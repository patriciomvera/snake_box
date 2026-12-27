import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1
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
private def s33111 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539291) (lf 8707755008982864412714) (lf 155653)) (node (lf 1319063) (lf 9150539902853831098384) (lf 1319063) (lf 1319063)) (node (lf 127008023109831) (lf 76972189679628) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250155) (lf 9002956938666584981512) (lf 16846250155) (lf 16846250155))) (node (node (lf 684626317392527492) (lf 1116999919636250640) (lf 8707755016679445807160) (lf 684626317392527492)) (node (lf 3288637449) (lf 8265123213309972791320) (lf 3288637449) (lf 3288637449)) (node (lf 8929188018558074372242) (lf 1004400584578973734) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023543) (lf 8707745985290935238668) (lf 2023543) (lf 2023543))) (node (node (lf 10805715085) (lf 95662343831587) (lf 10805715085) (lf 10805715085)) (node (lf 131403384971431) (lf 9150422824656682041388) (lf 131403384971431) (lf 131403384971431)) (node (lf 138003542139091) (lf 945864779774967878) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980549853) (lf 990899680093700116) (lf 16980549853) (lf 16980549853))) (node (node (lf 84122774184073) (lf 6346364587667236257808) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711622839) (lf 1116992771199664182) (lf 16711622839) (lf 16711622839)) (node (lf 1925315) (lf 6789140484234552836104) (lf 1925315) (lf 1925315)) (node (lf 3424565) (lf 8707755005684329529380) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7158066364012550996100) (lf 3309929) (lf 891820483057057840) (lf 7158066364012550996100)) (node (lf 6509830161) (lf 6862963498122637312024) (lf 6509830161) (lf 6509830161)) (node (lf 5302214667) (lf 1099000914021089292) (lf 5302214667) (lf 5302214667)) (node (lf 1958095) (lf 9002677717688710758412) (lf 1958095) (lf 1958095))) (node (node (lf 13624369291) (lf 954846689523949592) (lf 9003056050843736145988) (lf 13624369291)) (node (lf 58827831894059) (lf 7600842270470639566876) (lf 58827831894059) (lf 58827831894059)) (node (lf 121510330785941) (lf 1098971775352168490) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577650871) (lf 6125057704176870785044) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161436819) (lf 927848737836482614) (lf 14161436819) (lf 14161436819)) (node (lf 1089971177395601554) (lf 9150539918246993887276) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 123709890977949) (lf 120960372695122) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658067553) (lf 6567788577942053109796) (lf 8658067553) (lf 8658067553))) (node (node (lf 6789122479188201341064) (lf 7822122127965194256400) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16845856923) (lf 981902372551442504) (lf 16845856923) (lf 16845856923)) (node (lf 6778560549) (lf 8707610875103090622472) (lf 6778560549) (lf 6778560549)) (node (lf 3178821) (lf 828753594659766310) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074183301) (lf 3391869) (lf 134155183489072) (lf 11074183301)) (node (lf 1400995) (lf 8264925054926368129048) (lf 1400995) (lf 1400995)) (node (lf 12322920488879339945998) (lf 1004418175557320724) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577896691) (lf 6789149493632830849036) (lf 16577896691) (lf 16577896691))) (node (node (lf 774698310208405636) (lf 954870333855924252) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 59926403964965) (lf 1134992876326420508) (lf 59926403964965) (lf 59926403964965)) (node (lf 12618104422856248573974) (lf 134148203995184) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905641238713) (lf 7748380189865518874644) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 117108525670533) (lf 116553870278691) (lf 117108525670533) (lf 117108525670533)) (node (lf 1387172460662915092) (lf 9297978763947629002798) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 778327) (lf 1099005867393450088) (lf 778327) (lf 778327)) (node (lf 3326229) (lf 9002776810074652622884) (lf 3326229) (lf 3326229))) (node (node (lf 8043618171440365453450) (lf 6715398548333900709904) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516151) (lf 666607518017028104) (lf 516151) (lf 516151)) (node (lf 7986798663) (lf 1062924286098276360) (lf 7986798663) (lf 7986798663)) (node (lf 3539273) (lf 7305793449980110340134) (lf 3539273) (lf 3539273)))) (node (node (node (lf 11208417415) (lf 734172510832263184) (lf 9002902918560800620594) (lf 11208417415)) (node (lf 819750800901554310) (lf 9297996766251510611992) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 63227757748243) (lf 1004410480049553444) (lf 63227757748243) (lf 63227757748243)) (node (lf 8121131093) (lf 1044912086343614476) (lf 8121131093) (lf 8121131093))) (node (node (lf 13892706439) (lf 954857689941966892) (lf 13892706439) (lf 13892706439)) (node (lf 15906218149) (lf 8043564137036567134252) (lf 15906218149) (lf 15906218149)) (node (lf 15101239449) (lf 1062950674377728056) (lf 15101239449) (lf 15101239449)) (node (lf 16846250171) (lf 1062930883168043028) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429659287) (lf 1008922871206674467) (lf 14429659287) (lf 14429659287)) (node (lf 1107986675685277862) (lf 9298086850338686091310) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 942181) (lf 6124985639985762959368) (lf 942181) (lf 942181)) (node (lf 3473695) (lf 8707664933691781955620) (lf 3473695) (lf 3473695))) (node (node (lf 10805813389) (lf 8264979093723850162192) (lf 10805813389) (lf 10805813389)) (node (lf 5704818693) (lf 945830694914506760) (lf 5704818693) (lf 5704818693)) (node (lf 13282196222757368004680) (lf 8560117987306438590472) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3293523) (lf 891806189405732906) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 882803388063301680) (lf 1204357)) (node (lf 1269903) (lf 8265123208911926280208) (lf 1269903) (lf 1269903)) (node (lf 1035945575395639430) (lf 882782499154460684) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8389500973) (lf 8707908112678497615880) (lf 8389500973) (lf 8389500973))) (node (node (lf 83572548509828) (lf 774708756306296856) (lf 1098999267706437688) (lf 83572548509828)) (node (lf 7046733833) (lf 6862963500321660567580) (lf 7046733833) (lf 7046733833)) (node (lf 64327135158341) (lf 1004411579695415334) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147447) (lf 8707754992490189996044) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812111379) (lf 954870335063883822) (lf 1812111379) (lf 1812111379)) (node (lf 130853629149350) (lf 963864884029227052) (lf 130853629149350) (lf 130853629149350)) (node (lf 138003542139035) (lf 1044943972181205062) (lf 138003542139035) (lf 138003542139035)) (node (lf 1056887) (lf 9002902902068126203924) (lf 1056887) (lf 1056887))) (node (node (lf 10268893321) (lf 684626313029550096) (lf 10268893321) (lf 10268893321)) (node (lf 1531963) (lf 954865381221662778) (lf 1531963) (lf 1531963)) (node (lf 1597603) (lf 990882087102087176) (lf 1597603) (lf 1597603)) (node (lf 3408183) (lf 8560199067492894195748) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 1044942872669356080) (lf 1409392645)) (node (lf 15100813469) (lf 7895981166252251250712) (lf 15100813469) (lf 15100813469)) (node (lf 120410416439435) (lf 1004393986301149204) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911055) (lf 6567779557548658819084) (lf 16040911055) (lf 16040911055))) (node (node (lf 1946263563) (lf 981891931351760920) (lf 990907380299087946) (lf 1946263563)) (node (lf 96218878664843) (lf 9150368772665060474908) (lf 96218878664843) (lf 96218878664843)) (node (lf 14832803989) (lf 107758515421232) (lf 14832803989) (lf 14832803989)) (node (lf 113643749955258445950943288) (lf 6789140490831622602772) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1946329107) (lf 1008913531129298998) (lf 1946329107) (lf 1946329107)) (node (lf 3825623061) (lf 9298122878036193493036) (lf 3825623061) (lf 3825623061)) (node (lf 139103322218709) (lf 1062972121699680338) (lf 139103322218709) (lf 139103322218709)) (node (lf 3219847) (lf 990883188492779556) (lf 3219847) (lf 3219847))) (node (node (lf 6107127819) (lf 9297861653864642740240) (lf 6107127819) (lf 6107127819)) (node (lf 1126002723126591642) (lf 1135030259721961544) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15638241445) (lf 7305676339897124077576) (lf 15638241445) (lf 15638241445)) (node (lf 3293509) (lf 120957419520038) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1105927) (lf 3506557) (lf 7231952437086679138354) (lf 1105927)) (node (lf 125905692565637) (lf 819738699897421848) (lf 125905692565637) (lf 125905692565637)) (node (lf 13893197967) (lf 1044957719029415956) (lf 13893197967) (lf 13893197967)) (node (lf 16577880275) (lf 6567806579146423091212) (lf 16577880275) (lf 16577880275))) (node (node (lf 1171471) (lf 1116999920441557020) (lf 1171471) (lf 1171471)) (node (lf 59926672416781) (lf 8265096193911231774748) (lf 59926672416781) (lf 59926672416781)) (node (lf 16577650887) (lf 120958225211442) (lf 16577650887) (lf 16577650887)) (node (lf 2056315) (lf 6567806583544469602324) (lf 2056315) (lf 2056315))) (node (node (lf 954846693886673028) (lf 123156241842248) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93696104730989123407855638) (lf 9150422825756193669166) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827031) (lf 6124949611188743929864) (lf 1827031) (lf 1827031)) (node (lf 3473689) (lf 891802890870849572) (lf 3473689) (lf 3473689))) (node (node (lf 1279039888305635348) (lf 7822203192758487072784) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1597507) (lf 747672311309844488) (lf 1597507) (lf 1597507)) (node (lf 15638257863) (lf 7305712368694143107080) (lf 15638257863) (lf 15638257863)) (node (lf 3260747) (lf 8560172046994641551398) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1122313) (lf 878297594512916496) (lf 990907378688475186) (lf 1122313)) (node (lf 8486322024707295297670) (lf 1116976278525247512) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102158438020455122562727954) (lf 945846088077295652) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 136905641320661) (lf 8560090967907697573900) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 26939175854093) (lf 981891932693938220) (lf 26939175854093) (lf 26939175854093)) (node (lf 1433647) (lf 6863008545114027376684) (lf 1433647) (lf 1433647)) (node (lf 123159665344664) (lf 909834883244310596) (lf 123159665344664) (lf 123159665344664)) (node (lf 14020102025499227619436) (lf 7305712375291212873748) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14429642887) (lf 981902379597906006) (lf 14429642887) (lf 14429642887)) (node (lf 1515577) (lf 9298113871936450363438) (lf 1515577) (lf 1515577)) (node (lf 843811) (lf 6789068426640514777096) (lf 843811) (lf 843811)) (node (lf 3162411) (lf 990893084097576996) (lf 3162411) (lf 3162411))) (node (node (lf 121506572181645) (lf 954842291477479440) (lf 121506572181645) (lf 121506572181645)) (node (lf 116561454579844) (lf 1044909887320743944) (lf 116561454579844) (lf 116561454579844)) (node (lf 1925227) (lf 7748515291257270468616) (lf 1925227) (lf 1925227)) (node (lf 3490133) (lf 1098971775351783466) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1204359) (lf 3539297) (lf 1098976173398310960) (lf 1204359)) (node (lf 1826959) (lf 6346382606463792283672) (lf 1826959) (lf 1826959)) (node (lf 57729259986953) (lf 945832893937762316) (lf 57729259986953) (lf 57729259986953)) (node (lf 16980484325) (lf 6272559594774731063308) (lf 16980484325) (lf 16980484325))) (node (node (lf 5033517067) (lf 819744752580083736) (lf 990902981849858116) (lf 5033517067)) (node (lf 7046897673) (lf 7895981168451274506268) (lf 7046897673) (lf 7046897673)) (node (lf 1531287650685304852) (lf 122610311807014) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 16712130803) (lf 990907376138338316) (lf 16712130803) (lf 16712130803))) (node (node (lf 10134659219) (lf 1008901984982138926) (lf 10134659219) (lf 10134659219)) (node (lf 26941189365777) (lf 1135001672419442732) (lf 26941189365777) (lf 26941189365777)) (node (lf 138003407790235) (lf 1099000917913403462) (lf 138003407790235) (lf 138003407790235)) (node (lf 115457138689183988937637950) (lf 8707809040083765051412) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10805780629) (lf 9150269686876188377104) (lf 10805780629) (lf 10805780629)) (node (lf 11585104751532957909018) (lf 954876376337989704) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7852597349) (lf 6272640657369000624136) (lf 7852597349) (lf 7852597349)) (node (lf 3359035) (lf 8707809048879858073636) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630814725) (lf 3408249) (lf 1044943972181000240) (lf 4630814725)) (node (lf 1319057) (lf 9297933715856727310360) (lf 1319057) (lf 1319057)) (node (lf 1053962173196812426) (lf 1004400583371014164) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1958125) (lf 7453223273088327909388) (lf 1958125) (lf 1958125))) (node (node (lf 3020136461) (lf 774708756574732316) (lf 1062970471895367754) (lf 3020136461)) (node (lf 8633859947400709554314) (lf 8043600157037493141532) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 134705007206597) (lf 111057050353712) (lf 134705007206597) (lf 134705007206597)) (node (lf 13872528070710125199416) (lf 7748371182666264117268) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 5704458261) (lf 927848738104918074) (lf 5704458261) (lf 5704458261)) (node (lf 7852154901) (lf 9150593961442522431532) (lf 7852154901) (lf 7852154901)) (node (lf 1008927827197329564) (lf 127558315901032) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3326211) (lf 765702099828031524) (lf 3326211) (lf 3326211))) (node (node (lf 10537361547) (lf 774698305577123856) (lf 10537361547) (lf 10537361547)) (node (lf 12550774941) (lf 8265123242996786741326) (lf 12550774941) (lf 12550774941)) (node (lf 16443547845) (lf 9002776794681489833992) (lf 16443547845) (lf 16443547845)) (node (lf 3227975) (lf 7231925408891845099558) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4764917767) (lf 3408255) (lf 9002839868166017318962) (lf 4764917767)) (node (lf 1026915284114751620) (lf 8264961083723387158552) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1843407) (lf 1004393987374891044) (lf 1843407) (lf 1843407)) (node (lf 16309182643) (lf 8560054939110678544396) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301985295) (lf 878301994438541356) (lf 5301985295) (lf 5301985295)) (node (lf 11068532859376786243596) (lf 9150593952646429409308) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 9076798001593970114710) (lf 882806688410271800) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255135803) (lf 9002776801278559600660) (lf 8255135803) (lf 8255135803))) (node (node (lf 3691192343) (lf 954876383787122766) (lf 3691192343) (lf 3691192343)) (node (lf 135802102669491) (lf 963865983540854830) (lf 135802102669491) (lf 135802102669491)) (node (lf 193520556818464) (lf 6789032397843495747592) (lf 193520556818464) (lf 193520556818464)) (node (lf 3375389) (lf 1098968476816900132) (lf 3375389) (lf 3375389))) (node (node (lf 86322065875085) (lf 9150368766067990708240) (lf 86322065875085) (lf 86322065875085)) (node (lf 680003) (lf 801715506838388744) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 8560090965708674318344) (lf 16577781959) (lf 16577781959)) (node (lf 3440975) (lf 9002920926362240368678) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1677860873) (lf 878304191582781456) (lf 9003056040948131495986) (lf 1677860873)) (node (lf 7046750245) (lf 9298086838244058185752) (lf 7046750245) (lf 7046750245)) (node (lf 118211795902611) (lf 1044925280483532836) (lf 118211795902611) (lf 118211795902611)) (node (lf 136905641205973) (lf 7305739392490930634764) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10035172900632860393480) (lf 1116987276527599660) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 25841409253391) (lf 7896026213243641315372) (lf 25841409253391) (lf 25841409253391)) (node (lf 136354475966616) (lf 122610312052804) (lf 136354475966616) (lf 136354475966616)) (node (lf 1711438235534524524) (lf 8707664924895688933396) (lf 1711438235534524524) (lf 1711438235534524524))) (node (node (lf 13745439023113) (lf 1008926169741606947) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825655833) (lf 9298140893534214635566) (lf 3825655833) (lf 3825655833)) (node (lf 1990885) (lf 990873291008933896) (lf 1990885) (lf 1990885)) (node (lf 3457325) (lf 7305793448880598712356) (lf 3457325) (lf 3457325))) (node (node (lf 270363) (lf 1116971880478736400) (lf 270363) (lf 270363)) (node (lf 1630279) (lf 1099000913752653832) (lf 1630279) (lf 1630279)) (node (lf 7181262891) (lf 9002893888271801679880) (lf 7181262891) (lf 7181262891)) (node (lf 3424599) (lf 990889785965297706) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335435) (lf 3309923) (lf 120958627545136) (lf 1335435)) (node (lf 2214830097) (lf 7822122132363240767512) (lf 2214830097) (lf 2214830097)) (node (lf 1477237857281671176) (lf 1044912086343999500) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 1957999) (lf 7453151215494289850380) (lf 1957999) (lf 1957999))) (node (node (lf 13624254603) (lf 107212584845336) (lf 1044956072983199812) (lf 13624254603)) (node (lf 32438747504683) (lf 9297933718055750565916) (lf 32438747504683) (lf 32438747504683)) (node (lf 16443416787) (lf 1098969576328912934) (lf 16443416787) (lf 16443416787)) (node (lf 16577880279) (lf 1098999264753647628) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013723795) (lf 1135002774548742190) (lf 12013723795) (lf 12013723795)) (node (lf 3959873587) (lf 8265069181109560524844) (lf 3959873587) (lf 3959873587)) (node (lf 9224371956933029609626) (lf 1044946171204460618) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023647) (lf 9003056024455457079316) (lf 2023647) (lf 2023647))) (node (node (lf 101715631349897) (lf 6715317483540607893520) (lf 101715631349897) (lf 101715631349897)) (node (lf 12550824091) (lf 981901273039798344) (lf 12550824091) (lf 12550824091)) (node (lf 7315693637) (lf 7231871349203642138632) (lf 7315693637) (lf 7315693637)) (node (lf 3506491) (lf 1098999266364260388) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221568645) (lf 3506553) (lf 1098989367538040880) (lf 13221568645)) (node (lf 352291) (lf 7600842268271616311320) (lf 352291) (lf 352291)) (node (lf 7315480589) (lf 1004411578487455764) (lf 7315480589) (lf 7315480589)) (node (lf 1990771) (lf 8707601870102859120652) (lf 1990771) (lf 1990771))) (node (node (lf 95117487743109) (lf 878301993364799516) (lf 1098999269451268178) (lf 95117487743109)) (node (lf 26941055131685) (lf 954848888547246108) (lf 26941055131685) (lf 26941055131685)) (node (lf 9003002017000365523092) (lf 14967078960) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130793) (lf 9002749779680795328532) (lf 16712130793) (lf 16712130793))) (node (node (lf 86321931657363) (lf 1008913531397734458) (lf 86321931657363) (lf 86321931657363)) (node (lf 7852040213) (lf 819750794525327406) (lf 7852040213) (lf 7852040213)) (node (lf 1135030266232471708) (lf 134155385667700) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3440913) (lf 7305676355290286866468) (lf 3440913) (lf 3440913))) (node (node (lf 14698111123) (lf 8043555114444149587984) (lf 14698111123) (lf 14698111123)) (node (lf 2072749) (lf 8265123247394833252438) (lf 2072749) (lf 2072749)) (node (lf 1892455) (lf 891787497708060680) (lf 1892455) (lf 1892455)) (node (lf 3375433) (lf 9002812839971183280166) (lf 3375433) (lf 3375433)))) (node (node (node (lf 11208302727) (lf 13086818339) (lf 990899682106966066) (lf 11208302727)) (node (lf 6912663591) (lf 7600896311467144855576) (lf 6912663591) (lf 6912663591)) (node (lf 15034073232) (lf 1004400584444756004) (lf 15034073232) (lf 15034073232)) (node (lf 8121131123) (lf 828739301008605196) (lf 8121131123) (lf 8121131123))) (node (node (lf 13892722831) (lf 94568939323436) (lf 13892722831) (lf 13892722831)) (node (lf 11611234445) (lf 783720897994670124) (lf 11611234445) (lf 11611234445)) (node (lf 16711950551) (lf 1004418177973239864) (lf 16711950551) (lf 16711950551)) (node (lf 16980598971) (lf 909808493555744788) (lf 16980598971) (lf 16980598971))) (node (node (lf 5838921751) (lf 1117005970372755534) (lf 5838921751) (lf 5838921751)) (node (lf 100617327796375) (lf 1135002771931070510) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843421) (lf 8559919828922833928200) (lf 1843421) (lf 1843421)) (node (lf 3490077) (lf 7453286336677250744356) (lf 3490077) (lf 3490077))) (node (node (lf 121506572230797) (lf 9297978747454954586128) (lf 121506572230797) (lf 121506572230797)) (node (lf 1728707) (lf 1004410478170505224) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 7305739390291907379208) (lf 1908841) (lf 1908841)) (node (lf 3162451) (lf 8707908129171172032550) (lf 3162451) (lf 3162451)))) (node (node (node (lf 79791760533807327459983364) (lf 954870333050617872) (lf 990899682509619256) (lf 79791760533807327459983364)) (node (lf 3825524745) (lf 9150539907251877609496) (lf 3825524745) (lf 3825524745)) (node (lf 120410953375891) (lf 1098968476817285156) (lf 120410953375891) (lf 120410953375891)) (node (lf 1135043461982863572) (lf 8707691942095406694412) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10035244966473436856328) (lf 819750800632234030) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 91277957943850287122169870) (lf 9297978762848117375020) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12765696389844703002650) (lf 1098986069003329604) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 16980599021) (lf 990893083023835156) (lf 16980599021) (lf 16980599021))) (node (node (lf 10330428900450345598996) (lf 1117015865977405536) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 991289) (lf 7896044233139708969014) (lf 991289) (lf 991289)) (node (lf 1990887) (lf 6125057697579801018376) (lf 1990887) (lf 1990887)) (node (lf 3457327) (lf 8707745998485074772004) (lf 3457327) (lf 3457327))) (node (node (lf 221199) (lf 8265069165716397735952) (lf 221199) (lf 221199)) (node (lf 98530627489893313900199942) (lf 1004392886252634124) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906726059) (lf 8560199052099731406856) (lf 15906726059) (lf 15906726059)) (node (lf 3359067) (lf 7453367404769078444074) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 1098999266766913578) (lf 77978150488493595035746308)) (node (lf 1319055) (lf 9298113855443775946768) (lf 1319055) (lf 1319055)) (node (lf 1035945575865442498) (lf 122604942131212) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15772246187) (lf 1044956068956667912) (lf 15772246187) (lf 15772246187))) (node (node (lf 79174032212100) (lf 1134996725959720976) (lf 8707773031077955321912) (lf 79174032212100)) (node (lf 7046832165) (lf 9298140881439586730008) (lf 7046832165) (lf 7046832165)) (node (lf 8929206032956583854226) (lf 1004403883113906214) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121147507) (lf 9002893890470824935436) (lf 8121147507) (lf 8121147507))) (node (node (lf 10805715081) (lf 107214061240366) (lf 10805715081) (lf 10805715081)) (node (lf 131403384971407) (lf 9297996777246626889772) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510733439131) (lf 1004418178912763974) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980484317) (lf 8560172037099036901396) (lf 16980484317) (lf 16980484317))) (node (node (lf 101715094462613) (lf 6420151563962208682000) (lf 101715094462613) (lf 101715094462613)) (node (lf 136901614297241) (lf 8265069186607118663734) (lf 136901614297241) (lf 136901614297241)) (node (lf 1925283) (lf 7231862342004387381256) (lf 1925283) (lf 1925283)) (node (lf 3506485) (lf 9002902910864219226148) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1089541) (lf 3178861) (lf 909834881834975280) (lf 1089541)) (node (lf 10805813401) (lf 774702703623634968) (lf 10805813401) (lf 10805813401)) (node (lf 7181393995) (lf 738671709124853780) (lf 7181393995) (lf 7181393995)) (node (lf 1958063) (lf 6125057699778824273932) (lf 1958063) (lf 1958063))) (node (node (lf 13624500363) (lf 954870333587488792) (lf 9003074065242245660740) (lf 13624500363)) (node (lf 90068884478223274941366282) (lf 7822203199355556839452) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 117112149942421) (lf 97862910623792) (lf 117112149942421) (lf 117112149942421)) (node (lf 9150697582724241866934) (lf 6272631656766815633428) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7748434236364146507923) (lf 954870335600754742) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1089973376418857106) (lf 9298113870836938735660) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 139103053766869) (lf 122610312167506) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658034785) (lf 6789149506826970382372) (lf 8658034785) (lf 8658034785))) (node (node (lf 1269787) (lf 7895909104260166680592) (lf 1269787) (lf 1269787)) (node (lf 138001260109995) (lf 1008923970718318664) (lf 138001260109995) (lf 138001260109995)) (node (lf 15906709733) (lf 9002758780282980319240) (lf 15906709733) (lf 15906709733)) (node (lf 3195205) (lf 882796790993518630) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221666949) (lf 3416479) (lf 1062977062656868400) (lf 13221666949)) (node (lf 1466531) (lf 9150368770466037219352) (lf 1466531) (lf 1466531)) (node (lf 12322920488879339913230) (lf 120956211945492) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846332147) (lf 8560036924712169029644) (lf 16846332147) (lf 16846332147))) (node (node (lf 774704907479523466) (lf 963877533110681628) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 59926403964941) (lf 7822347314543632957468) (lf 59926403964941) (lf 59926403964941)) (node (lf 14430134471) (lf 134155384815664) (lf 14430134471) (lf 14430134471)) (node (lf 16712114361) (lf 8560036929110215540756) (lf 16712114361) (lf 16712114361))) (node (node (lf 702645114753925252) (lf 116561319460936) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1499191) (lf 837765193034842158) (lf 1499191) (lf 1499191)) (node (lf 778319) (lf 1099008059235991647) (lf 778319) (lf 778319)) (node (lf 3375385) (lf 801730896981262372) (lf 3375385) (lf 3375385))) (node (node (lf 1286173) (lf 6862972500923845558288) (lf 1286173) (lf 1286173)) (node (lf 516143) (lf 1004384089891045384) (lf 516143) (lf 516143)) (node (lf 6912794663) (lf 1098953083654111240) (lf 6912794663) (lf 6912794663)) (node (lf 3162443) (lf 7453367402570055188518) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13355901063) (lf 878287698908119056) (lf 990902980641898546) (lf 13355901063)) (node (lf 1035927981531652258) (lf 927825091357114392) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 102158438020456222141603906) (lf 891802892548751396) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8389566549) (lf 1062926485121531916) (lf 8389566549) (lf 8389566549))) (node (node (lf 13892968591) (lf 954870334929666092) (lf 13892968591) (lf 13892968591)) (node (lf 130303739076749) (lf 8264925065921484406828) (lf 130303739076749) (lf 130303739076749)) (node (lf 16711852185) (lf 1062972119954849848) (lf 16711852185) (lf 16711852185)) (node (lf 16846119099) (lf 1098959680723877908) (lf 16846119099) (lf 16846119099))) (node (node (lf 12282159251) (lf 1008922877850550356) (lf 12282159251) (lf 12282159251)) (node (lf 1107986675685277846) (lf 7896161322331974303790) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 876647) (lf 6272559592575707807752) (lf 876647) (lf 876647)) (node (lf 3490079) (lf 9002812838871671652388) (lf 3490079) (lf 3490079))) (node (node (lf 121506840682637) (lf 9150422809263519252496) (lf 121506840682637) (lf 121506840682637)) (node (lf 97926681115941660810297348) (lf 1004418174752014344) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16712016103) (lf 8707691939896383438856) (lf 16712016103) (lf 16712016103)) (node (lf 3342675) (lf 120957687955498) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1335429) (lf 3473761) (lf 120958224842800) (lf 1335429)) (node (lf 1826971) (lf 9150593946049359642640) (lf 1826971) (lf 1826971)) (node (lf 8486466157489704943750) (lf 891789698409218060) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788191944845590572) (lf 9003056017858387312648) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1006739467) (lf 878296495538143256) (lf 9003056044246666379320) (lf 1006739467)) (node (lf 3825606665) (lf 774704902646890524) (lf 3825606665) (lf 3825606665)) (node (lf 46734814781461) (lf 1004413778718703654) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986896951) (lf 7748542315054057996300) (lf 7986896951) (lf 7986896951))) (node (node (lf 3422724115) (lf 963865988708352046) (lf 3422724115) (lf 3422724115)) (node (lf 130853629149326) (lf 981879282807144492) (lf 130853629149326) (lf 130853629149326)) (node (lf 138003407855819) (lf 1062958370959122502) (lf 138003407855819) (lf 138003407855819)) (node (lf 1007735) (lf 7748542319452104507412) (lf 1007735) (lf 1007735))) (node (node (lf 12416393367) (lf 7822104113566684741648) (lf 12416393367) (lf 12416393367)) (node (lf 32439015923739) (lf 1008908577555415098) (lf 32439015923739) (lf 32439015923739)) (node (lf 8929278100447367282850) (lf 8560027915313891016712) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424567) (lf 8707773020082839044132) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483134469) (lf 3277173) (lf 1062957271447273520) (lf 2483134469)) (node (lf 10805780625) (lf 8043555118842196099096) (lf 10805780625) (lf 10805780625)) (node (lf 1053962173398212802) (lf 81370236190740) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040911023) (lf 6789140486433576091660) (lf 16040911023) (lf 16040911023))) (node (node (lf 24740957921293) (lf 1008913529116033048) (lf 8707809069770579001418) (lf 24740957921293)) (node (lf 102816082649227) (lf 9297942725255005323292) (lf 102816082649227) (lf 102816082649227)) (node (lf 16443416773) (lf 122608700391472) (lf 16443416773) (lf 16443416773)) (node (lf 13872528070710259515448) (lf 7231862348601457147924) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1946361877) (lf 1116999922186387510) (lf 1946361877) (lf 1946361877)) (node (lf 7852204083) (lf 8265123224305089069100) (lf 7852204083) (lf 7852204083)) (node (lf 123709890928797) (lf 1098993765584724050) (lf 123709890928797) (lf 123709890928797)) (node (lf 3227907) (lf 8560036937906308562980) (lf 3227907) (lf 3227907))) (node (node (lf 6107389979) (lf 6420241635954756255760) (lf 6107389979) (lf 6107389979)) (node (lf 1532077) (lf 1135043453861691464) (lf 1532077) (lf 1532077)) (node (lf 16443613413) (lf 7453250292487068925960) (lf 16443613413) (lf 16443613413)) (node (lf 3342661) (lf 1044926379994775590) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1006706695) (lf 3539325) (lf 990893085037101106) (lf 1006706695)) (node (lf 94569074278532) (lf 7600878297068635340824) (lf 94569074278532) (lf 94569074278532)) (node (lf 16040714439) (lf 1062930883168428052) (lf 16040714439) (lf 16040714439)) (node (lf 16577880243) (lf 6789167508031340363788) (lf 16577880243) (lf 16577880243))) (node (node (lf 1140973575) (lf 1135014318951071772) (lf 1140973575) (lf 1140973575)) (node (lf 59926403915789) (lf 8265105201110486532124) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430036119) (lf 122610311905330) (lf 14430036119) (lf 14430036119)) (node (lf 8389615731) (lf 7231889370199221420052) (lf 8389615731) (lf 8389615731))) (node (node (lf 954848892909928580) (lf 123158389325896) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 93696104730989123407757334) (lf 9297996778346138517550) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827023) (lf 6272523563778688778248) (lf 1827023) (lf 1827023)) (node (lf 3490073) (lf 120957285302308) (lf 3490073) (lf 3490073))) (node (node (lf 1279039888305635340) (lf 7895990169053459496976) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 565315) (lf 1004393985495842824) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 7453286321284087955464) (lf 15638257831) (lf 15638257831)) (node (lf 3342667) (lf 9002893904764476096550) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13745036271623) (lf 819744752043212816) (lf 8560235103986494619698) (lf 13745036271623)) (node (lf 3288653861) (lf 1134990677303164952) (lf 3288653861) (lf 3288653861)) (node (lf 102158438020456222074355730) (lf 1004418176631062564) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 139104664576213) (lf 8707664920497642422284) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 26939175854089) (lf 1008900880973791267) (lf 26939175854089) (lf 26939175854089)) (node (lf 26941189349415) (lf 819749695013699628) (lf 26941189349415) (lf 26941189349415)) (node (lf 1117015867253227672) (lf 945863680263340100) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 14020102025499227619436) (lf 7453286327881157722132) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14429905047) (lf 1008923977362178134) (lf 14429905047) (lf 14429905047)) (node (lf 466999) (lf 9150548926545760272430) (lf 466999) (lf 466999)) (node (lf 106994141370981130044981282) (lf 7231790284410349322248) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309867) (lf 8560118002699601379364) (lf 3309867) (lf 3309867))) (node (node (lf 14832345237) (lf 963849490866438160) (lf 14832345237) (lf 14832345237)) (node (lf 125357547602052) (lf 1062924286098661384) (lf 125357547602052) (lf 125357547602052)) (node (lf 7315742795) (lf 990899679288393736) (lf 7315742795) (lf 7315742795)) (node (lf 3539285) (lf 6789203553321033809962) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1335431) (lf 3162467) (lf 882806686598234160) (lf 1335431)) (node (lf 999887088542466190) (lf 6420169582758764707864) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 57729259970569) (lf 1004418175020449804) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676909) (lf 666609713886167052) (lf 15906676909) (lf 15906676909))) (node (node (lf 9597722763) (lf 878301993096364056) (lf 9002920942854914785348) (lf 9597722763)) (node (lf 10920724719606016802824) (lf 8043555121041219354652) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 1531287650685190164) (lf 1044926379995160614) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 16712130791) (lf 9002956940865608237068) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403094675) (lf 1008913530592428078) (lf 10403094675) (lf 10403094675)) (node (lf 3288719377) (lf 7822347323339725979692) (lf 3288719377) (lf 3288719377)) (node (lf 9224371956933029675210) (lf 945866978798223434) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056439) (lf 1044956069761974292) (lf 2056439) (lf 2056439))) (node (node (lf 101715094446217) (lf 9297843639466133225488) (lf 101715094446217) (lf 101715094446217)) (node (lf 11585104751532957843482) (lf 963883575726948424) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7047258181) (lf 747672308155727880) (lf 7047258181) (lf 7047258181)) (node (lf 3391803) (lf 9002956954059747770404) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9463472261) (lf 3424633) (lf 1062958370958917680) (lf 9463472261)) (node (lf 1843361) (lf 6715398552731947221016) (lf 1843361) (lf 1843361)) (node (lf 8634058124478159274122) (lf 882786897200971796) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1958121) (lf 7748371178268217606156) (lf 1958121) (lf 1958121))) (node (node (lf 86321394720907) (lf 878296495806578716) (lf 1098999268914397258) (lf 86321394720907)) (node (lf 8633913990596238000266) (lf 8264961085922410414108) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 121510330671253) (lf 115455096930352) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905775554793) (lf 990882087907393556) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1946329093) (lf 954870335869190202) (lf 1946329093) (lf 1946329093)) (node (lf 3825508373) (lf 9298167914032467279916) (lf 3825508373) (lf 3825508373)) (node (lf 9298167940976811344028) (lf 129757136912479) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3178761) (lf 6567806592340562624548) (lf 3178761) (lf 3178761))) (node (node (lf 12550643867) (lf 7600833256674315042832) (lf 12550643867) (lf 12550643867)) (node (lf 16980074669) (lf 8265105231896812109908) (lf 16980074669) (lf 16980074669)) (node (lf 16443547813) (lf 801715503818473480) (lf 16443547813) (lf 16443547813)) (node (lf 3260743) (lf 7453286337776762372134) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4765048839) (lf 3441023) (lf 7305793456577180106802) (lf 4765048839)) (node (lf 1368103) (lf 9150404799263056248856) (lf 1368103) (lf 1368103)) (node (lf 15101190289) (lf 765702102982148132) (lf 15101190289) (lf 15101190289)) (node (lf 9224480056519836713138) (lf 8707628891700623392780) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956875) (lf 837764099630121004) (lf 9731956875) (lf 9731956875)) (node (lf 11611234469) (lf 9298167905236374257692) (lf 11611234469) (lf 11611234469)) (node (lf 15101255893) (lf 1004410481391730744) (lf 15101255893) (lf 15101255893)) (node (lf 16980599027) (lf 801722100888240148) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838675991) (lf 963883583041880142) (lf 5838675991) (lf 5838675991)) (node (lf 101717107859607) (lf 981880382318772270) (lf 101717107859607) (lf 101717107859607)) (node (lf 1585337444088922144) (lf 7231754255613330292744) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3391773) (lf 6789203550022498926628) (lf 3391773) (lf 3391773))) (node (node (lf 10537361557) (lf 9297942718657935556624) (lf 10537361557) (lf 10537361557)) (node (lf 1614019) (lf 828737104602660872) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 8707664918298619166728) (lf 16577781927) (lf 16577781927)) (node (lf 3457359) (lf 9002956955159259398182) (lf 3457359) (lf 3457359)))) (node (node (node (lf 40133852274697) (lf 89619861930000) (lf 9003074055346641010738) (lf 40133852274697)) (node (lf 3825606695) (lf 7896161310237346398232) (lf 3825606695) (lf 3825606695)) (node (lf 133605361361107) (lf 1044957720103157796) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104664461525) (lf 7453313345080875483148) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10035244958226898321416) (lf 1116999921515298860) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 61026049810471) (lf 8043600165833586163756) (lf 61026049810471) (lf 61026049810471)) (node (lf 1794139) (lf 1044942872669577284) (lf 1794139) (lf 1794139)) (node (lf 139105067245805) (lf 7231952420594004721684) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 18143619751945) (lf 1008926176385433690) (lf 18143619751945) (lf 18143619751945)) (node (lf 8120639543) (lf 9150593962542034059310) (lf 8120639543) (lf 8120639543)) (node (lf 1876163) (lf 8559955857719852957704) (lf 1876163) (lf 1876163)) (node (lf 3359023) (lf 7453367401470543560740) (lf 3359023) (lf 3359023))) (node (node (lf 270359) (lf 1134986279256653840) (lf 270359) (lf 270359)) (node (lf 47834058006599) (lf 666609717040283660) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040960235) (lf 8707754990291166740488) (lf 16040960235) (lf 16040960235)) (node (lf 3473751) (lf 9002812842170206535722) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1597579) (lf 3342691) (lf 1044936275599491120) (lf 1597579)) (node (lf 6509830173) (lf 9297861658262689251352) (lf 6509830173) (lf 6509830173)) (node (lf 1663051) (lf 1044957718492545036) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 7748299120674179547148) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476787339) (lf 927848735823216664) (lf 1062970471492714564) (lf 11476787339)) (node (lf 32438613270539) (lf 6715398554930970476572) (lf 32438613270539) (lf 32438613270539)) (node (lf 14295916693) (lf 1099000915765919782) (lf 14295916693) (lf 14295916693)) (node (lf 16577880247) (lf 8707908114877520871436) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161207443) (lf 1135014320159031342) (lf 14161207443) (lf 14161207443)) (node (lf 133603213631667) (lf 9150512896649229615148) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956382669815962) (lf 1044957722653294666) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1958111) (lf 9003074038853966594068) (lf 1958111) (lf 1958111))) (node (node (lf 10805780617) (lf 6862891436130552741904) (lf 10805780617) (lf 10805780617)) (node (lf 16845856947) (lf 1008922871206674504) (lf 16845856947) (lf 16845856947)) (node (lf 7315693605) (lf 7453232278088559411208) (lf 7315693605) (lf 7315693605)) (node (lf 3522875) (lf 8707908128071660404772) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10000375941) (lf 3539321) (lf 1098993765584617520) (lf 10000375941)) (node (lf 417827) (lf 7822203197156533583896) (lf 417827) (lf 417827)) (node (lf 7315431437) (lf 909808494965243924) (lf 7315431437) (lf 7315431437)) (node (lf 7852679251) (lf 9002749775282748817420) (lf 7852679251) (lf 7852679251))) (node (node (lf 95118293082253) (lf 878304192388087836) (lf 9003074072938827055186) (lf 95118293082253)) (node (lf 26941055131661) (lf 963856087936204828) (lf 26941055131661) (lf 26941055131661)) (node (lf 1761367) (lf 127550328922160) (lf 1761367) (lf 1761367)) (node (lf 136905775456441) (lf 747678905225494548) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 117108525670547) (lf 1116999922454822970) (lf 117108525670547) (lf 117108525670547)) (node (lf 1387139474911428628) (lf 7822239238048180518958) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 1826911) (lf 1062977062656868447) (lf 1826911) (lf 1826911)) (node (lf 3457297) (lf 990885387516067876) (lf 3457297) (lf 3457297))) (node (node (lf 12550627467) (lf 8264916043329066860560) (lf 12550627467) (lf 12550627467)) (node (lf 2072733) (lf 122606687084582) (lf 2072733) (lf 2072733)) (node (lf 7986815079) (lf 909801896485978120) (lf 7986815079) (lf 7986815079)) (node (lf 3424585) (lf 7231952430489609371686) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13355786375) (lf 117660831105059) (lf 8560172053591711318066) (lf 13355786375)) (node (lf 100617059360903) (lf 7822257240352062128152) (lf 100617059360903) (lf 100617059360903)) (node (lf 1728595) (lf 828752497765449764) (lf 1728595) (lf 1728595)) (node (lf 68727597867093) (lf 882782497342357516) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11745222795) (lf 107213927022636) (lf 11745222795) (lf 11745222795)) (node (lf 15906218155) (lf 7600842279266732589100) (lf 15906218155) (lf 15906218155)) (node (lf 15101255833) (lf 120958627864632) (lf 15101255833) (lf 15101255833)) (node (lf 16846315739) (lf 945837291111579668) (lf 16846315739) (lf 16846315739))) (node (node (lf 10268893331) (lf 1135020368882270286) (lf 10268893331) (lf 10268893331)) (node (lf 135801968418983) (lf 7822347324439237607470) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101304993) (lf 8707493781512778776584) (lf 15101304993) (lf 15101304993)) (node (lf 3522845) (lf 7748434241857140441124) (lf 3522845) (lf 3522845))) (node (node (lf 14832345243) (lf 837748700360425488) (lf 14832345243) (lf 14832345243)) (node (lf 1613893) (lf 891787499385962504) (lf 1613893) (lf 1613893)) (node (lf 8121032807) (lf 7453313342881852227592) (lf 8121032807) (lf 8121032807)) (node (lf 3195219) (lf 9003056034351061729318) (lf 3195219) (lf 3195219)))) (node (node (node (lf 84122371432583) (lf 963877532305375248) (lf 8560172056890246201400) (lf 84122371432583)) (node (lf 7046897703) (lf 9298113859841822457880) (lf 7046897703) (lf 7046897703)) (node (lf 133605092909203) (lf 1099000915631702052) (lf 133605092909203) (lf 133605092909203)) (node (lf 1117027414004498644) (lf 7305793435686459179020) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 9731956877) (lf 878301994572759086) (lf 9731956877) (lf 9731956877)) (node (lf 91277957943850287122137102) (lf 837764093523214380) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12765696389844702937114) (lf 1099000917779185732) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 16980599005) (lf 8560117993903508357140) (lf 16980599005) (lf 16980599005))) (node (node (lf 10330428896601853558792) (lf 1135030264486920288) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8120639513) (lf 8264979114614571089974) (lf 8120639513) (lf 8120639513)) (node (lf 1892547) (lf 6272631650169745866760) (lf 1892547) (lf 1892547)) (node (lf 3506479) (lf 9002893903664964468772) (lf 3506479) (lf 3506479))) (node (node (lf 188431) (lf 9150512881256066826256) (lf 188431) (lf 188431)) (node (lf 98531217785703672605851654) (lf 747674510333100044) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943819) (lf 8707773004689676255240) (lf 16040943819) (lf 16040943819)) (node (lf 3391835) (lf 8560172049193664806954) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 1106053) (lf 3375457) (lf 8707908131370195288106) (lf 1106053)) (node (lf 1826977) (lf 8265105194513416765456) (lf 1826977) (lf 1826977)) (node (lf 963883583311200390) (lf 801717705861644300) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1941613) (lf 1062970467466182664) (lf 1941613) (lf 1941613))) (node (node (lf 83572078723204) (lf 1135014318145765392) (lf 1044956072177893432) (lf 83572078723204)) (node (lf 3825508361) (lf 6420241642551826022428) (lf 3825508361) (lf 3825508361)) (node (lf 8929206034056095482002) (lf 882796792805621798) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147495) (lf 990900779068473356) (lf 8121147495) (lf 8121147495))) (node (node (lf 720655664502898824) (lf 927848737299611694) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 131403384938639) (lf 927836086473392172) (lf 131403384938639) (lf 131403384938639)) (node (lf 138003542139083) (lf 120959567388742) (lf 138003542139083) (lf 138003542139083)) (node (lf 1139548161054703836) (lf 8707745989688981749780) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10268893333) (lf 6715299469142098378768) (lf 10268893333) (lf 10268893333)) (node (lf 16711622809) (lf 9298122883533751631926) (lf 16711622809) (lf 16711622809)) (node (lf 1990851) (lf 7305649318299359805448) (lf 1990851) (lf 1990851)) (node (lf 3522869) (lf 7748542328248197529636) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1409359877) (lf 3244397) (lf 945863679390810160) (lf 1409359877)) (node (lf 10805813393) (lf 7600833261072361553944) (lf 10805813393) (lf 10805813393)) (node (lf 99740291233317385788735498) (lf 1004392886789505044) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943823) (lf 6272631652368769122316) (lf 16040943823) (lf 16040943823))) (node (node (lf 1155085) (lf 963859940656201752) (lf 1098999268645961798) (lf 1155085)) (node (lf 90068884532266470469812234) (lf 7895990175650529263644) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14832804037) (lf 122607492284464) (lf 14832804037) (lf 14832804037)) (node (lf 2039929) (lf 738671705970737172) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 963877534855512118) (lf 1220629) (lf 1220629)) (node (lf 8929061901273685835922) (lf 8265105209906579554348) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510733455517) (lf 1044950569250971730) (lf 121510733455517) (lf 121510733455517)) (node (lf 3162371) (lf 7231871364596804927524) (lf 3162371) (lf 3162371))) (node (node (lf 3959660571) (lf 8264843985735028801552) (lf 3959660571) (lf 3959660571)) (node (lf 138001260109979) (lf 1008926169741606984) (lf 138001260109979) (lf 138001260109979)) (node (lf 16443580645) (lf 765686706665242632) (lf 16443580645) (lf 16443580645)) (node (lf 3227973) (lf 891803990382477350) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221798021) (lf 3441021) (lf 1099005860212703280) (lf 13221798021)) (node (lf 1351717) (lf 9297942723055982067736) (lf 1351717) (lf 1351717)) (node (lf 13893198023) (lf 122610311659540) (lf 13893198023) (lf 13893198023)) (node (lf 16443662547) (lf 9002758782482003574796) (lf 16443662547) (lf 16443662547))) (node (node (lf 774704907278172292) (lf 981891931620196380) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 26941055082509) (lf 8265069172313467502620) (lf 26941055082509) (lf 26941055082509)) (node (lf 16577650899) (lf 1004410480989077554) (lf 16577650899) (lf 16577650899)) (node (lf 16712016057) (lf 8707610881700160389140) (lf 16712016057) (lf 16712016057))) (node (node (lf 7822122132367603810436) (lf 117660831105096) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93694038668630720082395158) (lf 7822257252446690033710) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1843423) (lf 5460866824533992112136) (lf 1843423) (lf 1843423)) (node (lf 3408153) (lf 828752495148138532) (lf 3408153) (lf 3408153))) (node (node (lf 10477894764999764770828) (lf 783705504831881232) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1515681) (lf 738665112055087112) (lf 1515681) (lf 1515681)) (node (lf 16040927463) (lf 6789203534629336137736) (lf 16040927463) (lf 16040927463)) (node (lf 3195211) (lf 7748515307749944885286) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13356032135) (lf 774708755769425936) (lf 8560199075189475590194) (lf 13356032135)) (node (lf 1035923583015338118) (lf 954846689523990552) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 102157552558725185994768402) (lf 1004411579561197604) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 112434676557187077582389332) (lf 1098955282677366796) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 7600842263877932630150) (lf 963877534184423468) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 15906218125) (lf 9150368781461153497132) (lf 15906218125) (lf 15906218125)) (node (lf 16711950489) (lf 891820484734795844) (lf 16711950489) (lf 16711950489)) (node (lf 9298289549712696230074) (lf 6789203541226405904404) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429642899) (lf 1117009268907638868) (lf 14429642899) (lf 14429642899)) (node (lf 1107986675685179542) (lf 8265096203806836424750) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 942183) (lf 666607514862911496) (lf 942183) (lf 942183)) (node (lf 3522847) (lf 7231952429390097743908) (lf 3522847) (lf 3522847))) (node (node (lf 14832378013) (lf 9297996761853464100880) (lf 14832378013) (lf 14832378013)) (node (lf 125908377182341) (lf 120955406639112) (lf 125908377182341) (lf 125908377182341)) (node (lf 16712016101) (lf 9002839845076273135624) (lf 16712016101) (lf 16712016101)) (node (lf 3391829) (lf 1044928579018031146) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 1044932977064558640) (lf 1597573)) (node (lf 1237135) (lf 9298167898639304491024) (lf 1237135) (lf 1237135)) (node (lf 57729259987013) (lf 1004411577950584844) (lf 57729259987013) (lf 57729259987013)) (node (lf 16980484331) (lf 9003074032256896827400) (lf 16980484331) (lf 16980484331))) (node (node (lf 2885787659) (lf 783715955561054232) (lf 8707755023276515573828) (lf 2885787659)) (node (lf 7046897713) (lf 7600833263271384809500) (lf 7046897713) (lf 7046897713)) (node (lf 64327135158293) (lf 1004418176765280294) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986798647) (lf 990902978091761676) (lf 7986798647) (lf 7986798647))) (node (node (lf 5570207763) (lf 963877534318641198) (lf 5570207763) (lf 5570207763)) (node (lf 130853629116558) (lf 1008900880974020652) (lf 130853629116558) (lf 130853629116558)) (node (lf 120410684874907) (lf 1062972120894373958) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007727) (lf 990902978628632596) (lf 1007727) (lf 1007727))) (node (node (lf 88520954912905) (lf 7895891089861657165840) (lf 88520954912905) (lf 88520954912905)) (node (lf 11584834533905444192282) (lf 1116994970222919738) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1876069) (lf 8707601867903835865096) (lf 1876069) (lf 1876069)) (node (lf 3506487) (lf 9002920925262728740900) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630618117) (lf 3252619) (lf 1098986069003108400) (lf 4630618117)) (node (lf 1319065) (lf 8264916047727113371672) (lf 1319065) (lf 1319065)) (node (lf 981897982089117834) (lf 122605479002132) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040714415) (lf 7231862344203410636812) (lf 16040714415) (lf 16040714415))) (node (node (lf 1946296333) (lf 1116999920173121560) (lf 9002956974950468698186) (lf 1946296333)) (node (lf 6862972516324592599178) (lf 819740898920677404) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14295802005) (lf 108858027065392) (lf 14295802005) (lf 14295802005)) (node (lf 13872496543863466164280) (lf 7305649324896429572116) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 46731190542357) (lf 1135014320695902262) (lf 46731190542357) (lf 46731190542357)) (node (lf 3422855189) (lf 9150566939844758159404) (lf 3422855189) (lf 3422855189)) (node (lf 139103053717661) (lf 1099000918718709842) (lf 139103053717661) (lf 139103053717661)) (node (lf 3285391) (lf 8707610890496253411364) (lf 3285391) (lf 3285391))) (node (node (lf 85232590957988797898440714) (lf 6715389541134645952528) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1532061) (lf 8043735292514105196622) (lf 1532061) (lf 1532061)) (node (lf 15906676933) (lf 8560054936911655288840) (lf 15906676933) (lf 15906676933)) (node (lf 3162439) (lf 1062940778772693030) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2617319431) (lf 3359103) (lf 8560118010396182773810) (lf 2617319431)) (node (lf 125355869642914) (lf 7822239225953552613400) (lf 125355869642914) (lf 125355869642914)) (node (lf 13893165199) (lf 1062972117538930708) (lf 13893165199) (lf 13893165199)) (node (lf 16846315731) (lf 7231889365801174908940) (lf 16846315731) (lf 16846315731))) (node (node (lf 3154255887) (lf 783720904101576748) (lf 3154255887) (lf 3154255887)) (node (lf 11068532859376786292772) (lf 8265123215508996046876) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16577650839) (lf 1062972119552196658) (lf 16577650839) (lf 16577650839)) (node (lf 8389615707) (lf 990885386442326036) (lf 8389615707) (lf 8389615707))) (node (node (lf 954848893111279748) (lf 136352529055816) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 101717107957927) (lf 927837185985019950) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843297) (lf 630578717843881992) (lf 1843297) (lf 1843297)) (node (lf 3522841) (lf 1044925280483147812) (lf 3522841) (lf 3522841))) (node (node (lf 1279038238836817932) (lf 8043564121643404345360) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 581699) (lf 74773166424072) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 7748434226463977652232) (lf 16040911047) (lf 16040911047)) (node (lf 3359055) (lf 8560181054193896308774) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1677795335) (lf 878301992559493136) (lf 1044956071775240242) (lf 1677795335)) (node (lf 3825524773) (lf 7822347312344609701912) (lf 3825524773) (lf 3825524773)) (node (lf 120410953392339) (lf 120957285687332) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028069) (lf 9002812825677532119052) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 26939175837705) (lf 1008900885470511148) (lf 26939175837705) (lf 26939175837705)) (node (lf 61026184060971) (lf 7600878308063751618604) (lf 61026184060971) (lf 61026184060971)) (node (lf 136353804877976) (lf 1004418178778546244) (lf 136353804877976) (lf 136353804877976)) (node (lf 1711438235534573684) (lf 990889784488902676) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 7896026202252887867526) (lf 1117010368419266646) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3825655833) (lf 9298122879135705120814) (lf 3825655833) (lf 3825655833)) (node (lf 1892581) (lf 7305577260705321746440) (lf 1892581) (lf 1892581)) (node (lf 3326251) (lf 8707691955289546227748) (lf 3326251) (lf 3326251))) (node (node (lf 14832345229) (lf 981863889644355600) (lf 14832345229) (lf 14832345229)) (node (lf 1026937276495052932) (lf 1098953083654234120) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315742763) (lf 8560172030501967134728) (lf 7315742763) (lf 7315742763)) (node (lf 3359063) (lf 7231925411090868355114) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597575) (lf 3195235) (lf 891813885987192880) (lf 1597575)) (node (lf 1318945) (lf 6715317487938654404632) (lf 1318945) (lf 1318945)) (node (lf 1477220814650114056) (lf 120955675074572) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16980484269) (lf 6789068428839538032652) (lf 16980484269) (lf 16980484269))) (node (node (lf 10403029131) (lf 878304192119652376) (lf 990907379896434756) (lf 10403029131)) (node (lf 10920940896786848186376) (lf 8264916049926136627228) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 14832804051) (lf 1044957720237375526) (lf 14832804051) (lf 14832804051)) (node (lf 16712130775) (lf 1044956069225103372) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013707411) (lf 1116988376039227438) (lf 12013707411) (lf 12013707411)) (node (lf 3288702993) (lf 7896134299634698403884) (lf 3288702993) (lf 3288702993)) (node (lf 8191345281055680184474) (lf 120959835824202) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056431) (lf 1062970468271489044) (lf 2056431) (lf 2056431))) (node (node (lf 10268876937) (lf 6346382602065745772560) (lf 10268876937) (lf 10268876937)) (node (lf 94905178124557991190806554) (lf 981897974504865864) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 7047258149) (lf 6567788562548890320904) (lf 7047258149) (lf 7047258149)) (node (lf 3440955) (lf 1044956070835716132) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 120959835652144) (lf 10000343173)) (node (lf 303139) (lf 6862972505321892069400) (lf 303139) (lf 303139)) (node (lf 7315480645) (lf 1004410478975811604) (lf 7315480645) (lf 7315480645)) (node (lf 1941737) (lf 990882087370522636) (lf 1941737) (lf 1941737))) (node (node (lf 95117487743115) (lf 783715955829489692) (lf 9003074068540780544074) (lf 95117487743115)) (node (lf 8633913991695749628042) (lf 837755297430192156) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 134705007206549) (lf 122609640030256) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130805) (lf 8560027921910960783380) (lf 16712130805) (lf 16712130805))) (node (node (lf 5704491029) (lf 963877535123947578) (lf 5704491029) (lf 5704491029)) (node (lf 7852204069) (lf 9298276000423524368428) (lf 7852204069) (lf 7852204069)) (node (lf 1135030266232520860) (lf 129757339156588) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3326217) (lf 6789167521225479897124) (lf 3326217) (lf 3326217))) (node (node (lf 14698127515) (lf 7822194185559232315408) (lf 14698127515) (lf 14698127515)) (node (lf 16980074653) (lf 8265123246295321624660) (lf 16980074653) (lf 16980074653)) (node (lf 15369543845) (lf 828737101985349640) (lf 15369543845) (lf 15369543845)) (node (lf 3293511) (lf 8560090982201348735014) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9597689991) (lf 3539327) (lf 7453367409167124955186) (lf 9597689991)) (node (lf 3691372583) (lf 9297978751853001097240) (lf 3691372583) (lf 3691372583)) (node (lf 1695889) (lf 90166329212964) (lf 1695889) (lf 1695889)) (node (lf 2007157) (lf 9002776796880513089548) (lf 2007157) (lf 2007157))) (node (node (lf 9731956871) (lf 878304193461829676) (lf 9731956871) (lf 9731956871)) (node (lf 95119232770189) (lf 6715398563727063498796) (lf 95119232770189) (lf 95119232770189)) (node (lf 16711868629) (lf 891813887665029176) (lf 16711868629) (lf 16711868629)) (node (lf 16980599019) (lf 828743699055116308) (lf 16980599019) (lf 16980599019))) (node (node (lf 3691175955) (lf 981897981551394894) (lf 3691175955) (lf 3691175955)) (node (lf 135802102669479) (lf 1008901980485648430) (lf 135802102669479) (lf 135802102669479)) (node (lf 1585337444088922144) (lf 7305541231908302716936) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3440925) (lf 7231925407792333471780) (lf 3440925) (lf 3440925))) (node (node (lf 121506572230805) (lf 7822239221555506102288) (lf 121506572230805) (lf 121506572230805)) (node (lf 1630403) (lf 1004403881100640264) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 9002812823478508863496) (lf 15503777959) (lf 15503777959)) (node (lf 3490127) (lf 1044956070969933862) (lf 3490127) (lf 3490127)))) (node (node (node (lf 4899086345) (lf 107212047974416) (lf 7305793459875714990136) (lf 4899086345)) (node (lf 3288653833) (lf 8043735262827291246616) (lf 3288653833) (lf 3288653833)) (node (lf 120410819158163) (lf 1062939679261450276) (lf 120410819158163) (lf 120410819158163)) (node (lf 9298276040563618513108) (lf 990893082486964236) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10035244966473436872716) (lf 1135001675037114412) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 91276186993368266130636814) (lf 8264961094718503436332) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 67626072694859) (lf 1044957722250641476) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067245789) (lf 7453313349478921994260) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 84626873552489231146975240) (lf 1117012567442522202) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 66524279136281) (lf 9298167915131978907694) (lf 66524279136281) (lf 66524279136281)) (node (lf 1876131) (lf 8707529810309797806088) (lf 1876131) (lf 1876131)) (node (lf 3408175) (lf 990899681167441956) (lf 3408175) (lf 3408175))) (node (node (lf 270351) (lf 7822347307946563190800) (lf 270351) (lf 270351)) (node (lf 56630151028807) (lf 1004384090159480844) (lf 56630151028807) (lf 56630151028807)) (node (lf 16846266603) (lf 9002902895471056437256) (lf 16846266603) (lf 16846266603)) (node (lf 3490135) (lf 8707691958588081111082) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1335443) (lf 3178857) (lf 1062950674377408560) (lf 1335443)) (node (lf 2214797329) (lf 6420241640352802766872) (lf 2214797329) (lf 2214797329)) (node (lf 6107553867) (lf 1062926485121916940) (lf 6107553867) (lf 6107553867)) (node (lf 1958123) (lf 8559955859918876213260) (lf 1958123) (lf 1958123))) (node (node (lf 13624270987) (lf 954846689523687448) (lf 1098999268511744068) (lf 13624270987)) (node (lf 58827831877675) (lf 6862972507520915324956) (lf 58827831877675) (lf 58827831877675)) (node (lf 121510330785989) (lf 882798991828877354) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577781975) (lf 9003056020057410568204) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013756563) (lf 878304194132918326) (lf 12013756563) (lf 12013756563)) (node (lf 837769598262853778) (lf 9298086849239174463532) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 123709890978005) (lf 1062960569982378058) (lf 123709890978005) (lf 123709890978005)) (node (lf 137455464202462) (lf 6272640672762163413028) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 12416458905) (lf 702640711539064848) (lf 12416458905) (lf 12416458905)) (node (lf 12550758555) (lf 1117009263874179144) (lf 12550758555) (lf 12550758555)) (node (lf 7852564549) (lf 990883186613731336) (lf 7852564549) (lf 7852564549)) (node (lf 3350935) (lf 9003056033251550101540) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3187075) (lf 127558113624112) (lf 11074117765)) (node (lf 1351843) (lf 7895990173451506008088) (lf 1351843) (lf 1351843)) (node (lf 1695823) (lf 1004413777510744084) (lf 1695823) (lf 1695823)) (node (lf 7852679219) (lf 747674507178983436) (lf 7852679219) (lf 7852679219))) (node (node (lf 6346382602072256233604) (lf 107212853280796) (lf 1099005867192123496) (lf 6346382602072256233604)) (node (lf 59926672416811) (lf 1008892084880998428) (lf 59926672416811) (lf 59926672416811)) (node (lf 47834326425623) (lf 129749620613168) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130745) (lf 6567788569145960087572) (lf 16712130745) (lf 16712130745))) (node (node (lf 86321931657349) (lf 1135014320964337722) (lf 86321931657349) (lf 86321931657349)) (node (lf 1387172460663029796) (lf 8264961095818015064110) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 794719) (lf 1062977070374420584) (lf 794719) (lf 794719)) (node (lf 3490065) (lf 8560054952304818077732) (lf 3490065) (lf 3490065))) (node (node (lf 14698111115) (lf 9150359758868735950864) (lf 14698111115) (lf 14698111115)) (node (lf 138550948757660) (lf 122608834625599) (lf 138550948757660) (lf 138550948757660)) (node (lf 7047274567) (lf 120955406254088) (lf 7047274567) (lf 7047274567)) (node (lf 3457353) (lf 8560118003799113007142) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11208351879) (lf 734170311808974864) (lf 9002893911361545863218) (lf 11208351879)) (node (lf 127005875364007) (lf 7896044216647034552344) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033618231379) (lf 1004403882979688484) (lf 50033618231379) (lf 50033618231379)) (node (lf 8389599349) (lf 909804095509233676) (lf 8389599349) (lf 8389599349))) (node (node (lf 13892706443) (lf 927836092177694764) (lf 13892706443) (lf 13892706443)) (node (lf 130303739125901) (lf 7822203208151649861676) (lf 130303739125901) (lf 130303739125901)) (node (lf 16711868569) (lf 122610311954488) (lf 16711868569) (lf 16711868569)) (node (lf 16846315707) (lf 120956211560468) (lf 16846315707) (lf 16846315707))) (node (node (lf 10268893319) (lf 963886881576763476) (lf 10268893319) (lf 10268893319)) (node (lf 135801968320663) (lf 8265069182209072152622) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843361) (lf 9002641686692668473352) (lf 1843361) (lf 1843361)) (node (lf 3359007) (lf 990889785562644516) (lf 3359007) (lf 3359007))) (node (node (lf 88521223348365) (lf 7822257235954015617040) (lf 88521223348365) (lf 88521223348365)) (node (lf 5704851525) (lf 1004411577682149384) (lf 5704851525) (lf 5704851525)) (node (lf 8121032805) (lf 7748461248061741924360) (lf 8121032805) (lf 8121032805)) (node (lf 3227987) (lf 828755793683021866) (lf 3227987) (lf 3227987)))) (node (node (node (lf 84122371432581) (lf 981891930814890000) (lf 8707746009480191049784) (lf 84122371432581)) (node (lf 7046750217) (lf 8265105198911463276568) (lf 7046750217) (lf 7046750217)) (node (lf 8929206034056162730178) (lf 1004396186532397094) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1135041812513980628) (lf 990899679556829196) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 9731956873) (lf 837765199141748782) (lf 9731956873) (lf 9731956873)) (node (lf 91277957943849737030778894) (lf 7822257251347178405932) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 104576584825607806998102042) (lf 909835982755938374) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 139104664527069) (lf 8707691946493453205524) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10330428900450345598984) (lf 1135043458626453624) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8120639513) (lf 954863182198407222) (lf 8120639513) (lf 8120639513)) (node (lf 1892515) (lf 738665108900970504) (lf 1892515) (lf 1892515)) (node (lf 3375413) (lf 7453376408669798318116) (lf 3375413) (lf 3375413))) (node (node (lf 86441664369572614215221262) (lf 9298086833846011674640) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 98531217821732469624815622) (lf 1004393985764278284) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943787) (lf 9002920909869565952008) (lf 16040943787) (lf 16040943787)) (node (lf 3440987) (lf 8707746001783609655338) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 1138821) (lf 3408225) (lf 828760191729549360) (lf 1138821)) (node (lf 1269911) (lf 9298122862643030704144) (lf 1269911) (lf 1269911)) (node (lf 1035941177349128326) (lf 828739303625916428) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8389501035) (lf 1098999264485212168) (lf 8389501035) (lf 8389501035))) (node (node (lf 83572548509830) (lf 878287699444989976) (lf 1062970470687408184) (lf 83572548509830)) (node (lf 7046897701) (lf 6715389547731715719196) (lf 7046897701) (lf 7046897701)) (node (lf 1744981) (lf 1004410480183771174) (lf 1744981) (lf 1744981)) (node (lf 8121147479) (lf 8560181039900245147660) (lf 8121147479) (lf 8121147479))) (node (node (lf 1204243) (lf 954858789453594670) (lf 1204243) (lf 1204243)) (node (lf 96218677297294) (lf 954857684640268332) (lf 96218677297294) (lf 96218677297294)) (node (lf 121510733373595) (lf 122610312069190) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056891) (lf 9002893894868871446548) (lf 1056891) (lf 1056891))) (node (node (lf 101715094462601) (lf 6862873421732043227152) (lf 101715094462601) (lf 101715094462601)) (node (lf 136351858475160) (lf 8265123229802647207990) (lf 136351858475160) (lf 136351858475160)) (node (lf 1990819) (lf 7453223270889304653832) (lf 1990819) (lf 1990819)) (node (lf 3359031) (lf 990902979702374436) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630585349) (lf 3285391) (lf 120959432949808) (lf 4630585349)) (node (lf 1319069) (lf 7822194189957278826520) (lf 1319069) (lf 1319069)) (node (lf 129207314800843) (lf 747678908379611156) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943791) (lf 738667307924226060) (lf 16040943791) (lf 16040943791))) (node (node (lf 15944059559947) (lf 963877532842246168) (lf 8707908146763358076998) (lf 15944059559947)) (node (lf 102816082665643) (lf 8264925057125391384604) (lf 102816082665643) (lf 102816082665643)) (node (lf 16443482325) (lf 122607894986800) (lf 16443482325) (lf 16443482325)) (node (lf 66528306077753) (lf 6567779561946705330196) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1677893651) (lf 981891933365026870) (lf 1677893651) (lf 1677893651)) (node (lf 3825623077) (lf 9150548925446248644652) (lf 3825623077) (lf 3825623077)) (node (lf 139103053766813) (lf 1062964968028889170) (lf 139103053766813) (lf 139103053766813)) (node (lf 3187075) (lf 7453232293481722200100) (lf 3187075) (lf 3187075))) (node (node (lf 6107144219) (lf 9150287701274697891856) (lf 6107144219) (lf 6107144219)) (node (lf 138001260044443) (lf 1117015860944044104) (lf 138001260044443) (lf 138001260044443)) (node (lf 15638241477) (lf 7231889363602151653384) (lf 15638241477) (lf 15638241477)) (node (lf 3260741) (lf 909818389160394790) (lf 3260741) (lf 3260741)))) (node (node (node (lf 7231862348606289805445) (lf 3473789) (lf 1099008059235991600) (lf 7231862348606289805445)) (node (lf 368677) (lf 6863008534118911098904) (lf 368677) (lf 368677)) (node (lf 16040714443) (lf 1044916484390510612) (lf 16040714443) (lf 16040714443)) (node (lf 16443662515) (lf 765688905688498188) (lf 16443662515) (lf 16443662515))) (node (node (lf 774704907479523460) (lf 1008913529384468508) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 59926672416805) (lf 9150512887853136592924) (lf 59926672416805) (lf 59926672416805)) (node (lf 14430134423) (lf 1004411580500721714) (lf 14430134423) (lf 14430134423)) (node (lf 1121531563521933496) (lf 9002758786880050085908) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 954848893111279762) (lf 119859854393416) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 93696104730989123407855654) (lf 8264979110216524578862) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827035) (lf 6051162634893771505672) (lf 1827035) (lf 1827035)) (node (lf 3424537) (lf 882795691481890852) (lf 3424537) (lf 3424537))) (node (node (lf 10477894764999764770828) (lf 7600842263873569800208) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1507488) (lf 1004392885984198664) (lf 1507488) (lf 1507488)) (node (lf 16577798375) (lf 7231925392399170682888) (lf 16577798375) (lf 16577798375)) (node (lf 3244363) (lf 990899681301659686) (lf 3244363) (lf 3244363)))) (node (node (node (lf 7305658333200028598407) (lf 878296495001272336) (lf 9002920932959310135346) (lf 7305658333200028598407)) (node (lf 1035927981061849222) (lf 1008889885857742872) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 102158438002440724053245970) (lf 909817291058266148) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104933028083) (lf 990889783952031756) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1187857) (lf 981879287706239020) (lf 1187857) (lf 1187857)) (node (lf 1062944631225090188) (lf 9297942734051098345516) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 136354475983060) (lf 1004411581708681284) (lf 136354475983060) (lf 136354475983060)) (node (lf 2072701) (lf 7231925398996240449556) (lf 2072701) (lf 2072701))) (node (node (lf 12282159239) (lf 1135023667417153620) (lf 12282159239) (lf 12282159239)) (node (lf 1107986125593821334) (lf 9150539919346505515054) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 843843) (lf 6567707497755597504520) (lf 843843) (lf 843843)) (node (lf 3424553) (lf 7453313358275015016484) (lf 3424553) (lf 3424553))) (node (node (lf 10537312397) (lf 927820693310603280) (lf 10537312397) (lf 10537312397)) (node (lf 125358554259650) (lf 122610311561224) (lf 125358554259650) (lf 125358554259650)) (node (lf 136355080093924) (lf 7453367386077380771848) (lf 136355080093924) (lf 136355080093924)) (node (lf 3424597) (lf 1062942977795948586) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 1062947375842476080) (lf 1138823)) (node (lf 1826967) (lf 9298275985030361579536) (lf 1826967) (lf 1826967)) (node (lf 40136939708425) (lf 909804096918732812) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726061) (lf 6051198665889813790732) (lf 15906726061) (lf 15906726061))) (node (node (lf 5033385995) (lf 878297595049787416) (lf 9002902928456405270596) (lf 5033385995)) (node (lf 7046832137) (lf 7822194192156302082076) (lf 7046832137) (lf 7046832137)) (node (lf 64327135043605) (lf 120957419905062) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986667575) (lf 9002920912068589207564) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570453523) (lf 981891932828155950) (lf 5570453523) (lf 5570453523)) (node (lf 3288719405) (lf 1116987273641525292) (lf 3288719405) (lf 3288719405)) (node (lf 138003407855771) (lf 1098987168514957382) (lf 138003407855771) (lf 138003407855771)) (node (lf 974959) (lf 9002920916466635718676) (lf 974959) (lf 974959))) (node (node (lf 101715631349909) (lf 8264825971336519286800) (lf 101715631349909) (lf 101715631349909)) (node (lf 11585104751532957909034) (lf 1135009369000837178) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7315726437) (lf 9002749773083725561864) (lf 7315726437) (lf 7315726437)) (node (lf 3522871) (lf 990907377748951076) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630683653) (lf 3375481) (lf 120959567183920) (lf 4630683653)) (node (lf 15100813465) (lf 9150359763266782461976) (lf 15100813465) (lf 15100813465)) (node (lf 1053955576127045770) (lf 801722103908155412) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040960233) (lf 7305649320498383061004) (lf 16040960233) (lf 16040960233))) (node (node (lf 3020038157) (lf 1135014318682636312) (lf 1044956073385853002) (lf 3020038157)) (node (lf 8633913991695816810658) (lf 7600878299267658596380) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 16443416725) (lf 122608834625584) (lf 16443416725) (lf 16443416725)) (node (lf 13872528070710259417144) (lf 7453223277486374420500) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1677893637) (lf 107214866546746) (lf 1677893637) (lf 1677893637)) (node (lf 7852154917) (lf 9298140892434703007788) (lf 7852154917) (lf 7852154917)) (node (lf 1135030266232520916) (lf 127558113624159) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3293443) (lf 9002758795676143108132) (lf 3293443) (lf 3293443))) (node (node (lf 10537361555) (lf 6862963493724590800912) (lf 10537361555) (lf 10537361555)) (node (lf 2072763) (lf 8043744299713359953998) (lf 2072763) (lf 2072763)) (node (lf 15906676901) (lf 8707628889501600137224) (lf 15906676901) (lf 15906676901)) (node (lf 3211591) (lf 1098969576328527910) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4764803079) (lf 3383707) (lf 8707691962986127622194) (lf 4764803079)) (node (lf 125355399856260) (lf 7896026202248525037592) (lf 125355399856260) (lf 125355399856260)) (node (lf 8781650092016033906830) (lf 1099000914557960212) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315699) (lf 7305676342096147333132) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301739535) (lf 878297596391964716) (lf 5301739535) (lf 5301739535)) (node (lf 11068532857727317475340) (lf 9150566931048665137180) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 135804116164807) (lf 1099000916571226162) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615675) (lf 8560054943508725055508) (lf 8389615675) (lf 8389615675))) (node (node (lf 1237015) (lf 138551552344136) (lf 1237015) (lf 1237015)) (node (lf 101717107957911) (lf 954858784151896110) (lf 101717107957911) (lf 101717107957911)) (node (lf 193522637217886) (lf 6567671468958578475016) (lf 193522637217886) (lf 193522637217886)) (node (lf 3244315) (lf 1062939679261065252) (lf 3244315) (lf 3244315))) (node (node (lf 1279039888305586188) (lf 8264925050528321617936) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 614467) (lf 122604673695752) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 990889783683596296) (lf 16040911015) (lf 16040911015)) (node (lf 3408207) (lf 8560199068592405823526) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1677795333) (lf 837759150552727568) (lf 1098999267303784498) (lf 1677795333)) (node (lf 2617548809) (lf 8265069170114444247064) (lf 2617548809) (lf 2617548809)) (node (lf 133605092925651) (lf 122610311790628) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104933028053) (lf 7231952416195958210572) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 82208726765350394861289480) (lf 1008913530458210348) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 61026184060967) (lf 7822239236948668891180) (lf 61026184060967) (lf 61026184060967)) (node (lf 136354475983000) (lf 120959433171012) (lf 136354475983000) (lf 136354475983000)) (node (lf 1711438235534573676) (lf 8560090972305744085012) (lf 1711438235534573676) (lf 1711438235534573676))) (node (node (lf 1253401) (lf 1135024766928781398) (lf 1253401) (lf 1253401)) (node (lf 8120639543) (lf 8265123225404600696878) (lf 8120639543) (lf 8120639543)) (node (lf 1925349) (lf 7748299118475156291592) (lf 1925349) (lf 1925349)) (node (lf 3391789) (lf 9002839860469435924516) (lf 3391789) (lf 3391789))) (node (node (lf 8117288054694580748428) (lf 1008885487811231760) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1026937276495052932) (lf 1098953083654496264) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449960491) (lf 8707745983091911983112) (lf 7449960491) (lf 7449960491)) (node (lf 3408215) (lf 7453286339975785627690) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1204363) (lf 3260771) (lf 909828284765110320) (lf 1204363)) (node (lf 2214830105) (lf 702645109585575960) (lf 2214830105) (lf 2214830105)) (node (lf 1477237857281687560) (lf 122610311593996) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 1135037413930598572) (lf 7231790286609372577804) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 11476770955) (lf 89620398800920) (lf 9002956971651933814852) (lf 11476770955)) (node (lf 1400875) (lf 9150359765465805717532) (lf 1400875) (lf 1400875)) (node (lf 14295916741) (lf 1062972118746890278) (lf 14295916741) (lf 14295916741)) (node (lf 16712130743) (lf 1062970467734618124) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161191059) (lf 1116999921649516590) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 8043708252224643252268) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675162) (lf 122610312101962) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023663) (lf 1098999265290518548) (lf 2023663) (lf 2023663))) (node (node (lf 12416393365) (lf 6420169578360718196752) (lf 12416393365) (lf 12416393365)) (node (lf 12550824107) (lf 1117005965339246664) (lf 12550824107) (lf 12550824107)) (node (lf 7852630117) (lf 6789149491433807593480) (lf 7852630117) (lf 7852630117)) (node (lf 3473723) (lf 1062970469345230884) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074084997) (lf 3473785) (lf 1062960569982206000) (lf 11074084997)) (node (lf 319523) (lf 783709902878392344) (lf 319523) (lf 319523)) (node (lf 5033730061) (lf 891794096455729172) (lf 5033730061) (lf 5033730061)) (node (lf 15973843176) (lf 8560027917512914272268) (lf 15973843176) (lf 15973843176))) (node (node (lf 86321394720901) (lf 878297595318222876) (lf 1062970472432238674) (lf 86321394720901)) (node (lf 1417261) (lf 8264979100320919928860) (lf 1417261) (lf 1417261)) (node (lf 134704470204565) (lf 14764728368) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905775554745) (lf 8707601874500905631764) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 83418980732527781374738436) (lf 981891933633462330) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7852204053) (lf 6863008546213539004462) (lf 7852204053) (lf 7852204053)) (node (lf 1135028616763703452) (lf 134155183489119) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3375377) (lf 7231889378995314442276) (lf 3375377) (lf 3375377))) (node (node (lf 12550627475) (lf 7895981161854204739600) (lf 12550627475) (lf 12550627475)) (node (lf 1417373) (lf 9298167936022699835476) (lf 1417373) (lf 1417373)) (node (lf 9003074085041038983332) (lf 882780298319101960) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3342663) (lf 8707664934791293583398) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10134560903) (lf 95668450910254) (lf 7748515314347014651954) (lf 10134560903)) (node (lf 3691307015) (lf 837753098406936600) (lf 3691307015) (lf 3691307015)) (node (lf 1843345) (lf 122606552743972) (lf 1843345) (lf 1843345)) (node (lf 68727597867123) (lf 801717702841729036) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11745239183) (lf 94562832187427) (lf 11745239183) (lf 11745239183)) (node (lf 130303739125925) (lf 6862972516317008347180) (lf 130303739125925) (lf 130303739125925)) (node (lf 14430150809) (lf 1004411580903374904) (lf 14430150809) (lf 14430150809)) (node (lf 16980599003) (lf 882786895388868628) (lf 16980599003) (lf 16980599003))) (node (node (lf 3691175943) (lf 1008919579315667022) (lf 3691175943) (lf 3691175943)) (node (lf 135802102669463) (lf 1116988373153153070) (lf 135802102669463) (lf 135802102669463)) (node (lf 1585337444088922144) (lf 7453115184498247565320) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3473693) (lf 7305712384087305895972) (lf 3473693) (lf 3473693))) (node (node (lf 10537361549) (lf 8264961079325340647440) (lf 10537361549) (lf 10537361549)) (node (lf 1663171) (lf 882780300131205128) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 7231952413996934955016) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3539279) (lf 1098999266498478118) (lf 3539279) (lf 3539279)))) (node (node (node (lf 4899151881) (lf 927848735286345744) (lf 7453367412465659838520) (lf 4899151881)) (node (lf 7046832167) (lf 8265096191712208519192) (lf 7046832167) (lf 7046832167)) (node (lf 133605361377491) (lf 1062972118612672548) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135043461982863588) (lf 8560117989505461846028) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10035244966473436872712) (lf 1135014320024813612) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 91277957943850287122169894) (lf 9150404810258172526636) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 50033349713947) (lf 1062957271447494724) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980599029) (lf 7748461254658811691028) (lf 16980599029) (lf 16980599029))) (node (node (lf 10330320810210796666888) (lf 1135026965952036954) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 466969) (lf 9298276001523035996206) (lf 466969) (lf 466969)) (node (lf 1925351) (lf 9002677715489687502856) (lf 1925351) (lf 1925351)) (node (lf 3440943) (lf 8560172045895129923620) (lf 3440943) (lf 3440943))) (node (node (lf 221207) (lf 8043708236831480463376) (lf 221207) (lf 221207)) (node (lf 98531217821735768226848834) (lf 738667311078342668) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15906726091) (lf 990902977823326216) (lf 15906726091) (lf 15906726091)) (node (lf 3539287) (lf 7305793452179133595690) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1597587) (lf 3211625) (lf 1098979471933243440) (lf 1597587)) (node (lf 6509830169) (lf 6715389545532692463640) (lf 6509830169) (lf 6509830169)) (node (lf 7181295691) (lf 1098955282677751820) (lf 7181295691) (lf 7181295691)) (node (lf 1958119) (lf 8707529812508821061644) (lf 1958119) (lf 1958119))) (node (node (lf 11476885643) (lf 954852741401444376) (lf 8707908145663846449220) (lf 11476885643)) (node (lf 32438747488267) (lf 783712101901647900) (lf 32438747488267) (lf 32438747488267)) (node (lf 134705007206611) (lf 1062942977796333610) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577781943) (lf 9003074034455920082956) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161240211) (lf 107214598111286) (lf 14161240211) (lf 14161240211)) (node (lf 1089973376620322978) (lf 8265096202707324796972) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 139103322218715) (lf 1098989367538212938) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658067577) (lf 747687701318516772) (lf 8658067577) (lf 8658067577))) (node (node (lf 12416393353) (lf 7600761199080276983824) (lf 12416393353) (lf 12416393353)) (node (lf 16845856939) (lf 1135023662652096584) (lf 16845856939) (lf 16845856939)) (node (lf 7852564517) (lf 8560036922513145774088) (lf 7852564517) (lf 7852564517)) (node (lf 3547567) (lf 9003074047650059616292) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 3375485) (lf 129757136912432) (lf 13221601413)) (node (lf 1368227) (lf 8043564126041450856472) (lf 1368227) (lf 1368227)) (node (lf 61028197556295) (lf 945837291984273428) (lf 61028197556295) (lf 61028197556295)) (node (lf 7718199347) (lf 6567788564747913576460) (lf 7718199347) (lf 7718199347))) (node (node (lf 702640716170477700) (lf 927848736091652124) (lf 1099008066215379052) (lf 702640716170477700)) (node (lf 24741897609229) (lf 1116978477548503068) (lf 24741897609229) (lf 24741897609229)) (node (lf 12618104422856248672278) (lf 129757338239024) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712114409) (lf 7231871355800711905300) (lf 16712114409) (lf 16712114409))) (node (node (lf 117108525703317) (lf 113262784528456) (lf 117108525703317) (lf 117108525703317)) (node (lf 1387172460663029780) (lf 9150404811357684154414) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 778331) (lf 1099005860212703327) (lf 778331) (lf 778331)) (node (lf 3522833) (lf 8707628904894762926116) (lf 3522833) (lf 3522833))) (node (node (lf 14698373275) (lf 9297933711458680799248) (lf 14698373275) (lf 14698373275)) (node (lf 516155) (lf 630578720997998600) (lf 516155) (lf 516155)) (node (lf 7047274535) (lf 1044909887320358920) (lf 7047274535) (lf 7047274535)) (node (lf 3490121) (lf 8707691956389057855526) (lf 3490121) (lf 3490121)))) (node (node (node (lf 13355835527) (lf 878285499884830736) (lf 990900781618610226) (lf 13355835527)) (node (lf 127005875298439) (lf 8264979098121896673304) (lf 127005875298439) (lf 127005875298439)) (node (lf 63228026216531) (lf 882795693293994020) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121131109) (lf 120955674689548) (lf 8121131109) (lf 8121131109))) (node (node (lf 11745222791) (lf 927848737165393964) (lf 11745222791) (lf 11745222791)) (node (lf 11611185293) (lf 7895990184446622285868) (lf 11611185293) (lf 11611185293)) (node (lf 16711950549) (lf 1044936275599810616) (lf 16711950549) (lf 16711950549)) (node (lf 16846250203) (lf 1044916484390125588) (lf 16846250203) (lf 16846250203))) (node (node (lf 12282175639) (lf 981901280086278228) (lf 12282175639) (lf 12282175639)) (node (lf 828762948696850582) (lf 9150512897748741242926) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 843877) (lf 6051198663690790535176) (lf 843877) (lf 843877)) (node (lf 3440927) (lf 8560090981101837107236) (lf 3440927) (lf 3440927))) (node (node (lf 10805813397) (lf 7896044212248988041232) (lf 10805813397) (lf 10805813397)) (node (lf 6778691653) (lf 909801897895477256) (lf 6778691653) (lf 6778691653)) (node (lf 8121032777) (lf 990893082218528776) (lf 8121032777) (lf 8121032777)) (node (lf 3277139) (lf 882798990016774186) (lf 3277139) (lf 3277139)))) (node (node (node (lf 684626317392527492) (lf 1008913528579162128) (lf 8560181064089500958776) (lf 684626317392527492)) (node (lf 3825606693) (lf 9298122867041077215256) (lf 3825606693) (lf 3825606693)) (node (lf 8043744303020015894674) (lf 122606686961702) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1135043461982748884) (lf 8560172032700990390284) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 9731940489) (lf 878304193596047406) (lf 9731940489) (lf 9731940489)) (node (lf 96218744414351) (lf 8264979109117012951084) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510733439179) (lf 1004413780866187334) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980549869) (lf 9002839851673342902292) (lf 16980549869) (lf 16980549869))) (node (node (lf 10330428900450345582600) (lf 5756068777307456864272) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12416639129) (lf 1008906378532159542) (lf 12416639129) (lf 12416639129)) (node (lf 1990891) (lf 6567779555349635563528) (lf 1990891) (lf 1990891)) (node (lf 3391797) (lf 8560181053094384680996) (lf 3391797) (lf 3391797))) (node (node (lf 1319067) (lf 8265096187314162008080) (lf 1319067) (lf 1319067)) (node (lf 98531217821735768159698950) (lf 765688908842614796) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846250187) (lf 990907375869902856) (lf 16846250187) (lf 16846250187)) (node (lf 3490139) (lf 8560181056392919564330) (lf 3490139) (lf 3490139)))))))
set_option maxRecDepth 524288 in
private def p33111 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x53289ac3d7226944661e6911887d70f4c1f551e5807e436a86fc5a721bd433e29390cea1cf16a487347c38b6a1f0a8cec04121dd43ae02190ea849f08f4127424d847a0932227c54b089d0ab612082ac8563090415842af84820aba289c5470a250fa61e983e887cf0f4c1f3443387ae10ca216c3d7085910ae1eb842a8cff090c33f447d87b211f2133c23f04cd098e11f826284d308fc13442b384820aca864c09b21910c76121831c8643090c190448587b2121223fc3d908fd098611f826088130f5420444d18a921342192c24306490c7e121831e8647090c19142b584820ad2203c3d5080d100e1ea8402880b0f54202442f87ae10ba218c3d70861120e1ec84828a37151c28d45178a8e145a28ac5470a2914662a3851888170f54205519b8b5e46728c2c3d9230945d612091748b1316248cd51e38b66452a8b2c23d22c9447e121911ea3c300fc87250f5847e43d225bc043096d477e2d28676a3bb05e48edc8090e8f20d43a340ef843202ac07781f90389476613082670b9e0c2a8ebc6230615475601783e28ecf20d43b347f5901e1fd23c5c8350f15474e02e8212a3a3188c31b51cf80e236d28d1c26104c600142b6824e9d7f3afc8d151cd8952051a1f7c5ad07dd472e30686110b15472638e83050425102e03285d50815471e06f80db00410f8e1e583e2a38b00342b990d8a38715ec00a82649f8b1a5c760c15f06c53afe75f8ec1091e3f1275fc48d09123afa8e0c0d721f146fe0d281c8a37b06f406982128fdf1c8c2a091b708ba1fe43fd884f108620143f7855303e612fa8ddc5a30bcd46e639191a9043620440e4875b8f3e1d6a8dbc1ab0da2117427c51b5845606828c0d1811ee9155e29e855687db00e41f651b38a92151427351b18b96179a8d7c61f0c3a162a8d6c15f06bd46ae4048833906a20ca8d4c53d0436154a747c43508763a3a6ffc5b51bfd469e78b909d091642e28d2c7130e09468e7638fd309163f2a8d0cc4f1a5a122c67d503ba05a3b8c245903aa33f29a403889f0a33b00f417190d8a33715ec00a8266a33307fc10381a0a32f17b4046856b0546206c3b6c79d0ed94656102820f0341464e02283eea323045c241518f801a005403f518da306461a8c5c01100fd46262a4854509d5461e02c8266a30b151c2a4847ca307174c2e7871c89030f6408b8480a3033acc2458f8ea2ff0f64240517d8bca188c8a9517b87aa17242035179847e172c1315177819a0bea8bac60301460aca8b9c71f0cba1bb28b8c3090c5718ac313858a854b08e404682a49d2f3a3473e84351d2d45be209859307c545b614782751c8536466d28dad04ee36428b5cda11b8209dc70451699f4609f4814509b886e426a8b3c23901220a92128c23d05be09423d4c8030f5145962da8045049d458e2d98676849700f41254251807a09428b0c6c3095e065c0a383bb0cf1457e2d586ff0ced457638084a70cf11d063ce87409bff011486c4deb9bfe381c2448deaa2b715dc2bc86e4a2b315bc2b886e4a19b17548665157826a07228aac2df1cb5454e063871ca2a30f542a585490815453e35d871ca29b0244151514b847a01041275149a292167c2cd90a2a2933de42cb8f7aa28f0a0413a8f24a28b3d1c1378fa2a2870484242434987820d228a0c5a921b144fe01e90d8a27b02642164773909e1dca89dcea504de3aea0e3c53d0aaa071c89cc807226f210c3a940c78daa1b4c2c540c38186001c0634265847e099289ac099085d433611f90cca2670e041e351318bfe10bc21580190db6162a897c1f901e944b60d384faa2570264218480d901e2032894c6d103560e42893c6e1224b187438e51238a8e1b8c38e43eb80860faa890c233078d447e32881210641447606b911b8462041288cc5c300a60ff20dbc1b70041445e07f8082a22b03fc05f51138db21c72888c1ed0189443e3f6884f0e85443639387a0a21715cc2b68406a2130e741094825905a2092883c6a102d60d8a882c18d0302084a881c64f0dc60c8a880c21b03fa154c3ae884f100943fe359871ca1fb054c343817d0d5e43ee3a5880f107143e6311830c829b16a41264147829a00240a3408981120b1c1628d5a8113351c1648d8c810f02240028086a1ef1ae438e50f387ae43ca87ac5cb06a6018413350f38c06028c21750f18226044410950ef847a092a876c62d0619420e2a5862d089d3fe612190828f8716a42d990a08f6b200c3da47ad907a1f0a393c7270f5912de1e984b68ed320f43b447df82c2084a2f5c5ed0bd63fe2396c72d0fbd207e2de83fa8e531ca440f47af8e521eba875c3d3095a0fa2874c2e11cc5439e2d285a71ef512de2d884b6a1cb0f4c2d383ea896f12dc1f650e38ee220a43ab50e1832e050a86fc4ad21bb0f4c1f650d7a1ae38b42d38e36a1b70f4c1f550d9847a094286bc5a90b6a39fa86ac0f921a7202c39dc8290e7505a60b28169004143460b381630041056e0ae815b0041433e36b81b50a2d433603282669fcf1e44427883e8cff045419040ef815603ba154c2a9061519e633f85710cf1391e7298e4705963f9a729c2c7058a0ae472950cb9c4e3d3c1618f30a19308fc17f82aca18f3e7c7a882c91c75431616582c71cc9420e08a8647064141de8629083087641da862c439086e41f2861c05d00c2084a860c03b0295) (ReplayFast.packedGroup 6 0x4bce0ef90f0a5e3025c977c5f905614bb6323867aa25f0c540558e268e7b086439e8759225d4ba605692e8a5d7033c974c21924bf451486980f48ebb3b740f38e5e84b7037c12d830c8e9f1d7407a40eb8442497c07b40e9834a0efc10c80eb038a03a4076874f0e8e05d2075c7550ea21d1c39880eb02e94b9e2d58676a57f18b495f52e580e605f2971c60105654b860fb8392a5bf04ac96ec21703914b6e0958319255f1b3c0d28391255e072296cc32f1b8515563908554a5af1c4c8818362a5ab1104969c7d310154b4618c9128a597056496552cf8aae4b368fe86eca59715041df868f06320d24964c78f0e214b1e06780cd16bd4b1624284b8a4031c8490052c3861a096c1c352c187b20f5c28a52bf81c60c3295ec1fb01ed4aee3478348a57300440a152b78cc604d478b52b5a42a0712938d2710fa14ace0dc8212a563212c0e552af8eb21e62956c7470e9d4aae0cb8146a553212c37652a7807602f2952c3bf0f221cc41c8814f062e0d8a3dfc7bf0f3148460719210a5471cbc3b552a1a3fa155a94fc03907d14a2610d812d251246a294ec5b304994a6e877824d000e15bc1585299806e4a5e2d790d8a52b033c07a52938b52179a948c5591b7906be0d781b100414a3e0a8817c8ebb1cec3ae528d8ff61f3a945c5572513476c0bf5287886e40aa942c6990e394a0e20e92818c361102325c64b0e3949fe30d82f8a4fb010486c527ba04e10dc81a52798c020ad293bc1a50d9e0e4a3efc5490fbd04f63de880a827304f409c8020a4eb038c22c527385320e4a938c7f1098149be03980f6a4db0884039926b8aae476c0be5269807e0fa2313c307061a189c15952678e8e1ce2932c1a524c7072c930d137100e154292fd0d30aad497610681a089f71b4420e84faa4b7034422152598dc6146a92bc6130b1549561f9868f02b21302929c22b020949462b88320a49f00ec05f524d8eaa1d1c0bc524b8ff21d42425c75b109549260d584faa48f0ad4173524582be0d92921c05904c949063908609240144be89781caa47f07c41c9523d8b96099291dc5ad07cd48e60cf8086a46f054c0be52358b5e0932919c1b50a3148c62ea8408827f088c09f81eea45f04b40e4522d87260a5c185522b81ae0c2a914c037049d489e406877aa44b035c8eb52238e0e155a910c73b01ed487e2d285e6a43b06940e5521b8132031290cc1cb2272155a90bc03723e1485689b8744a427476404142a781ae0a9c8eb52118c5a0c2a907c61b05f548362e59186a41717242f3520985be092a903c5a707cd481639687a6a4070eac19144f98d9a13e2900c55723ff1bbc8fec81b100d47ee05580c31c4d47e613e8f4ca3ef11c419151f58eda1d828f9c04123e316a412751efa03a404c21d8e58a3db204c40251eb844e0f1a86ac221015e43542ab51d980aa015c10951bd8e5e1d7a8dbc22d078d465e3b782d0a31b003c03f51778d9a203a8b7c0cf01ed453601b90eea28f3d1c2ce8f50a28b1c842ab513189123b5a896cd5f091a363a892cd4d1b820b0c6d251179cc2410c1618fe4a203188c184509b872621563cd881090a71e441c841218242194419148518dda165c377484f8472465a426c53d2201210e11f91d88fdf1a1c3f74841847e46320e3c21b038d20f68a391448aa71c8c2a948358a8e46f2416c53f236d20ae21c909a9053009c8b746d58daa4492413c3c322ed207e2f8914c901f14fc8964803879a207a3ffc3d722611e7e019911685f30f0c17c42a384720a8a212c3cf08490fde1e683f687fb0f341fe434b87820d2a17dc3c305f50bd61e182f4868f0f041a3434587820d121c7c3bf071d0bf61e182fc85ef0f0c17b446787a2119a1fcc3cd07f10fee1e683fa87ff0f341ff446387a2118a235c3d108d511961e8846489f714fc27d44418a8611023a9c79f0ea51e6e3cf879a8f1f1e7c3c747858f3e1e123a6c79f0e991cfe3cf873e83fb203c0fe47e9901e1fa23acc80f0eb11f5640787d48f7f203c3ff473d901e1cf23cec80f0f7d1d2e407874a80071e7400147358f3a1cd2397c8030e5d1f8640187e08fa720a43e947bd90521ef23bcc8290ef11dc641487708fcf20d43f34781906a1e023f8c8350fe11eee41a87ba9037210c42047fb90861fea3f2c8430fc91e4e42187928eff210c3bf476f90861dba409c84f10251cc642787308ff3213c3fc47ed909e1fb23e6c84f0f991e4642787908f0f213c3c34819904e20aa0d6c82d03591f1e41687c68ec720f43b14725907a1c923ecc83d0fb11c4642a8710902f2144388481590a61c42409c84d0e2115ae40b856a8ecb20542b54763902615aa3b0c81b0ad51d7e40c856a83fb1d8c0fe475d8ec207f23a9c76503f91d3e3af81fc8e631d740fe41ad8e9e06b2001c73100051cbe39780028e571cac00147258e4a000a2aac21b0a7a155440388430ea606940e488410d9e1bb440291e9909e1e441988390872b0efc1ca438d877e0e321c8c3bf07210e4e1df839289fb14fc27e44f98a7e13e225fc541097d13062a084c08887150c221446987a211a22a7c53d0a9d154629e855087df0f4c1f743ed87a60fb28c3c23f230d464e1e99192a3230f648c8424b847a092a8b3c5f122cd44f61eb913ca28719448a1512b87ae44aa8f3c05b2215440e1219102a2530efc894414d847a)) (q (ReplayFast.packedGroup 6 0x16bc93e53cb8a8e152c2fb842aa79315142a387030a5d4f1e02d8404a78b1c84378527b85ca030a76cd27b1cbd3b5e7098ed9086e3b5a9e1c6ab278346ac2ab53bf845a0e141e3523180ca48c29d6c53d0cb6154c6b8d1ab0d551ede9db93ad0f6e0ce46b853bd8bce18848a74d71a76e00e402184a51ae14eb60228039094a3622881d103065e0cc46af51039ace0ce46bf47b7854a00e402280430012001c0028d771b1e2fc43db8dfd275a0cb41998e0b1baa379488185770bf617fc9de510397e210bc21886212206453c8d88da304d6370a9ded14f0bcd1ede01c84391c1a01146c780431aee0024002832d1baa2fc49d68e0b0c5e192c6e187b704d6368a9ddc70327654ede15283e6a76b1b5c28953b38bf20b6c30b53ad865a0ccc1388dd51bca368c1a687b70af2099a928c5f7085d44b62bb826487cb180c21842a5807e00e4022804300120f6c2b885b10b5a0f942d380a9054a123492893ab276644b29d5c009054a123492893ab051e3d429d5c009054a123414492518ae24eaa152c571275a0f4492882a4a75f06749bac18b04254946144828f1d493df629781b50a713d860da851a9de31c743f0c4f10d2a13a23b2c32f1de102a60048007275e02a43f087650512383a3b2c76505123ada4a0c39706451d962b7858d05123ae43b28ead274e10e475747658c760f442de8411128210e47578eb3086210bc279843d1ece1ecc3d788190e5a1d942318607097619945cf86a50a3e139a3f0c3d1054b35d46af8d771a8a18ec11a85710b1a0cbc19a8d671ad20c84191834d07120e5c6b08d630b7e17b48fa82a4815315c42b78009000e001408680a90c761f8419c8d8d1a8e3d843f1876d066235fc1918389072e0a946bd4f6188d213cc21884391b0d1f862b893b50fc20ce431d810d10060cc42b78f610fb61ebc21c8f59085e111421e8f571ecf16f4208804f07f53d8623484f3086210e47ac480386623d823f0c56d06720a4413e87e11eda4ee479647e18c7604342b8856f0ada4944191827d0522200c7b3876b0fc2119c23484bb09e610242188f7c9ecf4edc1a693189007104402784391ece10c421784f3087a11a49ba88029ecf3d9c1a68f269efb3e0421c8f7ca76f0e2479682a5072e3c72152c5ed05860a929dad3b727694ee61a68266a76f0ce419b83211c560d3413e8e22a76b0cc419c8e28815302a46ae82891c7502a60548f9f05123832054c571001202a46c793b3865a37543db82711b451ede1998321069a3792054c10d0ade008c00383d1051210e47c68f99086210bc9d3855909e610f47c185bd0822013c1fd89410f6e1ecc3a080030e5a02a42328137097605bc27453b1869a0c829d7c57100124eb49d793ab9f3a382c004832d06664eac838908b069a09bc7ed53af804600249d783391f354ebe2b893af0672435a9d7c10d07a20ce46c58331066e3d7c7b5832106460d341c483971e563cf411b804d0bda0b0c04692a305494eb678c8eb51ae60cbc19a93ad1dde3bec1a6826f1d854eb619783211ddd4eae196832120e14ea63509308a74f15bc2b68445080e0a76007842e8537005c0624259802e030212bc29d053608dc12b825923794576361915ca74b169432286bf0cf54e8e37e93a18b5619f29cfc6c30cf54e763618678a73712a49555399801e03029b9c03326e54e5e0048017017d4e563818616a72701649c5475f8f6a1d7a8b3c5f123ea459a9c8c5770c2d4e3e3e987f2a71b03fc9c5c035032a02029c4c153260643ec0bc53878bee44d29c2c5ab0dfa19d223ec4ff08f94e0e2bf8676a7030c7c18e8579002209a29bfc60301460ad29bec5ed0ec54dee00490dca6f315dc21753778fea13029bac72d0f654dce0409371801e02fa9b7c04309660fa29b6c6a509e14dae2de83f6a6d313fc895536780b610229b2c5b107cd4d8e25283eea6c312c41f3535f8b4e4d2286fc04321bd4d7602285b521b94d6e2ac8538a6b3169433d535783d243029aac4110b7a013c1fe53538b620fb29a8c4c3269f1724204534d8b6212ac1f6534b8ae2002412753498072436a9a3c037268b16cc127534380b209829a0c3bf0d9e204a23dc579080e11ea99fc241047e0c2223dc47b09a1192e327864aa67b1a2418c836f068d1bbe36786eea677156422c42a98042471c1545339815a08640e553378b624792940c0d125014cd638b8636a6671a1c0a984c0a59f1c8410d92cea5ab088406792d50aad4cc60df86e30a2d4cbe39092cea65b034c06a802080f701f403d8020a65706943678390a6531a7c1b353278442155a992c68f02b20d2a991c1530d0e12fa990c78b0f294c7e3c98816a06340c42079028a63b0a147a6531b8b420f8a8fed1fd0de14c6698c931b1ed60a0480d531b851e0a247a253199b6a37841418d80a62f155c989878f10214c5610d81a7243142c61ba90b0a6270dd40a8868906954c4698882cb05923d32988ce61058e38da987d30f1cb20b1c715530f85960b247a2530d9cf20b147b6530b9f36410c1628e9aa61305ac26853078d9a4802982c21f02f94c0e34386aaa60305440a98af0a163054497c411f9d2e20ac848843b2161046e08f811b04254bfe23684eea5fb0b247cb52fb800e003c04252f98e4649ae10f926aa5ef001400780c4a5eb06cc109528f80e64a3a95dc1592575) (ReplayFast.packedGroup 6 0x31ac2af934719b20a445f1455f890e4f5469185b30d8619e412786fd007a34a421d8c128a770fb4245848d18c233ec233ccf1268e457423344b18b664e7a233cbd90522334a1f6c3ed0b6a121c2b891850b62158c94f84b087db121c1f684870a92151c233855f0a7612c62b28be3091a12c45f84565824a121c1448c6b091a31cc63d455f8abe121c0928c730ac734e42468d228abf121c2a485470a774dec23f4467890e464a0d4c5490a964f22045c1a901160a3c5e541a98a92152c657840b18fd05ce08a814a8117312404585770ada151c2a5817101fe3034215934919fe10dc67341718a8a152c22c4127872e210a045c5d922a2049c04581a919ae05c46328bf5268e0cdca004171824e022c0d48cd722a232242ec8173066a30f49be940121823032093d151191201641078719062e049c1b18266824f45440938bbd18c9049e1968c890bb250549be404b8bb216e42df85bd00962f2c8a8812717ea4df48708467011605c41978cd728425002233c5d90b7216fc2de804b17964544093937d0352335ca188cc7095e50020d4d1512859049e2df85bd00962f2c2dc8c8902e6438491493470ae2500419b833119ae049c0454173865a0ccc045942b19ad05c62ec8327065250ba093c71b042232241a68321063e00441cb830b04d1012e2de85bf0bb250cc2b19401009630f45fa937d181a43840cb803b065e022c08a9406809716f42df856328022f74a0b8413004e157c2b285450a8e123c19883e30f561e9c3a0881901164fa4681804b021a04dc0e185db0cca1b9c29a8d06809716fc2de856328020cc404593e91a062f74a0b8413004e157c24783e30f421f642b2812708d205cc2de85bf17ba505c2b19401091e0ce4870812700962eec0b8853b0b76159420980270abe0f8c3d087d90662022c9f48d0308ce13043fb87530ace15a40d4806d0e49022e2a4854b2851012e20980270abe0f8c3d085bd0b7e159c2b4804b0e4a022c9048c0c8ac735042de85bf2866508461486c317ba505c20980270abe158c9ea86791a061b9c24583e30f4a209414490e10b66093415b86150c163432a1acff9190150ce2de85bf0522335a6a0c4a71a0d2f762de85bf0b722f746a08cd72862500425585b1198e0ccc8c990e0998f16f42df85d9187a2fd49be8c0d21c20c9ca128cc6a863176419a8337285d35062ec8d410b722f742de85bf2866500425586c30b6219ec3238cc7065a50c2a19c339286345948704d41a6fa50846a04bbd9912067c01b9412977715242a58bbd08162eeaa17cbf521c150b6644942b80b24ee2a14ccc708163202681c5490a9632342058d0297bb15242a58402979715242a58bdd08162f2a66bc5490a96335c2058c82981b15242a58c0ca84f00eca03c1e702854ff62bf85710c2d43862a4854b280d337608a81e721c1300e9be8bf518064ff46374ccb812e0ac2601d37d18064ff4a108cdd064e332c860c11503ce12bc8604c03987a300aa12c11503ce4302a10c6c32841508e1418289179d50860cb84af231150461a6831ea6fb306c5fa94111849163e11c858f26f949f619083a897eb311461e927d23362fd2a0fc49927a94f8e24f93d49a1b15242a585bf0b7a343261ecc3d2796311638d8636987b507c61e93e31889507e62284a918793436686840b192d50762fc82b29843128461054078b7e16f49e4cc51081631929a9c40d07c531362a28549033e13ba258c5450a8e12c4a034c3d988a30f49a984a5279210e46265353886e30d2622d353188930a62a4854b0b7e16f4614840b187135062568d40a8370a3c65a54198e8605f2a0bc5490a9616fc2de8c870816339a655c2831955505601a81932827016404254018a92152c64d840b1a214d4e68b9401095a4d4aa00cd1728024d4c1f7c04307dd500621c8d349a831c646a094009a0f15242a585bf0b7a32442058d06a6a710dc6784c73a6a631cca005411850630b2a07c647281b0454191540b8a8e152c89e540990662052a03c7010a5d501602985c307f54f7638d85450a964f7422c54018a8a152427453fb8e464fae2ab93dba3561aba698c153043e1c8468dd1dd0aad33d61be90fc98374f6c68d8c1b1a6210d467a4941822a25028d9c2df27d5454602d91509a7b0eec2974d318a8a151c69e8d310a5e46561dd85309a83065c36391b29a7b12946984c73a32a1b0c8d94c498a92152c9e34c1b983650042538d309837500469884a91a7a4fec60d8d4118e631229c8c56d272131ce19c8c72a80716b48f254019a7a4f2469853ff8dfa4fce25393f2a7fb1bf42a28547096a14ba9fdcd3d1a624f6c68d843719ea4fe62d693f7894a0f9a9fac7030a694fce2a285470a5d4fc62a3854b0146180c21953ef8e0214d29f6c8330d5d4fae2d9913ea7d315242a393d0a7cf010c2568148a7cb08141e34c73a33631ca93fc0d124fd4f8e2a3854527c307ac29853df876e14d29eec637042208142d6934923ca04129edc5470a9610ac21693db0ade001c86d8cf4a7b7151c2a5913d2796306c21d8d3ca63f1b4498f92d0a7b307cc2ab53d7880a100c9e9c0050ada436a601cc03183530862a4854727a5304e243848f0916308460993d58c8a46129e9c11708fd4f461ec9142a79f16bc9144c03a79a2fe41418c02a79b0b8491a4c0d981a102c5fe527d85c2))) (q (q (ReplayFast.packedGroup 6 0xc1a084c7ed23d9023e6fa8e0b081a37c2035c65d0e3e033c2a1821d0d5620e4417874b0faa07f49a0881302f205f42208109011e1b34095812f00d606b43955421837e06d41de478580c6132c20447118f0a1c42a0fc3990645506e10f868902a21c8c2ab88090e8e1e2c4198c5702f20cc435554178632315aa04c1310cc20d02a03c71f0cba1aaaa00d0f504254ffe02c805706cd4fc639193ef843e155a9f4c0770bbe362a9eec1e701854f560eb80bca19f00ec86753c982a249aa9d6c65d0d614e7e0959388a6f70014985534b86a6099a9a2c6c30b6d4c7621c8440a6231294934530b812a075c06253098f164c92978cf9b256636328c6c007231920de27784f1092e4ea209ec13d0aad1ef63de88368c4f0e7404f8626a5870e7415952b388223e02947c71b06420c7c1cc811904254a2e0f58146a507086c9f5522d89a626da8f6c3f30981474e1d783229d3b0cc47da4e699d3a38741988e68a3471a2435551a18ae215b413383211ac2368c1988d94a327079c0a35189a1e2050a8c2c20d0209423620884132119459e2948704a2a308c41e35143878e078406151418da247b2870cb230cba2c82867c1e70286005c05e506183da030a7b9c11b09093c26147916a9dd304c45474e31888e43ca6a0c4a709e1343668685569a531a243574d239eea10d47c34d0d90121a249f64d078d122be2681c05b22f533fe7ed82751c1533ee06b830699db33b47b984391c5933b621d84351c61339e04b80c099c71e1c65a4cdd83fe08240824cd9a14642d421b8e9e99af03fc01980c099a7111c89a4ccd82a649aa663c05b080d32fe1128104996b20bc3554caf8ae215b41a693b900220c92655c3cf22cd0aa699f82a8994f087c9454ca581be4b0a427c2c3109d326e38f93ac992f4c449854c95843a4a3a640c31319012ef608e8bbc88cf164c2334c9181a24a0a27dc1ab09f5323611e91a28aa714f42a942a385860a8a452c6a11149322e10d914490530f2c414481f8472207a644c0372281321e16e92f09907151c867420f841e3252640c30f10c931fe005800d235d31f698c827f051a362a151c08d0bda0a8a63bc4ff086131ce02081eb0295317601a8195029131662d286bf236117162e285c70e3930a62928c2898af1a241a44c51812e024c1854c4d8aae4b4c2214c2988da3032609c017001204040f180be981b06d428b4c0380ee0dc49824bfd8e2e1c5432991ae88f7081c10081ee82cb00440b2847a97f317342034bf580be084a5f1c28b05224c725eec22501aa084a5eacbd5065e0cb47844bd59dd20ce48304bcf979e41c419c8eee979f0cbc1968f189797104c2078fcc82bb460c133815d23a52ef61058bbb8c960c8a453c23f07aa175406348a589324c22412c8a5114e162a40cc319067d1e96312858a8e83028428384308ccb025c15945e98e2a1c1203dc22b106a01ec2a392b28ad3068c104922c8acf086c0e4455f8436072a29dc723260514ce19c833118b1119e20691d487db0b74060413783ce025c16c92a6824f20cc355408b8116049c8b28466824f022c09383ed024a04dc6558c6087db17649be94210abd04de2558c72824f0a1c1488c61269a2f1a045c127051a0a442998127050e159c29d808b081a164c2ec8bf9187a00a41f6810d07c61eac3a0856906ee04da2b4c5450a8e070c9f78c6e824f083c2af86c3024e1764a10937d0bd215a462b828f189a2f1a2f4c71b042216cc9a2824d000a0b4c1dc830b22c615e413241278c8e0d34190831f0022049a2ddd4092605163e3f6882e8acf507c2b38c6b050632d22b3d34728362f8a29dc5d90ace46cc29d937d180650842578c7719c60c9ca128ccc8a7746cc2b3853b0b1e31da29dd1b30a764ffc637453ba8460a1c1418ca7041e14ec2b4458f850632fa2b4c283065a32922b3c6050acb176462245638e464c522afcca7051e0a0c5ea934718b914ce9a38bce841f17642998c3d17ea4df45fe8c510076083c64d832f066a320466e8c82841f083c38c942119060d9419394348a670fb40458567190e10342ec855f0b260f8c2b185690f561d042a285470aca04dc0e1858f0a6632422b2c565193615a40b791890d860ddc641458f8aca326c3808c908acb159c6438565191a18ec19c85bb18a2163c6458c910e0610d464b45bb8ad216ea2c7c3ed0116159c643840d0bb2157c2c983e30f420f3402585470a964fc463e82390b1e1d8c64b85e90b5e0b84219800721b116ee2a285470a5e32422b4cc91094e326c2b48c9706724f3462845698aca32341f6808b0ace321c20685d90abe164c1f187a11922129c64d863b0ad210d4645456981160f3402593f1279631f42c78c968acf17649ee45658a92151c1ec91431902159c24c85648acf15242a383d9228632049ea85658662326a2b1c5490a8e04340858c8d27a232022afc02f00622fd4628453b80b20d349dc8579063e049e1a68211024d0fb624383ed0a76157c199856719a6158c2b24567890e4f542458d2322ba33622b2c28917b1158e2a285490d86067c275455f8a760fb42af833919f5157e29d83ed024a15242a3848f23420f648a1832d199d14ee1f6853b0abe158c630848f18f5158e24381250a92151c2b2848f0ac646822b2c4870a92151c676856388fe4d2c8c2455f8a760fb424393d519da) (ReplayFast.packedGroup 6 0x4a3c66384070f0a001402f8213275b4c2c082528f8c32163431186210f7a4c748a8838b06d208c431986310dce15c42e085b121d6235c1c38077275a03f494f928f09aa4c04a198b1928e62c92a19c72124d54eb687585b10c6615c49d684a500ee36241418e02a75b0fa4004832100ee1caa46bc381106d17062db9345286619e21c5c36914462c3456c88d7160a2c3c29e8721043e0f0c06883810aae31345758809100a054412a878b0ee61f34398834b068a0bf4220838b0b821a2c6554d71892e1342686cd710a9d1ef698e84570f7933fe10d8d0c8f7b4c748a883690c621884311856d0c3218cc9d687d30f7a4534877800504ca1974a658b0d0bbe33fa9d6c3690e3e28b451185df275a153a3dec3690e3e1f4c2db83db0cba532c58680770bbe1ef4a2ec5df08311f4e1b4871f0d4a1b9c32a867929962b8c58c8b0d01a201dc3e985df164a1ac4a18883907e25172a65c71f043e4f0e997870b27854eb69d68808a99311b49d454c78e3e087c9e254c5851e09d41408f2aa9870ae46d74e53a90248b2712ce531c49530633986268fcb01cc1bd81310cc20f740bf87450fca124aa5fc527246552f60399480a96302c409594b0a9770e5c15754b98d124d020e3c0b1038d52de31084589cd71a2498f4e499cd60af47244127824e2112a5acb3d06322d1aa59c71f0cba52c630481cd10961bc289cc12b227152363918609291952be0568a8a996b4d0465a54ada94a2c02a55c321251e005c00880e4a95347742a854538256087489c80ed02ed071e095837b0e46071c68d5423861e271298ec7e7010e188c2b78315048e0c3c4c189c500ee4c741d683bb055e274c3048631284636bc90482bb1ab54c764cb80c3025602c46a3919d1a8947a60b5836695c31974a2947e7810e1884311871529520eb41dd8227078e0da4a50949915c226cc4d589b1135e01dc70294a323d21f443f887e7263a26d409883dd0cc6124a98ec4df09a6527ca3889b6a3d3324494094ab13713816367821f0e42329c2ab926b265e20140fb91e895c318843118619062601c410e8adb263a528c702863115c138160bf817d0262054c56e84d315bd2b8606787430e921f3439d844101e2107421c8ae10a423812a55c41b0a42073aa54c623010e030ca50949d06ee04aca5489b100ee188431189ab042e04ac38a817f29561d144df9137075e46fc4d754ab8dce26cc0bf87430f9a324494089b908364cec0e754a980e202b46a28633233a35641418d4682ef04ac6458809100e1d1c89b817703ee159aa53c51b092a14e298ec721043e0c4c0388adb15ae033c36785572402201440587cd0e764c7275ac2811d6952960d29261a4c2159aa51c9bb06262b8a9e2d2a1278952864c083131439527e4de831315c952764ca949b86262a12a4cc9bf06262b9aa4bc7230cba47f2a4acbcf17aa104439551fda3fa322a774c12b1dd1524e03890b0a923087c2ab8807226e04ac68d8ca703ee03b40e2531f87824c7aa47c3810d8d51467a082bb1c753ab614782811d594ad60d292b4979f2f3c756cead1ebe3e72395d4510e553cd612393e89c973cd471582b91c953cd616282bb1e69523632e86f0a8eb0694a3a548b857638b2a37c0b1034a51baa44d41f0425521e09581789ebf0cc419c8f5ea90b197459954838cc2469a938cd8b1ba30cbc6e84109a60a49ac3a1870902111fce93884428fa70fcca3894810fe607d43e98442a903054ca38947fa21e05f2a3ec3dd1cf951c60a99470838f07dc0e3547b9eee0a046f6547982a2315aa3bc21b24394c5e3919316a8eb04ac95a547387e62f52a38c3f30d0e130298bc21f262d3ab65e78eb497ab2f5475652b5842e4ad40bc546f84364862a36ced105723ae2a35c3dd025a3c02847c4130822423a7b8c41308223dc2a34c12b0399519e4179302a55b4ab40bc50fb823a084a73cd0fb02f939ce83b8e791cde10d47394dab8b4a169c6f84d9b9b360bac6d552ffa5fe13c2a32c5c307fd4c7698e80f0a8c705ac1b24d4b9a96393c2088e50a14f12a494547bd8f7a1ac27fed0051ffa10348004e9b9d36356c2088e88a13f382484f840f214d4eb641993aca8c30884a2fc55721a603c2a2ec7d50885516e3a1870928b31e1c1a55457823a507a9a2c6c52689515609594538e3e513aa28c245220635dc1968dd4839f508428c41cd839a07c40e74841935e1c5438d89ad063e0c647da88411ba14b26964933ca89f1ac441c874b02ff05fc0f9817aa89b04d48dc544b83ee0722a24c45b0921511e41f86eaa273322c89c81cea88b101c06f8306a88750ac032862d17f1510627884ef092a1342a1fc2bd1e6950f614682731e5550ee0308266a87350e46f082771b2d50e614782751f793cfe14582731af138967128f3e9c53383c1988e28a2bb45742db9437894a0fa27abc3311d453ab67c18ead06623d5a9eac09527a93de6a1b8f78836306c40dd83bc9c733de471c84371f1550de1648e2c9f030b247c054359e5a0b24711543389de50c64528386a85f1044717542d837e0ea2691cd231f2d50ae0328264a85335e413b8d8aa69701849a552f1a8464bc415e8f3d08223ce2a12d3d504253cfe79f82bb1c711e263bf8788a84736348b3c2bd1af5389616482bd1c491cae8818d8e8c4f1c548b341ad8cba4c0a097c2090c4e)) (q (ReplayFast.packedGroup 6 0x2c0418c8fb894bf1c8c2a788091066198435585b71a0d28fe5918b2121c21c843e74a39a8420ea23e7c54f0b6f2024403883310361aac38591728a5b0c4c4da44418a7a186456e8ae515aa198439183c10d121aac41c882f101a204c8d48a85075a0eec56b86cf15cd023e0478ab7165e1c5433987050a4653042db86210c4618641d7852d14de29045408a5f01a2107427d928d088114b60478b2f0e2a2adc33983af0e0a14b429187cf0b6e1884311830f1472284c51f8a350162069c27d924b0abd2ade98e84570f9e16dc311908f011e0ebc1dd87cf0b6e188c1878a3b142628d4407c135034a2ada047c7cf0b6e023c311880e965f1f3c2db808f0c461844407c30f14891f3e2db808f0c42188c38a8a31143a28943088b2f298219cc51687050a4614b45158a111922107410d87cf0f9a1fec4029223101d2cbe2db931d011e28c4567ca2707760ebc5088a21026a069455b8acd88ae28b255bc21b24c12ac60589314955f026c15845b7a63a115c2db47f3975619845cf45b78b6e4c748a88369011e188431185710ade1c5430c863116da2abc1c0867109aa1fcc1dd83af0e0a0abc291842b156e2ac4a524ab78c321fcc1d7830f043e154440287f910121d1c980910f00ee4c123f9c837061e2c749808af9165203443f94aaf955e16dc2b685710c46188498e8b6d165e0eec1d786310e2a19cc382852328d215bc21582af22a20da4118928f15630c7c5588ac515662adc7f78acc9563085c095838b0eaa1d443a387f902f205445c18b7b09f62e1a557c5b70c46188498e8b6d165e0eec1d786310e2a19cc3828523043e15442b6857128d245441b48231251e201c89b88050f9a0e2c557941b159e32445634aaf956232445575469a8d2529658c8aff1656522627d928d192151a68a8836904623bac947c4ef092a4a3a775ceeb02562a5ca0d8a86a51f05ac94793a8a21f2bec58284fb16152cbe2db8621011e2db441b830f165d3fbe14c8319083a3fba597c7150c321c5c59a8b33163a1c8c10f8557101220143f887cd28e2324492d928116522cbc1f8841b08da146c782c20709a12db698e85b722a20da431185710ada2db41dd83af028e13c41c08263063e0c3c7748eeb15fe2bd418c82551d793bae10f94a90aa207dc0a8880728d22a1a5b6d31d0b6e45441b4808f09e20e041878b231666532c57c4837861e2c422dbc6330c464c740478f050c62115c8ae915106d218842b8856f0e2a16dc1c0867109aa3bac5b683bb075e1c1418f8523095210ac41b821f0aa220244038747226e0e2c54d8c0382a2300a5b6cb6116ea2d045b6807702a2495488793049dd72d545ac8b39043e0eec0a894c7153d16de311931d011e3c14318845722ba454411886210b6e071a452c21f02a2531a41bcb5d154e2dbca5a812b083a3baa2dbc4ef0ae215b438a8717070e05ac9479441114a20dc38285b716ee453403b85df1c05071e5aa8b5916ae087c1dd81c7153d45765718ae7043e0eec1d78a8515ae04aca524f058c46023c98e8457291252e4318915106d215bc38a84f107021b0ca6483dd29a20eec1d78705028e0abc8ae85b5049604c478282c91c2d45767129345007e4572a68cb751682532e098821f02a252a2a64cb6916ca2cec1dd821f02a22a8ca63c12b295152e65aa8b59043e0eec1d78551153e2d0c40380b1226e51daa44cae315ce087c1dd83af0aa22a147748ad7100e0694a34d1370acd50d6068943182b21fca950c6ed109607228b5c65d0cc62d9a047d31d08ae023a89cd4b9107d423e1878a40947b4a8437741778c12087c51e92410d9e2d241d68177155128f632e94c6871702c4a34408f811e4c741c586210c4645448478381061e290451b8a3914661824390854f0e42202440387f1103649543788a3d0cc6135451d508f811e0e2c311830f14823e6e52187210a9e201c74bc81b2919023e98e838b011e18cc31886230ada45441c08263061e3a5c03b8609048e45ac07f914d286a09dc7cd4e9796aa087c92086cf16860eb40bb8a9e8fe70fcc34787f291af125428d4177816244e2047c08f0c460e2c98e915106d23a5c187807716e6381410f8b4902ee0eb455445c189de5324278408f8c460e2c98e915106d23a5c31986310c4245441c3836904621b9c2b8856d0e2e13bc278816b251e50c446b85c1048a43bc8a6800504ca0d9c18b871f0cba023c19e877f1062423c358528f8e361c5ca15840706ce004402f94889d2f3a5c8d0c30f16ad3a5e1878b551b371974a65438ba63a115c1c5482b99961ef6158809b02090e2e319931d0f7a1884311858d0ada18648a8838b251e16d42d9919d229a43bc002800904ca2fe44158a1d145e0e0450f825523420a3c6c8cbcb1f9120ae2b7931d0c42454494790ef000e10bc31182b1000a2fe42b68265046245349048105041a002466e919d0b6616d430c858d0f7a0e2c31986310e2e20ac311856d04ca0da42b8871507020c8403b83a91b22366c57182eb2341366ea1981511c0a2ba2415cae5288201dc6cd882b1d2d4a3e30c858d0c4618843de931d22a20e2c2b6928f145e28b41c0872104c6287c3118a1d04aa18cca628621144a18c49a2854f07b620243dd87f1083249541418a291af2135494f54cf82a250caa66c28328e709ac6cf528fa63a08c4310856d0e36) (q (ReplayFast.packedGroup 6 0x28fe756872a897f1a3c0ac87150e2e1fc43c584be939b1a1c0a9821f0aae49ac404828f27d9271e10f812d23ba46a2475cf7f081e3dda420c46f09e11f0e09887c2906b11bc9d4480f848208fc67d479d82a20da438a87170d8613640bf8b090e861a3c3ce47c38cc2513a3dfcee9144e04d4508479d8f0e1fb425fc4bf2576116c18b86528d631ac438486ac8efb219c432858a8e2331f414593188e0f06d424143f58e42153a0e7c0e50425049e39186611a19023e0478623277e0fd43e187110f86023c11683c70ae20dfc09383af063e188c2b782af0c220fd41b486210e2a0c541878247039e203c41a85df10820cf432a86610f7e1c145ad852916b90cf618c8689067a1c1c3be81f70f391efe31188410c22115c3df4707867a1df43bf879110620e4438386a88f7f1c5432a86610e0a2d942918b6f25a21efc27d4841875e115c5a3483588ae2d52407c37f08ae2cf20e7c3bb039d1f0e047822d078e0dfc09383af0c460eec1fa93bf0f860c3c59f8aa91692086c0d28319016251dc3a891370f22201c91183908f870fd418783f50c46023c11683c706d20dfc09383bb075e1c8c29e8611048e1f0c2ef880f0d1234a4417878727d607cc10d8c5706322a72407ca9b28de2cda3e1c61916722d0c3448319263e2d4c3e1833d0efa1dfc3c38831267a09dc35447c38e2a195433087050a462d3a0e7c9c113860c644cb80c301623922093c3f50c46023c9df8127039e1c463c1830f0927115c5b941cf8c46023c09383f5062a0c3c11683c706fe18842b8856f048e073c249845716e9124e2b785710c461884047822d078e0dfc09383f5062a0c3c12381cf06d2186424983ad08ae197438f94b5168e2d7459e833d077e1b3c2a186890e21124e2b785710c461884047822d078e0dfc09383f5062a0c3c12381cf077a124c2ef84570cba1c7c11683c706fe0da438a861916ba2cf42a183c10d121aa4417883110261dfc366833d16de0c5ca1083a919960ac404d8835030e0412249cb55153e13845a780b1026a52ca0e7c3c706d21c5430c94ab139e27144e989c1138e177c38f865d07821a242a186a9105e20c49a088130efe270c3668341075a27344cb9421026a0ea44e482b1014614740e741f187e605649bb412787ea023c11683c706fe4efc3108623024e0c3c59f8b7716be2d5c390860909262aa41d68b490d9e0c643779241107e07c442944938e42322c40487f124aa2dac8fe84d722d5049e1fa830f0e46023c11683c706fe0da43118127075a124c5ac8b411696177c3448d2906324fac41781f30f3b1e1c62b4493824e0eb41fa830f0e46023c11683c706fe0da431186190cba124c2ef879d0d61124e391853d16722d0c89c948c824f0fd41878723011e08b41e3837f06d2188c0938b5916822adc555412787ea0c3c391808f045a0f1c1bf83690c46197409384928f3b3a5c418449389262a6a093c689024e52323c1c315061e2742249c609292d0fd6311856d011e08b41e3837f04c64efc3108571101e0fd430883bb075e0c7c3c1849315ca2bdc54b8b011642095409a8319032e3af2249c6230c42203c1fa8611075e124c3c1c715298219cc57186cb8e0a148ca524493811e08b41e3836906fe203c1fa83bb075e188c2b8831f0ada098c249841906261b2c2ef87830cc2297c2d285b3298a115c420825513591e0e22b852c8d97115c4d8441995ba2b5456c8a8508322b5a249cae3161a2bd457f8b1f0bbe095418c86611f7216947da44198cc204d41ee881909261fa43c143f5901e188c04793bf07ea527c22b8b3087eb18643118621011e08b41e3836906fe203c20c879d0b1a13841e18b33161a2c644758af5290a1c7c2ef854301a21a2412a86a9107220bc3ea87732682204c940925b05fa1b2c1fa8caa8f3b138457144198c46188404793bf045a0f1c1b4837f0ada098c40784190cf2186441b879d14be2c4458287c30e3e150c1d68a3e94bf0c4c311856d011e08b41e3837f04c6177c52f82550c663f6a579c19f1b45297e22b89ac8f872bac5458b0704aa04d452f479d961a2bd458f85df04aa0f747e585a71fb510662b6826315ba2b54573916b15b2177c1ee871f0f8634a441c879d083253142d3883c94bf065c76348378cc24382407c6230ada023c11683c706fe098c1b493bf0c4215c42b787150c32203c41b8611075e19cc18f87050a4610ac52f8ae515ee2c6c5808b2d04aa0c6420e8fb2956f177c67f4a5f8e4614f452f854f1012201441987f90bbe34a45748aed09f62bca52fcaeb15f639ac5854837901e023c11683c706fe0da49df86210c46186455b8837161e2cd457b8b1b0e422cbc54b83ad16021b3c9658a5e965f03443908619043631341f98a5f89ae2c9a41bc623011e4efc11683c706d22adc2b6837f04c615c452f83ad063e1f3c41b8af91606177c12a83190c663ed251fcaeb147e2bea52fc7cf106e177c52f4ab795ca2b9c3e7c7230cba1f3a540c6210a9a116252fc72315f233fc54c4a3f8d121b3c9a0883f22e5203e047822d078e0dfc1b493bf0c46110451f83bb075e297c5408b01101e2a5a540c7230a9e202441986610d621aac34485df15d5297e5838aef16422a3c2ef86890e464a0a51fc54d0ada098c2b88679147e297c59a8af70cc609545408fd7075a14e2540caf7063e) (ReplayFast.packedGroup 6 0xcfe3118215045a0f1c1bf861f04c6023c126819f0bce0cfc5758ad904aa53146cf82831af10cfea6285df28e6362a18dc33f0ff60c6a19fc31b08ae188c10a831b2242187c04785e706fe098c126844106d21864330833f07760eb4a4c84db0b750cfe3118215063644841bf87890d12187c04785e704c6093422086610efa0da4a4e833f0d5a2db4a4c83af08320c4c2ef89b0867f188c10a831b224204d41bf878906d21c5438b883910621fa43bf8819067e212c18b83af0cf25124329478995aa0c4c4d6444195ba2c1c5778255298a177c0cf8d9e8637187c10a8623011e08b41e3837f04c6093418d8b3115ca08b41e3837f15ee09545908441152e0eec59a86790cc63cbc1408af288832c8410d813508820ebca56444196422cd433c866311dd0c6e10a822d078e0c6c1dd8837075a0dfc1b486210c32110458c8af516662bfc2a186890e3e32d2220c215045a0f1c31183ad077620dc1bf83690e4611043e78af916061a2412a8ce326790c6e10a831b011e08b41e3824d0c46187c1bf826306fe0da43c48a95150a2a1c39182550d121984355882f0f0e4cf41a58a8903e60ebc64d8a988f130dfc1b48661026a2bec1d78ae915c62bd457f825510321e2499e4ae98cc21c8c8d4944d1012069441991a315d12bee09a86610cf223be0cb87d2863708b41e3837f0c46186458f8add15de14f439183c304aa1a2418d83bb075a2c8c57e86cf25910c6e11683c706fe0da4547821b15de188c56e872319fe2c8c1d78afd034a44e42ab4215842a0c6c311845729410c6e18d82150ff7188c22b949e8637085418d87fb09a644841dd83690c42115c4778b1d137e2ca45bd8b1091df18641d6912106d2188c32e85bb8e3e212c57d83bf0d9e16ea3fdc21508ae0c6c1dd88370cf21fea2ddc5410b751fee04782150c3e021c2f385591c0e0a3c85e458f8a8613ec36887fa8637085418d858f08ae18c4313866b0efb023c30e861f0efa188c8ee88ee909726bc1898ad68b1f0c6c10a912106d218844258a8b151a2a6438f865d09a62a44981858f28e1212e10a9121042e0da410a862308ae5264425871f273e188c2698afb936e0c4c56f484b8cba5262296c1c90923212c8b9431b842a0c6c0a386230c3a0ebc157861f2242023c38b838715f6124422b949c8923093477484570a5a030c330849095f719ec323864509da05ac57d44919da23ae424882eb1d8e490c3f5c2811aed124659e89aa8637085422b8215077a20dc33c8ee922420da431187150e2e0e1ca4e852d2932085c38f93890d9623bc18d865308b612443f5875b0e9a341a477c61f0c3a188c047877d235646ba472c41d03561b4489484fd08b60c5c5fe46cb87b20f549d488e488370d8c1b0816704c90856311808f0e2a1b2c50e8889111628bc5168621235e1c8c512821507760ebc5088a2104360694a268a270aae20143e68c91250228ac20d8523165908563658a31145a28bc10a915106d21f3a365c6cb11de0eec1d78a9702562cc410f94ac91df1b2c10a915116620da459a8835152e0eb45808b0f00ee381241ac7211a191f4e75c826b1d8d1b2e047883511de23b48d7862315c61f4c1d784f10cd6188438a86310d951f4e10a883522a25214599808f049a187c31086230c3218cc58685df00ee1f4c7ce8e0b04d6490c7ed4afb86ce50ac9d44835842a20d48a883691dd60eec1d68fb28b771a1c2dd4ab78e46343241ac21522a20da430f86210c3a087c2a98807226e20143e6808f0e46188c30c8ab715f60eec2788d9b15ce2c74655925b139a0fc441a8b28995723d447b858a95f708548a883690c42087c2a988050f9a1c8c311808f0c322a1454688b3116227340688443235e2a441f8884127512ade8a8836919550856311949f0c46528c74b83c7040207fc10a8723011e1c5430c871722ae2604444888b0c3a188430f91af144a4b542ab8ab7083620141b78791143e0d8c18b8afb0636146c510912914552ade3108a250c462874066861f0c3a0f1c1138a11040207fc10a87230a7a023c38a86190e2e4b542ab87cf0836201451883af1442069489c8a1f06c64a9457d86d1156d455e1e382270e460dec8ab8d0d1329455e1e3821503fe089c30f86210c3a0dec1008723011e1c5430c87170f9e455ca4883af151a2a2496a85532836106c4028a870f220d8c18b8afb2252146c5495157a9222a6274bce970c4652841dd83691b36455a74bce9722d5477618988cea3570c4c466516b8c46528274bc623293a1c8c74b51578c465262296c52d15b9443e38f910ea2730c6440488050f161e4499e82eb0719443e10d8cfea1c306948ab4fef8cd61c127d9c21f28362be4574865d0d9e4cba7bfc79125a13ab601d81429d2f0da4686c12b1a1939ae2fe8cca9c9346ac3584d0d842e155c40488070e8e44dc683d44b02f133fe32e93c29957087c09581c903ee52a263ec6cf107e1bb23fdc7fb102d31369968212970f101c9d44b8386ea506a3d2c6290f492cde2ab8b3710112dee10e94bc96db1c7c32d86aa96a70da4890465182d619449d44b41801a006c062447388e6303259fc661167b04d40568e20966f20cc25f8655260519463288366965f11cc3294b2d88e6144a585c03b02892bee12183d90ca2162a55bc51b145523c647888f30b15297e47688ef0b15))))) (q (q (q (ReplayFast.packedGroup 6 0x1ba640d86e882f71c8c0bd4b7180a651925b7c03301012d8632e866114052d7611093fa96a30c64995479d8f3a2d3a5a3c75903992cf61e3820106c92ce60029370966f144c0e04b2f8e2a3fba596d21502fd2c262068bd495ff0da48a84afd8e361c5c1b38213283e2bee38d811921f52bce04f8aec882f05ac277413d827a105a23ac4750a35200e4018eb68a5b14b45e745198c8e0c8223ac51908ea14e2033c0d500cd2bc61bd910e95db17f415a4ae9802e0c8a567c5cd08052a0e100918494c3295453092d115052b36120823d05cd2ade32d909c947317ec2174a2b87e6110c3e887cd0fe220149ec91ec8ac70254049821282ef05dc1168563139b067c1e345638c46158a4e3c71b0efe2abc88448ef800a001c07248e5823a0e6418e405f80be101a2b1c1770ac618c431988e502121874665808f045a093430f86210e361f9c2dd8403080e0584002800f00be5092472c109011e08b41e3824d0c62187438d8e250efe0ac41ce809b26e91f9e3f383112845212e047824c8ac7115c2b14841a986363241bc5fd0561206613a8f2d057a3c723c4c319257516ee97882b9058e401480084111b5d158e047861f0bce188c0bb8109049a158c8a891a1033e187430f86230c4208ac047882b0b761e242014563a2a2067c40c81610c4645441bf8369011e093430e822b02121c5c415878909a216ec42088e50d12023c26b824d0c4608ac08486311c4a029407d87df03ae4c2c41b8c7f0ac611dc0938b988f13187c310822b07aa101c002800f002603549d68788903345440cf86210c3e100c311915106fe023c126861d0456042441585bb1032210447283690c4608ac084808f0e3618c471280fb0316084c98581d718fe212c41b48e5861e2d52425c72304362cda420c30f167120de1878a9e8b77042404786310b7520661878b508ff7027c10945bb8b76479471245bba5e20ae41638ffc842b056410a431783a203120bbc31708ae0424311831722a208c4310808f0e361c5c126838702ee0ebc3bf863109de38940b580fb04264c2c0028c7f17f216ea0bbc10902ee188c847830f1f3629120bbc109061e05da3f4c11702851e26310871b0e2e46bc0b481651899124e253849517f9071e10f837b0f1105de18b86230212071c0bb83bb075e2aa45a482170256069405881c5226e201c10b8551092505de0e383170c4604245bb81770925071e18b8457038d14b632a86b0862f0c5c311852d02120c544c146ef9fce1bba296c6230a5a1e0c084452d82120c3c29647e7862a27123cec4d316a114b631181090c3e023c12685e7010e0c5412393e91389110629e914123510cee36681a70a59071e0e38317861e042210ac1a71099071e31181c70c422d7422083bb154e04ac084837b042e023c489861f0c3a24442c587150e2e0ebc126877f168e091c0d282150cd602c40e287550ea21e043c887f90676239418b8b2f16dd08565b281470cc23a8ca3682bd0dfe3ada0e3c4410776188c355837b038e506c54d41c788820eec31186ab0c420dec04788b70c3e187445a858b0e461b9c08483af049a2a7410a89cd154a11bc9d481c70bce331c79a42158e46085455146ab86f62ada220c08f0c461aac30e879d1226187c488858b0c422d745538b7502121c54126824709e2110430b842b16de182420e8f8a8f3b188c355861f0c421874084808f0e2a09342788177123624645b08aab0b160eb412384410c2e10ac3bf8b711c4a10740f68f868d571e748a883690c46042455b86ab16e91e761bd862302121f9c08487cf0f391f9e18a89ce8f3b0c544e947898e4633fa0f8c72303e11dfe2fe82ae8efb02c4a5946ad858e0b1470f46ab8e3e1974a584653818238922ddc84109a112fe987930c88e7086c2ab8809100e1e2c89b834b03ee157a0f8c9c703ee07c2220c52508e5085610f8553100a1e4440488330f020dec330813128121aac68d82b90e164b820f8c12d237105ee2a9868727b5042610a93bf0c42085431187e7021205ec26f915107020da458c8ae3161a2bd426a8255164a4c9434781f10f1905ee08487e7159a1f9c8a881090fce187c10a8623011e0e041268263088212fc2dd807707020da431084570e2a186458c8ae315ea0344098815104aa05ec3a187450ee61e1c89b82fd068a0a5c18b831915fe0eb41d48a9503464b722ddc457163d12fe10a8b0d160e2bac09886c5298a1e72220c61f0c3a023c22b8a5e82131f9c31082150c4618642208109143a289451184d522a20e045149435143d04268a88369042a0e0410a8623011e042410f861f0c3a16ec12a86530d5a19a426a8b09097e20242a846ad91b623642c545bb95b201dc3be41098c422bac576807709aa4c040848af088831f9c31082150c461c5430c8441143a289451380d1159e45441c08a3106d2287c390866304aa153c4048805100e1e2c3b9881b05fa1bb414b870b0d9e1b341a38a2114560c5c51c44418fce45440478215049a188c30f85bb04c60da436286ad298a087c220477d8a9a2b54a67915c8d5b2b745838aef04aa194e03b815124d6516c98245bb87020852220c13102fe0cfe8ed855086370fcc2208556842b0cfc10a831b09ae2c9c3108b1b0c462b9411683c706d20dfc57b82550d1e0564992878d0fea47b45874441a5a6496a20cc013080d) (ReplayFast.packedGroup 6 0xe5c8d291590242145281cc5710ada15141bf84db063e1a8c1cd871c9d5b188c22892dd0ade3ab481ad0f3207210ba756d2dd0b52169c2b6912108ae48e431a92f11b56188c99690350616037c133837f023e4e5c756933f9a461cac19c832f05023b4a997c0710e5540d622b9034a65b115c311903506114c3616c80c2a5bb448436292dd0af2179a81ad03505b2047a81ac0c3023d193681f90350872397a324c64d0c921c7296ec54522421b1498692dc9f1f12247c7530d8a8a4bc431a862322424c3436291b121f2036c8d2820d04121144879933f073e180415986e505b24b0428a858b02424ca41c384e107ce047a8d2c3af0772469436a82b2a5e344843118545260a4cb436085a525e14cb62a28623260a44848e886c322bd4c962d690daa63b4944879903981b60c2a6d5d12108ae48e46d542ab8c46003c00b80db061643e4879809f0556084c0c5835302da131c26685150e3a1be48ac93b29b5740e46d58559263a0a0c1408e0aa63b47449e68f98a1cf036c1594dab9b5640e489086230c6a115c873830906164c342e580df0b52099c7cf837f0502021c70650e79c023e7c14092391c193806169814c9b5740e4890862308a2115c98e8e011b5644840a690e69c034c7422891210c464c9470090e7a1ce3dec98691e121e638ec21c8f8c9c034c7422b9039224236ae14092391b5637c48f083e721b635743db84971c014c7622b90392242188c98e855924724c9470382811f314c9616985a926194c76311903908a2115c8908545029a4c74992843b1d1e3574879808706120dfc906532ba2f6172402f806521f14c96140843b1c754c760a6862318a2418406180c119ae0eb40f380091f322eec140872aa62b172c133530d86120c2c02e85cb23620e041334fe78e3e1b3c93b8fe70dd94b5636792771fce45ca81cc5592072474496a85a520814b5681c91d12242188c2a292d50d824c14978c6770dee4b762e285e6a5ab156482052d38d8a482a81cd1210c4618d4228845725a60c24185805d0412083406d925125ba40e437f92f125aa099a982c6430c821c72978c2330a8a0e041aa86770c86472296ac5790cee137c33e5039a5ba4f34822903925e240b496a82e5086e3992978cf5126924b961448dc2a5bb16ac30992dca5a7115c22882db21e64b4c2d592dd8b5a40e481692d5886e41048308e64a5a74eec9d986ff2081072e10c80ab0395471e09d8141238d4b3639086630d9e4b342a7520f81a2483a348c6930d22162a922c2d924490e0e1c19244a30b087497244298852113a7abcf571e653eae8c28fab050e09ec78f52cb8ba21c72940c19722412b3e918830d0c5a2b3a7ded33f0042471c02c830c91b709ac13f8fbc8fab002c009808285f7186c94087d505f506860af81a0883315f420c48d991b2236c01052c98af2017a76ed0272082123c76e5185a03646147a252a580b6020a947c04307d14a362ff842aa5071c5431b52658bca178c06347d58faa1dea045c08b18354986086810b20ad391e7128e469fc318147f0525b86ea51e2328c6a10ca1495630d925a82cb1a640b2524b8dae52fa920c6a128c548ce2ea942a99a717ec66952238a964ef28bec5e322f9485680d9013081a40527d5cfab04da3d322e7c5cf288547f62258bf8a30b09c47d050cb801200440424e47a196461472382bf1cc547e601c9436a3eb17ec21551dd8016004c04251db80b62fe28dec187042540ee2d69348a04b016489c4f93a04a3e4c75c50258912123c7584edba04a3b6c81d515781ae04128a0d15722820a241378fd4a373173c13151ab81a24ab2898c5f123ea207a818d1312061468e6da901b04fa3e828d0cd5904f63522415c22b020a035c4154da1a342382413d8da0a3430a4413c8fd8a30b432c1608e46a2d737041448f4ea2bb01dc0be4d559aaa10346ac51579b3a36241388e02a28f014c8de51419f2a09f47945131a98a5334a144f2b850a364a2cfc59f208d367e7958d9f1b1635e413d8d809b3f44c4143826d1b3d44c68988de09e5745041488279050a3caa8a0d1411e4609f47b55141851209bc7de51398b9e0992898c2711b2d44268a3859f0b4240b26f4c053046e02448de4d6f9bd235ac6b784891aed37a66f4848f091638026f4cdf1091a37a27c9c48b1f2540c687d8dbf206235f287dd0fb23f23c7a87dc28904de3eaa847cdbf050e35f2812d03b091a123c812429b80120a6a818c28904e2364a815cdc1204335f41608da4a00b086c9315001a75213ba7fecffd1b7e36e42068db69ffb40c4208841320413fbe27884e702c21342026c04f009a3e92716ce2d081e38ba7f0c59922913f7e8159033081e37027d9ce2502113e767ef82c11e8d3e6e7a482c11fc13e2e14c8e4c9e6b086c9324d7189e235c4277447f823611fa796c00b003203122b3c1a70acd3b6e8988eda9d0f103c743447189e211c42774475837211d2775c5fb088e10aa579c71b0bfa0ad4579809b0425315e62b81f707213a5e29187049c0b08847024e798cb64cba702c0ad243136be18c81fd0f324caa035c37b0d0e054c0354d8d82424ea268dc07302fd34360a98e792605341e25484f099ff14849194ce3806602fa597c52929822cbc8d74cb58ab24272655c559217d31fe4179406989b085c96d4b998d12501a5bac2210aa5)) (q (ReplayFast.packedGroup 6 0x29b453b927f244e322a1c7c2ad143206c453b8c8b100e0d2e0588609232d0bf68a88369149a0ab450c83ab14b649dc18c87950f2e1e2c3bc82f7147606c42aa8a7685ef09541a2834703f61c3c17e42f5855a286416681b114ee1c8410d82470aae201c05886090ede0b3a166c30f14750ab611383bb14f60ab453c83b7078e44cc1d68a2706d2293452d83190d9e0bd451d82cd062a262c0d8922514ee0a5c30487210ddd0b361dd8a7b055a29e411383b7144e0f1c1b49133149a0eb452d831905ea28ec12382cd052e0bdc9688a750a8e188c185830901be099c8cf856d049a3d0a17bc2cd052e0ab453c83ad14b6089c8998a4d06320f1c1b48799101a0eec53d83b7144e0bd451d81b1244a29dc4c58721264d0b361dd8a7b055a29e411383b7144e44cc52683ad14b60c643678247071e1e5c3b8860905990bd6367830f04aa0a6417a838f0e1e1e5c3bc82f6855b0edc51383bb14f619743528679048e0eb452d86cf055a0c54187898b147606c49128a77052e5234304883f0f2248fc90042ad9ea24f340a690ef0496411c8e880071cca0b0c1568fe885eb1b3c14c82f503f207ec1c9932106951fee156809b0ff50bd614c86cf05ea1ddc3ba878b0f264b841a5426d84da09bc6da4f2b9e563e82a05c5770afe0c8c20d53eb8bee10c29e5c5830aea185a9a6c71309a1482e1228d8b20ba0cb478346ef8dde0e3a8a3c6230e3944f634b83629a6b169c9054d17a35e18da678c559023d32e600b8007028531be35f921e987b186ca1a4c178e46177c1b982551a524fac41781f328b11c6e65c8cf10e3631bc61e8d17227a34d48cd8437182d44f661e8d17197210d46784c3d997233c4a0593cb187a305a69cc237228d32e638d916518dd2f9e2a4854b28951c6e5f38cb919e200fc38d8cb919e247845f34cb997ce32e42a3854b227a345c31a84351a6930f621d8d3497cf305ca488be7292a33c461e934d067234e261ed35f1879525660b84371a2e10ec9e58d34a92301a41088545040a152c08284589973306c1418cb88e371c6c9928636a78b1c849e24469930a0c644c3410d821a123431d846898ff06c422c41b98372048a62bc36f06321a243678c7f0f0e1e4462b5485a466038c032474f819a1d3aa3cc201078d19c633886690b1551de6a78d5d065e351aa25c5c9080506f60de944aa6e300cc9b852b1a5621bb2a39cabd0256299aa36c4a7176951a6693848b19ed4aa69549338a8cb1c0429c5463a55248baa2dc5a50ce951462b883e6a89706e40105449a4ca1c72a21c20d09a150ae104851aa8531b5c28d5259837e4962a12c6db0dbe162a902c59d24092ec60508430975b150c29f853d1762134c5d65423867231a2a0fc53d173550462e386990b15502601f8099017d4ee69dc8c5ea8032fcc9f6c33917ed4fa662193db867231b29cacc4b067231d2212c5f7272902462a1853f012217c421253d9806e0212689c4c31a254f0e0088144a77b04540a453b9850632a28c8c4a123214eb619c8c2aa40b12241f19205273f14fc2a0863b08c54dde19c8c5ea6e30264010536b8a8615049b5531da40a4bc629f8541021a119292bc72726a944c602783f887df12b41f742fb81a20bea881c2392261430e01b805901053fee34b871c9fef183c92b4cf5843a01c467a43e581460f927b8c45501ae43e4032c06522053aae2f285e30b15399e34a86c69ba3514416282b91ca9096600482589b57430c1344da78b0215cc30b4d8b9d560ce41978ee68eaf3fdc7fd84111b4d05d610e812b015a07343aa87570e8e1cec0ba81fb01e1361e05794ae91d738d41978e668557362c7b888ea8363188c0d8845123a2448411985451b0e0ebc1dc87030df21834155871d21ce174c1aa93709b0f188c0d891d108a244849e692f11b5615146e883ab05b60c2418580df2206467c6c3838509c21fcc0cf81972929361e3118dd1075606c48e882db06121144185861305ca0edc98e93cd08ae4bc46c38daaa33f192ca0851038baa101a6c3c08701be44848cf9377070e0d3488193ad07d649c41418d831a8e10dc6c353778702099c2bc941109be4aac881519fa242467c1c082670af250442ac84df24764aac5e7828f1db1467e8cf807700ea264432e89929ba3188c0d891d108a24c7489093cd08ae4bc46d5854527224ddc1bf838104b6021c203939f069a0d5438e85f50c2e16b49dc8ffd292a433c6e8828f050238b47c484371eed37466c582831ba1362e6c58d83081a36129dcc087233e4eb49dc865d161e0c544f853b996220c544f9519fa33e19744f9807114d54eb66be832f1b654e7e0439030a6ef06c48e88623272244841198545234a4dc418493b325c615c438e86bd070e136c351537596221974587537184ce4d2c06f821306160e74a0e52e3873e4b8a755ceab06623d52873c62321f2439c184533f8aee15bc2f352dd8c960c7a3f9c7f30cc619745ce4ead80e2285a657ccaf12ce19844be4caf8cc619744b241b18ab244849788dab0c4608cc2a2845708a218d491c92dd0ade169c2d48ead07760edc1d68caf0566036c0d8932da80243e2657c56f206a44841848caf023e079c99f51a5801e036c81cc26721f13ab6311845125ba15bc81a85710ada18d489086c525e215147569457207232941c393b906a243e4184871d01b6) (ReplayFast.packedGroup 6 0x4cfc911913c890b10ec054843920aa416482d834500be3ec411b85cb1dce331428283ff088e3fec1c1c5e70b520e0c19c8f5487ff141c28285cb21e628e422c830b0ab636ac38e835d042508de224933b00ba172c06b826480bf02a421d83451dce00a482c843920aa08dc1ff809d08921dc421790f309fe15dc7f6926120ae017c04683d120a6014c397876b0ee90ffe21d80a904a61d841ff8fed0872415430180a321da4dfc1d582b087ff10ec054843920aa1d84223843d0de2414c02985c3079a08dc1a28ee70052331482c808d20120b343b587b50e5e0ffc0839261097613fc32484848ec310ec05486f120a602a421d843920aa43cc7f6808d00a60f3411b83451dce00a482d8cc520b218cc80482cd0ed61cbc93084ff04e610ac9469049229e4cfa378c0a90876416c662843920aa4e9c22285c922f61ffc0078a3921ee1d821a2c43b0152416c1a286f08ee30274224842c8de31dc43784775859a40223b8c0a90876156482c46f1815210ec66290590872415437885050c6643dc21d80a920b210e482a8fb10de2141466285c50ec310ec054900904d6179c2d48f548de310ec05490590de24f821a2c43b01520d1482d438d8a0a4a320eac50703aa14c21a2c0a9087610e482a9059198a0e346e385cb0de21d841a2843b015218142d483831eaa4d1419a90488ec310ec05485e70b523d5414090088db7042471882e6868b18cc1a285ff0c063fec259c26722f2017418543458c66172c11f83d70d22162c1a2871d0db61ffc228852e871b172c1c684b30ade1d02378c43b015212a482c44b380b200d492194130106035c882438d806a0164a0a920d010a3f142f340a9871a02a4259928e815302a41c68eef0eea3bb2259c3eb0966169c836438d815210e4378838d21d6129477646f18152459487582891d4d1a369d3844521b600140039379080d0a962228406815302a434684ab22ca0a92346c4a501510a967ae833920dd02a6054800907d102a6a28868d087202a43ba8761054902a637894510d1a049421c843b014a01a49ae86050ee21d842ec83e726ca0fa405490688de35144346806926ba049421c8605014a1d8437890690ee217643bc46f18d1a1dd4152c3e726ba0fa415286f120d51de61f3936527560fa23b0d35d0ec21dc41c790650eeb169c9fb4771a40e41b23b0c761071e0a247ae476185123d62378c2891eb51bbe3938f668d1b10e41c6468b8c8a0e3e27f8482871b0f9c94f83e90ade373c6e58007054a31dc6e643838b4a169c82e434b8d2e0e0a1a3cd8d220d0d16319944885eb001c0198037248d0b3617582a2855b08b44e6408b81164c1214fc549250907d62bc85710bcd03e6325832481e703cc0fa80f880070a7c001898b059a289c18a82ad143202ac17a80c30a72397a14fc3450006262c1668a27062a0ab450c80ab053e29e40a3834b068e0e34125824d21de15c430885b30012474c734829104fa396471e91d1070232321c6c00313160b345138247062a0ab48fd8a1886970b3451382470006262c1568a19229a0d2c03f800f017a44ba1a5c00313160ab450c82cd144e00cc8974347859a289c12382ad0006262c18a8a1901560d1c1258d4c868f000c4c582cd144e0c546be43458006262c1668a27062a29940438075029a0bde1238d7c859b0bd41668a7685eb000c4c581b1147629941568a1900ea0c4c04382f5144e02ac0618d4c85eb000c14f8a790466021c4c581b114760c4c53280750a8a448489983ab149a296c12a83191b2636cc8dc919e85a31c2c1c842cd855a28641dc83ab14f6155452d429f8006262c1568a19053e289c055936d036228ec18880c31316299404380751a990a8618880cd01e908563918214853f0ab450c83b9075629ec52d865d034a1b3c38f82ad1432000c954898a82ab02b49584003800629e40aa8a27077229ec8a883ab06d2197452d86cf22e62114419838d0d61055617a8297244a05520abc3311ea1055617a8a3b0532296c1d78a7b059a18241d78a7b000629e432e871f055a286437888470ee2091c1684003800629ec1dc8a2705ea0a5c91283af14760a6452d400385ea0a5c11882ad1432228444e82f7144e0eac89983c714b629341b481a50d9e0c641c887950f221e2c41f922514760a7c12a82a1068e0d14384868b0d1a07cc0ab815510a21d84957813300050bde1568a1905ea0a5c1188247244a0b348998a3b149a095422a8a6d241e0d2c3ba42d18162182416842f585ea289c1c78a3b05ee29ec1568a19061e1bba17ac2f714f60bd411882ad14320eac8998a5b25aa29e21c7c2f714f60bd411882ad143244cc53c86790cba3f9c52d83ab144e091c156838f1f3206c429c42f785ea0bdc1189133036213c21c7d14d0496447217bc2f5046244cc53c82f7071b177c53242f78772289c17b824714760c3c1d7877f1e6205347f242f78772289c51d830f075e091c17b93cd0c1a0abc79842f78c6e0534798933f055d0bd61568a19149a0bd453d9151075e0da452d81a506320e343ca878b05ee0d1c12991c104aa28ea17bc2f514f645441b48a4d075e296c18c82ad143206941c687950f164aec53985490f2e1de444f88a30d021a2453c82f7147645f431191d105fb1be438e42f585fa289c12382fd144e0bd41568a19071e28ec377c45508ae))) (q (q (ReplayFast.packedGroup 6 0x412679388df11ee16142b985810af64bac0d88a5e9ef7070c00d800d017a157c8e28f7aa07322a492c8894925f0f5c1ec892f24b2251a804c5690772070c7b3c01b0b020f5c1ec83af0df60acc7b3942b23ad3fa649493a912d5366e20e89508abf157c0d8887e8abf366c431855f1fd20eac2aa88708abf366c00d8581001a219c05e855f0566402438183bca01347440a68e468abf157c4038d9b10c60ebc64588848abf366c431886707b20f5c92c887d034e157a7f6c1a525bd3fa61dc88848abf44dc058855e9b37366c2c085891fcf0edc1d690e69b37089c6cd91331101366e1bc83bb1b9622146cd885e8ad315a47f38fe91b960f541ec93a9036213ba7f4c86d1fd23f9c4408689036221fc3918f2710ee150c2c2801f07aa0f5c53b887d23a60ebc4388319263e417c21f90629fd322147f38881036221fc2c2801f0ae600341eb83d91fd249641d583ad10fa218c190867721b2086c32e833b1f320cb48374fe990da315c4384fe78c4616142b9801b0b0200349df8fe71fd2463c2c4824f21f24404818820904221aec960914f14320e7c1dc86e49fd33f9c00a857b078e080c81c4fe78c46161400f858107021a5c89981ff0402080c10292c1227a475c38e91d3072e1b927d8d3bf10bd15a67d885689fcb47142c285730b020f4c2bd83d511e225347e2c24705553ec61db83bb1f4315cc00d8581001a030430b8e388ad3006c00680bf0ad13dae45c93a9118523ae4758e988ad338e42b48a770c2a1be41d78f67803e005400d85810af6439c15981c104ce475c1018211041a0f1c1aa91c894ef0f5c1ec93b48ad318142b985810c2e0eac31181b105b615a48eb88cb04124b047b54569843215a449e8939260e3e8449b81a3258115a6793856912ae256c3678a768ad30694056821907ae3e844bd8f670d9e3a343a8841d0f2225cc2b492c09f4302b410c92629ef7091c8974f718406475a7b5c8c7118a08849834e079d32381c07690409ecf02b490e4f5d83ce12e27adc1350cc64a827aac5211cd13c9e31683d507ae038c2274f25891a3c02777c3d507ae18842274eed8e263fba773c6bf26b139a60da92c09c730f4c1eb811e92bb038c841492392464ea44ae4e3187021a5c1b182012265373e2b685790bc6345a194c1a504361c8c8d48809100a201c4198791226e44a40e4832906624c0a6e6c22325e933b66768e389b1b5214185407b80f63dc46c690cd010e372e116837f078d363603d8d8d257e470404384db08b1363691892bf278d361e38e850b14e933161189132982f1114928407b80f629e6156808694eb19242414a73a8420e848ad42fd8b9246ea03dc45505fa016c03d90cb14ea48cc6248a728ba30e1c8a842fd94ea05dc53c863714ea05dc17e85d109924d9a17ecc49182e0bf42b68455198d305e62485f285fb0bf430b4bf98df24e42539d3c717f245441d583871776127a20cc37f235906de3448c1680fb0eac15a407b94f2312402d83d514b603f422a91e708324f1c20385d10af21c7403d86f91a2d01ee0b0807d04561c743ef807b22b629cc0db4a7b833e1de209ec5df027929e622a8d0294ef086c90047978c020e7c15a47798ef250f43cb4a7581fe016c8fe923308aa340c8f393490c6e4efc97d93d9108f49444288847086e20fe53a826b107d29d672182831c4529ce3ef871d0376456a20ac3dd082929b628584b894b718848ed44619b1611822f9c5f30bea1c720e7c563039d29362f985f92455289e2b7938294334b8c38e48db8cce19b42c548a38d2a22863508386829300d40c9814888eb11d429a489f896a4a2a3b5c5f90ed5227616d92ee90a3214479282771eed2146141826b1f91211e423828304d63f3a423cf8904ee3c9a41fc2771c6d1ed606c80d3085d1e5e3bc8f2304ee3daa3bcc28311b51dd616a8cca8ed75074157809b06191d860a9947f26651cbe9db83e88e4b172c36d46f18bf20b7433246db82be50ea345c1090c6d156e2ad807500ee26022adc9b100e2288a24fc6a123d111fe808832d1dc511869058f7a8707411c73282c31fd106e608d84ff092a11fc1c784c70afe06e21a2c04f07a21c9c392846126a908de6c389b08153127c345405f887602a421c9055046e02740508cc500be371c1a2821303124bea1a2c1030336463202fc43b0152017c1479008846f02a421d9009046e3ec413b805e846f017c21c843b015241541eb823f20120a3c6e38059046e0e0c7aa80372186504c1a280fd00f50e0e1419008868b08fc0ad9412846f10c4397912c83731d04109405f815210ec21c905500be3ec482c905b046e172c0dc800f01460994319830a837310ec054905b0872415482c8cc503720e0c319834521ee12162ff850508610d1699f8455085d06e621d80a920b60d1402f8fb1087241541ff90090592416411b85cb047e0f5c66280a504ca099c39784ff0a0a141c24293a90ab643d40dc82130042040c02386330b52453c8d8455ba01208fc1eb8cc50c0a156c081821321a20d7401b86db0e39156e0828a83236a156c89e84ee87ff111403243838de202a421d805f1f6210e482a905920b60d1411b85cb047e3b9c1eb8cc504c61cbc28283ff088e109c38e83830bca1a42397c3e5242210b2378c0a90876017c7d880610872415482d85cb090a10b4218856f0bfe) (ReplayFast.packedGroup 6 0xda432e837b224222ac1db8887259e1b3c486c6cd2011222e445890d00d6223c1bd8916921b23ec44582f300d6223c32e871f12063d7448984d3121a054c98188390fea1d2ca389185120a114c4344f5d80d6223c57883b7116d222e26b84e1111623ec38f865d00d6243448993031b4f20e4406854e9117222c47dc06b122d222e1b7806b1b9623ea19dc5850ae616042bd83d507b21a1c34488252752224a179cf7b0b0a15cc33b801f0b020f4c2bd800d07b20bcc0a184b91b4e222c47888b315e2085c0958a5f067614744744da78ae6003417990d90036160403582b10ae6003430b80c51c8d1b2e1bb837911590afe7ee8f45057e3962179d1eb0ae6003486c801b0b0201ac15890530b0a19dc2bd8369075a2fb47ae8da71c8e23c446788e911aa1c7c32e853f18ae06ac46886cb23861a1c981882f0f224d041c982ed05e63eba7aec3d307b207b47ae50578ae615ec2f34f7b80d615cc00690d9002a15ec8db837f033e09a47bd431b8c360c6a82ac43d08b1414e2928e689fd30f541ec86870d123fa2824c253241d16264408959019a162281cc5410a7e25a248ec0cf019a2472804c3d707b240e27f3c54d09dd15a61ea83d902a605442b44fab8d1215a27b5c3d507b223ec9d4890c9ecf0f541ec86870d123daa6fec9692752249a374c6e9100d36be035888e99f7404c80b84352039036606c844e97db1b3c366893697330f0c035891296a30fcc92a494392e6496449c493580fa0b9a48ec9571e4e244a484c9430a5622f245cc06b1219225622a80ad10fd211620e9176902301ac47d47cf927649644ba420b84161c721b0c69706c11e6e03589088f3307b488a446b8a8214fc235478d862601ac4814753a4ae1e822c4cf27122d15a649693a912dd157e3bc8faa8a3f0f041e188fa887f510c227415587ae0f64a14406b80d60554006851f002a10fc042911c887f491421f451f887e00542bd8dcb04ce33ec8a882d9033e447221fc62301ae0c3400a857b04ce372c06b8623061a0034a098b4122390d0e28f8a7682b313a43f084d082ab01ac1db801b0b020eb4159922480d715a40aa815900d5073605e8e4682b30d0c00a85810af6099c7f380150af6099c87c8203078e15cc006824f0b0a007c190855f02b2221c8c78387028601c481886c10e5505660d888c704060f1c1b493bf11921f3c46583b91ecd01ae0aa85690ae6006c2c0800d00d607340ac91eb03da0eb41db82b321b210fc2c446a986aa099a2c4c8d106fe222a0e6c06b077605664438dcb117101ae2af816f00d607348c785890d520e040ac46a98ae60034127816f003e0eec0a1807106ee35a46c083390e0237922c4c3bb11910736035855f043a0f541ec815927520eec461837b02a601c40be87471012154c0d888c682b30eec45c406b8abe3c9c2c2857302b20734352867700d6162221fc6171c8d01ae1bd86a50ae6003486c816f231e01ac468838700e2091c6c0406b80e219742b9800d21b20f541eb8bed1bfa37d46c78235048e0f2446f86cb087e01aa2c4c37b043a3c9c1ea83d912b623dc49680cf275225bc0a98071062a05f417bd2210e9107360ac816f0abe463c0388573001a43641bb81cd062a0bda0e6c573001a43642c2801f1166234447983811b0207ac1d68d6906460cb46e24159875605641db88ba82b3161400f83ab0646056471881cd03fb0edc46441cd82b20f541ec93a9039a0edc46541cd86f61b3c38f865d22e6211441983b72606230a0acc3b7117105562b4855f1e4e161400f800d07aa0f640e18219201216241d5815502de05641918143039a07f4490891d0a86033c09583bf034a1b3c0e487510eb21cc4424814f02a645cc492892b0d2a13420fec585003e0c8c0b785731c62463c33b80710ae6003412781c302de007c0a1858506461caa0e6c16f0b0a15cc006892d1c62463c1278677265d05660aa855f02a20864095836d249a02b40e641558b120eac2af8f2702b2033c4ad893111364efc0aa8c5712b105662c483ab0abe05640aa8893231e22540d288af0d9e08640e18585003e15cc00683230286093c71888ad0cee1c7c32e872b256203b423f8f5082ab08649df81fd1b9624ac496891d0e3e1974367815483fb007c1eb83d90346069c0d28937123a146c1bf815f25ad056679381fd075600542bd83d707b20d0c0ac81a3034e069449b893d112a146c9df86c90e2a24ec38f868922e60dbc32e8267108a0c2441982db0d5217648e841fd8a7a15042a189571136136c4a9415986860eac10c80150af61d4c408883b02b24efc0fe8b510f1a099c829478da77e24d462b8c8b12f107f641d83c103fa1e343cc879b16a324f449d836f17311e6e5a8897d06de505a0acc3c1043222bc44a8daf0b0a15cc2c0857b07aa0f640a78159104a134434a8c5711591d4e1e08343075608642c280150ae616042bd83d507b21e6c3a9814f02b2099c8299049112a209493b84d1052e1c5c1845049802a0d0c2bd8267277e15cc006824f002a15ec8245053802a15cc2bd800d115e4efc127904981063dee2f39030926b4efc0ac84db126a315c4b64e2387ae0f640d381a511d2496446a45898abe3dec0e1801b001a02f405691c51e4e237c06788f7043216142b985810af641240d88a5f0e42517c03882750502222c7118dcb0b11)) (q (ReplayFast.packedGroup 6 0xebc464893b0436069c368829921361542040c0811b9608d2040c13f010205e411a84d7128a24940db88b8846b02040bc813f03fa14ac1ea83d9046a4ea419d93f1100a1f341c9845f08aa2e0c21f445f87aa0f649d48b83123e01cc436439383fa04fc040817907aa0f6411a93a906761c8c858839310da116477780c928c202bc1dc88d0872714ac858892727e220143e68455072510fe4938393924232440358f6a867707f4295808102f20f541ec823527520e4c42f833b112622642ef837316b90e4e22a87231152226c2a788050f9a32446d7432987aa0f5c1ec87130e2a10fa178c3b9168108d62778081827e07f42958585002a15cc2c0857b001a0f5c270852909a625a44a2882508ae114443d808112a601cc20e8df682f304fc0fe83d507b225ac9d484d7125222ac1788179042e0ca20bcc45512ae0dd40a8852b12e614fc5cc81790f0e4c4c12991c11226034439881a7035608d446341798e8605e409583298776231a178c4d711560f541ec93a912520dd40a8852b12e621fc10e82f10e8632544a542f190fe247429f8b990e62154c0d58235876a24e209fc1fd046a04fc27085850ae616042bd82f10772297a178c2b7046a138409f894b072600542b983d3001a0f5486c905701063f1209fc72305e24c9c405873b027e07f4295845f07760ca222fc22101560a840358ab1121d0ca639182f1264e202c39d8221027e02bc03582a1116d0bc61c981fd0a5621f422f886306520ebc438413f872604fc1788866827f0e4c0fe823509c204fc38190570a5b116425ec6210c6d04fe3918393046a138400d800d05e2415446f8f271dde233c0648209078603041ea83d9027e22cc0568e23109a3a4425e8e84872708d4270853b1296117c29d823503fa14ac2c2801f0ae6006c2c0857b001a01ac1dc905709c2436452f82b1075e231c4b98913064624e40d386d105320e4c3ca883315fe14b425784a90b1114b62ef852c8a7707f4295806b07720ebc1dd853b0e461a1c2a0868f118a22cc45d88b703561b4414c83930f26205c30c861b01b222fa347c7230d1e0ca4a3788e88d1f24dc55888d481b30f541eb80d88ad31c8c8d44553918e2e6443f81a7123a1cc229dc3bf078623fa295c52314ed08d611a845f877607f211ac23503fa117c00f83d3001a0f5c1ec8143110e12e432a852b11560ee45a086ff19e114ae39191a9101220cc365853a88bf12ec0fe852909dd08d60fe83bb02a60dec0fe82f10ad2154c11a82170a56231a11ac37b02a6003400f81430aa601ac00d85810562121c1e983d902f21d0c3a2874b0fda44dc41c932326661a3c25c8a770caa1ac42de8573001a43641e483d307ae3c047868eb31d9a10342c98235006217c41f187a10ec6117c12388e88d1f16142b985810af614a452f838b118d154e10f81790e8e20242a9456986f612ec09584ef0a57115c45e886316f60bce22888be85e30ee40fec5850ae619dc0fe897d05e622bc2b4837b05e223dc035891b07861f4c4b785410fea2034347897b0a5614744658977025611440d391ab12b520360fe897d05e622bc3e98fe68feb007c1e9800d07b212e41db81428fa70dec1ea83d92752134c496941b12f51f3e1ea83d90d0e3eaa357cea31d920cbc76845898b123fc419790028b1312a479d42f18b120adc00d858100d60ac40fe891b0ae6003486c897d05e622bc1bd85850cee0e1c18782471e620adc035891b0ae6003486c88af003e0a6449e82f109ef0eb40a142f187b20f5c035891b053224f492c897707aa4ea44b78541048e470c2b483d309721a3c178812b075a232a178c3c307ae0f647578ea11d6213dc17892ac8d1f087c10b897b0a56232a2c4c2b70036160403582b10ae6003486c81fd12fa0bcc457837b078e454411380bd057f392c15f42f383fa25f41bc84d712de1a1c270897b129e1c8c2ef8da70d5d07f60fe84d705e616244b6868f1b9624aa2c4c4d70d0e1a246e5892485e7222c0fe84d709c21f3c17987d3107220341fa42f3911607f426b84e10f9e1c844b6894d05e6186c0688a2a85e70bcc44581fd09ae13843e7883512ea0fd4405873b0fea1c8429e83c312b2115444085891dde08244178813115a24ec18992e907622322456c2210ff21e440d5839324924804176843901e920d61eb83d924b2414c49d8555119120be1eb83d90d921b3428d89748feb222c0fe84d709c21f3c40283f48fa7501c1b491b68f9f0f0c4bc896b1fd21c7c2a087d30f9e20bc1bc94068fa70ba42b9800d0c36255c22a8eef0a9608241019057049e470c90990308f9f0f5c1ec881326821b344a141fd91160f0c17985850ae616042bd87cf03fa22b419d871f280e20bc3e988ab09a620942a087f510264d0448647f58c36114444d47d38676501c41c880d0e3e153a0fec2f30f9e1f4c0fe87f5043e0edc38f8f672782501a3fac2f30fa607f43e785850ae619dc243801f07a600341ec883502863d9c46384b9280e134c484883911861fd43a5815308a251c422b9185133d20d61db82f28fa70f4c2c285730cee0f64006801f0386050c25c82f30f9e20d444582e923863d74006801f0386050c0958573049e1f4a7aec55912f11f4e32e87d31dc51f3e1eb83d906d23d744569121076e25e44648721043e04ac2ab8807226e159c8df87ce9ebb) (q (ReplayFast.packedGroup 6 0x69c04083bf01b204fc38f81fd11820cec0d58f5512be11444a8858f0c361e6a0d5c1fd010203640d3813f0e3e16142b981ab0cea32bc4b188c107a60ca41f083f7040e428a1fbc3d307ae18140f6839287c31b3c1eb838907be07b474743df87ae081c85a4389886a1ba41fa43298ae616041e983d72166427421b84351d3242fc178c2e50c2d07f609f85850ae602040d586750712069c00f8015003616041e483d30af60f541eb83d90cb607f4192806b056a09a41788081065206ac29c813f034e196c2c285730cea0f4c1eb81ed040e0e4e66c8e8f212610e474142078ae616041034329834e06ac09f81fd0712007c2c283250cb615cc0408675002a006c2c083c907a615ec1ea83d707b201ac15a82690ab20bc685990b9213a429483790031fae18fc08783df07c2170c2f88de8840f0edc30b41fd827e069c32d80d90b0a15cc04081ab0cea0f4c0fe82071cd214a484e42078ab20f541ec93a90102139a0fec3d507b24ea409f81a70cb616142b98081035619d40fe86870d061a140db885b040e1564297420787920f4c1ea83d721664274852841d08460f7c1ee875f07ed07f61ec813f034e196c2c28573010206ac33a801507a60f5c0fe91a72166427421b84351d3242fc31a938d217a41041478dea83fb0f541ec93a9027e069c2c28573010206ac33a852f20721c7c36783bf08a207f44aa82071026186c21f42078cb61c7c63e41fd8cb61c7c1df81fd12a6163c30d88b883fb1b3c1e983d707b211744169097215a1fe421a9446827f06ac1ea83d9040e4ea44b781a70102259c0fe89770fde20b422e897b0ffa1fc499188af0ab204fa0fec1ab01b2232c1ea83d9040e4ea44b7854103fa069c3e783bf1eaa0bc44bd895b0e460ca2103c1ab01b2232c0fe81a70f9e0efc1038f5512f614f439182f112b60ca62a788051026186c035891a85e306ac06c88cb1eaa0f5c1ec8f6101020ca427342078356081c4bd897700d6114448d948912b5081e0d58977125a069c1038f7f1009081e391854e83fb0f5c1ec86c90da23d844bb40d981b21b3c0d581c3010207f429b85850ae619d40d3801b001a081c4af82f106230c441c9844188ae02fa1c9c3d71d1a11446cd4311815a115c43c42f181b2069c38f81a50102258c10d8a3d2432181405282f0840f1c7c1e983d707b2196c85990b9213a1bb421b848b168e212206cc1ab038602040fe8537077e069c3e789770da2081c4bd87230ad2110440286190ff213ec4ad80d90621081e04089670386007c1e9800d027e0514457946b129d04fe040896712ee136c09f894e83fb0e4c1eb83d903fa1c4c2ac851283fb0e4c0fe8559258107f61c981ab07aa0f6410384d10a5614ec00d800d038602fc2b9858107a60f5c08f86170c6a07f41e983d7023e06c415682e1238640c229dc559072514ae22b8393835602041ea83d904690c4600d800d038602fc1788605034a06ac0d380810622258c4bd887f0e3e196c9544311834a1c8c10d8e05147a2212178c0810356070c29c8e38835706ac1ec8c8305e20c440d58155041207fc1a18081020a2734278431183560f646418343034e020418888c711823d9c1bc812686230c4400d81ab001a0f6464180bf02aa068c1a181a70102161400f85730cf6052c59f944d10fd0c460d5815503460d0c0d3808112c621e4179c7231c0907f604084ec8357006c1c4801f05e6070c0e08393035614fc0fe8545077e00542288457036208cc07283b90426053c18884fb29122004434875b26710c4643b890511be086405683110e9d0bce1c981fd00d60eec45b948905e504fe1e983d907ba04fc84a845d08a2254a294c3dd117913ce26686a28677069c04083d507b20cea1c9c08112be07f41c4801b0b020f4c00683b911d20acc22b887d0182251c05783dd1c9a0a6421f41fd834e0e4c4b981fd0e4651bc1dd88c488bf0a8421fc06b121d0e4e1c981a701021c8c21f81a70102161400f857307a600341ec83bb0a6219ec0a59482854308845ba80af10161cec150443f8772238ca3783bb11810e4e040896300d6244c00d83890b020ad42c2857307a615ec006948912ae115443f894b07720f7452f80c1015e3e2a19dc6870d12248a0fec3b911d106de1ea83d90d0e1a246fe41a783fa0f540d383d9036e25d41eb8f610e2602047f741b783fa069c04084f31a7a0cec22a81b712b1069e19d81fd010225940d3853112ea11544ac813f1299069e1eb83d924b224ec0d381fd12f23cd446441a7872623242c285730b0215ec05881a6872707f44bc88c904360cec04083d507b225f48a2880508aa1fe44ac884512ea08d67768234867707f404089650b0a15cc00d83d3001a0f6444083930cea0cec46480bf0a7202b473e8e9109123a6219dc881067616042b985850af60edc478439391020cec2c085730b0a15ec0d3433b83fa25e4110855110161cec05782a111f508d61eb83d90a363df428941fd88ae11444ac808112ca253411a8f5503fa25d211ac08112ca2534440801b07a6003446480bf015a1564a3e41fd8ab204fa0dbc94d0102259409fc3d307ae10741ee9090810302040fe85850ae616042bd813f034f0ee4478413f856e020409f80150ae615ec00685e7010a3f920bcc12b0acd04fe04081fd0a5625d4270897900d6245c1dc83bb11e6) (ReplayFast.packedGroup 6 0xd2c47c83191d4e0cd477242d18392241c1a188fd111a0b4410b90e08393137c488821b068623f40d281c909c60b463a887910eaa1e2c1a188fd034a070c00e800b111a050c1d48369070223e40a8831905a20d221a2c1c3003a002c1a28389111a050c1a188fd048608f411f83a9070223e418c812b1d4e3af41358ed28753090c11f836111f20db418c812b1dc90e269df83458cba24521a1c3ad075e0eac466823d04823cb40dfd3cb1c8d069e0df81a686770fcc3e687ed08861c3c8f643298e4634a2188c4c324610bc635a871c85df026492742a18c624c1211ac6930bad081e00686dd0dc23aaa0d5c5c31a71069e12182410dc60ea2040c51b0a2a1b5c29c406d82d61a84a20406b9cba408c21d9036803f16741f1401b882241d200ac46116122f3a006c08100da007c00a857b04ce06ac00d800d040e21b4041806b034e21a436282551b2d081e00a857b04ce006c00a8573001a4efc8a880850469069e00d8573001a4efc8c78206803f039c03680150102006c1e9800d07aa020c00f891f034e0a843628ffc854306ac6da41a78626204200fc00d002a039c041806d010206ac0d3878d1b6a003400a80e7010615ec133801b0b0a007c2b986c300d6240c12a8321049e368c6bc832f1b29069e006801501ce020c040857b04ce069c150801a834f01b4006801501ce020c0d583d307aa0f5c6eb8dd91bb610346f08635086a378a036c1a700d90a862b9800d046b1b14103c24f206101be1c2915080db081c8a88207002a02042bd826700360f5436186c5046a226448f91c100de01b4481825505423f341478fa4854347044818455127e020448f825510b20f4c15082f11f92164417742f18102247c12a8585003e0f5c2ce82ef1f9e1074497831906423ed2177c2550356006c35285bd0bc20a3c40e920f0e4e1ddc98483fc8543006c35283c907a60f5c1ec8fd11fa63f6c7e5841f084216f42c985e1103a0d143b1423580361b1400a80810af6099c1e983d5238208d403b888f04aa224a11acd91179610447e0408180360e040404207846a081c44c423580ee01c443a420780ea217a0fecdd9081a37820dbc40f082641fa040c01b00d6470ca3c80808357006c1bb836922a23ec400d93bf00d6470c006836922a200540d5808306ee223c03a801b036e0ddc1b483c71b26080412a8081112506de1bb8369003601ac8a893bf10be0c4c44741ab86ee22640d3d3bf0035055673384e8827f09b479540d988263ffa040c69706c9006e0d58155027e03640d380810b0a15cc1e983d707b2006c33a81fd0a5e14e492c893d0cb60f7c85690931d1e122c0f48f0e8037055409f81a7010216142b983d307ae19ec00d86612125006e1dc813f02aa15cc2c280810cf607f40db83dd003506de15b83d707b2081c856848f1e1606dc745843b0e0642aa103c2b707a60f5c244848b1e1e06dc381839283fb0f4c1eb83d9212242a424490b28037007c00a801b001a23620dbc1e9168106ae0aa813f010216142b981b70cf606aa0dbc3d307ae0f642ac9091091242a20d5c3d70ab242ca0aac13f01b2069c04085850ae6006c00683d707b205540d5925906863d5433a893d0cb611040fe41ab82aa114409f81a7010216142b983d3035619d40db865b03fa081c65584351969081e2b9858105e107f61e98559040d06de4bb841d12b506ae06c815508a206dc2ac81aa836f24dc20e89308357115c09f8081003e006c1e9800d07ae0ed405f8311023e1bfc0a5820709123c920aac0d907ae0f640d59259127206dc1ec83d724b2320c0aa813f034603640fe88ba836f0f640d5808107aa08d20d5c13f01b2069c04085850ae60f4c0db82a112e624bc0d583dd0cea14bc55b8976854306dc09f80d901020a8449c894b07ba0bbc19483b50a610ca64a5845500360f4c00683b5118e02fc44a947c85df04fc0d380810b0a15cc1e986750a5e2adc4bd42a18a7e06dc77780c907aa1154793813f01b2069c0408585002a15cc00d85810af600341ec87230a9e2014405873b035619d42978fef09ce1a049d482690a3e3e8415080a5017e0ec449e8bed10e20ad447f865b1026088407a82ed20050a8629f8f2707a60f5c18884f510263b64103865b0912246c1778fc6840f427421b8e9883573bbc10483d51e4e02042c2801f003616041ec81ab0db20ecc15883a9040e0c820d5c4551e4e03640d3887111fe0a840d541b781b2020419d81b71262255419481a70e4604fc04085850ae60f4c1f0867512b6196c366838921390f8606c8931027e069c0408585003e15cc1e9800d07b219ec33083b50296469a0dbc0d9083a24dc1fb83af034e06dc391854f101220cc09f80810b0a15cc1ec867512ee196c5b690b906d245441f043f781b224dc0408329865214c21f0c1a70e46153c405873b10fa117c47480cf0442036449b813f010216142b9801b07a600341eb83b1118a02fc056811f01e239f430a8069091219d4703433b92e610744ab4329876a14ba188c3d307ae0f648549095086e3a42103d3a909cd07f6a2681a683570ee446a413f810204fc4b380d9075e24ca09fc08101b224cc09f83ad118104fe09f808101b224cc37383d907ae49644af801b001a070c29b8310827f020406c89330dce0f641eb92590a5e16142b980810dce19d4657832881b3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5bc0cf802518c22f1c2ce804f081e0f8c3d5873500f2039c0b8420fa7ca083c19c937d0e1a1d943fa420fa7ca083c38687f50f9e1fba107c7cf18360a0c66141a98a92152c0d487fd08162f9c624820f04de1fd20d4cc6503522f9c6248c1b04fa2f1a3fec7cf18720ce468847f58f9e2fc419c8bc28fdf0a0466147ed8e36116c9f18c210a651f561cb83bc8fa7129c33e47cf8e361c049f947c3894e14ba3d2d2a305991e6e00292b88f3307ac9cd45478e3615142a393f48f2b001413247938d7e4bb23c6c4a918b90096012802f004e2f0a012cc35004a2f623bbc03502851d961408c2c8ec7283418a8b328e1b067c3b145338a8e152429993d10e1a31023b1c5450a921b14277475f80661d76060875b801e020a386cd2d067231aa299c533189e30941978c308a6714cc667832d18f51bb600293988b2b16442ca8c7a8d830fa41f380052215161e2828a6c8aeb1c84936443f833e48521c2c80306721d9203fc007001e027c03f819923790d2e08a942685f30be4386927285a302ac92f4013847a08fc00984190faa40c2009d3bf0faa004c168834a8027004c121801d047a002c39583850dda050a20fc3391dc90f561db80be870b090c11e8750839b407c7a2832f200d004e2c38575083e004c8af81cd0ced004e20f801307aa0e149df83b707560ee4435885d10c221bc6268882883f004c189814a839b0ee41dd81cd10c9004e009823d047e002c21f841901060e149df86c1027e107c7a240f5844203d23a8cd7d25b236ca3a7c243047a04ac39ecee31da60cbc75241cba26e072a387c1a526711bb61db83d48dd7169433e46e980c62fd2370c0ad0e79180e051860305611b468d890f881c3038401046cd844239e2365d2f702090e26367838887db025c1f643fb8ebe0fea18bc095062d1ad631b86918e2e1b1a347c5cb047e169487f93050ce3180428d45cd8b9a4b2a32fc723043e01dc09e400d801a236a32cc00d1b9d18ae00686708be300349b845b7801a50922c7c00d2821162e0068d16837b00340de4589801a3ef22c2c00d238d06be00681ae8b0700349324581801a1a422bdc00d1d5515ce0068ff68ad300345974567801a1e92249c00d0925154e0068bfc855300341544139801a04e22a7c00d0c5514ee00691ca8a6f00348d7452b801a45c2294c00d22a5031e00680c68a3f0034868415b801a056a0b4c00d02d1008600680208a3700342c544fb829a4f3431b44418882431a27ace1106723952237ce291c75117e00690ff0c0219c222ec30105ce3eca221c2c5058e3a02220c2c5058e3a7a0abc1571e8510fe11e823f2062157c0cf8423847a08fc8ee9030884310e421d8fc2883f0dac1bb8890883315d42be85e687ef1b148a843e180661e62136c26b04d90f7e36b8e96875311bc1d443d989564d921ebc545228d0f56640814a87a71c7c2db43c986f61f0a1dac217245d0ece2fe89c6875315e45c34375a98a43ea0dfc3751929006611e8575047e15f400c80ff2062179c36281a7827e3c7c7a282791af9006600c82b7077608f412081be80330eec1db8243047a00642c193cb08aa0ea40d3842f014a07b43ae8d23065a402a0d3c3bb076e4f2c47a80190b060ea422a88dd085e01ac08f841d08ae239c47681a70a4a234c96688e08763127c27743a98aea002c86d4385848608fc1c24389834a3d6a1c2c38106c10d2e4398071112d0d1611e823f20610d0e10183c6839b0adc11e80190482002c0e6433d847e090488042d180ea01dc42e414b848208fc880814a857b04ac12bc07102fd072626484088297095c466814b077224620a5c257119a052c1db88b4829707244468217029623e41a192db11f9095e0a588f9068623f419e82d1029623e40e4834311fa0e1c19e414b82960d0c47e8587048608f42ba823f0482127c485834506d20e0448a868704ae246433b86cf0e3e501c418881b0dd60d2c46682471e820af47a8434b868a0e0448a825712321c7c0a5834311fa1b3c1b48243047e127c485868703922234a03883110361bac3028153076e2b3445a80a528e9095e12b81c9111a090c11f849f12160d141b48153068623f400e823d0482002c12383bb116a050c0958ea31d4a0aec95a4345848608fca3c835e8393090c11f81c9083223e20e4d3bf02960d0c47e8587048608f4120891503920c6462b836f20a23fac7a9891922be0ee482782c111990cf618c8344839324540a5834311fa090c11e823f06d20c6462b891907722334123833d1e4209dc7a1414b829622d40e489190cba24541a582d1076e23321a5c14b23d622d21a2c243047a0dac1238f5285a3091c1a188fd0486004c11e823f00160e041c288f906323c847a18275010a35fa0e4c14b077622d20a5c14b111a0d1448c81c30caa090c00e823d0482002c09581430d5e07241dc88cd1d4a0aec7968e0e839309041218655047a1abc19783b9119a0ae4769414b845a0f1c0a5834512320d0c47e837f11f20c640e4824704af0ee446641c9848608f411f8ea71e423d0c0c982751afd052e0a58915068a246432f8659068623f442b8243047a08fc120812502520ce40998331066e3d5c7908f5307720dfc466825711f1052e121823d02960ce4198812b066e3d4c1c2888c8297070c1a188fd0486007411e823f001607240a582d1070a) (ReplayFast.packedGroup 6 0x243e48782c50576236448a84111af524be12388d9051e351c496c2bb1af524a634f8532924f1c4c1cd8362923b0c24185805d123d246e02e82668b13003c2c448c39ede3d4c1988ea8914b4afc0718762816302c48e84845923635542098e868edf00144784763878a21123abc387078d0b2664b82c901110e2e495853285930b242088e9b058e38ba164c2b7058a0b243ab8dff192e4acc0444297a1de093400288c281630adc2fc80b10df20ebca0e800f123902c615b88d72722212414b83bd01620e7c6e5822d02ba0b3e95f8c7e852f188c46b8227075a0f1ca0e876b2696249a058c2b70c4621242fc86170b5e06c49c88605052e0ef41cb839f0a660c5449487cf0d2a1d8c123876f134a263c058838b21c60b3a3b7c3150e421dbc4bf89a313320ddc10f8d3127924f141478f5e8edf091c64588070ede02c416747638ec6264c4d489d906ee2292494c92912571a842774929870e1c448c3855e924f036c109492585fe0d9a48ec2e90296188c308891d21cd248e97d81049243461c081835d0425247e2b28266923b14cc2b2869f04cd246e73d8e7f0822354a48cc3550a65245ea458f36922b38bc15d8f3892270cb419c8ff292233dd42478f98921f352c15c88d9285e351a36ec6dd0a3516260028588921b461c8e0490b853e1a7428d415582aa13c2366c2210d9a1c2c64d490998ae2e9a483c99d13e6262457889f0920b280c50089d518ae2772481c62305d2052c30888b291ff16b49d944cd89da157426682128d23003434848fd9c3a35142098e1691f700f467344b1893212c247cc11b22fd23de70b8e1f086a386247acecf05763872479ce1705763b2a478c5cd080d1a7e34f869b0a3523b637b853291d317fc299444388863de2356c6ad1c1e0b2475b48e78d6e14ca471c5f505e1238601983ec91bf1be446948dd88c21cac2098bce91b71dac18448d99e7a0aec71b4719826205fa27ac2b9058a13d2045c08b22bd077e38c81df03a605b246bc39d013e507246ac6f90a65234e35e85329097212c31b48d1811e18da3bac7750ade44fa467c5af149a185a466d10709dd232e6a88e6f081e39c23abd09f211a37bc2068df281b31d5c46580d91b51232e206840f1b59232605880af1339231e0c28191042523160509250918715b413346a98ba61aa2460c64b06b617cc28d48bf8a6a14e42db88d68103020429848bd8426147c3f748bb84ce06bc28f82128b1300442c448b9a67e0aca0f1c7130d8d07660f181d9042522de7518f4106623cca0b6c16d0425225e2d588970c2d088e11187de912f184415086f3112d22d62d686169167160429448af86a221e2456c4cb080906660cc81870ac522ae0048878915309942e9871d2721226e8c6819b8312066c10942698aca09a244cc5630181225e2b2851a912b203431b447f822a00820abc47f02ad04d644a8131026a25fa44ac98b02562682449c333066e3d42448ca1f143a288c5128c3d1451223e7a890c5208d22361998337218d222e71a92fd1e95221e0b484d0910b1be42e248838382084a440c39d05cd11fe19c847e90ff3e6c81942c19e963f8c160903e90fb4cc49bf41198232084a43dcf0b06723e1243cc64b064110ce28885ff08650846108850f8a1e082a43bc3a7056521d65948b11163a2b9c61e8af890e70e9c15a48718dae070218dc5c50bcd063610385328303086c18d4139807606040c68563027202fc0e886d490df080c92e486d82be084a09ec723044201d409e4427884e1b7ca15844e90d7135c0364869872e048209cc0130ac600ec09c80be90cf14cc01291fc90cb018402e821290c71644247935290c3164c2de85e090bf16748ea485d8b9e3634919485b83a2084a42cc4b526ad2126311823122a2035c8e0884904261ff49a588578c6e15b4426c5770aca1be430b4849a44a4544311839d013e2044a0e82b323a21aec99f484586aa0d4c4088835813e084a418c697291d20be36792ce8dd33d4497290448ce30b6ca5d46439c621f3c32586708c8319d432086430c6614ca012c0250dd11a3e012868e8b9b00942e6407f804a01fa150c0250541117e012845e85e30094178482d804a4b72412c0252311073e01281ce8be700942f9481d804a361a40dc02514e9205e0128dcc9023009450c480d804a43da401c025275d1fee01287fa81f3009407c41b9804a06e2400c02517751ff6012932c8ac700942b14649804a19223fac02526091fbe0128daa8fdb009490947cf804a3fea0aec02502b91d960128bdc8b8b00942e2471d804a444a38dc0251de1192e012864a8e330094979470d804a4bd208dc02502351b5601291d88b2b009436a4565804a460a2a5c025229d14a601285288a93009487f4547804a449a2a2c02521e114ce012871c84270094109440b86d22f8c388908e85f7069436792b0842300943248f72841f00943748406840b016491e41a984aa0bea022c04526c5012e36291b0804b00949e6804b004a31141db814c80974f94012871b042208142a5804b18361c340a682df020a4cea025c5470ac900969f2871b0f321f3c9f2871b0a6606a41078c7b184a123401286a50d8a306c2ca804b18c205c6252872e8097012c233840d0f461ca42f040258f9e14cc1078c2518f612340d483f10fda4f9438d85450a921c647f784ef094a)) (q (ReplayFast.packedGroup 6 0xb248eb46a98eca02249df8039056e4cfc6658dcb22f208b41e3819f0d511ab663783fd097f1bdc2e242bba67e07d455782bb0593027c9614089897e02241648593002600e415b86230bca178c0a68e250c8646943ae44bf85921d9471282b702ee02242c981b1097e0e1c4528458897f0b243b28089036200e427781f51c4a12fc36885a50ed62234356476b878e080c87c82270f364c544a091068da30f1c10186d08ecb0adc0a68038862b18cc406430fa2b64bfc26840898072164c15b8087061e0b240a6808900ee1f9a187c593062a0c3c4c142c9859200e4362876485930b243b585930f47484463f4783920e27ba3b5c765056e05dc1648c51102206c4279c8a109dd0b262c98039056e0b241e284f3127e48f2279c5930072021c15b84f3267e332c35442c98b2600e404382b709e64cfc665884105160b223b2c2b70b26450a3aed2e31019164e2c982b71091164e01c86350eba00e42c982b70c66454427d854b09ee38923aec59300720adc0bb875d04564cfc0fa8765191203f471284f7055e0e7429985c50fbe21b435147658456164c01c82b7020a2abc0a68e248ebb0adc0bb859300724cfc11884fb1c4a0ac455789228dbb056c49b4593856e212436e80390b260adc394d3bf0a751b7615b8593277e00e42799151267e332c1bf917901fe1aa6420828110311a9e14082751e51164e2c99151056e00e4362817718a2035c0bb8387061a48ac1aa88108d3308940eb80b70eca22ea338c0971cd62042329c2b70a7516ee13a8ebe8b4346c49944593a2a200e43629151007210642c980b303ae02dc49b851f070d164e01c81f508ae0adc27780fb0202454497b923d070e151e0b5849f28ae084a29dc5a3267e179c442861689e716a489f44438b3a16847f08f9e87fb16943fa8676862f0264227408f811e0222163cbd508c2103c39542bb8fbe1a8a15cc03b062d03662a386dc811f110c20788f30886103c71682c71d1101fe83e8de3081e420201cc2b7011e00e4019807f0eb902c611687ec80ff023c07f8039811e01ec05882b70072021c3f3822d277e0f1c0bb914d0c6e01fc279403981b200e415b80b1011e0ae41158e2501fa06260c4819b073a1fea15cc2b7011e4bec058803901b2389441b863681b3023c028c2b7229900e601c82ad011d00e615b808f253202c497d889d0d52036401c88d90b2600d4011807b09e645441b482b90b7a432c03484570c620aec27784f10976121c1f187a10f461c9c39483fd10c201441878b5525f228da15dd151198a1b0c43c82ba81b302c404782b725324bec44e941301b113ce712808f207613ca27bc60111a113d6371942c89e71aa446c840d05710b162f986e48577374427a846f05763d5a15cc91505720b1472742c985923fd415c8f6c85930b1ca1f429f8b560a8433e407fa5de17e4557807e83931fd497340d98d5220fc141827705763c72047c0d9056e212c06c808f016218dc30e87e7053e16ec0e491fc853f023c05887e701b20adc73588370592003c8fe41c9856e001400782b10ca50366047801301620adc06c83bb0df2184430683af049a030c15787e7121e17340e486311165072606c808f002602c415b86f90776030c30683af055e184412687e7121e173429d86ff0e0605dc3c185330c920a7c353869908060f140078011004a111459b40d9839216ac15b80d90557185c31888e283934f3404780b10fce0adc318939101b2251415581c90b5a436c91d800509aa10220e4c08f01621f9c15b8631128a0aac06c88312722098c9df84f70d52236420984f30f0a37449df82b70392399c15f8409066e1e6c42241c9877a0f1446981c907420eca27bd2ef0bf219c43b58007002e13dc46e44f3875a20b4a3b82c5125907261de83a10736009446e840509aa051a06cc0d90542457a06cc08f01621f9c15b84f3078e089c9c880c3125e16bc8b292972766185c00280d9039217ca497c71109e70adc058817709e613ec4978945811e0adc93d8259075a079c4008a3e89e74e441e288d70bf24ecc55788d1128a15c410984f30a651a9e6e886a90d4e0afa4a2c8d7155e234448bc21306af0d5c29946998b9a102434c853a9213441c91848d9922e0ae41628e4c91a30e7c15748bd8c9245fa354c8d905720b1472843b3889a084a047c2b70d52212c04788bd15061aa411280b1056e38941d98636917b1aa415b88bd11a2094245ec6a9011e075c49b863722a2187c9a590308d530adc91a86a891532e2c4848b7e8d53023c35480b1197e034c44e892e8d53023c11280b1056e02cc8cd80b703ae03ec1dd9391279622f4818408f81620adc3548637011e09344548a831f6623fe11883b291530adc31b808f049a02c473592f7108244e41ba46a9856e23fc318823122a2041427d80d511521be435448a981620adc1de88a9206123fe15b920922a223fc37c92f70c621aa629986a9206123fe0589209056e4bdc9c8826520610aae48788ff055523f63fa9162908b211447e82bb1ac5250e0128408927f00149ea8864927b219413048f5926e158c0e048f3858a3e02422c8f3082623d2155c2ab058a211249dc71307360d9a49cc5650fdd210642082c722cd1bee37d85329267080c4994937820203ec1094933955e15dc3f740b1816224c6908922518fd036606c82bb1089) (ReplayFast.packedGroup 6 0x467487784fb049a001c0048a390ae20c8427b8392803345443618019109208c422b8455009a40c407e90cb00de0ebc1dd831d028618c42f4835d094a4d14249435d8c621b0c94f84e9268a14c42c584770aa5050e46f863680df40c486583750d8601bc1ae81432842178626a816c80df0da42f084d500de21d22f0c6c30d7a0da494f8c5d09d2178431893450b16194c0018b23299e2bba329cedd1db611dc29745e18c6e14cc43c9391198e178400a8b068bc33b7476d801d8a0214ba00cc01d0031050e57a8b3315c62c7c12a86631f5d0066026800b1112006445881430e9d175e2b6856f234a50ec38682b28b7f1fd49ac45bd8dae14ca162c20b03660b1219dc15302fa0cec3a1455f89de1a846b8441d8aca098a203c49f24664ea21aecae315ea2c6420e8b2a80df2244390930124d5013615b804d246a01ba192c5ab0ce905261d2811d064902de0de8bb080df02dc8a8804d00de18c446f406f80de0adc0269391016e08c489985bc80df0adc026939108aa02dc118913300de00e44868149077a115c31880ff20764bec865889d24a221e427a85351db1052615b804d272202dc118913327fa11548a8806f080e115c31880ff01fa40ec97d90cb198e0d74928814909aa05b40e981db28424b120a4d133056e4ff41d6831f00d20da401c81490d7a234c27485f30dca06d4109814f098e3b6c0018015108a50cc5cf435d8b562104473416d8daa05b205bc04d056e02dc2af915106fe4e441ae85bd880e21241319030816f0d742af822b22a20dfc02686f9080e0adc42480b7045633740ae90308b3f102c98c455f88ae0adc026855f0b5a21042e886310715157e15b884906ba11542e89151080e0134318903106aa0d4c2af85328b1b001441f455f856e21042b6806504ca001400792510abe4c2c49b455f807216fa2a3c7f50ce9140e34e85d686bb03fc026863106b9106e0cf855e86bb0ab408180fd08ae4bec20d856d0ade15c4281835d244a13bc921854686bb013415b82c925de4b8c10991c106ba14ca281c04d25f62bfc8c391c1113a140a20dc04d23ba040c22b82b7108214cc20d93b309de1a8457f8503870e0afa20dc60d0d3e1d5a203c04d080e18bc2d182b710822032203c65300990e0e2b88afc80db01b42774315849a43bc2b68794849707b490d416982d2147c1cf41ab8a361a7c325841a81cf0f340d540518c0214ca026c04d198a0adc02880ff0496039c8e881898c6e46e481840e787ee0132028c04d0d4a115401c82b701ce37fc0c48051062a0934877856d0b1a16cc00280230082099c20391c125360e0c36891170b3e178441087a904fa3e8c7d288631d75107620e81a889ef1aa41988ed6862b039c0c48051056e37fc01c86371ffa47f400290ee83130adc0a680e79c8e062418a80e6874f0cc479743578b62436a18ac04d0482196415b835706290e76007826086af4b8c8d284f6856300944568212831301341208659056e03f40819187238213dc0c492fb106e225214dc24d21de15bc003842e830f061c27b839d122d09a60b586a104260e9c2994187855e1fec30083568167098c9e98260809b0adc026824b04d2489405982b7009a37fc0c380390da2445c31b82310c3a187c08280d50f6a099413e8fa31f4e10d47d642698166013415b826923a21dd2134c0b3030e039e15b8a83109223fc31b40b38b7a01360c3845708aa0adc158810101f6013494180b3244a18dc8a880e706fe13bc278816b126e4c2c002913907522bf2073c101056e02de13490308167013499a82b1056e2124338404d8562115c15b81f50f7a48948a8804d06fe13bc0b586a1126e515c9858367000a48f2026c4550562454420c82b7070e01e497b917b05621ef431982b7083200e422b9151070e01e414d8879009a0ebc27a853505810136158841922a20e1c03c82b7009a0ef203cc0b3016e075c36e404d830e0ac43de876b244a45e401c804d23c21c9443f84570c6645441c3816f056e039c1dd829b1096025498582b90382008c35686d707be01e4884870509ce1ccc39a850309761c9c3d58edb22320f8c7d1484b81f6200a3ded33f056e2124665476b807240aa392c03910fe3f7c3b5840f20410e7e2e386a28563391c15885fd05774cfc31b42b19c8e061c15b884904621ef20c3c2b7229a040c07e80ff056e391c392839f073a084c15888490c6e0f1c41b818725f50ac608180fd056e18cc99f85c50a6624848e082b125f621b415d472581fe391c08180fd056e1c9415b88490efe18da392d33f05920abc15990e725f61c9410940c78c1a18440638928908b299c5cd81311dad210637c85f50c2d20fe9858cdc903329445378a41187a29f23f3d2511db109a6134937b12711dae01c8f9c8ecb05ac350849f126e1c745de46d1807244922dfd4411db116f615b814c8b3f16e42df85bd080e3e921c1c03907050b0e01c8fdd203a0b0c72c459b8b36167a354ce5700be403a2c9c6c50a7515ee325857a861b1a7c1b141778d3e3b02044c5a30c2d00e601c86350111023e10690f5061902263b2808900720adc11693bf1b9605dc1e3819f267e07d4356859308823894164880301362abc40882b301c6171c35183af2656179c26b85a7011e1fca2c9c6a901124efc01c82b7267e08b41e386d10362164c93a46d19006))) (q (q (ReplayFast.packedGroup 6 0x10bc3384015a1961ddc97d86c30d8a40ec17092510a72178476c807b002914ee45f853b04151ab640c8a668d532a9c0688ac48d3b22a45d445e197522af495b8b9a8ba32ea45338b7f189a2e2a29dc5090a69108e2bf8601073e14ca0add22505b64742081c019077217842e884190206006421184550a7602ec05a80b905b248240ad922522f21a7449b46a7956a2b0462b8aac8d3b10642a6806784de14e429a84d7037a512c033453b8846040c11585e10ba207d499f801924a633748ab863501a61ed449e893523e616a48b185e70b8a059c210d16507270e4c29d869d04ea1a9c21088f7066238fa353cec506623eda34ec69d0d331a646ab84351ab51a766b583311b8d1a6621d84371bf516365d58abf0aaa2e3229dc58d0a7519c629c811e88ef027c15a426f88ee36f47d4826f1e9517862f092090846178400c82d905ca062691281888bc319c48b285e08ce30064081842319ba494c06983b708aa17842a693cd250618dc329ca390bad17862118103030308ac8ab8cdd030117469df81028847067c081c38702061b1421141038d8a040a1c8c01905ce446c069879682070e4408184730a9a18dc941861d0ba248248b28cdd22361ed42ebc11f294e14d22e8c39123a218dc8dc81032061157e00c8a830aa32bcc17344f78236206a1c8c10300320e4491282a701ae1bc488d43f585023e521c8c0190c6a040c17282f5a79a33741188181927a40c2081c6c525f603fc081806908aa0da400c8473075613dc31b91d10c3a28e457682f505ce021412791650b661b540d1854d023e0e4c29c84d50aa21c841fa88050f22157c367839103020cc465341818632292c5278a49142a0604519458d80d610d421c91548abf1c842af94332792054c5bc455f94ba291c52c8a35187a295a2a8c55f043e1544404874702fa05440a98b848abf29c45358a7f148a30f452a453b80d64a1c87444f7803211cc86583ab25f603f407f810308aa15341b486050c1e18c4309925120764ecc2c092250a664d0c27b86c900d23b6403d82350b6e0704109814f0a76157c10f821b1435157e2a88809100a1d1c3c8817d14c114ee39091ff07e913de29a85390a121782239c3b70031102e9c882628573040c07e82128353242c29941578b06152a0a1c12502ad04160fa9456818f1b141c3407995f60c72037ca2315d64f24586401980324542026c13f1e8a360413a8f228033050c063806f003208ac026807906aa4cfc3198533020a489406b87fd1056025c43b4105845648f406a84f724a501e60a180c700de0064115931522f2001400780d5244a494c06285d72361013600c8dcb028605348e083690286031c00c806f08aa01340fa841908ae18cc08280a501f6478403c880325ee0ae4a2b917b0d5a0b1c5878ad915d62c34545868904aa1c8c2394105809a0064115806f08aa031c8e081430c664cfc0d4810501aa1ed48bd86ad0a76102a1d3c3a71e4114ee0cb81f50a76481c2d384a50bce17140b386a70e5514ee1c98ced067209ac1408d608817065c0fa840b075e0c7c0ab913b0e55102e29d840b240e1294326453b961e2b645758b1104aa19747d7440b9fbe01ac21a8439107a354a0d4c143018e14ea0a1c0191b9621240a18019045601bc49e858d04c1050e00c8dcb00de40c42058631009a042438a8dff238211540a18b0515b22bac12a81a91f5a10d47d1440b8c6e01bc136d3cd206109a631191b8827f04fc136828104fe365a112c5831019059e1cd831e80df01bc8a840c7a77e0062037c19f003301bc0b380c70c46006489c80d504620eec3654019818e18cc0378457044a059c00c903109de43bc126849f001215c48e940c788ae0894037801904d2102c08080c7267e172c27b8265244a1994495871c89ef00149858864881709a40b38cdd018e172c118884906eb219413240c784d208fc03780190c6e031c37c856484d3115c112806f003209a43b284ee84d3115c22a822502ce01bc00c826903ea08c41d7810501aa13bc278917b093e47dc9d4426982ce01bc31b90310c2209320b3c457044a0064118840b10920dd4921820510ad01be22b84f700de188c30f80190c6609a4904903102ce44e2134c06f0c6218cc27b82250c42188c30f861d00323374118820f020a03543da9139206237fc13444f788ae00640378231044a102e52d8623204a03f4277816b0ca22bf2037c40b00de089400c8457109213dc2af85cb247a059e0b392f68abf13bc350849f02d614cc1cd8bbd126d13de03780190462089499f863508ae11542058a83020a13dc06a87b522f609a227bcd350abd11de3538d9d04d63622205c06f044a4d7c00c845508ae18d407f8d0325f64cfc217826980da047a037c63708ee09a400c939109ee102c98c8355272208c4424806f04c9154e27784f109364ea227bc8cf0f2a4a5a23bc269206248d431b426988ae0dd431b92fb044a03f408180192722490c9128a4d056609a42774375a196089422b801909de1a8424f835d8a660b161cd8800844b331400c4167844a08fc00780d502ce1a6408241439bfe43bc3b78ffc80df0354007800527fa219408280c5036a0b1200cc5d122a21b14424806f08aa013400c81090d1613ec81880ff25f640ec423406f847e098c2b6884d0cb100668a884550d8600646ff9209279a) (ReplayFast.packedGroup 6 0x6e83d801b1bad19c683c8e750876421a335c219131d194e2aa8a568a3719ac339851a8ca3158c05f46258c4a09cc1458d988c4b36dc13c8fa28bf7378c7df8275203917868098dd704ea3eea2ebc0050811070600881c086431804372411982320c8222fc24108bd116600a84588ba317244a1445f88be157a0d3c11d042504fe0d3804d027e3cfa2e1c5c50a350dc61b8837d1701170600a80c28b4316848d0829104f2390a259c5cb09650dce524837314d116c629985cd0d45070600781c110c9168673b8d5104fa39022c4c865247915ee91e80112815157e35985290fea1baa29dc5b126c10dae1b58377149114be1bb837914d114ae1bb8379145d0cae1958f428a3f0ddc1b58a1e86470464191445786ee0de422b450f894e14e227bc6af122622da1ccc34f0732084a0edc1e503b6084a25cc5f70e81127e0f081d70425124e05f83b7018111de19683391f7111061db844088e73abc7c683311eb10f061e7842a871f31dc2bf838e823b143c27b4119823a046207ec3c101f911c61e7843088af0dac52944559daa407c198900688830f141d58882884f409c81f843b1cbd0e0e1cb8e4680d70e0c03544198c8e19f220bcf451daa0cb480343d38c060eac9bf43cf8bf623a20bfc12b02fd0f064498ea5066a3b8a1d8c7cf123d0c7634b831c845708ac19143a986ee000a0a1c1430e790e462229379198d0e0e1c192871cc50e0e21a84391cb509ee13d9045066e3b7a1b3d21122ea257213dc27b05533aec19b8fae80db156403640e78c7a042c04685ed01cd09c6138902884b7096c15442719f4609c47a3435f802a021a1a2cf871eea10dc71a433d8d6e17cc315431fa02e396421b9012863b0e0459e430d8882223a160c03905810bd601c90d48577183448142b986f61c62159c2ff12650a9e01c868a84bb0cf429541678c9e059a118c2d511f508563128426806300c498d41498c9e0522102c2db11ad06ee27f849d0ade10c400b85710905068e1cb857105a615bc57482b28313085ca3141818cba0f4a077c03901dd04261e08214820b0f3c88140fd9daa3d1419c901e81ab00e408440c780723a9477082cb1c2502ee2e1863d109d02d659c82e68033001c3ad401588ae03f400a8dcb00310216319820a803300641d58015010a0b6491280bb016a0404277816b093e48cc0c085c111e902160dd80190312183c00a8085150602d430986310c2a1154082911d22360eac06a83450d3e0d9c03280c704c9062e186823f06bd06260428a8319ba041405a8015266a4a0c1b38231223a15941ba4085810a00640c486130c1e005405a818b047e067c8d6418b833e05da0c4c085002a041405a9335033e3b02042c105031208f401b80b5002a006497d80852826147c9ff9329266a1a6c2b94189816a005400c81a30c1e4774309869f27fe18c4299861508aa062c277818902d6127c2b982b924660e8406341a3802a02d40c5801909de0b9c0b5849f24860ae42bb81a28317188c2c491c1002a0974407801908aa062c3118637020b00546e58105002a02d454182a70b520812153c5a10bcd081600a80190c6a0b9c05a82050c6613bc350849f0a6648f40078796840b041488e41a3910211da082c1bb016a005408282050761041600c83b70032005497d90cb054e115468181a3002a105c15c40fd998a005205cc2e704560ad205ac015198a00546e5845522a20aec00a801901fa02d412180b90a3e041449b42bb81fa03fc00a834d241240c207ec0fd22a108d6007826484570e5c17341a38b82070207ec1a3002a00641a8834d069e47041d580fd0c6614cc5de8801057200248f8839081fb068c00c8015069a470411883ab02420d3c31b861f15e60b9c07e8cdd041e400207ec0fd070648a2108c2430c5e15ea0d1c455034606ee6e580148347454400a8cc50c6a006400a834d07564f34818801521960c8c40091db0ca213ba0c5c573031313bc1d484f0830313bc23893a8802b00548a8416d9156093a0b2c017037649f2081cdd70876378a063c4ef03521c4c1874067a872468a00ac0190772115c0818019002a02ec0b286c507560b7c22a92450462031c8f080b9070e45e40cb818b03ea106434e831f00ce477c16340678b92019c1074165802a059407f801905b20b7c0c4416580320b9400ac4570029031e0cf80c681a71a9c55f401582ca00540cf925301a6337400c822b22ae115449e816d076e06048b281a30e2a194a0d1c015033e059400c822b08aa455c92980d319ba24f40b68197030245941d588fd0c6e20b499f87b50725060600c83ab033e494c069822b22ae157c15d893482db065c0cf86c50d86138c9418637147240c48b2811f072614e4297911f1ec1059600c82e1002a067c31a818082b70c740b2831e802b11cc1c386c50032056c00a8cdd02da18dc941861d04620eac88d855f0f6a45942eb416d870e1b140ad801505e9056e0ad8018802b432c0348473070e1b140818369003208c41d58455063a005426a82110c6e186407e816d03461ab411a849302562cb496f449395662b143549431159508d62e88abc842308c422a8387020611cc9a190cb00320eac18e801509aa4f1c3bb91dd25f61af436186c50c2640ec9288235097203f4318821102d908d624982350a75005697d86c50032005431b861d253e)) (q (ReplayFast.packedGroup 6 0x54c5a982f7230909569c78b5083e7054c8ae41bf837e136454b41bf9516134c54780150fca2652097c61901aa2a2c2728a97002a18843118995151a2a140f98a11025e01cc10e916f0e721cdc3a387f10ee606fca388827150e2a44129924106d2134c7748d1a83e7188c5428621151a00544ca84e5152e2a2c06a8255152a136c548868707e62d443e887d70fe21cfc26081f300ea45ba272c255152a2a2c06a80150c42188c4ca8a8d150a13945088073043a45bc39b87cd16a2136454842558a9a04ba0c0d3bf142104be54a80151501049e00a812703022a62093c015132a2dd4402879110121e2c1d78a89236e372c1b48a870f124b44344933d15222a4c093825304aa1b5c5478a850a4611b4097851683031c8c4ca82210aae0de40c0488f802a2652446c7230e422cd2443c695110d222686980f28107005404142a58b920a921a8c53306a220b2442c55908b110fe35f843e80df2c44586872100dd220e4ae844f0412080c106934d1271220611b8872886340346d982891e850e76399839d0861140e28185b690ff098c5fc841c90ef284454a8a87152e01cc858487586aa098a439ce271a9a0a247304871a19a1bac15484d090db01cc6f5462da57e18b448c48419e122102431c3b7028d21862ff850b22551b0636084d327ad215e26388f88643192c1908532906b1734204473599da0a0434cc69910691c9639a8724909b111c1054847889e082e05088470415027e04f820b0c0221ca425c6f5041521261c290731f3e0cb478d444388864522423c5110861211635384d09083410c70482751fb11d6e198904c8ddf1bbc41445b58b6a4d221fac75b07e920fe1408f88906f20dc6c2483da4e2382a41bcdc9065e37d2335c2170cd5042608489948e6b1cd4a3d474f8e9e0a3c13b8d9c906b37bc6f384391aa51eae6b287ab1b8520ae7098e650662395a410c9ad137a260498b89ba903b1404345433da7220cf240cd1d712360c22084c9ad137226ec4db81091379205e01c949a8327064c1af40d1819a03444d9480f812603922a3c5ab0a8d1fee6a6827d1c79196627a835122450fd61fa8e028c53188c89c40f1843a03c22fec283051e357a168c03905a117c659c85f08bf71afc2fd45038c52140a159c209056515f62be8658860717f41814433814210ca23fc24308fd1ef600a8012899b13343f047b5847e225a1fdc3cd07f5108e2fe84228c83090c460443f8b4a1902162c43f1ff9095e38a82c482830df412b413b81563962010c141027600823cac7951f5d0c0e1818aae82bf503433f815f102d1bbe37787a08f570ce46be47a9860248f2375d0cd12ba1baa3cacebb06723c7a24dc49b20011dde004918a834f131c26281a68eeb0d441cd85328be3004c9cb85f08db3067c1af440589de4bfc36c4307a4220c1a06fcacf01be038c202474f9c0609d47ea4307860e01942b694448e831d043a78a0a8edf00148f84305a0620d343b24079a70220b418280788ed737c40768e828ecb28fc0a1474f934e283c2aa89e28e831d043a78b8313322bc44ec45bb9db616ec6b7475b851e0a0c6c44757860e48ca3a7ca0d13ae315c4f04741930a26444c38c5713251cf6003824e8e6b0a3c1418d828e6748441f2895c8e4b3d1c81482891b6d0c1e908806504ba4b2418347199e9640f41448dbc8e1b027492843a5869e0d441d2820b04251bae91982612372017422740e181ba0382281c4010a0517863a085e08dbb419c21b8e6c874b084c1d283228db33c1428a44818c921202368cf991f1e3dd2365ca6500e227a2359d0991d2a10dc85746af800a4f0a0a4c263127a05242b246ad815a03ca354cf2f280a3e0a353c7130e2e06a234dca0b015a2b42332c2630aca1b641318261127a1594007801110e10db6332836d06f62bda1d1c3a30c6d1a4600a94b68d1713142994673937602b454a42d184420b421cfc4d7073d17ee25793588b434afc995420f889a083a25fc4bf18dd08be2288402834308bc0d0404da36e0132012c0250426083c06e80208ac7026c41a431d8ac64a9a14ec115100107f620184050aee0a720dbc4d90809006e00d81b703f908de4648236861f48b44da42a9898a2072026d1210099019e00a852c809b168402685fb061e0c7415480668bf717ec2d0c5a1009a1896170859e8b430c3c02693350d8e019c6cf86251b4246cc21d85a08bf701342fd92350b3d17ee026830f266a1b1c00a80130cb218dc30e862b07460f1c11385390186109a2f0c44904250e8e00a80130c3a187c348432187460c82026c30f063a013228fc0150026063440042a98072147a026c30f009a1afc2f282a9027e452c33942a9861e013435f85e5027e452c154404d8c6a0c3c35f804d0d15163e21d8d50809b01342f085fb241210ec2c7468ba03e18cc4068167200e115419791f31e8919ce145868a85530aa413c86728d1709cc6b083371b4519ce6e183371ac90c5e04983168ccb287c1b78a2e861f0c3c277924108ad0c3e0338635061d163e6a882751c810f4e0f4924e80a30144332430f802a14b41e3820321f2005400986330ce61a2c27783ab07720f1c100933f061e0b9c1e98e72861f16a42f381a90b1e1724187468b8ce60b7c0264673878e080c87c8227002a030c33980150ab619f60818d508ce700e4161860319f5) (q (ReplayFast.packedGroup 6 0x27c05a815d029102d631980d3277e0ff40a1807b013e1cac6e590cd02ba08ba04fd3bf267e07d46e590cd0b421724045822d002a135c2e8934f0b621a8c04f83a10dca50840da80b4845f00e400a8075136a0eac482415d828601ec2e4848702ba130c2dd415d845e139a069d3bf0c660ff406982ad058d034e0698487277e18cc1fe84610fe6017c052832d12223e4c2ac84e7098a007429940d3a77e18cc1fe8143007211840458dcb045a00540ae81f5267e0b141c280d30cba27c4587831307560edc5ab858d03621a72069c039002a2c444f983ab076e0c4c21d80d3171e2d640d281b1200a2ea2162c4610886017c052832d005e3e7c1f184350f4211cc393839f0a66082c2c38205251a10f4354415da77e18cc1fe81430072372c0a4cb07173e2e745be83ab18ae2e22045c635279a0ab46e5822d206209a404586f9077619942a6815c8117372c8188269277e094c04590cd236e08b4162814904c2098c49e840b00ba15dc423845925021d92162cdcb206209a486691b706d200542e18685116a01bc16286a7075a030c44046a79b9640c4866868503620d9c22c4685802a0b6c3d1457f9ab221cc1408e3689071a9c342447f997211fa08dd36909fe15fc3b884831826046a1eac445110902960528f1b07aa388437785571aee3b8c8b282811d710f561ea8f0f014a3c6c38584351e0d0f5605283d519a618da1eac7291d7216a401e90d9013200541ea47299dc6155c3f540a59dc6155c6bb8275051e0a2c7638f191dfe172c052405980b2020a385c03f286e3c5a377c43b1e0d1b76193805e8d4b17dc27f8c771dd6005c40d45038a0606a2344cb6f26e6015402b81d88d0b16042774683877608da276c4ed0a3a13ba340c8d5077919068838641248119be35f83fc86c708341b1891a8c33079c16f80c28c03493c0498095118e32e20a2c4a902890b2e01c888b1cbe0b2c81f45d7832a1ddc5b784f11616015c02a822910b514a67158d510502396224fcde5065e37120a7c64b029d062e30087850a5216dc190818a884b45942d4921702ed102e389856510e906460df85cb027d061600a8191030a194218ec48f10bd05de8d8804c80bf40440bb8fb900be09ac7b142b3806a06543f4417782ee41c402f8f63050640420bbc177063a37520bbd35f20ba0d7c90682b31cda08fc21d90730dba168c36c85f702ed0ace159831d80be3d8c140901085673754125c0590f3d04e609c835e814b1b148dd405f814a0b8416f805f20e502966ff905d014a39b401e919b20e610d4837824b20cd02960528dff20ba10ec36e907320de16bc212420f8ede48f202fc05f1cd906662d492d2831f06648c641838142226a0adc1e1041e127a090d0cf03ce063c0c1831c811304849d4815a80df1b642ba80d500de0acc1c3854b0bea022219ecad9062626c2159c72900dd0816432931480df15d491a9031067a01bc20582b3040a200a205c575246a40c406a9391103221fa19ec0d510f200440b3891e80df15d491a9031219a03541b480150072102c0d8833d0b86156c41e806f106d170e2bb85f9103101be01c88b50e4a1034037433d8aea0e1c06a87bd0fea0cf49d0440b8aea48d420590308aeb48d400a80d50072372c1c0835f039215d431a9031069a0d5491985f3116a1c942ad883d106e0a0c20693751b1d15d606a8dcb06be48d4498857520620bfc3b145758bf203541c087bd0b46023c49491b11276236a2abc2ad06bd1536102891c89b7169435f84a709b6516a28bd03d1b7a1bbc81744fd895e317227cd24124660d1a0afc64702be4ef2274ce4927e1136e37a87f50b85130600a91b1082b021c02643f38b4e46c21d2c3e707d215b42eb4395806603fc3f6433f90ae084a088c111126d0c0e0f1870483e74b8c1818532837f0d7c2cf4181a3d60ef20a7c3a5023104be00a80372549049e0fa91de820b041450881bf151a06045478127152a2a2c09781f3029e10520f9c1051422049c54a8a8b037e2a340f9814f87e6053a0f9c7b90f9a06fc5468127152a49540d88a84837f049c2288a948303041450884e1024e2a520a7c4db152104be00a899500ea2a2a093c105142204bc0938a96825f0604082c1bf152a041454c8721025e00544ca81f3152e0ddc0388a8b0aea4f240a78a870f9e0e0449383bc843f1c842ba80eb83f603aa0f9c1bf002a265454a8105153207cc548815300e20df4a1941f3802a26540df8a95020a2a64390821f0aae20143fc807106fa524ca198a8703ee2a2c3528105153206fc54a816f027a0fc49d4845b25fe13e45494105837e2a5410f816f025e2a2c03b8015132a07cc54b88770e460df409e85df09824fec9f8926b194e0fc454886810e161a143418809100a202c0fd81f7275216f438e87bb10661e443fc873b01ee116c5498a8928ba1ac418984fd06621674082839483e70cfc0f984d5152107ce458812f037e2a5419f866f09ca2a1c1bb8a8b043e07cc3a18787075e1e2454444e58f9e160c41844c186fa06fc54a8723199a01c4447433f837e2a5410f816f025e22c42608a9715161394543833f180513961c086970f9e1c742c181e309d219b492088a7068d13061be8015132a01c40df8a950e463ba465342f782a646120dfca8b002a26540d8881703622a1400a899500e6033410e81bf1522) (ReplayFast.packedGroup 6 0x1ce43a387671066177c1be8141052a0ce4358435380a628ec5b3803915ba0edc0a383b90cf22a8c5b4865d025602921a7c4510603014c27842cd8bb202c2163c865123d0b1603b837702fd0ac62ae82b0857b24a443c405f91860af4052832d00bd0af6197841e856b158c97142af806a504a10dc6c504350ab6180868e85530cd4052427d8ac60ad213dc21d24dd036638980d8831f063c6714277a42211620f9d0f901b607ca139c623226602f47b8426d9b7a15641368b9f1b7a14e400a8b9b0e4227a417a83b7160d09b6948826d1a9a00544f480ad07762ae2136c01504da36f429382718772030a136d1951b7907f622281fc849f1c9412784370afd097611f8565125214cc13382630b02014c652424f907e37e20cfceb51ae502c611c835f083608e41af819504ba09b411c803706be067c127857128ae0054058426da68e08e20cfc08304f61152041c23906be067c11c8779006e09b41af9347245215c4041805504e2422c0ca819b1df6515c3ad427184da08e41af82731fb606540cd8ec328ae3a72136c23906be067c11c835f14f609b413b828d1c82005416f875e84db08e413693cf047229ec1af426d84720d7c53d8277051a09747df826d08763eea136c5b50471097636c823884ab014c1c34239a06208e412a825d279a10ec420425d847240c412e828f04ea45947e4425d847240c412e827722ca366212ed03122ca37b212ac255047240c412e82772412352212ed0312412356212ac239206248248b64239a062095411c92091cc108e612a8239206245948b493cd0876410a12ac239206209f412a92091c79095611c903122ca45a413e843b279a3eb211dc645096108e61368dc11b7e40c411d803d04721fea11dd03121de08ec16f8d4c847740c412785af1b8208e68b2843b1b6d08be2d481990b92173c91894852362433491984c923ae062c40641ad86f606b20aac55902a9086e00a84148103156425383d9110a112c04084e724621afc361804d26ce15e49d1863681032214226844b07aa156425384c3099613240ff81db010107fe4258f7c83771c5c2ac888508963fba0c2c5ab0a6e0bc20b6c49502350596756899c82330d4c49e411384aa51c2088c5cb04b904062ac81ed02c903ee0dd849d21ba001c004838e817707fc0c2816d086a086c07d800900763c0c19c832d0666428482d907b0c8e1464a2b834f126e02ea07dc16d086a086c0ff8185022642840888f03065a0ccc82d907b0c8e02ec08080fb06460e6408c40bb8c8e07b41229397276202ea088c1e902222162089c16d086a086c0c2811306723c0a089c11303fd031604b81ed05b2031210dd31103ff06140b68439086a426474a926921d612ac7898339217906160b68435030a42648b28f94830b05b421a81851eee05b421a8439241239fa0c2c16d087210d498890d727ed05b68578605097a22120b2c7010a1d058629c87e10df5051601d811383d205840a28111822604449cb416183d200ec0c2415d8e2e22ba0a4c0ff11c1037606e84288267086c3354129802a0fb208ec1dd10b5042e2d2855e821315ec8bc40d3855222f2064c1ff023902f612086428177214413840b586ee0af2053c5a508bd027e0fc8e0480a70ab4029408b93e60c4c5ac40538116014c31b86211b9609a481891652412005499d84270116014c31b8621002a4cec6e582690e9d02361d5855080f70cc419c8f4280a746dc0cb93bf00a6169404686f70635014e8db808d07720ebc9df8dcb045a18cc02988b90ac6023c0b08423055d014e04683bb077205341d78dcb011618cc41681430072041404f86e7002a12cc27b80c3016a029402f8129065a014c2378bd501da01ec3954053879a08e405a805f014a04cc196846f1e5e3e7c05380530f4902d601c83850b2e17b430588230ed202ec05a8331065e3a8205dc2cd04d611ba05acf2108ee3af204fc08d077205341d783bb01164efc6e580150c6620b40a18039020a26bc4de89ad0632017c33089b509c20f7c4dd89b90e464b4442a91a8811b022c9df8dcb002a18cc1fe809f241216a490b824f049a452c0b691651c0200241d584b3017a023448285bb117a0aa4210408d817a372c319809f1c0212cc2d4824f004600148b2816d2296485c90493bf07fa022c06482a5011a01d43f980b5105609d472240b581da40b421d9046811b02d41e580d30176017c0528da31b6237d47068dc30476042c166808d00a64a8a05dc3cb0b3a04246b28d751ada359c6b18d61062602ea084c3310876374a069cd451a9e0cc46ae40c9813e45940458dcb0c6616a40b6914b277e0ff490492171c0212cc1c9824c817b372c319809f1c0212cc2d4824d075645940b6914b242e48249df83fd011607d499f85e70b8a1b942c38420816b36dc6e3876b066235aa04fd3bf045a027c8f085a703ea4cfc2f385c5016a02f41db83ad14e61b940f7852507cd02f69df863307fa372c04f85a70bce17140b380b5028600e48d8933f23c2022c8db8015240e135c05e8451257e439400389350f2e0ef4539810509ea200c29a80c911d602b408440bd89c2116205ad0df013f46dc0cb86330116372c8db822d002a027c416816710f2053c32583ad07560e5c0b28009002202f448e80e508a2112423a811e813f4efc31983fd1b96050c01c80d3219a))))) (q (q (q (ReplayFast.packedGroup 6 0x18d468c42d5886e18d467942138b5a0fbc10993f71885084e018916527f24f6a015c0d3009200c431a821305aa16bc2d693a7180232ec62a8ca9195a00ac206801f240a121c65986a5196d0b562fb86350c2e300465d82d5179a0b7465483ef22ca30ac19c8c5485bb005431a8cbb08261a0a16ac015002618c42fb85410a7a40ec0c18ca927d649441c886d708a232b40d4840d1745084e06985f7057a00e401885410a7a18441098b251666198c58f84d50cba2cc2109c01501a617dc15e85ad0072150c2a084510ab215744d98b05162a2314217870d0fbe084c2698183144a131c4368b12857b035401c85430a8214f430b87bd02521b5c0d48b15051b114459241298a8614fc29e8b1708a22caa069c0150062012409480d3051a0af42d693490bee1a34992923b092e0b54076800727d61294998925100160fbc2a0853d08a2185450284d509ae21149d4847b0e810b563db8be0857b0fbc8b29400851b034c018804907de4594a0080d3006245941f7828d056330ec19c8c66851b034c018812924764c942d69349051a1edc5f0849d17c90a362d683ef22ca48ec243828d092e4fdc690428da73e1f743e38091051a0a04611428d86720b6c62940d385c218d40698129051a316c1418cde851b04a41708635051a09fc638428d851a04a2069c1290c26034c31a8d2f050631b4914828f17c90a1e20684131a0a0e4c5f240d38c1e1854309804901a6302415e86350c6200542ac80491832004c2a0853d08b205245d1841324722efa0a4c1a90a0614142db8501050d034e06986130c1e18c431a81490c2a02b415882bd8ab24f7a158c5430562114428e852115850ac600a853d05620edc56442b18062150429e852515a62b2c32e84d50d35052600a80130a86150429e814903fa27fc50289f908da06a428185050b6e0a1e2ea835283fb0054228851d13e9052600a85430a7e14f4504845113ed034e24380d30e060edc9ad40d3809200c40948cef029230542448d210142045c24384371a2a18c406941e9898607f20a4c489090e0adc0a48c110ab21a9460783dd03d22ffc04887cb0f8a1db43d7881f05d62fec1888c0b26d6088e31a8c1883d314fc2a0853d048217e43488ba51746184c28081a88293122424784870e0610dc0d986a5029230fa0d9c703187605260f5935a82530b84094401f881a007c097d10d26d504a600a80490062315465b801318024fe46548437196217dc19c8c2b065e328c309811504ae18c415e40b7816e2f141488c70816f0a1c1428be88143123c621404985ca012202cc40d26d501260248031002a030c0f38c2b0672466c62a4049802a012429e803900b2116490882e52945016601c82e508a24e1c00a80310a8614fc2a080c3162e2c5492584d309b22c74589865b163501260188049002a04a41188c5500764eb2024c039190e1bc416e80150a8614fc061805908a24e1c0248b1680b306cc06a80390a8614fc2a0853d16322c9459580e304461b8c8918c290d2a1332024c6e319fd00c60248d4300622fbc31a83ca806301246a186351a7e00c463c8283198100de60b8445013a028409740318062016c0248d43047a00dc02c8d1f0bee305c22280b7013a04be1588458806301246a18031279e31e202cc0491a8640ec67c84372336307a018c0491a8600c431a8d3e8063343c0248d43207633e4206936b0f621c9c3e387a10062016468f84370122307c0a48ca080b334dc0248d43207633e4243853f0a8214f425c88850ab21a94223844917462e944a48d2b0336037424584f1014a00d4443404980920e1463c81e9025e2fba024c38518f2343c02480591a7e10342088cf90b6a2fba02ccd0f00920e1463c85a900b2307c8f28cf9081e48a45f740599a1e01241c28c7900b22fbc207838e80b34d7c1cf404983d22fbc02c935f19f2012421d8c1e80b301640418cc080b30e1463c81e917de00dc02c404983d22fbc1c28c790a86150407f8619014a0b543d0872707f201243cf42d5805e16641f18435090e122c68f8d37023634aa0f4c38518f20ea460f803d07c2166421a8d1f05aa34dc0f4921a87c30ea460f8cf923c20f2e69f828f19810ea61c28c7908760e3e8b28cf8809f150c2a0804f081e0fe21c2c385050233021c2cbef070a307c1c7839f887633e21c9c391030702740c1438fa3f234da1c2cd37070a4c4467c4385886a347c04c83e11a6d0b5604c82d51a6e0e145f7839101fe343c30c80a502da34ac24592f10e5a1e9c23392171a7d0e166608d37007a166404c8cd303d202fc915828f1a7e09d41078c9883d3009c0f480a502da34ac24592f10e5a1e9c1ea83e3081e343a1a9d3a911050d267b2843b1ed90bde1db8898843f0edc37641fb8a964cfa039c07300722b7400a834f076e2a8c1a98147147604ac1d58b4513920d7c03883a9178235a4074838102a22cea039c07306a60ea20bec36923d501ce1a98015069e2d3c17b8b65139228ec039821f16d205f404393ef0e1208743f081fb1676054464a87430e921e1c39d834922de2d6c310871d06322d120fdc3811b6905f6039821d1012202c3a3873b02fa07ec13d42f786a628ec00a89c9069e2d3c03984d916c60bdc3a4873b0d5a03cc55180af076e2b721a9d3bf069f2d9c5a78053147600544e48073069e2d6c067835304f6) (ReplayFast.packedGroup 6 0x44c200fc02d19de007c2438015005a00ac01880a1182a1864636833519b6065c8c9401f805a015c0248015003e00a40178d32803f00b402b801f0062310c03480970fb234149cf80291a66348421a81e91a2901a60168057003e009c018859d00d2005400987a110520f8c207833918da34140c18d2e818b08bc0264057805a33ba00fc02d19de00540168031018a007c24480a117ca34849c582b300ab015c02a811c803f031400a802d005234cc5f2801f188600be21a8d1503ce0bba00fc029005a34cc018802f086a345404c83911a0a007c6978339242e31b2062c02d0091025e207804f221a0c72024c02b182900b601681ed009200b40a28c33018a025a086c33900610316018803d26ed025e024802d028a30cc018853f012e1254675810d0fba1f1c0628c9d012233a490d82df26ed025e024802d0ab200c40148cf70b2e14e43738015018602fc15b8099012e33a464e85eb01221eb4411860a809300b40a2802d024a05840b6809907aa12140248bc1081e30da024ccd30ab200c429f848f02520124206840f17d22f84406810d06721f6c5e287af0b52076c8d88bc880930f54018833918c600f4024416d805a0584092803102da10d45ef8c3b081e104c67e8d190672319c11e8183845e0664026416d82c204944428029189634745f5840f0826342c69d844d0b921e140ec8015005200c429f8b3926a2349c08687dd0f8e0ce40488c750462327a092c1610ab200a401885410a7a060c902816d03fa0f545d18125098610d4693416d8062060c90285590426088c0b68c3e8447123c18e812904461e82109c031030648142ac80290426123c18e941f0f421254111c727009e2f82109cc4b086a30ea0fec559005200c461b8d011a16123c09481b9886a33f20c1c027005e2f020b0c0ff00a61a22016c02b181200b45f9802b005230740178031091e10d4607853f0ab20f5460581291822043490287db0672103c3d78bf7177e076c00a90c317f504a629f853d092a13fc5da402d805600b45fb802b025200c2016c02b00523074018802d182212249cf87db086a1ebc6078161177e013c1ea8c0a82c307ac0ca91cc805b128401641298f320cd46034117813200541e9404981320b7c888402d822e31ca015c02d087601240c18161006204a40dc8c43006205840c191650092116c19c802a8373128c9474129a2ca116c9b780fb00560ce461d40498306058401880491a2a4dbc8b282b08093060c0b0804900621a340dc812922ca129425693e882531504903929f0e5e34940948be0837345943d9872d273e00ac690833926de30fa0c1c161009200c401685970a7e150429e8ce9037233ac1e8863b273e1f8c3ed872d0eda1ebc0fe8459088a33940ed8c8503060f944b88bb9193a4ea42f682a30ad60ba42dc82628307058467481fd006200b40dc8459088a111c224804919de060c29e85070426148c6418ac9015a00544ff421399de150429e82130a4a088c56580ad002a2812111d3a909aa12a426b8c33066e0e1c668421399d64e7c3ed87af19ca076c642872d0c760f442cb85410a7a14e44b08bb3176e4ea430386090ad62c7c16981e50b720c2c3f741fd8ab233ba0dcccef02c233a4024853f0a7a13fc2ac84951769060e0188c5f19de0ce461983350f3233420b0c439005901262438031005a01240c1855908b207f40dc8ceb091a30cc016855908b2034c224844703aa231c0f581608373156406984ff089214c40f281b883fb10ec01641db8a8615045b84183809200b421d8cee81a710e421d8ce88093121c9ae8031005a43ac06993e908b64d7487580fb03060ce40244183887200aa069c031090e4d7487580d3091a508a094d3551a01034e3978c3e809310e461d402d805200b467b803121d645949ca402d805200b468584371a3a0f54699402d8052034c69d802d081e2fac00a86d919c210dc68e81831a6615642428691101a171465e827f252631d2016c029005a00c421b92051a3a349c699853f0a7a0122069c02d006200a429f853d081a10dc9028d1d1a4e34cc024c55909fe2e92015cc6718da03ec6344029842600a40158c3319de18c402484a90c92120440e91908093034c109802b006201246048029186633bc2ac84a90a7a00546548039025219cc58f8c830cc62cca0d9ccf308222f5a015c02b086e18d4024803101a600a45f981db182a15642448c11022e14f460c878d177e104c0d98b0c83b714f460a855909522c7c0d9c039180104962a0853d240a344c5d1402b805600a461d8d15095206ca014c2130056034c024803104460a34014812519d2123c00f8cfd1a2a221422685590a7a1c0c00a939119621e1401c81db0ce50496018804901a600ac109828d0a8214f421b8125090e12346758cef0ab21c0c318801d195214cc01c84c516490496111828d086e04943e48091193a0af46774125851a088c21b81250a7e1cb40868ceb19de07f43e58091193a4eec43485af1b1507f621b8cef03fa0af69dd85af277107f63b6843719de150c29e8c9d002a32a401c8283103e04a462f82eb190a430c5eb80ed03fa26ea146c2231812303c14687c901222ffc2fc8c01057a0ce42d78bf6851b123c017801f181614fc2a0853d0e5a04346088631180200e40948c150a0214cc2e684cf051a100a111c22305aa)) (q (ReplayFast.packedGroup 6 0x334c654828f19e619141789358809f0124034801901fe015c019801f0932191405f804f0aba014c5b787770e0e1b52027c019006603fc02b80bf002614fc2a0853d174611645d284c708f233bc07081d88093007c24c8019009200cc07f8057017e013c02cc3bb087d015e04980951135013e02b8049809e012400f84990c8a19ec36186bf19be006412880b6809f012400f84990c8a176402c867b009e1b0c05b8c5b05122f4a02cc5d900af00dc00c404f84a20062024c01f0932012400f85a50b56006469d80bb023634ba024c01f0b56012400c801f020234ca024c01f003210d402481011a29012600f85b30ade1264322801919a6046c895913518da142c286844905e20cfc2ae804905122f92024c19b09e100de12580b080030064000803f06ae007a018ccd10666317a000c0010057006400f810119dd0006000848b090e116c015810d0fb61ebc018402b87e200ac207803700920a3c61540498032007c2a1853f0a8200ec0a28cc904863fe408a940f01524ea499880e1175d00de00c8037028a007c6978cc90b4a1e4a01bc01f0a7e14f46238c2f188610fc2d286bf0486156444286f5037604945d28215035100ae0158019003e00dc0808c42806f065400c80ff0eee00da015c019178205145f2400180021e8439387d925e200c2000c01f0a7e150401592f108ca118c00081070ac218e41f1840d081e01245e085fb17d1012600c803702c2310a01bc4fd003d00ae3ed87af005600c602c81db0032007c01880370d7e316400a8c27095e175a01bc019188e324c07f93928063013c5e0803717d210340184037803e12bc2d286bf23c645849768bc517a60c9c5e8402b8fb61ebc0ed804f003e015c0158be918b22f22015c0570fb61ebc0ed801901fe00ac64990c3247231c41998cde805700640b08128803302042ac80d3012e00640158c43006e012468280571a5e18d408740498102028400f844500b647f49e391e7036e23c43fa84d3175a1b5c33a4037812e310c06980a1003200ac00f8be5023a31b4024823b1a424bc43ed87af009e10ec68280371a6501265f280971886034c050801919b604bc6978413009209e468283ff191d04be00f8be5023a31b42d9801907b61afc0bb411d812e310c08e833319b5047600f86c3051234bc2d291b1196e09ac64740d381a634bc08e8c6d050632da08ec019023a122c690801f010208ec89040d3803204742458d2101a6007a094c01f03b63164647411d812e310a069c645090e3b9a050c12f0ab2020604080a1003200ac00f853d015a00544f783dd094e27fa040c019010214f4050801f157a0f742538ac88143020400c853d002a047405080d31579047600a80190a7a27bc069c12f023a0a1c31a8d2e814302b4015408181020474040801f0b561bfc1db86170bee04ba040c01f01a61bf43e1801f01a616ac22c80190a4a0494150862101421ef4040814881a7116406985250a4e04a2098c40d1a7504a604b801907b600ac00f853d086e10ec68e8c4b088a13fc68594691736103421f8d3a81a7006400f853f0a7a2e941ee946c812f034c0948097025e007c0158019086e10ec68e86fd03d614e2097c019005610dc68a4129812e006401584370ab2345204bc129023a025c00f41258a8214f40928ba28253156400f8885089212d40ea88c7113d04962a0853d07ba2eca08ec0190056043e21d8d3281a712bc00f40a982be05ca050c6fd094e18bc35f85468033007c1ec801919dd02062fa80808033006467b801f05421bf42d587d281031bf425382f1064900660158605002a034c0408c5f01522f5c00c80a1088e28e2050c01500321214043801f021e0284679410f8b4a152418d40a9850232a2050c01f0bb2129c2ac88850d22112499a81ff03350206015808101a6007c050934717ad028600f80150026028467986330fea136c2bb8c6e814310441ea8ce48103020401585430a7e150429e80a117422e8c5c9845313d602b455d8521036a08a40f740a180d233bc2ac80a1003e129ca32801e814302040348c33003e14fc29e80a10ab22e942938525173619e429e84dd0262299a050c0810a8614fc050822903de06d42288b948143020429f853d174a06d411381ee8103007c04080a117ae064c66891e318be09fc65440a18102007c654828123c6317a040c4b7003d00c69b5802917d100ae00f802b17e600c425b8c08806300ac5f9801f01422efc0188197180e0a148f18bf6806330542ac802b17e6007c0188c190d7e341a018c01f182a020460580a1177e013c3d9872d0ab200ac5f984af0062304405484eb27523fe4602810d8c7e043c23540a9803e1b0c1488c068143007c60a802b17e6065444f4097895e0a7c37f801e8057305401584a7003d00ae0158c1480d30f6400f402b803e00ac29d8c08805700ac2458c110063007c322802d183a10d460780a909fe11f400b84c508e100b62ac86450dfa4e1400e863105e100ae0158c09005a2efc0178c0b0062307431a8c1900af1034024c12f08cd00c621a8c0f003e14fc29e8559110a2ed422485070a0a066c6a0844705e100b60168c0b005f020400f402d8056302429e840f0ab22e6a015c53b003f00ac017802d17e600c49f69165003d00be00f9311005a310c086801f22ca4c44636402da1d6007a014c5430a82) (ReplayFast.packedGroup 6 0xc2015cf4d0b2216e417483bb06be4324798884f272245aa014c079052e08fc1af83bd0cca00a40a187510f36004448f90c901ae1be49ee8e470ab500a635b88ed0cce19b42a740118f3632e448f92e31085003600880b1047e003431086370052184c307858101721bac86681230056037408740b98052004400686210c6e4efc1af838105c21c42015c029002200343108637016200ac16b9211191900ae00880b10baa00ac9df835f0d860642015c00d0c42004405886370052183c11f86130b0214cc375884d03c600ac1e2893c8057003431080110c6e00a430780b1047e184c2c0853302461bac28293bf06be484416b83f48053003400886210c6e02c411f80290aee15942ea93910f6a139436b81228053004400686210c6e02c4014838100de0aec131402980224efc1af80330e21004601583c507ee00ac11986350bc617943488013001a4efc1af80b9002200a40269165027d00a68bc82650d2e003c01440118bc6179400682730022484205cc5e30bca4efc1af80b9027e4334139923281734594062402b8d8a0f1a006c02b002a15f400980f901620a9c31b91d104c6099430e8025106238c400780b90b660034315841881f31b1406940a7809a37fc09f4011a34a1d742be85e504e60f1c10190f9262a004431191d7014e00948f593bf06be0b4c07c879b00be0a2c395413180720cf2097c1f3220104a603b807508d104960508d5f04d63582059c5fd033d00ae9df835f08b208cc89993cd0c6a06c401580b1127a21fc0598261083a0e8421983b7049e070414185090689048e1ce86ea80331e1400c411d834a0a6417c411b842e0deca4340ef8e8a1d2489b873b01dd046612980b081b30d7c6df405191122dd2012c0d9005647442be8015004a2ce40284025876e009206cc6c501b2034a012c0150dda00ac01286c5018318dc30f862300a309940584025802a0094028811b007e49a425580c109be0464363411b802a1d7c376804d0c5200ac31b8051802a1d7c12c80130bc617948f08633101a1ae4026820700a2147c084836323ad03660128633062e47842f2802b0afa0054009880d0d7216dc0878733089e082410183950b120132028c01500261c4c06c80508213098c08481aa8053017412f810f089d009600a802921d604e4012811b03ba07444338715023a0134918806509960eca08ec02b0d8a18da08dc029002a1802012c0130d26046c0128b38805300a401584df09aa138c34892310c6e478410d402980560054934811d00224e5c01491fd0022046c2998015002600240d7857d077618dc3c285e50d8a4d442db804d02460c843ab411d823a49a400a801323fa046c2998029024a178c2f2917b0d8a4d3c3c2804d10e2062c3ab4125823a47f40158636823b005410f8b3882371c4c34a883482331c5c18b8458821f14cc2db8470821b0eec13841079c3638cc19c8e9281ff0ce478a40f98c9608aa075d121060103a619982a881c30db43ea805e8093012408f40d3a242116205dc6bf016f16940fa84bf0ced02a607592f881430a0413a8ea0812f1594132409386b6174c133801101f1024600a80130a6d0206174814b0a9d000600092ac80d300049a04063800203a202dc001102901560008730809f00044094049854a154a01bc143069a03f2019d235029a0a9a018c6cb04d900be8448f69065e412a015c015002600ac01786670de60612017c2e5005616ac155402d823221940e7402b805e0b9400a802d0c6218d437694030ebe00ac35e88311022210c058402f85ca005431a86ed005e1164071883104c202c2017c2e5002a00b4376845103620392016c01505ca18c431a8c5101621bb4061826507764e42015c1e30762013200fd18122c21b4200cc1d702b500060158001003e172463740018002006400f81011a0900ae0008019003e00bc015933719c900ae000802f003200ac61b81451a0900ae000802f1a1200b40158d011a0a0004017801f0932191401886c300324e1408d81b91a1500c60248001005e318c00c8cd51a0a05141998c36805f00bc6978031051200b2018c02f009231b2016c02d0066006407f9238805b000400c802d17a600a466a402d809200b40188bc4806700045ed802f17c900c600c801f06660c9c5e090c117a100b60008019003e00b40188c37095e4e340ca80550d5d00c60248001005a0ccc631402d80520062015c48b263a20a2014c0ff00a6016c5b7402580c6004401d81d103ba0092000c01f0052000424c802d0056103c0188be50032007c01980ff00ae016405f402b80d200aa018c01f02020062016c02900d2006404880ff00ae00dc0278cd705c600b46548c5f04d600c4642402d803e000424c8029006e013c016840d1a5d013e034804e806f01a40158019005200dc20680ba806f0004014803701020246048840d081e2fa2048c0690365020600f84992749013e0988cf6806f0064000801f093203fc2f88059006d00c600c80ff272648e4861803118650006014806900020064675840f009d00a600c8029000201246348cb30502013e5f081611a41012600c91b3003d00a60348049009e2f5c01487b10f8e007c24c86450a8214f4654828f19e6169421f808119d202446778c9d0ab2221437a82411746159c34540818032218400f849900d201240278bd70032))) (q (q (ReplayFast.packedGroup 6 0x172c030826706b21b6c87a835f00de01640148417065a0a046e240598b961b6c02c814680df172c041824500c2099c1ac90f500de017a041c2450b960184133835921ea0254041805e812b018491e820d010316948d885a50101020e03785cb0db60abc8f9806104ce0d6487a84af039a0a0424f4081855a19a403dc081061501e600084af039901be2e586db23e60184133835921ea051c1dd8863000210fc0e6404b901a0c6a011c04b00460f1c100912100a6169c2f38d350b8e35c2025c023078e080c89084590c6618d42d390db0016001c2be804b089e015e35c810e80471b1402b81270b4e1b142f385c5002a46c431a90db000e45948f0802305ce0b3c3cb40238b4e1b142f385c521b6002412b80150b9246c431a8023000e45949a483eb23c200049718e4700a6156c6be8dc11aca35346e18d931b7236cc6d2859b01cd015e1ec85a721b6002c02b81572362169c8b2934927ee09ba02bc6350b4e0f9c3138690807f20342f3402d802a00b401f8057092500b6016912126220054016803f06ae478402a90eb24d2125c03780790e26078c03d85152332101203dc03f0132124a03cc513181a5022037c05523c200fc1ab802d21d6500c8f2856f22561ad499a869108b2113c106886f1ae101761cc8322805b00548f2856d007e4784016805d269602c2016c06f280600fc8f080bf012a4a0c99a845107ae157401680b080df500c8f0852c80bb078417b405587b2459402a806f00ba1294397923b21d601ea02ec0790b5a436c00283d922ca43ac81d800b0096017404192312281020e04184c90be6185c20086210ae6192c3b240838df220d447884c90c42235203dd0bb1f220ce4788404b8096481a03cc06f00aa45941ec8f97217e42dc39784ad01fd01be2618497074901561ec916500de49a439783e70ada0fa40028409098601e4947868d00aa10e443d40799d261a3421c90ac80df012c302805d089618da02ec6c108b101568b281068097169c2e490e50bce001426a934e80930cd436e403384320bea018c705023e1b5c1f2402b8706031c03d830c805300c477e802b1de600cc0148e1480673be40158ef308723bd407d81711ded00ae0158efd006318d477d8557006635a2015c031005635a477d8033851e3b52018c02b1ad23b541408ea90b5210ec70a83db004a05da015c43b1c2a058477c4029a6223be2010c663014900060008033075a014c1af800d01aa00e41d78021070e029c0df9315096619bc3cd80e080430ebc019805306be035401086370aea167a010c02100a6003406a8029078e0804493838a8053003406a83af07fa00cc1d68053002a1dd4037835f0072156c39590cf0f36437c9cd8048804300cc1d6805306be005400680d50072448422883870eea0ebc2ba8637024e030c2ad933f0e56437c65c842f0d31000601c87bd0002041406a91eb001a014c1c383bb0aea18dc2ec817d002a00e401081b108a200ac2ad8131293e00541dd8039005226fc4d589b30e3e044c1e4830e80530eec01c8313043a2b6c57394810e3e2b7c1e484d3069d008606a91eb001a014c1c383bb0aea18dc2ec817d002a00e40108a2f130200ac5188a2d194a1b34110817b0062000c514917b11464ea4299812f08da4564025402181aa47ac0068053070e0eec2ba8637024e00cc1af817d002a089c01c8021137a2c045988b35062601c4966888d199a2b945908b27011e228c299812f056a0d3418585850e55008606a91eb001a014c1c383bb0aea18dc2ec817d002a00e401089bf13761974274402181aa47ac0068053070e0eec2ba8637024e1764189807109de00cc8f58053070e0d7c0be82270776035401c88a302d614cc36482b500421c8c2748ca727e24be432e8331100a07dc4298b02804347ac02983bb01aa00e45998ae30e3e3294097830b07920d3406d8b1f00421caa000c0150386030c00a800d0072014c0008029145e26045108a2d034a0bca018c03906ce0fc409e8a2280530054000805302660d7c0e1800d01aa00e42ad80290c6e020c1298031015a19cc11b89bd10421c8c32f837d0bbe4a2487e8e0307e226d443589b68063356414192351a8d00a601c80530ab6003401480ad0a560034029835f1aa205341c38d4704d635241a691b10b4a51da014c00d007226f435589ba8003014c0068039036211440158001005226f2015c0392941000610b912101aa13ec1b481b10466014c01c8029135626bc4d980d1034a00042ad8e530261000601c89ab0786085c1b4835f038603544da8147025a0004059812502a648f42c49179081648cc4db805d01924ea2014c21722420da40d881c301aa00e4189807115b62b5c06783bf034a007c0a8815315aa2b7c35083bd0b2a14cc34085bd09a61bec2159283240e047a00fc0552831004600893bf06be08e436293bf06be029a008d3bf06be003414b801f23d60f1c2cf82030d7e004407e401f852e4efc00683c5003e0eb40158031041200440144031878a00ac00f83ad052e0814361800d277e0d7c21881430dd20cbc9cd8f4a8057059c47282c6803f0f1414b800d00f2007c014c6c30285007e36183c5001a4efc01481d310ca099c163871503d60d7c14b820500f210c449e81e7223a21cc86687510dd204a4197863d1e920f3401581df0a8a13540d393e7003e) (ReplayFast.packedGroup 6 0x23493c81fa80bb021400082d9078a0eac02280bb00a6021c1db80cb001a0e1c0fa933f00ba09f439590f502ca0a04050812b08de03b44c4408580020edc0058053078a0214065804505ce021c04480bb0c66053c395827505022ce491e83a702490226005928301622ce404b40858002002c1738045076e021431b86210111021600583c501760212044cb39101d0216106804500020eac1738053010e0edc8f08633272e509c40084610e56212421a865111de11241408472808b00040298087076e004c1d581b1025a011400591d107720f1413b80a7070e0b6404280e32656046c27780890171021631180a7194a43e43fe80cb23620fcc1aa8085008e06f48ac4045800204b40d88053010e0edc1e383b90406475c16c82db23a2008c006852f0f0601140768528825b04b41e382d31ee104b600591d10223029c0fa92930b520b4c08840a78016029a094c0ad0389049e9c489e909a627aa091c3b90f0504861dc8a6a80c704ac031402f885610b42b7873c803700bc00d4027804e0f8a08ec34709dd041e1ec81068217155c026407f9f0e3e5c21c8e34805f042c01788cb07aa18d4739402f805e10ec31a810b20ee0f5403f402fa026375c31a804d005e172c004810b20ee18cc2ac8885023a14142ff853503ca178208ec03f0b520a041a4410b8ce24064000863505c240647b482832109041e8b2923b020e0fbc00584a51ed23acc19b8f98820f0fbc005923b094a041c84483330149041e19c83350051040e07e834b0091034607e867f0091032e002882481931f3c2594093802a004c2c18548801300240118015006229e40264031877200aa004c01507760ee406183b90056172c63780230c6618d40048093072e00c2049c00100d246c42d4863309660d6c38e829d01f900261dc802b000201a48d885a90b960022018c0930df600c2034c633002a004c112401f834a0efc1be80710e3e08643438153246e33d43b08d0d003e1d0c2ef85db0bba195c06580cf0f2201a41fd85ef24ed002e064800b0c6a0b8400a8053010e041a005c559001503260648593016103260058001036208cc00a840b0be618c446a9391116a09941ba85590dda034476c401180220952005c10b00a60d7c0818631246a18d408d800b070e23540e4811d0aa60322005c1030015047642e94850ec5046e35e84f2821f120c46a410380a6040a085c6350161040e17080150d22184c30786350162097404384590c2a004c1db8103020e14d40a484ec820f0fd438c410381620e0400690cd0dd6048c282871880431b9c01040ff84a60b3203ac6cb00ee01d44c540ef80e202d409580ee81f3005400986bb0319039e95e92f881c30edc00040dd8e9a046a06dc721013e4ba202dc83300b5035e43e83e4816f05740a1402b8d8a02dc36c814d0056036c00080d71b79036e000879900bf035c3d5402b8d8a4cfc06d805f059203740a680150c6a0004362933f01b6017c873839701c20b2c3cc802a81c304dc0a140dd85fe0f143fe405f800218d43198015029a391c184812104a6017c25940db8c6a053400a80db1c8e418416040db800218d401186c5267e180c665806a81af0054029855a81ab00540c740d1879e082a064c3050b3d031e1e7884c817f188c40c404390f20d6c1ae4041842e04ac03c403b85a2322c0fc81cb100d00d63cd800508fd002e1c08010800b002c021803b000a01041db80052556002c021803b000e12a401a84510fcd00d62548487001600d4021803b000e116431a843d1db2305c28b902680831e64213400998de0122002c03b008202fc1738035001200142cf813f0f524c5489080b3078e07d411680c6818b24241b040bf8c6a00d4020859e80930734024832b1ea102e61068924814f1b148e8400b817e02e41bf838100020104021803b0012001c1db814700160b9c1d580a70c664cfc49a81b1018a168424d40c58756029c04783c506aa0bfc29987fd08821444284811e814f18dc8e88aec801702fc00080430c6a0edc020803b000e4e6c005845124a20312005c0bf00020edc9cd800b0c1e02e4309869f008618d41bf81470702010401d800708b213bc24d8401014e03163598283068902fe02080350e22448405c8001008200d4021803b001200141e38201045a031405981f5017e031e11588cc818b1c5c38a862f06ca117404b40bf8b4605da05cc041006a010c01d8005017202fc026931504c2117431b40bf8172000401a8043000a0f1c02682db0406210a05cc053001a0e1a059ce310f9e0e6c14e40a7888e043a04ac6230c3e188411a8a3881071dcc3c8811c808b020c0228d5105b201146a8804d0b96005459c8ddf04ca48444424083800236d2022c635020500e601c9019058600e415b8703057e16bc30b85f7008a0c7a040c701084d01e63678491237d01be2ef8ae080c30d440a1405f806e1e5202cc99300ee27ca010c679004100be030923d041a025487a80590b9600bc030826706b248f4106808100bd01662e586db005e01bc030826706b2058c91e90f5041a47cc03c94271c56188c185825b05b6010c1a4402f8b96018413383590db643d404191f300b24a2c01740838b9601841338359247a43d4053808300bd029e030923d041a0252041c623010502560a682d323ad020e2e5823f021616fa037c083048a)) (q (ReplayFast.packedGroup 6 0x4c32068c0151671033e00a9396819b00544e140cb802a2792062c01513bd030e00a8986817300544cb40af802a2702056c01513a502ae00a89ce815300544fe40a7802a264a052c01513e5028600a89a0813f0054501409b802a272a04bc0151305023600a89d0810f00544c74085802a2632041c0151321020600a89d880fb00545074075802a266a037c01512fd01a600a89a680cf00544d2405d802a268a028c015133d011600a89a8808700545064031802a281a009c3b90026007c01880bb054e47440208637008637fc04040439c8e0ebc3bf4013803e00c405d82a700a6005400980870ab60eec31b861f0c3a146c0a387bf1ac900c600f80310c6e188494188850e0900c602980150026007c1dc814d000200c489080450e0a17a4369858309de010c92080d0808b00040a690a701f9010600a810c8077007c0334035806a44841c081b1006600041dc83b707560da401d80cf043a0c4c19d804102ea2aa455285df0e3e0f2403e4041955602b40958d1b24ce03c201dc36902de005401d89d31352283c089812b140e134c9ce814716c2029201dc16f002a00e44cb89a70226177c32e871f1346513c2698134807304ac01c806f13c500e67f687550e8e05fa01ad12107020da400a81b108a200cc01a89fb16be0c4c963827b0e721d9c01c8b1b076e05d4563403996be27ec1898369048e0a5407f8292806b44841b4816f002a021c22880350bbe00ec00080391b7d00ee1dc83b713fa267c32e9454806b44841b481b108a200d400083b7062605d4550403582de005404384510bbe00e406c4033802a003c01a845100a606c48908369070200cc4f38b9714c6017410e807101ee1ce43a3923705722e4c2698b90806700d48908381002a014c01d898914d2010402283b9076e0eac535816514ae197438f80ad0065011622881b1002a262402e8a37001e007c2ad8247008a29ac3048068808b00544c4800f0776059410c80450e6e020c1d78a56808306c451b8015131244841b4808708a2003c01c8041144602bc12380f30e721d9c08c8292808300544c4800f076e02c450b86e104a61dec907403b806a44841c081b1002a014c0438451001e00ec020803900a20edc1d580a1133a276c3bd87591fd9014600789b1048e35f418a80b0808344841c089f1001e007c020855b048e01441dd89f3012e01a632e8f4f253a411a028d12104660e044f880410ab606c4007801f0026030c11b81650256384c3be8cb90f3646740a389f301ca391c2b4818680830ee41db83ab13e6059402089da8077087401a845103620174890838106d200540298087001e01c407b87390e6e1d1c3b980390162094c9078b57057248dc3ce4039803e008c99f8dc11b6e10ec21a8d4d226a36ea01ac053006a0da48f58039006a00ec1bb8a228077014400a803b157a26740b2872105e900ee01a801500760ddc4c4403b80a200540438035001e02ac01d8a67010a01c40128d4c80a300d40288a6b06d2007c2978069074501461bb8034807300d402983b707720eac01c805106ee29aa028c37714ce155450b403986ee295a01ac035076e00d400a91eb0056023201ac05300a20e040078015010e01d401c83b91c6236d401a83ab02ca00a4095865314d500e6028800f002a00e44d8809b020900e61c08025003e00e4718901d261e068c126409b80a20e04012800f002a026c09d855a813701441c08015010e003c6da4075810e003c4f791cf14cd014600a805113de2e9c0298a6700e2026c39c874728e60502028c051157e014c00a899d0442003c0b2809f142d0146029805100ea029c00780db0241029e029805100ea01c405387390e8e02d2053c00f0d59027e9f8880b0e76039a03ac0150245014600a8053003e029c028898913e24fc440488070e8e1e0489b817f0f06091c09581f102f20d0403a89ed0caa0f7a028c053014e02ac007805100e229a43918b7510161cec04f80f480a302ac007805101de29a2053c00f002a26c45118b0f0ab61c8c05440a1801e007c8e880b12092271204dc00f0d5a2af2022c00f008a01c45314097936218244f9408d803e14b2045c01f2669006600c8ffc81130dc41b9408594ce0df45d3404b803e44840334049803e18da022c0ad2529007e029804b003e0054009860d0c221144310810e803f012c0058621008a007c1a1844e803f155c31a800b0c4a17dc005801f0c2d010e07e8049022a010a02ec0cd019e2d32025c00b01a50116005804500ca015408540458aae1884022800b0b46012c17e85f504220314866805c808b002c022923300bb041c02640458c42002c06f92bf08024334320801f8b5e167a007c015008a007c00083b9001e0172022c00d008a27c41898b5680bb0114045401f808a00041db8a9f06262672007c71f001e197400083b900ba0eac1b48053003e26244ed821702560e24093401f8e3e00041dc805d0756011402983130432240451b8b43003e0e243ce407d89a601ca02ec00d008a00041db80530f060c4c5ab8a3716aa2a7c5788b58801f003c022800100a6021c89083ab22ca01349198c8d001a0472007c0450002014c043800f22420eac0df800d027e13bc27c9178801f0114000800b010a017431b92830c3a02c404b800f00f90176042800b008a00041d583c505b20174106809b04fa) (q (ReplayFast.packedGroup 6 0x4594000805e800f00ac0034009800a007c8b2800b007615641654005803e000c0008005001601aa001c0050016007c004916500d604b40014009800a002c00f800f00120034035400980120044002800b003e15643264011801e00ea004c00f0032022c004400f8046007c00580050e6a01aa003c005000e002c00f8e730046022c00c80390013000c1eb800500aa00c2003c557000a002c00f8007009a047c44280150dd5001e875805522ca155c002800b003e001c03f8885094a1144310844f041a21bc0ac871b09e2002400e400787b243ac07440058aae00140098041002211140038033001e004c011800500a60dac01240078026004401185cb000a155c310800b002e45e48d280070bca006c0298456802f001400a400780ae05da002c0110042002c00f80230d8a00140a6929323e204442e280070006121421340058046155c00b800b008e00140154017802e002c00886c503ea4cfc2248451003e00ac17380a307ca038c01e8027078a1782013c01f001600ac17380170e261b1400880d70c5a095200bc00b0d8a0044224844508a2188400f80c70a6600ac17380a307ca1e5c285808f0ffa13440ce84ee8023034c00880138092025405840118c66007c879802700160b9c000801101760eb40118427071a07ac0304011802e014c00f90f3004e002c1738029012a28e404e8cb90162004400980010176050c1de83c5073100a6009801f00160b9c02483bd01f2196412a401780a6007c879802700160b9c000842b251a10b48fa80171972004c1e08037016d009e0148095009200a404a802721e6083c259903506aa0f3a014c02f053600a40038249147210bc2bb86df007e0122014d1f10161009e87991650aae013404a80490b5247cc2e584b30ffe11640d080c909810096005801f23dd002e2ab800b004a014c014802d009a009c2e591b1243e16a40814029805a013401385cb0006000401482d9017d00a601a8002804f009c006c00d0005009e016804d004e1144024806504d23ff4019402789de00b402680eb090e12ec01385cf0091009e00f8ffd006602240149013203a406c80a85990ea6009a01ed2ff0a1a200a01cd01d1cb210e480b403791ce289a014c0291bae00dc0838de2806f00a46eb8037005a354201bc0291bae00e46ef80291bae00f43db80371bb900f6014853b1bad00e6a1b8dde806f03ec21c8dda805300a400f8de28053377c2c78029022e10d46ed402987b600dc1ed8029007a10d46ed809901c900a601b80291bbe360408083391bc900de302867c802b448401c80430d22014c1e3835f04060eac0268015006a13e42774035a2421a4401c80490086014c1af804d0b960f1c10183ab002a487c212801f006a0c2c27782d9068e0ffc39a8036802b01242e586970f9e38c42f280bd0c9e01ec00a40438046012a01cc04b0072014c1af80418046013201cd12108b2188400983c700a6080401c835b0a66249c0c04039a20e38c42774035806a4484029845909de18840594035a2421a8488381150d220d72004c035003e00240aa8302806b199c33680910126007c06d4021803e12f200cc01f250500562e580e6801b007c8e8400380020edc009800306260034000801515562aa402983ab14262a740388c57153600640e38aa68033014c01a8a12802b000c189800d000200545bb80530756290c5a4837700c606940a98b6b016a514c3a28b73226e134c1da8072802b000c10c83130002014c1d58015148a2d2c09581a5016a1d1489b8128802b00041d5865d06f2006441c80150d61006602983130eb21d2c05a870f1469000e00680010082000c046837900260eac01c80ac802b177c0074003801a000c00a801300310056001801500a6004c0534015801a000c00a8041001e0b143a3880900421884228804527e2010a022c01f001218da010c00f00ee00d422c4015802601f2001c041001a000400180530756020c1bb800f00ee0052001c04100020de432e871f00060084095821727120eac03c80c4804319741bc80010e3e014c1d580c3010a1a1ca3386cf07861e4402782ed24ed000e1bc8041001a0114029910f010e134c001814701be0082022c04102561c7c32e8379001e177c03b944e80830034000806900a6004c1d5806f008a01040e38066808302e40098045001a01a403a86cf0e3e014c03783c308a2014430d804100ba003c26985df00ee0f2405040418e3e1a1c02d81ac807319740668c570d9e06940578039012e0dfc890882f015500e638f865d15e204ac10b818901564e2403984d3013500c64ae84588033029400c807d0072014c05387f708a202a4018809f0f820f7402c945c80630294a3884d30061006601c883b0102006403e80430652177c05240398f1e020403e8053014e054492d803901ba011201cc3ad0632032a00cc36f00f9002e00580e10071002e012806d008200b401c800b00a60d7c00c861f0c6d01b60198254808300e41db802a8073010406080390d8a014c03682548083030401c85c101b2033c06886c526a245ec0fa934f060e1144020853909ae0e1c9018406807300e4060c00b01a2030201cc0d50b820b7c06c80d1126248f41374015802a00e202cc01500b1015e3de805681cf1ef408440e5802a124a071c7bd02d1037e00a813481b71ef42c540d9802a) (ReplayFast.packedGroup 0 0x2ab80050006001c1ec800921d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33111 : (runProg 6 (evenMask 217) (s33111,get4 s33111 0) p33111).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6351 := (m.poolC false [23, 24] [46] 0 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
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
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h20 h26 h38 h46 h84 h88 h90 h94 h96 h100 h102 h104 h108 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u120 (R u96 Z3299 96) 120) 127)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s33111 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3741,Z7459,(R u1 Z5 1)⟩,⟨(R u79 Z743 79),Z4887,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1808,(R Z6047 u88 88),Z1808,Z1808⟩,⟨(R u113 Z2744 113),Z6873,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z189 u100 100),Z4044,Z7658,(R Z189 u100 100)⟩,⟨(R u20 Z982 20),Z5047,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2133,Z6244,Z2133,Z2133⟩,⟨Z3018,Z6999,Z3018,Z3018⟩⟩,⟨⟨(R u104 Z394 104),(R Z4329 u100 100),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1168,Z5361,Z1168,Z1168⟩,⟨Z2327,Z6579,Z2327,Z2327⟩,⟨(R u94 Z3222 94),(R Z7133 u46 46),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z593,Z4735,Z593,Z593⟩,⟨(R u96 Z1427 96),(R Z5615 u100 100),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u113 Z2535 113),Z6752,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3566,Z7263,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3799,(R Z7522 u88 88),(R u65 Z34 65)⟩,⟨(R u15 Z767 15),Z4940,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1875 38),Z6100,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u127 (R u120 Z2840 120) 127),Z6900,(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4095,Z7767,(R u65 Z238 65)⟩,⟨Z1038,Z5094,Z1038,Z1038⟩,⟨Z2169,Z6347,Z2169,Z2169⟩,⟨(R u127 Z3063 127),Z7037,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4440,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1285 u90 90),Z5401,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2378,(R Z6659 u46 46),Z2378,Z2378⟩,⟨(R u63 Z3267 63),Z7175,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z612,Z4761,Z612,Z612⟩,⟨(R u94 Z1483 94),(R Z5774 u100 100),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2551 49),Z6777,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3632,(R Z7308 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3874,(R (R Z7563 u46 46) u88 88),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4962,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2001 u40 40),Z6148,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2940 113),Z6920,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z296 u102 102),Z4164,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1083,(R Z5156 u100 100),Z1083,Z1083⟩,⟨(R Z2214 u44 44),(R Z6399 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3112,Z7062,Z3112,Z3112⟩⟩,⟨⟨Z503,(R Z4561 u100 100),Z503,Z503⟩,⟨(R (R u26 Z1314 26) u30 30),Z5442,(R (R u26 Z1314 26) u30 30),(R (R u26 Z1314 26) u30 30)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6708,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3420,Z7201,Z3420,Z3420⟩⟩,⟨⟨Z669,Z4800,Z669,Z669⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5959,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2608 49),(R Z6804 u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3660,Z7353,Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3978,Z7604,(R u65 Z128 65)⟩,⟨(R Z964 u84 84),Z5001,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2099,Z6196,Z2099,Z2099⟩,⟨(R u26 Z2981 26),(R Z6956 u88 88),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u79 Z344 79),Z4286,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u94 Z1120 94),Z5322,(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨(R u108 Z2281 108),Z6487,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u127 Z3165 127),(R Z7093 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4657,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1389 u95 95),Z5487,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u49 Z2511 49),Z6732,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3464,Z7225,Z3464,Z3464⟩⟩,⟨⟨(R u94 Z711 94),Z4845,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u38 Z1730 38),Z6007,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R Z2668 u56 56),Z6826,(R Z2668 u56 56),(R Z2668 u56 56)⟩,⟨Z3704,(R Z7402 u88 88),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,(R Z7491 u88 88),(R u65 Z21 65)⟩,⟨(R u79 Z748 79),Z4894,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1815 u100 100),Z6063,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u38 Z2773 38),Z6881,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z4058,(R Z7684 u46 46),(R (R Z193 u84 84) u100 100)⟩,⟨(R u20 Z986 20),Z5076,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2144,Z6260,Z2144,Z2144⟩,⟨(R u63 Z3025 63),Z7007,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4344,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z5376 u100 100),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2331,Z6591,Z2331,Z2331⟩,⟨(R u63 Z3233 63),Z7144,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4741 u100 100),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1447,(R Z5665 u100 100),Z1447,Z1447⟩,⟨(R u113 Z2539 113),(R Z6760 u46 46),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3574,Z7269,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R Z7528 u88 88),(R u1 Z40 1)⟩,⟨(R u79 Z788 79),Z4946,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1912,Z6108,Z1912,Z1912⟩,⟨(R u127 Z2849 127),Z6904,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u38 Z256 38),Z4104,(R Z7804 u46 46),(R u38 Z256 38)⟩,⟨Z1052,Z5100,Z1052,Z1052⟩,⟨(R u108 Z2175 108),(R Z6363 u88 88),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3093,Z7041,Z3093,Z3093⟩⟩,⟨⟨(R u26 Z465 26),Z4456,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u26 Z1291 26),Z5407,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2386,Z6668,Z2386,Z2386⟩,⟨Z3320,(R Z7184 u46 46),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z633 15),Z4767,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z1499 u95 95),(R Z5785 u100 100),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2571 113),Z6784,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3639,(R (R Z7316 u46 46) u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z88,Z3878,Z7568,Z88⟩,⟨Z909,(R Z4981 u100 100),Z909,Z909⟩,⟨(R u104 Z2007 104),Z6160,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2952 113),Z6933,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z300,Z4184,Z300,Z300⟩,⟨Z1092,Z5174,Z1092,Z1092⟩,⟨(R u108 Z2223 108),(R Z6435 u46 46),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3124,Z7069,Z3124,Z3124⟩⟩,⟨⟨(R Z509 u90 90),(R Z4574 u100 100),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1364,Z5452,Z1364,Z1364⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6715,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3436,(R Z7206 u88 88),Z3436,Z3436⟩⟩,⟨⟨(R (R Z694 u30 30) u46 46),Z4806,(R (R Z694 u30 30) u46 46),(R (R Z694 u30 30) u46 46)⟩,⟨Z1659,Z5967,Z1659,Z1659⟩,⟨(R u113 Z2623 113),Z6809,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3666,Z7359,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z141,Z3992,(R Z7619 u46 46),Z141⟩,⟨Z969,(R Z5019 u100 100),Z969,Z969⟩,⟨Z2108,Z6211,Z2108,Z2108⟩,⟨Z2994,Z6968,Z2994,Z2994⟩⟩,⟨⟨Z356,Z4296,Z356,Z356⟩,⟨Z1129,Z5340,Z1129,Z1129⟩,⟨(R u108 (R Z2290 u100 100) 108),Z6539,(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨(R Z3198 u46 46),Z7098,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u79 Z556 79),Z4676,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1394,Z5493,Z1394,Z1394⟩,⟨(R u49 Z2517 49),Z6736,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3517,(R Z7234 u46 46),Z3517,Z3517⟩⟩,⟨⟨Z715,(R Z4861 u100 100),Z715,Z715⟩,⟨(R (R Z1760 u100 100) u102 102),Z6019,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2700,Z6842,Z2700,Z2700⟩,⟨Z3713,(R Z7410 u88 88),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3764,(R Z7500 u88 88),(R u65 Z25 65)⟩,⟨(R u79 Z755 79),Z4905,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1828,Z6079,Z1828,Z1828⟩,⟨(R u120 Z2790 120),Z6886,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R u1 Z213 1),Z4070,(R Z7744 u46 46),(R u1 Z213 1)⟩,⟨(R u20 Z990 20),Z5082,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z6280 u46 46),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u127 Z3045 127),(R Z7023 u46 46),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4354,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1185,(R Z5381 u100 100),Z1185,Z1185⟩,⟨Z2341,Z6600,Z2341,Z2341⟩,⟨(R u63 Z3247 63),Z7161,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u108 Z604 108),Z4749,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1470 u30 30),(R Z5761 u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2543 49),Z6764,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3589,Z7281,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3859,(R Z7536 u88 88),(R u1 Z45 1)⟩,⟨(R u96 (R u79 Z792 79) 96),Z4951,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R Z1922 u102 102),Z6120,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u120 (R u104 Z2888 104) 120),Z6909,(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩⟩,⟨⟨(R u38 Z267 38),Z4126,(R Z7813 u46 46),(R u38 Z267 38)⟩,⟨Z1072,Z5122,Z1072,Z1072⟩,⟨Z2179,(R Z6371 u88 88),Z2179,Z2179⟩,⟨(R Z3097 u44 44),Z7047,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u26 Z475 26),Z4484,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1298 26),Z5413,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R Z2396 u102 102),(R Z6692 u46 46),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3327,(R Z7188 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z646 79),(R Z4789 u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u94 Z1534 94),Z5828,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u113 Z2575 113),Z6792,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3645,Z7322,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3882,Z7577,(R u1 Z103 1)⟩,⟨(R Z915 u90 90),Z4987,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z6172,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u113 Z2958 113),Z6943,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4264,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1102 u30 30),Z5188,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2241,Z6455,Z2241,Z2241⟩,⟨(R u63 Z3140 63),Z7081,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4624,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1371,(R Z5467 u100 100),Z1371,Z1371⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),Z6719,(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,⟨Z3451,(R Z7214 u88 88),Z3451,Z3451⟩⟩,⟨⟨Z702,Z4811,Z702,Z702⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5979,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2634 113),Z6815,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3683,Z7376,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4004,Z7631,(R u20 Z158 20)⟩,⟨(R u20 Z974 20),Z5035,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2113,Z6223,Z2113,Z2113⟩,⟨Z3005,Z6973,Z3005,Z3005⟩⟩,⟨⟨(R Z375 u40 40),Z4306,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1141,Z5346,Z1141,Z1141⟩,⟨(R u108 (R Z2294 u100 100) 108),(R Z6556 u46 46),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨(R (R Z3203 u30 30) u46 46),Z7105,(R (R Z3203 u30 30) u46 46),(R (R Z3203 u30 30) u46 46)⟩⟩,⟨⟨Z567,Z4693,Z567,Z567⟩,⟨(R u20 Z1402 20),Z5502,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u113 Z2527 113),(R Z6744 u46 46),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3531,Z7248,Z3531,Z3531⟩⟩,⟨⟨(R u15 Z726 15),(R Z4866 u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1765,Z6028,Z1765,Z1765⟩,⟨(R u49 Z2719 49),Z6847,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3719,(R Z7419 u46 46),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3773,(R (R Z7508 u46 46) u88 88),(R u65 Z29 65)⟩,⟨(R u15 Z760 15),Z4914,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1844 u40 40) u44 44),Z6091,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2806,Z6893,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z227 65),(R Z4084 u100 100),(R Z7763 u46 46),(R u65 Z227 65)⟩,⟨Z1025,Z5087,Z1025,Z1025⟩,⟨(R u108 Z2165 108),Z6291,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3056 127),(R Z7033 u46 46),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4366,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1236 26),Z5393,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2345,Z6619,Z2345,Z2345⟩,⟨(R u127 Z3258 127),Z7171,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z608,Z4755,Z608,Z608⟩,⟨(R u94 Z1479 94),(R Z5769 u100 100),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2547 49),Z6769,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3595,(R Z7289 u46 46),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3863,(R Z7545 u88 88),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4958,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1934 38),Z6136,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2912,Z6915,Z2912,Z2912⟩⟩,⟨⟨Z285,Z4140,(R Z7839 u46 46),Z285⟩,⟨Z1077,(R Z5150 u100 100),Z1077,Z1077⟩,⟨Z2187,(R (R Z6388 u46 46) u88 88),Z2187,Z2187⟩,⟨(R u108 Z3105 108),Z7052,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z486,Z4500,Z486,Z486⟩,⟨(R u26 Z1308 26),(R Z5433 u100 100),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R Z2400 u102 102),(R Z6700 u46 46),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3394,Z7193,Z3394,Z3394⟩⟩,⟨⟨(R u79 Z657 79),Z4794,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u96 (R u94 Z1541 94) 96),Z5853,(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨Z2594,(R Z6797 u88 88),Z2594,Z2594⟩,⟨Z3652,Z7331,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3934 u100 100),(R Z7593 u46 46),(R u65 Z117 65)⟩,⟨(R u20 Z926 20),Z4994,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),Z6184,(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R u26 Z2969 26),(R Z6947 u88 88),(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4274 u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u94 Z1110 94),(R Z5317 u100 100),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u108 Z2274 108),Z6472,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3154 127),(R Z7087 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4644,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1381,(R Z5472 u100 100),Z1381,Z1381⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6728,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3456,Z7219,Z3456,Z3456⟩⟩,⟨⟨Z706,Z4837,Z706,Z706⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5992,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2647,Z6820,Z2647,Z2647⟩,⟨Z3697,Z7395,Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z163,Z4024,(R Z7648 u46 46),Z163⟩,⟨(R u20 Z978 20),Z5040,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2122,Z6231,Z2122,Z2122⟩,⟨(R Z3014 u90 90),Z6980,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R Z379 u40 40),Z4318,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1153,Z5351,Z1153,Z1153⟩,⟨(R Z2318 u46 46),Z6567,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u94 Z3212 94),(R Z7114 u46 46),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R Z588 u44 44),Z4716,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u26 (R u20 Z1409 20) 26),Z5592,(R u26 (R u20 Z1409 20) 26),(R u26 (R u20 Z1409 20) 26)⟩,⟨(R u113 Z2531 113),Z6748,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3540,Z7255,Z3540,Z3540⟩⟩,⟨⟨(R u15 Z732 15),Z4879,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1787,Z6036,Z1787,Z1787⟩,⟨(R u113 Z2733 113),Z6860,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3733,Z7445,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R Z7485 u46 46),(R u1 Z18 1)⟩,⟨(R u79 Z744 79),Z4888,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1812 u100 100),(R Z6048 u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2745 113),(R Z6878 u46 46),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z4046,Z7665,(R (R Z190 u84 84) u100 100)⟩,⟨(R u20 Z983 20),Z5050,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z2134,Z6248,Z2134,Z2134⟩,⟨(R u63 Z3019 63),Z7000,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4332 u100 100),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1171,Z5362,Z1171,Z1171⟩,⟨Z2328,Z6580,Z2328,Z2328⟩,⟨(R u94 Z3223 94),Z7134,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨Z594,Z4736,Z594,Z594⟩,⟨Z1430,Z5628,Z1430,Z1430⟩,⟨(R u113 Z2536 113),Z6754,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3569,Z7264,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z35,Z3810,(R Z7523 u88 88),Z35⟩,⟨(R u79 Z785 79),(R Z4942 u100 100),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u38 Z1879 38),Z6103,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u127 (R u120 Z2841 120) 127),Z6901,(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4096,Z7768,(R u65 Z239 65)⟩,⟨Z1046,Z5095,Z1046,Z1046⟩,⟨Z2171,(R Z6351 u88 88),Z2171,Z2171⟩,⟨Z3068,Z7038,Z3068,Z3068⟩⟩,⟨⟨Z455,Z4444,Z455,Z455⟩,⟨(R Z1286 u90 90),Z5402,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2380,(R Z6660 u46 46),Z2380,Z2380⟩,⟨(R u63 Z3270 63),Z7176,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z618,Z4762,Z618,Z618⟩,⟨Z1491,(R Z5775 u100 100),Z1491,Z1491⟩,⟨(R u113 Z2568 113),Z6778,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3633,(R Z7310 u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,(R Z7564 u88 88),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4964,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2002 u40 40),(R Z6155 u46 46),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2943 113),Z6929,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z297 u102 102),Z4168,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1086,Z5165,Z1086,Z1086⟩,⟨(R u108 Z2217 108),(R Z6400 u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3113 108),Z7065,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R Z506 u90 90),(R Z4564 u100 100),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1341,(R Z5444 u100 100),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6711,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3432,(R Z7202 u88 88),Z3432,Z3432⟩⟩,⟨⟨Z671,Z4801,Z671,Z671⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5960,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2610 49),(R Z6805 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3661,Z7354,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3980,(R Z7608 u46 46),(R u65 Z129 65)⟩,⟨(R Z965 u84 84),(R Z5013 u100 100),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2104,Z6199,Z2104,Z2104⟩,⟨(R u26 Z2984 26),(R Z6957 u88 88),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u79 Z346 79),Z4288,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1121,Z5323,Z1121,Z1121⟩,⟨(R u108 Z2284 108),Z6488,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u127 Z3166 127),(R Z7094 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4660,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1390 u95 95),Z5488,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u49 Z2514 49),Z6733,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3465,Z7226,Z3465,Z3465⟩⟩,⟨⟨Z712,Z4847,Z712,Z712⟩,⟨Z1736,Z6008,Z1736,Z1736⟩,⟨(R u120 Z2678 120),Z6827,(R u120 Z2678 120),(R u120 Z2678 120)⟩,⟨Z3706,(R (R Z7407 u46 46) u88 88),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3761,(R (R Z7497 u46 46) u88 88),(R u65 Z22 65)⟩,⟨(R u79 Z750 79),Z4899,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1817,Z6067,Z1817,Z1817⟩,⟨(R Z2775 u56 56),Z6882,(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨(R u1 Z195 1),Z4060,Z7686,(R u1 Z195 1)⟩,⟨(R u20 Z987 20),(R Z5078 u100 100),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z2145,Z6264,Z2145,Z2145⟩,⟨(R u63 Z3031 63),Z7010,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4346,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z5377 u100 100),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2338,Z6595,Z2338,Z2338⟩,⟨(R u63 Z3237 63),Z7146,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u108 Z601 108),Z4744,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1464,(R Z5668 u100 100),Z1464,Z1464⟩,⟨(R u113 Z2540 113),Z6761,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3575,Z7270,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3847,(R Z7529 u88 88),(R u1 Z41 1)⟩,⟨(R u79 Z789 79),Z4947,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1918 u102 102),(R Z6115 u88 88),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2850 127),Z6905,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z261,Z4108,Z7806,Z261⟩,⟨Z1063,Z5101,Z1063,Z1063⟩,⟨(R u108 Z2176 108),(R Z6364 u88 88),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z3094 u44 44),Z7043,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u26 Z471 26),Z4464,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u26 Z1292 26),Z5408,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2387,Z6671,Z2387,Z2387⟩,⟨Z3321,Z7185,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z634 15),Z4784,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u96 (R u94 Z1528 94) 96),(R Z5788 u100 100),(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨(R u113 Z2572 113),Z6785,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3641,(R Z7317 u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3879,(R Z7574 u46 46),(R u1 Z89 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z4983,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 Z2009 104),Z6163,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2953 113),Z6934,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z305 15),Z4188,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1095,Z5179,Z1095,Z1095⟩,⟨(R u108 Z2224 108),(R Z6436 u46 46),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3125 63),Z7072,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4576 u100 100),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1366,Z5453,Z1366,Z1366⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6716,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3437,(R (R Z7211 u46 46) u88 88),Z3437,Z3437⟩⟩,⟨⟨(R (R Z695 u30 30) u46 46),Z4807,(R (R Z695 u30 30) u46 46),(R (R Z695 u30 30) u46 46)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5968,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2624 113),Z6810,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3670,Z7361,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z146,Z3998,Z7620,Z146⟩,⟨(R u20 Z971 20),(R Z5020 u100 100),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2109,Z6212,Z2109,Z2109⟩,⟨Z2997,Z6969,Z2997,Z2997⟩⟩,⟨⟨Z359,Z4297,Z359,Z359⟩,⟨Z1130,(R Z5342 u100 100),Z1130,Z1130⟩,⟨(R u108 Z2291 108),Z6547,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R Z3199 u30 30),Z7099,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z557 79),Z4680,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u26 (R u20 Z1396 20) 26),Z5497,(R u26 (R u20 Z1396 20) 26),(R u26 (R u20 Z1396 20) 26)⟩,⟨(R u49 Z2524 49),Z6738,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3524,Z7235,Z3524,Z3524⟩⟩,⟨⟨(R u94 Z716 94),(R Z4862 u100 100),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6023,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2706 49),(R Z6844 u46 46),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3715,Z7411,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3765,(R Z7502 u88 88),(R u65 Z26 65)⟩,⟨(R (R u79 Z757 79) u95 95),Z4906,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1834,Z6080,Z1834,Z1834⟩,⟨(R u120 Z2792 120),(R Z6887 u88 88),(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4072,Z7747,(R u65 Z221 65)⟩,⟨(R u20 Z991 20),Z5083,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R (R Z2162 u44 44) u46 46),Z6283,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u127 Z3049 127),Z7026,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4356,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u20 Z1188 20),Z5390,(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨Z2342,Z6607,Z2342,Z2342⟩,⟨(R u127 Z3253 127),(R Z7167 u46 46),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z605,Z4750,Z605,Z605⟩,⟨(R Z1471 u30 30),(R Z5762 u100 100),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2544 49),(R Z6765 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3591,Z7282,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3860,(R Z7537 u88 88),(R u65 Z62 65)⟩,⟨(R u96 (R u79 Z794 79) 96),Z4953,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1923,Z6131,Z1923,Z1923⟩,⟨(R u120 (R u104 Z2891 104) 120),Z6911,(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨Z275,Z4128,(R Z7814 u46 46),Z275⟩,⟨Z1074,Z5123,Z1074,Z1074⟩,⟨Z2180,(R Z6379 u88 88),Z2180,Z2180⟩,⟨Z3099,(R Z7049 u46 46),Z3099,Z3099⟩⟩,⟨⟨(R u26 Z476 26),Z4488,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R u26 Z1302 26),Z5414,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2397,(R Z6695 u46 46),Z2397,Z2397⟩,⟨Z3351,Z7189,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z647 79),Z4791,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u94 Z1535 94),Z5839,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u113 Z2576 113),(R Z6793 u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3647,Z7324,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3883,Z7588,(R u1 Z104 1)⟩,⟨Z917,Z4989,Z917,Z917⟩,⟨(R u104 Z2065 104),Z6175,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2961,Z6944,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z328 79),Z4266,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u94 Z1107 94),Z5189,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u108 Z2269 108),Z6456,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3151 127),(R Z7082 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4628,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1375,(R Z5468 u100 100),Z1375,Z1375⟩,⟨(R (R Z2477 u44 44) u46 46),Z6721,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨Z3452,Z7215,Z3452,Z3452⟩⟩,⟨⟨(R u94 Z703 94),Z4812,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5983,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2635 113),Z6816,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3684,Z7387,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z159,(R Z4010 u100 100),Z7632,Z159⟩,⟨(R u20 Z975 20),Z5036,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z2115,Z6224,Z2115,Z2115⟩,⟨Z3008,Z6974,Z3008,Z3008⟩⟩,⟨⟨(R Z376 u40 40),Z4308,(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1142,Z5347,Z1142,Z1142⟩,⟨Z2295,Z6559,Z2295,Z2295⟩,⟨Z3208,Z7108,Z3208,Z3208⟩⟩,⟨⟨Z576,Z4696,Z576,Z576⟩,⟨(R u20 Z1403 20),Z5504,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u113 Z2528 113),Z6745,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3536,Z7249,Z3536,Z3536⟩⟩,⟨⟨(R u15 Z727 15),(R Z4867 u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1770,Z6031,Z1770,Z1770⟩,⟨(R u113 Z2727 113),Z6854,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3721,Z7422,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3774,(R Z7509 u88 88),(R u65 Z30 65)⟩,⟨(R u15 Z762 15),Z4920,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1871,Z6092,Z1871,Z1871⟩,⟨(R u63 Z2826 63),Z6895,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4092,(R Z7764 u46 46),(R u65 Z232 65)⟩,⟨Z1031,Z5089,Z1031,Z1031⟩,⟨(R u108 Z2166 108),Z6292,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3057 127),Z7034,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4368,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1274,Z5395,Z1274,Z1274⟩,⟨Z2347,Z6620,Z2347,Z2347⟩,⟨(R u127 Z3260 127),Z7172,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u108 Z609 108),Z4756,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u94 Z1480 94),(R Z5770 u100 100),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2548 49),Z6771,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3596,Z7290,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3864,(R Z7556 u88 88),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4959,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1943 38),Z6139,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u49 Z2920 49),Z6916,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z287,Z4144,Z7842,Z287⟩,⟨Z1079,(R Z5151 u100 100),Z1079,Z1079⟩,⟨Z2189,(R Z6391 u88 88),Z2189,Z2189⟩,⟨Z3106,(R Z7054 u88 88),Z3106,Z3106⟩⟩,⟨⟨Z492,Z4508,Z492,Z492⟩,⟨(R (R u26 Z1309 26) u30 30),Z5436,(R (R u26 Z1309 26) u30 30),(R (R u26 Z1309 26) u30 30)⟩,⟨Z2401,Z6703,Z2401,Z2401⟩,⟨Z3395,(R Z7198 u46 46),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z658 79),Z4795,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u96 (R u94 Z1542 94) 96),Z5890,(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R u49 Z2596 49),(R Z6798 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3654,Z7333,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3950,Z7594,(R u65 Z118 65)⟩,⟨Z960,Z4995,Z960,Z960⟩,⟨Z2083,Z6187,Z2083,Z2083⟩,⟨Z2977,(R Z6949 u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z340 79),(R Z4276 u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u94 Z1111 94),Z5319,(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨(R u108 Z2275 108),(R Z6479 u46 46),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3162 127),(R Z7089 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4648,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1382,Z5481,Z1382,Z1382⟩,⟨(R u104 Z2495 104),Z6729,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3458,Z7221,Z3458,Z3458⟩⟩,⟨⟨(R u94 Z707 94),(R Z4839 u100 100),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1712,Z5995,Z1712,Z1712⟩,⟨(R u20 Z2656 20),Z6821,(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3699,Z7396,Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z172,Z4028,Z7649,Z172⟩,⟨(R u20 Z979 20),Z5041,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2125,Z6232,Z2125,Z2125⟩,⟨(R Z3015 u90 90),Z6992,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u104 Z383 104),Z4320,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1154,(R Z5353 u100 100),Z1154,Z1154⟩,⟨(R Z2319 u46 46),Z6568,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u94 Z3213 94),Z7115,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R Z589 u44 44),Z4720,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u26 Z1410 26),Z5594,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2532 113),Z6749,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3542,Z7256,Z3542,Z3542⟩⟩,⟨⟨(R u15 Z735 15),Z4881,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1788,Z6039,Z1788,Z1788⟩,⟨(R u113 Z2738 113),Z6861,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3735,Z7450,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3758,Z7486,(R u65 Z19 65)⟩,⟨(R u79 Z746 79),Z4890,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1813 u100 100),Z6051,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2753,(R Z6879 u46 46),Z2753,Z2753⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z4048,(R Z7682 u46 46),(R (R Z191 u84 84) u100 100)⟩,⟨(R u20 Z984 20),Z5073,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2135,Z6255,Z2135,Z2135⟩,⟨(R u63 Z3023 63),(R Z7005 u46 46),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z400 u88 88),Z4340,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1174,(R Z5374 u100 100),Z1174,Z1174⟩,⟨Z2329,(R Z6587 u46 46),Z2329,Z2329⟩,⟨(R Z3224 u128 128),Z7135,(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨(R u108 Z595 108),Z4738,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u96 Z1439 96),Z5642,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u113 Z2537 113),Z6755,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3570,Z7266,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3813,(R Z7525 u88 88),(R u1 Z37 1)⟩,⟨(R u79 Z786 79),Z4944,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1897,Z6104,Z1897,Z1897⟩,⟨(R u127 Z2846 127),Z6902,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z247,Z4098,(R Z7793 u46 46),Z247⟩,⟨Z1048,Z5096,Z1048,Z1048⟩,⟨(R u108 Z2173 108),(R Z6352 u88 88),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3071,(R Z7039 u88 88),Z3071,Z3071⟩⟩,⟨⟨Z459,Z4448,Z459,Z459⟩,⟨Z1287,Z5404,Z1287,Z1287⟩,⟨Z2381,Z6663,Z2381,Z2381⟩,⟨Z3317,Z7178,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z621 15),Z4764,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1492,(R Z5779 u100 100),Z1492,Z1492⟩,⟨(R u113 Z2569 113),(R Z6779 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3635,(R Z7311 u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3876,(R Z7565 u88 88),(R u65 Z71 65)⟩,⟨Z864,Z4965,Z864,Z864⟩,⟨(R u104 Z2004 104),(R Z6156 u46 46),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2946 113),Z6931,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z298 u102 102),Z4172,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1088,Z5168,Z1088,Z1088⟩,⟨(R u108 Z2218 108),Z6412,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3117 108),Z7066,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z507,(R Z4568 u100 100),Z507,Z507⟩,⟨Z1362,Z5447,Z1362,Z1362⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6713,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3433,(R Z7203 u88 88),Z3433,Z3433⟩⟩,⟨⟨(R Z692 u30 30),(R Z4803 u100 100),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u96 (R u94 Z1644 94) 96),Z5963,(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R u113 Z2621 113),Z6806,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3663,Z7356,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3986,Z7609,(R u65 Z130 65)⟩,⟨(R Z966 u84 84),(R Z5014 u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2105,Z6200,Z2105,Z2105⟩,⟨Z2986,(R Z6958 u88 88),Z2986,Z2986⟩⟩,⟨⟨Z349,Z4292,Z349,Z349⟩,⟨(R u94 Z1122 94),Z5325,(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨(R u108 Z2287 108),Z6535,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3175,Z7095,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z551 79),Z4668,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1392 u95 95),Z5490,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u49 Z2515 49),(R Z6734 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3467,Z7228,Z3467,Z3467⟩⟩,⟨⟨(R u94 Z713 94),Z4848,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1758,(R Z6015 u46 46),Z1758,Z1758⟩,⟨(R u120 Z2684 120),Z6828,(R u120 Z2684 120),(R u120 Z2684 120)⟩,⟨Z3708,(R Z7408 u88 88),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R Z7498 u88 88),(R u65 Z23 65)⟩,⟨(R u79 Z751 79),Z4900,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1821,Z6068,Z1821,Z1821⟩,⟨(R u120 Z2781 120),Z6883,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R u1 Z200 1),Z4062,Z7739,(R u1 Z200 1)⟩,⟨(R u20 Z988 20),Z5080,(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z2146,Z6272,Z2146,Z2146⟩,⟨(R u63 Z3036 63),(R Z7012 u46 46),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4348,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5378 u100 100),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2339,Z6596,Z2339,Z2339⟩,⟨(R u63 Z3238 63),(R Z7148 u46 46),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z602,Z4745,Z602,Z602⟩,⟨(R Z1468 u30 30),(R Z5670 u100 100),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2541,Z6762,Z2541,Z2541⟩,⟨Z3578,Z7271,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,(R Z7530 u88 88),(R u1 Z42 1)⟩,⟨(R u96 (R u79 Z790 79) 96),Z4948,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R Z1919 u102 102),(R Z6116 u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2852 127),Z6907,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u38 Z262 38),Z4116,Z7807,(R u38 Z262 38)⟩,⟨Z1070,(R Z5117 u100 100),Z1070,Z1070⟩,⟨(R u108 Z2177 108),(R Z6367 u88 88),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3095 u44 44),Z7044,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z472,Z4468,Z472,Z472⟩,⟨(R u26 Z1296 26),Z5410,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2393,Z6672,Z2393,Z2393⟩,⟨Z3324,Z7186,Z3324,Z3324⟩⟩,⟨⟨Z643,Z4786,Z643,Z643⟩,⟨(R u96 (R u94 Z1529 94) 96),Z5818,(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R u113 Z2573 113),Z6790,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3642,(R Z7318 u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3880,Z7575,(R u1 Z91 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z4984,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 Z2010 104),Z6164,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2955 113),Z6936,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4254,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1098 u30 30),Z5183,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u108 Z2225 108),Z6444,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3127 63),(R Z7078 u46 46),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z511 u90 90),(R Z4584 u100 100),(R Z511 u90 90),(R Z511 u90 90)⟩,⟨Z1369,(R Z5465 u100 100),Z1369,Z1369⟩,⟨Z2454,(R Z6717 u88 88),Z2454,Z2454⟩,⟨Z3439,(R Z7212 u88 88),Z3439,Z3439⟩⟩,⟨⟨(R (R Z696 u30 30) u46 46),Z4808,(R (R Z696 u30 30) u46 46),(R (R Z696 u30 30) u46 46)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5975 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2632 113),Z6812,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3680,Z7367,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z4000,(R Z7627 u46 46),(R u20 Z149 20)⟩,⟨(R u20 Z972 20),Z5029,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z2110,(R Z6219 u46 46),Z2110,Z2110⟩,⟨Z3002,Z6970,Z3002,Z3002⟩⟩,⟨⟨Z365,Z4298,Z365,Z365⟩,⟨Z1133,Z5344,Z1133,Z1133⟩,⟨(R u108 (R Z2292 u100 100) 108),Z6548,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R (R Z3200 u30 30) u46 46),(R Z7103 u46 46),(R (R Z3200 u30 30) u46 46),(R (R Z3200 u30 30) u46 46)⟩⟩,⟨⟨Z562,Z4688,Z562,Z562⟩,⟨(R u26 Z1397 26),Z5498,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u113 Z2525 113),Z6739,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3525,Z7236,Z3525,Z3525⟩⟩,⟨⟨(R u94 Z717 94),(R Z4863 u100 100),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R Z1762 u100 100),Z6025,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2707 49),Z6845,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3716,Z7413,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3767,(R Z7503 u88 88),(R u65 Z27 65)⟩,⟨Z758,Z4908,Z758,Z758⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z6087 u46 46),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u120 Z2794 120),Z6889,(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R u65 Z225 65),Z4076,(R Z7755 u46 46),(R u65 Z225 65)⟩,⟨(R u20 Z996 20),Z5084,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u108 Z2163 108),Z6284,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3050 127),(R Z7031 u46 46),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4362,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u20 Z1194 20),Z5391,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2343,(R Z6615 u46 46),Z2343,Z2343⟩,⟨(R u127 Z3254 127),(R Z7168 u46 46),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u108 Z606 108),Z4752,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1473,(R Z5763 u100 100),Z1473,Z1473⟩,⟨(R u49 Z2545 49),Z6766,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3593,(R Z7287 u46 46),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,(R (R Z7542 u46 46) u88 88),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4954,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1930 38),Z6132,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u120 (R u104 Z2897 104) 120),(R Z6913 u46 46),(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨Z276,Z4130,Z7817,Z276⟩,⟨Z1075,(R Z5128 u100 100),Z1075,Z1075⟩,⟨Z2181,(R Z6380 u88 88),Z2181,Z2181⟩,⟨(R u108 Z3100 108),Z7050,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u26 Z478 26),Z4492,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1303 26),Z5417,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R Z2398 u102 102),(R Z6696 u46 46),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3359,Z7190,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z648 79),Z4792,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u94 Z1536 94),Z5843,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2577 113),(R Z6794 u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3649,Z7329,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3886,Z7589,(R u65 Z115 65)⟩,⟨(R u20 Z922 20),Z4990,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u120 (R u104 Z2066 104) 120),(R Z6179 u88 88),(R u120 (R u104 Z2066 104) 120),(R u120 (R u104 Z2066 104) 120)⟩,⟨Z2965,Z6945,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z331 79),Z4268,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1108,Z5314,Z1108,Z1108⟩,⟨(R u108 Z2271 108),Z6459,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3152 127),(R Z7083 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4632,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1376,(R Z5469 u100 100),Z1376,Z1376⟩,⟨(R (R Z2478 u40 40) u46 46),Z6722,(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨Z3454,Z7217,Z3454,Z3454⟩⟩,⟨⟨Z704,Z4831,Z704,Z704⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5984,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2636 113),Z6817,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3686,(R Z7392 u46 46),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4012 u100 100),Z7643,(R u20 Z160 20)⟩,⟨(R u20 Z976 20),Z5037,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2116,Z6227,Z2116,Z2116⟩,⟨Z3012,(R Z6978 u46 46),Z3012,Z3012⟩⟩,⟨⟨(R Z377 u40 40),Z4310,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1150,Z5348,Z1150,Z1150⟩,⟨Z2312,Z6560,Z2312,Z2312⟩,⟨Z3209,Z7110,Z3209,Z3209⟩⟩,⟨⟨Z586,Z4704,Z586,Z586⟩,⟨Z1404,Z5505,Z1404,Z1404⟩,⟨(R u113 Z2529 113),Z6746,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3538,(R Z7253 u46 46),Z3538,Z3538⟩⟩,⟨⟨(R u15 Z728 15),Z4876,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1771,Z6032,Z1771,Z1771⟩,⟨(R u113 Z2731 113),Z6855,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3722,Z7432,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3793,(R Z7510 u88 88),(R u65 Z31 65)⟩,⟨(R u15 Z763 15),Z4937,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1873 38),Z6095,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 (R u120 Z2834 120) 127),Z6898,(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4093,(R Z7765 u46 46),(R u65 Z233 65)⟩,⟨Z1032,Z5090,Z1032,Z1032⟩,⟨Z2167,Z6311,Z2167,Z2167⟩,⟨(R u127 Z3061 127),Z7035,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4424,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1282 u90 90),Z5396,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2375,Z6623,Z2375,Z2375⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),Z7173,(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4758 u100 100),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u94 Z1481 94),(R Z5772 u100 100),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2549 49),(R Z6775 u46 46),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3613,Z7291,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,(R (R Z7561 u46 46) u88 88),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4960,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1977,Z6140,Z1977,Z1977⟩,⟨(R u49 Z2921 49),(R Z6918 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z294,(R Z4152 u100 100),(R Z7850 u46 46),Z294⟩,⟨Z1080,(R Z5153 u100 100),Z1080,Z1080⟩,⟨Z2204,(R Z6395 u88 88),Z2204,Z2204⟩,⟨(R u108 Z3107 108),Z7055,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z496,Z4512,Z496,Z496⟩,⟨(R (R u26 Z1310 26) u30 30),Z5439,(R (R u26 Z1310 26) u30 30),(R (R u26 Z1310 26) u30 30)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6704,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3397,Z7199,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z659 79),Z4797,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u94 (R Z1551 u90 90) 94),Z5918,(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,⟨(R u49 Z2597 49),(R (R Z6802 u46 46) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3656,Z7340,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3974,Z7596,(R u65 Z126 65)⟩,⟨Z961,Z4996,Z961,Z961⟩,⟨Z2084,Z6188,Z2084,Z2084⟩,⟨(R u26 Z2978 26),(R Z6951 u88 88),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u79 Z341 79),Z4282,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1112,Z5320,Z1112,Z1112⟩,⟨(R u108 Z2278 108),(R Z6480 u46 46),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3163 127),(R (R Z7091 u46 46) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4652,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1387,Z5484,Z1387,Z1387⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6730,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3460,(R Z7223 u46 46),Z3460,Z3460⟩⟩,⟨⟨Z708,Z4842,Z708,Z708⟩,⟨(R u38 Z1723 38),Z5996,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u20 Z2662 20),Z6823,(R u20 Z2662 20),(R u20 Z2662 20)⟩,⟨Z3701,(R Z7399 u88 88),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z178,Z4032,Z7650,Z178⟩,⟨(R u20 Z980 20),Z5043,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2130,Z6236,Z2130,Z2130⟩,⟨(R Z3016 u90 90),(R Z6997 u46 46),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u104 Z386 104),Z4322,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1155,Z5356,Z1155,Z1155⟩,⟨Z2321,Z6571,Z2321,Z2321⟩,⟨Z3220,Z7116,Z3220,Z3220⟩⟩,⟨⟨(R Z590 u44 44),Z4732,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u20 Z1414 20),(R Z5610 u100 100),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u113 Z2533 113),(R Z6750 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3563,Z7257,Z3563,Z3563⟩⟩,⟨⟨(R u15 Z741 15),Z4882,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1789,Z6040,Z1789,Z1789⟩,⟨(R u113 Z2739 113),Z6862,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3737,Z7451,Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3759,(R Z7489 u88 88),(R u65 Z20 65)⟩,⟨(R u79 Z747 79),Z4893,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1814 u100 100),Z6055,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u38 Z2761 38),(R Z6880 u46 46),(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z4052,(R Z7683 u46 46),(R (R Z192 u84 84) u100 100)⟩,⟨(R u20 Z985 20),Z5075,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z2136,Z6256,Z2136,Z2136⟩,⟨(R u63 Z3024 63),Z7006,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z406,Z4342,Z406,Z406⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5375 u100 100),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2330,(R Z6588 u46 46),Z2330,Z2330⟩,⟨(R u63 Z3232 63),Z7136,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z599,Z4739,Z599,Z599⟩,⟨(R (R Z1444 u84 84) u90 90),Z5643,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u113 Z2538 113),Z6756,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3572,(R Z7268 u46 46),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,(R (R Z7527 u46 46) u88 88),(R u1 Z39 1)⟩,⟨(R u96 (R u79 Z787 79) 96),Z4945,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1911,Z6107,Z1911,Z1911⟩,⟨(R u127 Z2847 127),(R Z6903 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z249,Z4100,Z7794,Z249⟩,⟨Z1051,Z5098,Z1051,Z1051⟩,⟨(R u108 Z2174 108),(R Z6356 u88 88),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3086,Z7040,Z3086,Z3086⟩⟩,⟨⟨(R u26 Z462 26),Z4452,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u26 Z1290 26),Z5406,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2384,Z6667,Z2384,Z2384⟩,⟨Z3318,Z7180,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z622 15),Z4766,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1493,(R Z5784 u100 100),Z1493,Z1493⟩,⟨(R u113 Z2570 113),Z6783,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3637,(R Z7312 u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z87,Z3877,(R Z7566 u88 88),Z87⟩,⟨(R u26 (R u20 Z875 20) 26),Z4979,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R u104 Z2006 104),Z6159,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2947 113),(R Z6932 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z299 u102 102),Z4176,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1089,Z5170,Z1089,Z1089⟩,⟨(R u108 Z2219 108),Z6416,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3119 u128 128),Z7067,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R Z508 u90 90),(R Z4572 u100 100),(R Z508 u90 90),(R Z508 u90 90)⟩,⟨Z1363,Z5450,Z1363,Z1363⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6714,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3434,(R Z7205 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R Z693 u46 46),Z4805,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),Z5964,(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128)⟩,⟨(R u113 Z2622 113),Z6808,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3665,(R Z7358 u46 46),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z139,Z3988,Z7611,Z139⟩,⟨(R Z967 u84 84),(R Z5017 u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2107,Z6203,Z2107,Z2107⟩,⟨Z2992,(R Z6967 u46 46),Z2992,Z2992⟩⟩,⟨⟨Z353,Z4294,Z353,Z353⟩,⟨(R Z1125 u88 88),Z5326,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6536,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3177,Z7097,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z555 79),Z4672,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1393 u95 95),Z5492,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u49 Z2516 49),Z6735,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3510,Z7230,Z3510,Z3510⟩⟩,⟨⟨(R u94 Z714 94),(R Z4860 u100 100),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z6016 u46 46),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6840,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3710,(R Z7409 u88 88),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,(R Z7499 u88 88),(R u65 Z24 65)⟩,⟨(R u79 Z753 79),Z4903,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1822,Z6071,Z1822,Z1822⟩,⟨(R u120 Z2783 120),Z6884,(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨(R u1 Z212 1),Z4064,Z7740,(R u1 Z212 1)⟩,⟨(R u20 Z989 20),Z5081,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2156,(R Z6279 u46 46),Z2156,Z2156⟩,⟨(R u63 Z3037 63),Z7015,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4352,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u20 Z1183 20),(R Z5380 u100 100),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2340,Z6599,Z2340,Z2340⟩,⟨(R u63 Z3241 63),Z7151,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z603,Z4747,Z603,Z603⟩,⟨(R Z1469 u30 30),(R Z5671 u100 100),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2542 49),Z6763,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3579,(R Z7279 u46 46),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3858,(R (R Z7535 u46 46) u88 88),(R u1 Z44 1)⟩,⟨(R u79 Z791 79),Z4950,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1920 u102 102),Z6119,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u120 Z2886 120),Z6908,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R u38 Z263 38),Z4120,(R Z7812 u46 46),(R u38 Z263 38)⟩,⟨Z1071,Z5119,Z1071,Z1071⟩,⟨(R u108 Z2178 108),(R Z6368 u88 88),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3096 u44 44),Z7045,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u26 Z473 26),(R Z4476 u100 100),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u26 Z1297 26),Z5411,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R Z2395 u102 102),(R Z6691 u46 46),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3325,Z7187,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z645 79),Z4787,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u96 (R u94 Z1530 94) 96),Z5823,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u113 Z2574 113),Z6791,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3644,(R Z7319 u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3881,Z7576,(R u1 Z92 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z4985,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2029,Z6168,Z2029,Z2029⟩,⟨(R u113 Z2956 113),Z6937,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4256,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1101 u30 30),Z5185,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2229,Z6448,Z2229,Z2229⟩,⟨(R u63 Z3128 63),Z7079,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z512,(R Z4588 u100 100),Z512,Z512⟩,⟨Z1370,(R Z5466 u100 100),Z1370,Z1370⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),Z6718,(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨Z3445,(R Z7213 u88 88),Z3445,Z3445⟩⟩,⟨⟨(R (R Z697 u30 30) u46 46),Z4809,(R (R Z697 u30 30) u46 46),(R (R Z697 u30 30) u46 46)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5976 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2633 113),(R Z6814 u46 46),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3682,Z7374,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4002,(R Z7629 u46 46),(R u20 Z155 20)⟩,⟨(R u20 Z973 20),Z5032,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2112,(R Z6220 u46 46),Z2112,Z2112⟩,⟨Z3003,Z6972,Z3003,Z3003⟩⟩,⟨⟨Z374,Z4300,Z374,Z374⟩,⟨Z1136,Z5345,Z1136,Z1136⟩,⟨(R u108 (R Z2293 u100 100) 108),(R Z6555 u46 46),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R (R Z3201 u30 30) u46 46),Z7104,(R (R Z3201 u30 30) u46 46),(R (R Z3201 u30 30) u46 46)⟩⟩,⟨⟨Z565,Z4692,Z565,Z565⟩,⟨(R u26 Z1398 26),Z5499,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u113 Z2526 113),Z6742,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3528,Z7237,Z3528,Z3528⟩⟩,⟨⟨Z719,(R Z4864 u100 100),Z719,Z719⟩,⟨(R Z1763 u102 102),Z6027,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2713 49),Z6846,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3718,Z7415,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3771,(R Z7504 u88 88),(R u65 Z28 65)⟩,⟨(R u15 Z759 15),(R Z4911 u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z6088 u46 46),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R Z2804 u102 102),Z6891,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4082 u100 100),Z7758,(R u65 Z226 65)⟩,⟨Z1023,Z5086,Z1023,Z1023⟩,⟨(R u108 Z2164 108),Z6288,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z3051 127),(R Z7032 u46 46),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4364,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1235,Z5392,Z1235,Z1235⟩,⟨Z2344,(R Z6616 u46 46),Z2344,Z2344⟩,⟨(R u127 Z3257 127),(R Z7169 u46 46),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u108 Z607 108),Z4753,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u94 Z1478 94),(R Z5766 u100 100),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2546 49),Z6767,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3594,(R Z7288 u46 46),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3862,(R Z7544 u88 88),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4956 u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1931 38),Z6135,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R (R u120 (R Z2907 u88 88) 120) u128 128),Z6914,(R (R u120 (R Z2907 u88 88) 120) u128 128),(R (R u120 (R Z2907 u88 88) 120) u128 128)⟩⟩,⟨⟨Z284,Z4132,(R Z7838 u46 46),Z284⟩,⟨Z1076,Z5134,Z1076,Z1076⟩,⟨Z2182,(R (R Z6387 u46 46) u88 88),Z2182,Z2182⟩,⟨Z3101,Z7051,Z3101,Z3101⟩⟩,⟨⟨Z481,Z4496,Z481,Z481⟩,⟨(R u26 Z1304 26),Z5431,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R Z2399 u102 102),(R Z6699 u46 46),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3392,Z7192,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z656 79),Z4793,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u96 (R u94 Z1540 94) 96),Z5849,(R u96 (R u94 Z1540 94) 96),(R u96 (R u94 Z1540 94) 96)⟩,⟨Z2593,(R Z6796 u88 88),Z2593,Z2593⟩,⟨Z3651,Z7330,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3915,Z7591,(R u65 Z116 65)⟩,⟨(R u20 Z925 20),(R Z4992 u100 100),(R u20 Z925 20),(R u20 Z925 20)⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z6180 u88 88),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨Z2966,(R Z6946 u88 88),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z334 79),(R Z4273 u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1109,Z5315,Z1109,Z1109⟩,⟨(R u108 Z2272 108),Z6460,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u127 Z3153 127),(R Z7085 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z529 15),Z4636,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1377,(R Z5471 u100 100),Z1377,Z1377⟩,⟨(R (R Z2479 u40 40) u44 44),Z6723,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3455,Z7218,Z3455,Z3455⟩⟩,⟨⟨(R u94 Z705 94),Z4834,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5991,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2645,Z6819,Z2645,Z2645⟩,⟨Z3688,(R Z7394 u46 46),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4020,Z7644,(R u20 Z161 20)⟩,⟨(R u20 Z977 20),Z5038,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2121,Z6228,Z2121,Z2121⟩,⟨(R Z3013 u90 90),Z6979,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z378 u40 40),Z4312,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1151,Z5350,Z1151,Z1151⟩,⟨Z2313,Z6563,Z2313,Z2313⟩,⟨(R u94 Z3210 94),Z7112,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R Z587 u44 44),Z4708,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u26 (R u20 Z1408 20) 26),Z5508,(R u26 (R u20 Z1408 20) 26),(R u26 (R u20 Z1408 20) 26)⟩,⟨(R u113 Z2530 113),Z6747,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3539,Z7254,Z3539,Z3539⟩⟩,⟨⟨(R u15 Z731 15),Z4878,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1786,Z6035,Z1786,Z1786⟩,⟨(R u113 Z2732 113),(R Z6859 u46 46),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3724,Z7444,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3794,(R Z7511 u88 88),(R u65 Z32 65)⟩,⟨(R u15 Z765 15),Z4939,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1874 38),Z6099,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u127 (R u120 Z2837 120) 127),Z6899,(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4094,Z7766,(R u65 Z237 65)⟩,⟨Z1037,(R Z5092 u100 100),Z1037,Z1037⟩,⟨Z2168,Z6343,Z2168,Z2168⟩,⟨(R u127 Z3062 127),Z7036,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4432 u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1283 u90 90),Z5399,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2377,Z6627,Z2377,Z2377⟩,⟨(R u63 Z3265 63),(R Z7174 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u108 Z611 108),Z4760,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u94 Z1482 94),(R Z5773 u100 100),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2550 49),Z6776,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3620,Z7292,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3873,(R (R Z7562 u46 46) u88 88),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4961,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1989,Z6147,Z1989,Z1989⟩,⟨(R u49 Z2932 49),Z6919,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z295 u102 102),Z4160,(R Z7851 u46 46),(R Z295 u102 102)⟩,⟨Z1082,(R Z5155 u100 100),Z1082,Z1082⟩,⟨(R Z2212 u44 44),(R Z6396 u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3111 108),Z7058,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z498,(R Z4560 u100 100),Z498,Z498⟩,⟨(R (R u26 Z1311 26) u30 30),Z5441,(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6707,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3399,Z7200,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z660 79),Z4798,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5955,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2598 49),(R Z6803 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3658,Z7341,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3976,(R Z7601 u46 46),(R u65 Z127 65)⟩,⟨Z963,Z4998,Z963,Z963⟩,⟨Z2095,Z6195,Z2095,Z2095⟩,⟨(R u26 Z2980 26),(R (R Z6955 u46 46) u88 88),(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R u79 Z343 79),Z4284,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u94 Z1119 94),Z5321,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u108 Z2280 108),Z6483,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u127 Z3164 127),(R Z7092 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4656,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1388 u95 95),Z5486,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u49 Z2509 49),Z6731,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3463,Z7224,Z3463,Z3463⟩⟩,⟨⟨(R u94 Z709 94),Z4843,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u38 Z1729 38),Z5999,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u20 Z2667 20),(R Z6825 u46 46),(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3703,(R Z7401 u88 88),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4036,Z7657,(R Z188 u84 84)⟩,⟨(R u20 Z981 20),Z5046,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z2131,(R Z6240 u88 88),Z2131,Z2131⟩,⟨(R Z3017 u90 90),Z6998,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u104 Z392 104),Z4324,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1167,Z5359,Z1167,Z1167⟩,⟨Z2326,Z6572,Z2326,Z2326⟩,⟨(R u94 Z3221 94),Z7117,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R Z591 u44 44),Z4733,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u96 Z1426 96),(R Z5613 u100 100),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u113 Z2534 113),Z6751,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3564,Z7262,Z3564,Z3564⟩⟩,⟨⟨(R u79 Z742 79),Z4885,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1791,Z6043,Z1791,Z1791⟩,⟨(R u113 Z2743 113),(R Z6870 u46 46),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3739,Z7458,Z3739,Z3739⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33111 ok33111)
