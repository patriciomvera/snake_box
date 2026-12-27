import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s23778 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116987276527599660) (lf 90117) (lf 90117)) (node (lf 96218878664843) (lf 102266258800686) (lf 96218878664843) (lf 96218878664843)) (node (lf 134704470319301) (lf 108858899685446) (lf 134704470319301) (lf 134704470319301)) (node (lf 9298289549712696230074) (lf 8117396148228301717546) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 13624500363) (lf 1008922875703066708) (lf 13624500363) (lf 13624500363)) (node (lf 1499191) (lf 9298239990318203011150) (lf 1499191) (lf 1499191)) (node (lf 14832803997) (lf 738665112927502344) (lf 14832803997) (lf 14832803997)) (node (lf 3326211) (lf 9002956965054864048184) (lf 3326211) (lf 3326211))) (node (node (lf 1220745) (lf 14227767312) (lf 1220745) (lf 1220745)) (node (lf 1056825) (lf 738671709124853780) (lf 1056825) (lf 1056825)) (node (lf 16040911015) (lf 8117306064141126238228) (lf 16040911015) (lf 16040911015)) (node (lf 3277139) (lf 8117513257211776352326) (lf 3277139) (lf 3277139))) (node (node (lf 1368227) (lf 9298239962830412316700) (lf 1368227) (lf 1368227)) (node (lf 131405666967695) (lf 1004403883919212594) (lf 131405666967695) (lf 131405666967695)) (node (lf 16577880243) (lf 747687705076613156) (lf 16577880243) (lf 16577880243)) (lf 119857706909763))) (node (node (node (lf 1597575) (lf 14362894422) (lf 1597575) (lf 1597575)) (node (lf 4094009381) (lf 9150666020136072118318) (lf 4094009381) (lf 4094009381)) (node (lf 12618104422856248573974) (lf 1004423677142073424) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139104664395965) (lf 936842188229836842) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 13892706439) (lf 1117012567442522202) (lf 13892706439) (lf 13892706439)) (node (lf 66524279136297) (lf 9298167937122211463254) (lf 66524279136297) (lf 66524279136297)) (node (lf 106390194929471084095471648) (lf 7305712368694143107080) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3260709) (lf 8117459208518689669180) (lf 3260709) (lf 3260709))) (node (node (lf 14698111115) (lf 1008922871206674448) (lf 14698111115) (lf 14698111115)) (node (lf 1630279) (lf 81371108990996) (lf 1630279) (lf 1630279)) (node (lf 16846250155) (lf 7674674278363839266836) (lf 16846250155) (lf 16846250155)) (node (lf 3293533) (lf 945870277937086544) (lf 3293533) (lf 3293533))) (node (node (lf 88859811120682653817520134) (lf 131952670539816) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7584096337) (lf 882806688410271800) (lf 7584096337) (lf 7584096337)) (node (lf 136905641320661) (lf 7305757420083579682852) (lf 136905641320661) (lf 136905641320661)) (lf 117658683621392))) (node (node (node (lf 13221568645) (lf 1080971125167358006) (lf 13221568645) (lf 13221568645)) (node (lf 855780147877691534) (lf 138552693194836) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51133398278219) (lf 1099000918718709842) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105535) (lf 1098976173398753330) (lf 2105535) (lf 2105535))) (node (node (lf 12013756563) (lf 981870486713761808) (lf 12013756563) (lf 12013756563)) (node (lf 138001394393259) (lf 1004384089891045384) (lf 138001394393259) (lf 138001394393259)) (node (lf 1876131) (lf 7674692286165279014920) (lf 1876131) (lf 1876131)) (node (lf 3424567) (lf 103361341620284) (lf 3424567) (lf 3424567))) (node (node (lf 270359) (lf 92369446043676) (lf 270359) (lf 270359)) (node (lf 7046995977) (lf 105014367158308) (lf 7046995977) (lf 7046995977)) (node (lf 16175194347) (lf 7674728321559367811092) (lf 16175194347) (lf 16175194347)) (node (lf 3244397) (lf 134148204101736) (lf 3244397) (lf 3244397))) (node (node (lf 22542605918217) (lf 9150593959243499175976) (lf 22542605918217) (lf 22542605918217)) (node (lf 102158438020456222074355730) (lf 122608163848252) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986667575) (lf 891802893421166628) (lf 7986667575) (lf 7986667575)) (lf 927831143905607708))) (node (node (node (lf 11208417415) (lf 954876381639639118) (lf 11208417415) (lf 11208417415)) (node (lf 335889) (lf 9298276008120105762874) (lf 335889) (lf 335889)) (node (lf 68725987057749) (lf 6051198663690790535176) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658034785) (lf 9002893914660080746552) (lf 8658034785) (lf 8658034785))) (node (node (lf 5838921751) (lf 954857684640038928) (lf 5838921751) (lf 5838921751)) (node (lf 68723570745373) (lf 909801897895477256) (lf 68723570745373) (lf 68723570745373)) (node (lf 7852630117) (lf 891787500258377736) (lf 7852630117) (lf 7852630117)) (node (lf 3227973) (lf 9002947964452679057476) (lf 3227973) (lf 3227973))) (node (node (lf 1826959) (lf 119857237147676) (lf 1826959) (lf 1826959)) (node (lf 1663173) (lf 105014501376038) (lf 1663173) (lf 1663173)) (node (lf 140753663541456) (lf 8117504222524730900500) (lf 140753663541456) (lf 140753663541456)) (lf 3506553)) (node (node (lf 7046766601) (lf 136350985551916) (lf 7046766601) (lf 7046766601)) (node (lf 64327672045651) (lf 107759388057668) (lf 64327672045651) (lf 64327672045651)) (node (lf 17249018101) (lf 7674674288259443916838) (lf 17249018101) (lf 17249018101)) (lf 927848736896958504)))) (node (node (node (node (lf 90119) (lf 878301994572759086) (lf 90119) (lf 90119)) (node (lf 102816082649227) (lf 131953073193006) (lf 102816082649227) (lf 102816082649227)) (node (lf 16443482325) (lf 936859785985917002) (lf 16443482325) (lf 16443482325)) (node (lf 68727329366077) (lf 846770195413827626) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 11611119749) (lf 1117009268907638868) (lf 11611119749) (lf 11611119749)) (node (lf 101717107957927) (lf 8855419056655101018196) (lf 101717107957927) (lf 101717107957927)) (node (lf 794719) (lf 7231871349203642138632) (lf 794719) (lf 794719)) (node (lf 3293461) (lf 101162318364728) (lf 3293461) (lf 3293461))) (node (node (lf 1515657) (lf 16107044880) (lf 1515657) (lf 1515657)) (node (lf 614467) (lf 1004400583371014164) (lf 614467) (lf 614467)) (node (lf 1108016365720617126) (lf 6789149498030877360148) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3408215) (lf 9003002008747719229510) (lf 3408215) (lf 3408215))) (node (node (lf 10773096719422698307588) (lf 95668786282536) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8781650092566125297862) (lf 891817741525762098) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9224480056519836713138) (lf 765702103586127908) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 107213926793232))) (node (node (node (lf 1335443) (lf 16107044931) (lf 1335443) (lf 1335443)) (node (lf 103915460059301) (lf 136351656640566) (lf 103915460059301) (lf 103915460059301)) (node (lf 14430036119) (lf 122609506025552) (lf 14430036119) (lf 14430036119)) (node (lf 1139548161054572732) (lf 7231970451485188653106) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10035389081661512728584) (lf 1080987068958376032) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 136901614297257) (lf 9150666044325327929434) (lf 136901614297257) (lf 136901614297257)) (node (lf 9445746397716005126304) (lf 7231952413996934955016) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3211559) (lf 909830485801779260) (lf 3211559) (lf 3211559))) (node (node (lf 51131384569877) (lf 981902372551442448) (lf 51131384569877) (lf 51131384569877)) (node (lf 963883583311200390) (lf 1099000914557960212) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13429788193594314408036) (lf 828743702544842772) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3440993) (lf 990906274479308880) (lf 3440993) (lf 3440993))) (node (node (lf 100616656707719) (lf 8264961092519480180776) (lf 100616656707719) (lf 100616656707719)) (node (lf 15101206735) (lf 945857083193573432) (lf 15101206735) (lf 15101206735)) (node (lf 136905641205973) (lf 8117414159328276348964) (lf 136905641205973) (lf 136905641205973)) (lf 123156241842192))) (node (node (node (lf 11074183301) (lf 927848738104918074) (lf 11074183301) (lf 11074183301)) (node (lf 8781505959233624260750) (lf 123159932829786) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9224371956933029675210) (lf 122610311331932) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056383) (lf 7674692312553558081592) (lf 2056383) (lf 2056383))) (node (node (lf 1220629) (lf 774711497837576208) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029098) (lf 1004393985495842824) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892515) (lf 846751503984590856) (lf 1892515) (lf 1892515)) (node (lf 3391803) (lf 7748524331441874059332) (lf 3391803) (lf 3391803))) (node (node (lf 1319067) (lf 8043537106642709839900) (lf 1319067) (lf 1319067)) (node (lf 50033081278475) (lf 90167202013220) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943823) (lf 882786898073387028) (lf 16040943823) (lf 16040943823)) (lf 3285391)) (node (node (lf 7046766631) (lf 9298275998224501112872) (lf 7046766631) (lf 7046766631)) (node (lf 120410819158163) (lf 1004411581708681284) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577880247) (lf 8117504231320823922724) (lf 16577880247) (lf 16577880247)) (lf 963859940924637212))) (node (node (node (lf 1122313) (lf 981897979403911246) (lf 1122313) (lf 1122313)) (node (lf 11216124825265393434640) (lf 8855392031758801862734) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 12839492374438441861204) (lf 7231790284410349322248) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1056865) (lf 891813888537444408) (lf 1056865) (lf 1056865))) (node (node (lf 1761431) (lf 1116987273641295888) (lf 1761431) (lf 1761431)) (node (lf 139100906021021) (lf 1004418174752014344) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852564517) (lf 9002947931467330224136) (lf 7852564517) (lf 7852564517)) (node (lf 3457353) (lf 9002956971651933814852) (lf 3457353) (lf 3457353))) (node (node (lf 6509830173) (lf 138548935098396) (lf 6509830173) (lf 6509830173)) (node (lf 1810629) (lf 1099000915765919782) (lf 1810629) (lf 1810629)) (node (lf 140753663541456) (lf 8117513229723985657876) (lf 140753663541456) (lf 140753663541456)) (lf 3375485)) (node (node (lf 101716168335497) (lf 8265096202707324796972) (lf 101716168335497) (lf 101716168335497)) (node (lf 64327135158293) (lf 909835989198389318) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389615707) (lf 8117414160427787976742) (lf 8389615707) (lf 8389615707)) (lf 1008913530189774888)))) (node (node (node (node (lf 1106053) (lf 1008913530592428078) (lf 1106053) (lf 1106053)) (node (lf 8633913990596238000266) (lf 8043618181331607306286) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16443416725) (lf 111057654505546) (lf 16443416725) (lf 16443416725)) (node (lf 114852675792889672658288700) (lf 7674728333653995716650) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 94568470102148) (lf 1080981569252753494) (lf 94568470102148) (lf 94568470102148)) (node (lf 135801968418983) (lf 9298167936022699835476) (lf 135801968418983) (lf 135801968418983)) (node (lf 1843423) (lf 6789167505832317108232) (lf 1843423) (lf 1843423)) (node (lf 3490077) (lf 7453367414664683094076) (lf 3490077) (lf 3490077))) (node (node (lf 6107389979) (lf 1080963973643681808) (lf 6107389979) (lf 6107389979)) (node (lf 1663171) (lf 1004411578487455764) (lf 1663171) (lf 1663171)) (node (lf 8121032745) (lf 6789167512429386874900) (lf 8121032745) (lf 8121032745)) (node (lf 3539287) (lf 8117504252211544850506) (lf 3539287) (lf 3539287))) (node (node (lf 10773348923200854310916) (lf 9150368779262130241576) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8781650092016033906830) (lf 1004418177570586674) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867109) (lf 7231952429390097743908) (lf 68727597867109) (lf 68727597867109)) (lf 100066497314832))) (node (node (node (lf 1409359877) (lf 837769597188259894) (lf 1409359877) (lf 1409359877)) (node (lf 103365704237220) (lf 136351925076026) (lf 103365704237220) (lf 103365704237220)) (node (lf 16711950551) (lf 1004423677276291154) (lf 16711950551) (lf 16711950551)) (node (lf 1056879) (lf 7305793456577180106802) (lf 1056879) (lf 1056879))) (node (node (lf 3422773267) (lf 1117024662070427760) (lf 3422773267) (lf 3422773267)) (node (lf 1531963) (lf 9298276037806919712880) (lf 1531963) (lf 1531963)) (node (lf 876647) (lf 7748461248061741924360) (lf 876647) (lf 876647)) (node (lf 3326251) (lf 936852083834486844) (lf 3326251) (lf 3326251))) (node (node (lf 12684861595) (lf 1080983764853276688) (lf 12684861595) (lf 12684861595)) (node (lf 5436399685) (lf 1004410480049553444) (lf 5436399685) (lf 5436399685)) (node (lf 13429788191944845590572) (lf 7453331363877431509012) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3539297) (lf 1098992666073202768) (lf 3539297) (lf 3539297))) (node (node (lf 6715398561535624495238) (lf 8855364989270316662824) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 131956429430990) (lf 122607895412792) (lf 131956429430990) (lf 131956429430990)) (node (lf 1135043461982863572) (lf 7674728330355460833316) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 136352529055760))) (node (node (node (lf 2617319431) (lf 963877535123947578) (lf 2617319431) (lf 2617319431)) (node (lf 7583686697) (lf 136354475212896) (lf 7583686697) (lf 7583686697)) (node (lf 9224371956382669815962) (lf 7248609375) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1958079) (lf 9002857885863061717048) (lf 1958079) (lf 1958079))) (node (node (lf 10182981046450943836164) (lf 954855485616750608) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1548349) (lf 1004406080123928584) (lf 1548349) (lf 1548349)) (node (lf 1990851) (lf 8117450172732132589576) (lf 1990851) (lf 1990851)) (node (lf 3350935) (lf 9002902928456405270596) (lf 3350935) (lf 3350935))) (node (node (lf 1269911) (lf 9297915703657241051164) (lf 1269911) (lf 1269911)) (node (lf 14698537163) (lf 1004403883113906214) (lf 14698537163) (lf 14698537163)) (node (lf 16040714415) (lf 8117459186528457113620) (lf 16040714415) (lf 16040714415)) (lf 3228021)) (node (node (lf 3825541157) (lf 8855220876281263800364) (lf 3825541157) (lf 3825541157)) (node (lf 133605361344659) (lf 945863680263340100) (lf 133605361344659) (lf 133605361344659)) (node (lf 9150697582724241866934) (lf 8117513238520078680100) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 1008913529384468508))) (node (node (node (lf 5033517067) (lf 1080977171206242382) (lf 5033517067) (lf 5033517067)) (node (lf 102816619585683) (lf 9150548944137946316878) (lf 102816619585683) (lf 102816619585683)) (node (lf 14832853205) (lf 6125057697579801018376) (lf 14832853205) (lf 14832853205)) (node (lf 17249018097) (lf 7748569360841078079544) (lf 17249018097) (lf 17249018097))) (node (node (lf 14429905047) (lf 954858784151683088) (lf 14429905047) (lf 14429905047)) (node (lf 138551150198940) (lf 74773770788872) (lf 138551150198940) (lf 138551150198940)) (node (lf 15369543845) (lf 74774039298056) (lf 15369543845) (lf 15369543845)) (node (lf 3293515) (lf 107759388131396) (lf 3293515) (lf 3293515))) (node (node (lf 1319069) (lf 8265096193911231774748) (lf 1319069) (lf 1319069)) (node (lf 61028331806795) (lf 891817740988891178) (lf 61028331806795) (lf 61028331806795)) (node (lf 7852679219) (lf 990873288862040084) (lf 7852679219) (lf 7852679219)) (lf 3539325)) (node (node (lf 828755251310133384) (lf 8265123224305089069100) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 64327135043605) (lf 945864779774967878) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980599019) (lf 882796793678037030) (lf 16980599019) (lf 16980599019)) (lf 13087637548)))) (node (node (node (node (lf 1597573) (lf 13087719478) (lf 1597573) (lf 1597573)) (node (lf 4094009387) (lf 8855401021365870575662) (lf 4094009387) (lf 4094009387)) (node (lf 1761367) (lf 1098989367538212938) (lf 1761367) (lf 1761367)) (node (lf 139105067049149) (lf 891806191687614506) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 5301985295) (lf 1135024766928781398) (lf 5301985295) (lf 5301985295)) (node (lf 9076653869361651826838) (lf 8855419057754612645974) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843297) (lf 765686710423339016) (lf 1843297) (lf 1843297)) (node (lf 3522847) (lf 882808888037507132) (lf 3522847) (lf 3522847))) (node (node (lf 14698127515) (lf 1080977167783411728) (lf 14698127515) (lf 14698127515)) (node (lf 15369674949) (lf 1004423673115541524) (lf 15369674949) (lf 15369674949)) (node (lf 7181262891) (lf 6936804515414115024916) (lf 7181262891) (lf 7181262891)) (node (lf 3490139) (lf 111057923014730) (lf 3490139) (lf 3490139))) (node (node (lf 1026913085091496068) (lf 113260972589096) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5436465169) (lf 122607492726834) (lf 5436465169) (lf 5436465169)) (node (lf 13724918087124272316500) (lf 828752498369429540) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 113260637044752))) (node (node (node (lf 4630683653) (lf 963877534855512118) (lf 4630683653) (lf 4630683653)) (node (lf 96218744414351) (lf 136353267253326) (lf 96218744414351) (lf 96218744414351)) (node (lf 2040021) (lf 115461539594322) (lf 2040021) (lf 2040021)) (node (lf 2105595) (lf 891810589734125618) (lf 2105595) (lf 2105595))) (node (node (lf 12013707411) (lf 756690501989793808) (lf 12013707411) (lf 12013707411)) (node (lf 11585104750433446281242) (lf 107764958093380) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1892581) (lf 9002839845076273135624) (lf 1892581) (lf 1892581)) (node (lf 3195187) (lf 9002956967253887303740) (lf 3195187) (lf 3195187))) (node (node (lf 14832345237) (lf 1135030259721961488) (lf 14832345237) (lf 14832345237)) (node (lf 5436399625) (lf 936853736860024868) (lf 5436399625) (lf 5436399625)) (node (lf 7584210991) (lf 846758100785922068) (lf 7584210991) (lf 7584210991)) (node (lf 3342691) (lf 1098993765584830546) (lf 3342691) (lf 3342691))) (node (node (lf 8486322024707295297670) (lf 8265123222106065813544) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102158438020456222141603906) (lf 1004418178241675324) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2023543) (lf 882795694166409252) (lf 2023543) (lf 2023543)) (lf 819744752848519196))) (node (node (node (lf 11208302727) (lf 1080971125435793466) (lf 11208302727) (lf 11208302727)) (node (lf 368681) (lf 138555109113976) (lf 368681) (lf 368681)) (node (lf 53332555816989) (lf 134155384815720) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658067569) (lf 7748515317645549535288) (lf 8658067569) (lf 8658067569))) (node (node (lf 14295474325) (lf 1116985074618007568) (lf 14295474325) (lf 14295474325)) (node (lf 68723570860061) (lf 891817738707189768) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315726437) (lf 7674737322161552801800) (lf 7315726437) (lf 7315726437)) (node (lf 3506497) (lf 7748569367438147846212) (lf 3506497) (lf 3506497))) (node (node (lf 1237135) (lf 95667980976156) (lf 1237135) (lf 1237135)) (node (lf 14027415749) (lf 1004413778718703654) (lf 14027415749) (lf 14027415749)) (node (lf 7584194665) (lf 7748542319452104507412) (lf 7584194665) (lf 7584194665)) (lf 3252619)) (node (node (lf 57728185999397) (lf 116559775957036) (lf 57728185999397) (lf 57728185999397)) (node (lf 8929206032956583854226) (lf 107764958167108) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13872528070710259515448) (lf 1098968476817358884) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 1135014318951071772))) (node (node (node (lf 1663115) (lf 1135020368882270286) (lf 1663115) (lf 1663115)) (node (lf 1089973376620322978) (lf 8855446074954330406990) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 15101305045) (lf 7231862342004387381256) (lf 15101305045) (lf 15101305045)) (node (lf 3219847) (lf 9002947957855609290808) (lf 3219847) (lf 3219847))) (node (node (lf 1515671) (lf 1116988373152940048) (lf 1515671) (lf 1515671)) (node (lf 1564855) (lf 122604674187272) (lf 1564855) (lf 1564855)) (node (lf 7047274535) (lf 6936714443421567451156) (lf 7047274535) (lf 7047274535)) (node (lf 3457359) (lf 8117504250012521594950) (lf 3457359) (lf 3457359))) (node (node (lf 319523) (lf 8855419025868775440412) (lf 319523) (lf 319523)) (node (lf 100949364644900102929432590) (lf 93465468461098) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846332147) (lf 1098959680724369428) (lf 16846332147) (lf 16846332147)) (lf 3441023)) (node (node (lf 90068884532267570048622626) (lf 9150666019036560490540) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 16443416787) (lf 108864469794886) (lf 16443416787) (lf 16443416787)) (node (lf 16846315707) (lf 1098969576328986662) (lf 16846315707) (lf 16846315707)) (lf 1008900885470511148))))) (node (node (node (node (node (lf 155653) (lf 1116999921515298860) (lf 155653) (lf 155653)) (node (lf 129204361732267) (lf 113261375242286) (lf 129204361732267) (lf 129204361732267)) (node (lf 117112149942421) (lf 122608834936902) (lf 117112149942421) (lf 117112149942421)) (node (lf 2072701) (lf 828755797172748330) (lf 2072701) (lf 2072701))) (node (node (lf 11611119755) (lf 1080980466318344227) (lf 11611119755) (lf 11611119755)) (node (lf 31339772796967) (lf 8043744303011894837332) (lf 31339772796967) (lf 31339772796967)) (node (lf 16980353181) (lf 6272640657369000624136) (lf 16980353181) (lf 16980353181)) (node (lf 3457297) (lf 990893080071340088) (lf 3457297) (lf 3457297))) (node (node (lf 1515669) (lf 14362001424) (lf 1515669) (lf 1515669)) (node (lf 1441222253529727008) (lf 1004392886789505044) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 16577781959) (lf 738671709728833556) (lf 16577781959) (lf 16577781959)) (node (lf 3342675) (lf 945864780378947654) (lf 3342675) (lf 3342675))) (node (node (lf 1400995) (lf 9298275991627431346204) (lf 1400995) (lf 1400995)) (node (lf 131405532717255) (lf 1004406082942500914) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315731) (lf 6936741473815424745508) (lf 16846315731) (lf 16846315731)) (lf 107212852920336))) (node (node (node (lf 1204363) (lf 14631329882) (lf 1204363) (lf 1204363)) (node (lf 7315234853) (lf 9298239972726016966702) (lf 7315234853) (lf 7315234853)) (node (lf 14430134471) (lf 114362027933776) (lf 14430134471) (lf 14430134471)) (node (lf 1153060609606975708) (lf 93465736970282) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 13892968591) (lf 1135026963804553306) (lf 13892968591) (lf 13892968591)) (node (lf 8120639529) (lf 9298239994716249522262) (lf 8120639529) (lf 8120639529)) (node (lf 12987084341976450596896) (lf 801715507442368520) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3309861) (lf 891816087292264508) (lf 3309861) (lf 3309861))) (node (node (lf 14698373275) (lf 1080980466318344208) (lf 14698373275) (lf 14698373275)) (node (lf 5839118407) (lf 122605479493652) (lf 5839118407) (lf 5839118407)) (node (lf 15772246187) (lf 7748461254658811691028) (lf 15772246187) (lf 15772246187)) (node (lf 3318163) (lf 945870278205522000) (lf 3318163) (lf 3318163))) (node (node (lf 100617059377319) (lf 136350717116456) (lf 100617059377319) (lf 100617059377319)) (node (lf 6510223377) (lf 1004410481391730744) (lf 6510223377) (lf 6510223377)) (node (lf 139104664576213) (lf 7453331372673524531236) (lf 139104664576213) (lf 139104664576213)) (lf 117660831105040))) (node (node (node (lf 1220741) (lf 1135007172595253302) (lf 1220741) (lf 1220741)) (node (lf 1071961176664260774) (lf 123159664394326) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 67626072694859) (lf 120953259155548) (lf 67626072694859) (lf 67626072694859)) (node (lf 2056439) (lf 1098976173398786098) (lf 2056439) (lf 2056439))) (node (node (lf 14161240211) (lf 1008892084880637968) (lf 14161240211) (lf 14161240211)) (node (lf 102816351084699) (lf 860277697908342792) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925351) (lf 7748479262460251439112) (lf 1925351) (lf 1925351)) (node (lf 3522871) (lf 1098981670956892220) (lf 3522871) (lf 3522871))) (node (node (lf 221207) (lf 6715371533333206204444) (lf 221207) (lf 221207)) (node (lf 7047094281) (lf 90166933577764) (lf 7047094281) (lf 7047094281)) (node (lf 16175194343) (lf 7748515297854340235284) (lf 16175194343) (lf 16175194343)) (lf 3260781)) (node (node (lf 57727112241189) (lf 9298167911833444024360) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410953392339) (lf 1099000917242314812) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712130775) (lf 8117477209723059650596) (lf 16712130775) (lf 16712130775)) (lf 927848736091652124))) (node (node (node (lf 13355901063) (lf 954876383787122766) (lf 13355901063) (lf 13355901063)) (node (lf 925737) (lf 7896161339924160348238) (lf 925737) (lf 925737)) (node (lf 53332555767837) (lf 6124985639985762959368) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056889) (lf 7674737348549831868472) (lf 1056889) (lf 1056889))) (node (node (lf 1237139) (lf 981879282806915088) (lf 1237139) (lf 1237139)) (node (lf 11658900734477227884572) (lf 936853734980976648) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 7315693637) (lf 9002902895471056437256) (lf 7315693637) (lf 7315693637)) (node (lf 3260741) (lf 8117513256112264724548) (lf 3260741) (lf 3260741))) (node (node (lf 8191210140627507527822) (lf 123155772080156) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1810635) (lf 122606687420454) (lf 1810635) (lf 1810635)) (node (lf 17181843694) (lf 936830093333495828) (lf 17181843694) (lf 17181843694)) (lf 3539321)) (node (node (lf 57728185999369) (lf 138550008840236) (lf 57728185999369) (lf 57728185999369)) (node (lf 51132995624981) (lf 122608700719172) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712114361) (lf 8117396146029278461990) (lf 16712114361) (lf 16712114361)) (lf 954870334661230632)))) (node (node (node (node (lf 155659) (lf 878304193596047406) (lf 155659) (lf 155659)) (node (lf 6862972516324592599178) (lf 136351119769646) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14832803989) (lf 945866978798223434) (lf 14832803989) (lf 14832803989)) (node (lf 68727329235005) (lf 846770195682263082) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1286277) (lf 981902379597906006) (lf 1286277) (lf 1286277)) (node (lf 135802102669491) (lf 9298140914424935563348) (lf 135802102669491) (lf 135802102669491)) (node (lf 778331) (lf 747672311913824264) (lf 778331) (lf 778331)) (node (lf 3326229) (lf 1098979471933636664) (lf 3326229) (lf 3326229))) (node (node (lf 828750302433935496) (lf 16643981328) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 680003) (lf 1004406080929234964) (lf 680003) (lf 680003)) (node (lf 7047274537) (lf 6936723450620822208532) (lf 7047274537) (lf 7047274537)) (node (lf 3424599) (lf 108858899759174) (lf 3424599) (lf 3424599))) (node (node (lf 10773348923201055662114) (lf 7822203205952626606120) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 8191291231262545068174) (lf 1004411580500721714) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2007157) (lf 765702103854563364) (lf 2007157) (lf 2007157)) (lf 107214061027344))) (node (node (node (lf 1597587) (lf 16107724912) (lf 1597587) (lf 1597587)) (node (lf 11611234469) (lf 138550679928886) (lf 11611234469) (lf 11611234469)) (node (lf 9076798001593970114710) (lf 1098992671106433104) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153060609204125884) (lf 8117414167024857743410) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1204243) (lf 1117015865977405536) (lf 1204243) (lf 1204243)) (node (lf 16711622839) (lf 9298239996915272777818) (lf 16711622839) (lf 16711622839)) (node (lf 843877) (lf 7305739390291907379208) (lf 843877) (lf 843877)) (node (lf 3227943) (lf 9002920938456868274236) (lf 3227943) (lf 3227943))) (node (node (lf 10478164998020239958042) (lf 1008923970718318608) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1035941177349128326) (lf 1004393987374891044) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 110016824881924623630630956) (lf 9002839851673342902292) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3473761) (lf 9003002014245277368400) (lf 3473761) (lf 3473761))) (node (node (lf 127005875314855) (lf 9297978760649094119464) (lf 127005875314855) (lf 127005875314855)) (node (lf 16174948559) (lf 990893079467360312) (lf 16174948559) (lf 16174948559)) (node (lf 139104664461525) (lf 846766896878944292) (lf 139104664461525) (lf 139104664461525)) (lf 123158389325840))) (node (node (node (lf 13221666949) (lf 954865386523361338) (lf 13221666949) (lf 13221666949)) (node (lf 385069) (lf 131956025983066) (lf 385069) (lf 385069)) (node (lf 8191345281055680184474) (lf 1098999263142862940) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2023663) (lf 8117414170323392626744) (lf 2023663) (lf 2023663))) (node (node (lf 1243008891726479364) (lf 783718697226534928) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 9224227824150620029082) (lf 1004400582565707784) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990891) (lf 9002857859474782650376) (lf 1990891) (lf 1990891)) (node (lf 3522875) (lf 8117459212916736180292) (lf 3522875) (lf 3522875))) (node (node (lf 1319055) (lf 8264898035527627112476) (lf 1319055) (lf 1319055)) (node (lf 12175328519692063694914) (lf 1098968476817285156) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943791) (lf 9002893894868871446548) (lf 16040943791) (lf 16040943791)) (lf 3482023)) (node (node (lf 31338833174537) (lf 95669054717996) (lf 31338833174537) (lf 31338833174537)) (node (lf 133605361377491) (lf 909834889686761540) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781975) (lf 936838889426518052) (lf 16577781975) (lf 16577781975)) (lf 963877533110681628))) (node (node (node (lf 11342520455) (lf 981897981551394894) (lf 11342520455) (lf 11342520455)) (node (lf 1466419) (lf 9150539936938691559502) (lf 1466419) (lf 1466419)) (node (lf 15101305051) (lf 7305577260705321746440) (lf 15101305051) (lf 15101305051)) (node (lf 17249050873) (lf 9002902921859335503928) (lf 17249050873) (lf 17249050873))) (node (node (lf 12282159251) (lf 1135001672419213328) (lf 12282159251) (lf 12282159251)) (node (lf 139100905906333) (lf 990866691188293640) (lf 139100905906333) (lf 139100905906333)) (node (lf 6778560549) (lf 8117513223126915891208) (lf 6778560549) (lf 6778560549)) (node (lf 3162443) (lf 990899677141106756) (lf 3162443) (lf 3162443))) (node (node (lf 270353) (lf 9150422815860589019164) (lf 270353) (lf 270353)) (node (lf 120960239354052) (lf 1004406082405629994) (lf 120960239354052) (lf 120960239354052)) (node (lf 17181843664) (lf 945837292588253204) (lf 17181843664) (lf 17181843664)) (lf 3391869)) (node (node (lf 101716168319113) (lf 8855392013067104190508) (lf 101716168319113) (lf 101716168319113)) (node (lf 64327672045637) (lf 909835982755938374) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389615675) (lf 846767996390572070) (lf 8389615675) (lf 8389615675)) (lf 1080956280485314600)))) (node (node (node (node (lf 1138821) (lf 1080971124630487086) (lf 1138821) (lf 1138821)) (node (lf 8633913991695749628042) (lf 8264979110216524578862) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 134705007206549) (lf 122609103339594) (lf 134705007206549) (lf 134705007206549)) (node (lf 114852675792889672121417788) (lf 882798992432857130) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1171471) (lf 1080981571400237142) (lf 1171471) (lf 1171471)) (node (lf 7010591510958326464662) (lf 9150666041026793046100) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827035) (lf 6936741458422261956616) (lf 1827035) (lf 1827035)) (node (lf 3522845) (lf 7674728343549600366652) (lf 3522845) (lf 3522845))) (node (node (lf 10537361555) (lf 1080966172666970128) (lf 10537361555) (lf 10537361555)) (node (lf 1728707) (lf 1004413777510744084) (lf 1728707) (lf 1728707)) (node (lf 108807751488355205487820840) (lf 6936741465019331723284) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3359067) (lf 9002947967751213940810) (lf 3359067) (lf 3359067))) (node (node (lf 125905692598437) (lf 9297942731852075089960) (lf 125905692598437) (lf 125905692598437)) (node (lf 1712209) (lf 1004423675128807474) (lf 1712209) (lf 1712209)) (node (lf 68727597867093) (lf 7305739405685070168100) (lf 68727597867093) (lf 68727597867093)) (lf 107214597963792))) (node (node (node (lf 2483101701) (lf 927841589735833654) (lf 2483101701) (lf 2483101701)) (node (lf 1433647) (lf 138550948364346) (lf 1433647) (lf 1433647)) (node (lf 1843415) (lf 115461539561554) (lf 1843415) (lf 1843415)) (node (lf 1007727) (lf 882803390479368242) (lf 1007727) (lf 1007727))) (node (node (lf 5570453523) (lf 1135039058432458864) (lf 5570453523) (lf 5570453523)) (node (lf 33539064487979) (lf 105013293342740) (lf 33539064487979) (lf 33539064487979)) (node (lf 942183) (lf 8117396129536604045320) (lf 942183) (lf 942183)) (node (lf 3359023) (lf 9002947960054632546364) (lf 3359023) (lf 3359023))) (node (node (lf 10805813397) (lf 1135026961187029008) (lf 10805813397) (lf 10805813397)) (node (lf 7047012421) (lf 891817740586237988) (lf 7047012421) (lf 7047012421)) (node (lf 13429788193594314358828) (lf 7674692292762348781588) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3162467) (lf 990907373722501202) (lf 3162467) (lf 3162467))) (node (node (lf 8486322024707362447522) (lf 8265096200508301541416) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 50033618231379) (lf 882808887433527356) (lf 50033618231379) (lf 50033618231379)) (node (lf 1117027414004498644) (lf 7748515306650433257508) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 138549404860432))) (node (node (node (lf 4765048839) (lf 981886984287633466) (lf 4765048839) (lf 4765048839)) (node (lf 385041) (lf 138553498501216) (lf 385041) (lf 385041)) (node (lf 1810525) (lf 14966161512) (lf 1810525) (lf 1810525)) (node (lf 1827007) (lf 7305793459875714990136) (lf 1827007) (lf 1827007))) (node (node (lf 10537312403) (lf 963862685005709328) (lf 10537312403) (lf 10537312403)) (node (lf 4094124077) (lf 882810539452432392) (lf 4094124077) (lf 4094124077)) (node (lf 1990819) (lf 882780300735184904) (lf 1990819) (lf 1990819)) (node (lf 3375425) (lf 8117477227315245695044) (lf 3375425) (lf 3375425))) (node (node (lf 1269903) (lf 94568469331996) (lf 1269903) (lf 1269903)) (node (lf 15772278987) (lf 1004406082137194534) (lf 15772278987) (lf 15772278987)) (node (lf 8855513644349823500462) (lf 891794097059708948) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3277173)) (node (node (lf 2751766537) (lf 9297942734051098345516) (lf 2751766537) (lf 2751766537)) (node (lf 8929206034056162730178) (lf 1004418178778546244) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2039929) (lf 990882084955062308) (lf 2039929) (lf 2039929)) (lf 1080971123422527516))) (node (node (node (lf 1171595) (lf 1080977173353726030) (lf 1171595) (lf 1171595)) (node (lf 133602945163411) (lf 9298122896727891165262) (lf 133602945163411) (lf 133602945163411)) (node (lf 139103053766869) (lf 6272631650169745866760) (lf 139103053766869) (lf 139103053766869)) (node (lf 17249018081) (lf 8117504242315940200504) (lf 17249018081) (lf 17249018081))) (node (node (lf 1237141) (lf 963865983540641808) (lf 1237141) (lf 1237141)) (node (lf 1135011022429847708) (lf 122604674154504) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 134155788124324) (lf 1098953083654569992) (lf 134155788124324) (lf 134155788124324)) (node (lf 3342667) (lf 1098986069003403332) (lf 3342667) (lf 3342667))) (node (node (lf 15100813469) (lf 8855392004271011168284) (lf 15100813469) (lf 15100813469)) (node (lf 61028197556295) (lf 990885382885965866) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986896979) (lf 9003001981259928535060) (lf 7986896979) (lf 7986896979)) (lf 3359103)) (node (node (lf 101166412513416) (lf 9298140892434703007788) (lf 101166412513416) (lf 101166412513416)) (node (lf 12544200348022960848916) (lf 1004418178912763974) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16980599003) (lf 936839988938145830) (lf 16980599003) (lf 16980599003)) (lf 878304193461829676)))) (node (node (node (node (lf 1138823) (lf 13087752250) (lf 1138823) (lf 1138823)) (node (lf 7315234859) (lf 8855419035764380090414) (lf 7315234859) (lf 7315234859)) (node (lf 65426780905495) (lf 945870283775557712) (lf 65426780905495) (lf 65426780905495)) (node (lf 141304224719069) (lf 891806191956049962) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 11745222795) (lf 1008926176385433690) (lf 11745222795) (lf 11745222795)) (node (lf 9076653868811560468630) (lf 9150566962934502342742) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12987084341976450695248) (lf 765686710691774472) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3178789) (lf 882808888305942588) (lf 3178789) (lf 3178789))) (node (node (lf 12550627475) (lf 1117005965339246608) (lf 12550627475) (lf 12550627475)) (node (lf 14295801989) (lf 81370840555540) (lf 14295801989) (lf 14295801989)) (node (lf 16040943819) (lf 7231952420594004721684) (lf 16040943819) (lf 16040943819)) (node (lf 3539291) (lf 1098989367538286666) (lf 3539291) (lf 3539291))) (node (node (lf 1026915284114751620) (lf 116559507521576) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 62128917192783) (lf 105015306715186) (lf 62128917192783) (lf 62128917192783)) (node (lf 13724936101522781798484) (lf 828752498637864996) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 113262784528400))) (node (node (node (lf 4630814725) (lf 981884785264377910) (lf 4630814725) (lf 4630814725)) (node (lf 131403384971431) (lf 119860995244116) (lf 131403384971431) (lf 131403384971431)) (node (lf 2040033) (lf 115455969452114) (lf 2040033) (lf 2040033)) (node (lf 2105591) (lf 9002902918560800620594) (lf 2105591) (lf 2105591))) (node (node (lf 14161191059) (lf 783712100156669968) (lf 14161191059) (lf 14161191059)) (node (lf 11585104750433446215706) (lf 115461539487826) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1925349) (lf 7231970428395444469768) (lf 1925349) (lf 1925349)) (node (lf 3326259) (lf 990895279094595644) (lf 3326259) (lf 3326259))) (node (node (lf 121508719730837) (lf 1117024657037197328) (lf 121508719730837) (lf 121508719730837)) (node (lf 7047012361) (lf 1004417077119418404) (lf 7047012361) (lf 7047012361)) (node (lf 7449960527) (lf 846758101054357524) (lf 7449960527) (lf 7449960527)) (node (lf 3211625) (lf 120953527664732) (lf 3211625) (lf 3211625))) (node (node (lf 1384489) (lf 8855419032465845207080) (lf 1384489) (lf 1384489)) (node (lf 102157552558725185994768402) (lf 1004423675799896124) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147495) (lf 9002893903664964468772) (lf 8121147495) (lf 8121147495)) (lf 878301993364799516))) (node (node (node (lf 13355786375) (lf 1116999922454822970) (lf 13355786375) (lf 13355786375)) (node (lf 368657) (lf 8855392018564662329398) (lf 368657) (lf 368657)) (node (lf 68725718605909) (lf 134153237332076) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658067553) (lf 8117450199120411656248) (lf 8658067553) (lf 8658067553))) (node (node (lf 14295408773) (lf 1134999473395925008) (lf 14295408773) (lf 14295408773)) (node (lf 4094009373) (lf 891787499385962504) (lf 4094009373) (lf 4094009373)) (node (lf 7852597349) (lf 7748524298456525225992) (lf 7852597349) (lf 7852597349)) (node (lf 3522881) (lf 8117504248913009967172) (lf 3522881) (lf 3522881))) (node (node (lf 1564823) (lf 8855220867485170778140) (lf 1564823) (lf 1564823)) (node (lf 14832771275) (lf 1004417077253636134) (lf 14832771275) (lf 14832771275)) (node (lf 8657969261) (lf 909808495569223700) (lf 8657969261) (lf 8657969261)) (lf 3375481)) (node (node (lf 57727112224777) (lf 119858310889516) (lf 57727112224777) (lf 57727112224777)) (node (lf 8929206034056095482002) (lf 107759119622212) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710259417144) (lf 1098968476817391652) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 13087604776))) (node (node (node (lf 11476787339) (lf 963886879429279828) (lf 11476787339) (lf 11476787339)) (node (lf 1089971177395601554) (lf 9150593980134220103758) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16980386013) (lf 7305649318299359805448) (lf 16980386013) (lf 16980386013)) (node (lf 3252619) (lf 8117513249515194957880) (lf 3252619) (lf 3252619))) (node (node (lf 10805747849) (lf 12214255632) (lf 10805747849) (lf 10805747849)) (node (lf 1564847) (lf 1098983321566609416) (lf 1564847) (lf 1564847)) (node (lf 7986798663) (lf 7231862348601457147924) (lf 7986798663) (lf 7986798663)) (node (lf 3490127) (lf 936857581124190278) (lf 3490127) (lf 3490127))) (node (node (lf 352291) (lf 9298140883638609985564) (lf 352291) (lf 352291)) (node (lf 114912858300615) (lf 122606955855914) (lf 114912858300615) (lf 114912858300615)) (node (lf 16443662547) (lf 6789149506826970382372) (lf 16443662547) (lf 16443662547)) (lf 3506559)) (node (node (lf 90068884478223274941366282) (lf 9298239971626505338924) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295916693) (lf 108858631249990) (lf 14295916693) (lf 14295916693)) (node (lf 16846250203) (lf 6936804527508742930474) (lf 16846250203) (lf 16846250203)) (lf 1008913530458210348))))) (node (node (node (node (node (lf 286725) (lf 11678277678) (lf 286725) (lf 286725)) (node (lf 102815948431499) (lf 119858445107246) (lf 102815948431499) (lf 102815948431499)) (node (lf 134704470319253) (lf 1098987168514957382) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727732019293) (lf 9002839863767970807850) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1286283) (lf 1080980469741125716) (lf 1286283) (lf 1286283)) (node (lf 11437512781245968695318) (lf 8265105231896812109908) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 9298167940976811344028) (lf 6789149491433807593480) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3178773) (lf 990893080339775544) (lf 3178773) (lf 3178773))) (node (node (lf 1319049) (lf 14630469648) (lf 1319049) (lf 1319049)) (node (lf 565315) (lf 1004393986301149204) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 738671709997269012) (lf 16577781927) (lf 16577781927)) (node (lf 3424597) (lf 9002956972751445442630) (lf 3424597) (lf 3424597))) (node (node (lf 1466531) (lf 6420241649148895789096) (lf 1466531) (lf 1466531)) (node (lf 113813078204559) (lf 882810542271004722) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315699) (lf 7305676355290286866468) (lf 16846315699) (lf 16846315699)) (lf 107213658325008))) (node (node (node (lf 1335435) (lf 15033720928) (lf 1335435) (lf 1335435)) (node (lf 7315365933) (lf 116560447045686) (lf 7315365933) (lf 7315365933)) (node (lf 16577650899) (lf 122609505992784) (lf 16577650899) (lf 16577650899)) (node (lf 1153060609606975676) (lf 1098971775352274986) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 927837190347636870) (lf 1135026965952036954) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1405189058262908968) (lf 8855446081551400173658) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 15101305041) (lf 9002812823478508863496) (lf 15101305041) (lf 15101305041)) (node (lf 3326245) (lf 891816087560699964) (lf 3326245) (lf 3326245))) (node (node (lf 8043618171440365453450) (lf 1117009263874179088) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 127008023109831) (lf 1098983322371915796) (lf 127008023109831) (lf 127008023109831)) (node (lf 1126030764498567338) (lf 8117396136133673811988) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3375457) (lf 9002956978249003581520) (lf 3375457) (lf 3375457))) (node (node (lf 96218610196615) (lf 138549740404776) (lf 96218610196615) (lf 96218610196615)) (node (lf 7583965201) (lf 1004411580903374904) (lf 7583965201) (lf 7583965201)) (node (lf 139104933028069) (lf 7674692301558441803812) (lf 139104933028069) (lf 139104933028069)) (lf 119857706909712))) (node (node (node (lf 1351813) (lf 1135014320695902262) (lf 1351813) (lf 1351813)) (node (lf 1071961176664260750) (lf 131955757547606) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 104576584825608357357961242) (lf 122610311299164) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056431) (lf 7231970454783723536440) (lf 2056431) (lf 2056431))) (node (node (lf 14161436819) (lf 1080949679992307728) (lf 14161436819) (lf 14161436819)) (node (lf 138001260109995) (lf 738665112055087112) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990887) (lf 8117414143935113560072) (lf 1990887) (lf 1990887)) (node (lf 3277113) (lf 1098981670956924988) (lf 3277113) (lf 3277113))) (node (node (lf 188431) (lf 7600815248872875294748) (lf 188431) (lf 188431)) (node (lf 1477237857751449608) (lf 122606553202724) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 16175194319) (lf 8117450179329202356244) (lf 16175194319) (lf 16175194319)) (lf 3309933)) (node (node (lf 3825541159) (lf 9150666016837537234984) (lf 3825541159) (lf 3825541159)) (node (lf 118211795902611) (lf 891820491177246788) (lf 118211795902611) (lf 118211795902611)) (node (lf 16712130743) (lf 909817291662245924) (lf 16712130743) (lf 16712130743)) (lf 954852741669879836))) (node (node (node (lf 13356032135) (lf 963883580894396494) (lf 13356032135) (lf 13356032135)) (node (lf 7583637521) (lf 8043735292514105196622) (lf 7583637521) (lf 7583637521)) (node (lf 68725987057693) (lf 6789068426640514777096) (lf 68725987057693) (lf 68725987057693)) (node (lf 8657969249) (lf 7748524324844804292664) (lf 8657969249) (lf 8657969249))) (node (node (lf 1237127) (lf 1008900880973791248) (lf 1237127) (lf 1237127)) (node (lf 103916399599773) (lf 1004417075240370184) (lf 103916399599773) (lf 103916399599773)) (node (lf 7315693605) (lf 936823496263729160) (lf 7315693605) (lf 7315693605)) (node (lf 3293509) (lf 945863680867319876) (lf 3293509) (lf 3293509))) (node (node (lf 2214830097) (lf 131951865233436) (lf 2214830097) (lf 2214830097)) (node (lf 1712325) (lf 105014501408806) (lf 1712325) (lf 1712325)) (node (lf 16175186128) (lf 936830093601931284) (lf 16175186128) (lf 16175186128)) (lf 3187075)) (node (node (lf 101716168335525) (lf 9297996777246626889772) (lf 101716168335525) (lf 101716168335525)) (node (lf 64327135158341) (lf 1098986069003329604) (lf 64327135158341) (lf 64327135158341)) (node (lf 17249018041) (lf 828753597881057318) (lf 17249018041) (lf 17249018041)) (lf 963877533915988008)))) (node (node (node (node (lf 286739) (lf 927848737299611694) (lf 286739) (lf 286739)) (node (lf 8633913991695816810658) (lf 138550143057966) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 16443416773) (lf 990902975072010314) (lf 16443416773) (lf 16443416773)) (node (lf 68726792364093) (lf 9002857878166480322602) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1417349) (lf 1008923975214694486) (lf 1417349) (lf 1417349)) (node (lf 135802102669479) (lf 8855446078252865290324) (lf 135802102669479) (lf 135802102669479)) (node (lf 778327) (lf 747672312182259720) (lf 778327) (lf 778327)) (node (lf 3375389) (lf 1098979471933669432) (lf 3375389) (lf 3375389))) (node (node (lf 3959660571) (lf 16912449552) (lf 3959660571) (lf 3959660571)) (node (lf 1614019) (lf 882786897200971796) (lf 1614019) (lf 1614019)) (node (lf 8121032805) (lf 747678908983590932) (lf 8121032805) (lf 8121032805)) (node (lf 3473751) (lf 1098987168515031110) (lf 3473751) (lf 3473751))) (node (node (lf 88255274378863047984037892) (lf 8264925063722461151272) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8781650092566125297806) (lf 909832140035276850) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727597867123) (lf 9002812838871671652388) (lf 68727597867123) (lf 68727597867123)) (lf 1335312))) (node (node (node (lf 7158066364012550996100) (lf 16912769148) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12684992683) (lf 123157785346106) (lf 12684992683) (lf 12684992683)) (node (lf 15101255893) (lf 1099000918584492112) (lf 15101255893) (lf 15101255893)) (node (lf 1056891) (lf 846774593460338738) (lf 1056891) (lf 1056891))) (node (node (lf 3422724115) (lf 1135030262339436640) (lf 3422724115) (lf 3422724115)) (node (lf 16711622825) (lf 9150666047623862812768) (lf 16711622825) (lf 16711622825)) (node (lf 876645) (lf 7453313342881852227592) (lf 876645) (lf 876645)) (node (lf 3162411) (lf 8117504244514963456060) (lf 3162411) (lf 3162411))) (node (node (lf 10478164998020239958036) (lf 1080981565829988368) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1035945575395639430) (lf 1004403882979688484) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13429734148749317144620) (lf 7231970434992514236436) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3490145) (lf 114356457898064) (lf 3490145) (lf 3490145))) (node (node (lf 127004935774343) (lf 9150422822457658785832) (lf 127004935774343) (lf 127004935774343)) (node (lf 132506252353743) (lf 1004423675531460664) (lf 132506252353743) (lf 132506252353743)) (node (lf 9298276040563618513108) (lf 846766897147379748) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 131952334995472))) (node (node (node (lf 13221798021) (lf 954870335869190202) (lf 13221798021) (lf 13221798021)) (node (lf 7583686701) (lf 138553095848026) (lf 7583686701) (lf 7583686701)) (node (lf 9224371956933029675162) (lf 1099000919389798492) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023647) (lf 846777891995222072) (lf 2023647) (lf 2023647))) (node (node (lf 10182981046450943836164) (lf 11274616848) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9224227824150619963546) (lf 860288693024784392) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925315) (lf 7305793433487435923464) (lf 1925315) (lf 1925315)) (node (lf 3178813) (lf 891820485338775620) (lf 3178813) (lf 3178813))) (node (node (lf 1564833) (lf 8855193845887406506012) (lf 1564833) (lf 1564833)) (node (lf 12175328513094792527882) (lf 1099000915631702052) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040911055) (lf 7674737328758622568468) (lf 16040911055) (lf 16040911055)) (lf 3178869)) (node (node (lf 57728185999399) (lf 8043564137036567134252) (lf 57728185999399) (lf 57728185999399)) (node (lf 120410953375891) (lf 909834883244310596) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577781943) (lf 936838889694953508) (lf 16577781943) (lf 16577781943)) (lf 981874339434151964))) (node (node (node (lf 11342520453) (lf 1008919577168183374) (lf 11342520453) (lf 11342520453)) (node (lf 11289920813158002606098) (lf 9298113889528636407886) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 139103322218715) (lf 666607518621007880) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249050865) (lf 7674755362948341383224) (lf 17249050865) (lf 17249050865))) (node (node (lf 14429642899) (lf 11677319184) (lf 14429642899) (lf 14429642899)) (node (lf 103916332482716) (lf 1004423672310235144) (lf 103916332482716) (lf 103916332482716)) (node (lf 16443547845) (lf 990866691792273416) (lf 16443547845) (lf 16443547845)) (node (lf 3244363) (lf 990899677409542212) (lf 3244363) (lf 3244363))) (node (node (lf 6509830161) (lf 9297996768450533867548) (lf 6509830161) (lf 6509830161)) (node (lf 1695823) (lf 882810541734133802) (lf 1695823) (lf 1695823)) (node (lf 1990771) (lf 945837292856688660) (lf 1990771) (lf 1990771)) (lf 3416479)) (node (node (lf 101166412513444) (lf 9298113870836938735660) (lf 101166412513444) (lf 101166412513444)) (node (lf 51132995510293) (lf 936857586962661446) (lf 51132995510293) (lf 51132995510293)) (node (lf 8255135803) (lf 9002857875967457067046) (lf 8255135803) (lf 8255135803)) (lf 1116999921246863400)))) (node (node (node (node (lf 1204357) (lf 1116999921649516590) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 8855274920576303972398) (lf 1417261) (lf 1417261)) (node (lf 134704470204565) (lf 111057922941002) (lf 134704470204565) (lf 134704470204565)) (node (lf 139105067245789) (lf 882798992701292586) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3154255887) (lf 1117010368419266646) (lf 3154255887) (lf 3154255887)) (node (lf 9076653869361651925158) (lf 9298239993616737894484) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827031) (lf 7231889363602151653384) (lf 1827031) (lf 1827031)) (node (lf 3359007) (lf 7748515319844572790844) (lf 3359007) (lf 3359007))) (node (node (lf 10537361547) (lf 954876376337989648) (lf 10537361547) (lf 10537361547)) (node (lf 1613893) (lf 1004417076045676564) (lf 1613893) (lf 1613893)) (node (lf 7315742795) (lf 7231889370199221420052) (lf 7315742795) (lf 7315742795)) (node (lf 3391835) (lf 990902975675990090) (lf 3391835) (lf 3391835))) (node (node (lf 774711505958748292) (lf 100066832859176) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 6510223439) (lf 105015306682418) (lf 6510223439) (lf 6510223439)) (node (lf 112434676557187077582389332) (lf 7674674287159932289060) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 102265520603152))) (node (node (node (lf 4630585349) (lf 927848737836482614) (lf 4630585349) (lf 4630585349)) (node (lf 3154468903) (lf 123159127523406) (lf 3154468903) (lf 3154468903)) (node (lf 2040023) (lf 115455701016658) (lf 2040023) (lf 2040023)) (node (lf 974959) (lf 882803390747803698) (lf 974959) (lf 974959))) (node (node (lf 10134659219) (lf 1135039060579942512) (lf 10134659219) (lf 10134659219)) (node (lf 33539064487963) (lf 105015306608690) (lf 33539064487963) (lf 33539064487963)) (node (lf 942187) (lf 828737105206640648) (lf 942187) (lf 942187)) (node (lf 3244337) (lf 8117513251714218213436) (lf 3244337) (lf 3244337))) (node (node (lf 12684894365) (lf 1080987063388209168) (lf 12684894365) (lf 12684894365)) (node (lf 4765294601) (lf 891802892548751396) (lf 4765294601) (lf 4765294601)) (node (lf 1957999) (lf 7748479269057321205780) (lf 1957999) (lf 1957999)) (node (lf 3228003) (lf 9003002015344788996178) (lf 3228003) (lf 3228003))) (node (node (lf 8486285992611741450374) (lf 8855392010868080934952) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 63228026216531) (lf 1004410481660166204) (lf 63228026216531) (lf 63228026216531)) (node (lf 1135041812513980628) (lf 8117450188125295378468) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 138551552344080))) (node (node (node (lf 9597689991) (lf 1008913531397734458) (lf 9597689991) (lf 9597689991)) (node (lf 925743) (lf 136355548954736) (lf 925743) (lf 925743)) (node (lf 53332555817045) (lf 134153237332072) (lf 53332555817045) (lf 53332555817045)) (node (lf 9445859000902036996286) (lf 7453367412465659838520) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14295408787) (lf 1008898681950502928) (lf 14295408787) (lf 14295408787)) (node (lf 4094124061) (lf 882780300131205128) (lf 4094124061) (lf 4094124061)) (node (lf 8929278100447367282850) (lf 882780301003620360) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408193) (lf 909834883848290372) (lf 3408193) (lf 3408193))) (node (node (lf 1564827) (lf 8043555121041219354652) (lf 1564827) (lf 1564827)) (node (lf 14698504331) (lf 1004410480183771174) (lf 14698504331) (lf 14698504331)) (node (lf 1974385) (lf 9002902902068126203924) (lf 1974385) (lf 1974385)) (lf 3309941)) (node (node (lf 7046766629) (lf 100067101294636) (lf 7046766629) (lf 7046766629)) (node (lf 8043744303020015894674) (lf 990899676537126980) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 66528306077753) (lf 990882085223497764) (lf 66528306077753) (lf 66528306077753)) (lf 1116999920441557020))) (node (node (node (lf 1269899) (lf 1117005970372755534) (lf 1269899) (lf 1269899)) (node (lf 133603213598867) (lf 8265123242996786741326) (lf 133603213598867) (lf 133603213598867)) (node (lf 16980353243) (lf 6789140484234552836104) (lf 16980353243) (lf 16980353243)) (node (lf 17248952545) (lf 936849884542795832) (lf 17248952545) (lf 17248952545))) (node (node (lf 12416376969) (lf 1008901980485435408) (lf 12416376969) (lf 12416376969)) (node (lf 138551150084252) (lf 105012488142856) (lf 138551150084252) (lf 138551150084252)) (node (lf 1892455) (lf 1098953083654602760) (lf 1892455) (lf 1892455)) (node (lf 3359055) (lf 1098986069003436100) (lf 3359055) (lf 3359055))) (node (node (lf 1843361) (lf 9298113862040845713436) (lf 1843361) (lf 1843361)) (node (lf 100948774286038799349235726) (lf 1004423674591936554) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7718199347) (lf 81371109064724) (lf 7718199347) (lf 7718199347)) (lf 3383707)) (node (node (lf 101166412497032) (lf 8855446056262632734764) (lf 101166412497032) (lf 101166412497032)) (node (lf 14832804051) (lf 990900776048754758) (lf 14832804051) (lf 14832804051)) (node (lf 16980598971) (lf 990883184466690086) (lf 16980598971) (lf 16980598971)) (lf 954870334929666092)))) (node (node (node (node (lf 1204359) (lf 13826023502) (lf 1204359) (lf 1204359)) (node (lf 59926403964965) (lf 9298140893534214635566) (lf 59926403964965) (lf 59926403964965)) (node (lf 12618104422856248672326) (lf 1004418179583852624) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 141304224719037) (lf 909820590197129258) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 13892706443) (lf 1080983768276009050) (lf 13892706443) (lf 13892706443)) (node (lf 1515577) (lf 9298140915524447191126) (lf 1515577) (lf 1515577)) (node (lf 12986944728738600452128) (lf 6789203534629336137736) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3195173) (lf 9002893916859104002108) (lf 3195173) (lf 3195173))) (node (node (lf 14698111123) (lf 1135020364117164048) (lf 14698111123) (lf 14698111123)) (node (lf 15369543813) (lf 122605479460884) (lf 15369543813) (lf 15369543813)) (node (lf 16040943787) (lf 7305739396888977145876) (lf 16040943787) (lf 16040943787)) (node (lf 3244381) (lf 1098989367538319434) (lf 3244381) (lf 3244381))) (node (node (lf 1368103) (lf 117659019165736) (lf 1368103) (lf 1368103)) (node (lf 53331750412305) (lf 122607492759602) (lf 53331750412305) (lf 53331750412305)) (node (lf 13724936103172250566740) (lf 9002839860469435924516) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 116559171977232))) (node (node (node (lf 1122437) (lf 981891933365026870) (lf 1122437) (lf 1122437)) (node (lf 131403384971407) (lf 123159530176596) (lf 131403384971407) (lf 131403384971407)) (node (lf 136354475983060) (lf 122609640243282) (lf 136354475983060) (lf 136354475983060)) (node (lf 2105583) (lf 9002920932959310135346) (lf 2105583) (lf 2105583))) (node (node (lf 12013723795) (lf 10469212176) (lf 12013723795) (lf 12013723795)) (node (lf 103916399648939) (lf 120959097626716) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990885) (lf 7305757404690416893960) (lf 1990885) (lf 1990885)) (node (lf 3359031) (lf 990895279363031100) (lf 3359031) (lf 3359031))) (node (node (lf 14832607389) (lf 1135039055815114768) (lf 14832607389) (lf 14832607389)) (node (lf 7047094341) (lf 945846088077295652) (lf 7047094341) (lf 7047094341)) (node (lf 7449927759) (lf 9002857866071852417044) (lf 7449927759) (lf 7449927759)) (node (lf 3178861) (lf 1098999263142936668) (lf 3178861) (lf 3178861))) (node (node (lf 2751782949) (lf 9298140890235679752232) (lf 2751782949) (lf 2751782949)) (node (lf 102158438002440724053245970) (lf 103361073111100) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147479) (lf 7674737337554715590692) (lf 8121147479) (lf 8121147479)) (lf 837759151358033948))) (node (node (node (lf 11208351879) (lf 1135009371618508858) (lf 11208351879) (lf 11208351879)) (node (lf 925741) (lf 8265123229802647207990) (lf 925741) (lf 925741)) (node (lf 51133398294557) (lf 134148204101727) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056893) (lf 882806689014251576) (lf 1056893) (lf 1056893))) (node (node (lf 954848892909928580) (lf 783720896249823248) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8389107757) (lf 1004411577682149384) (lf 8389107757) (lf 8389107757)) (node (lf 7047258181) (lf 8117459179931387346952) (lf 7047258181) (lf 7047258181)) (node (lf 3547567) (lf 936856481612562500) (lf 3547567) (lf 3547567))) (node (node (lf 1826967) (lf 102265050841116) (lf 1826967) (lf 1826967)) (node (lf 1712331) (lf 1004418176765280294) (lf 1712331) (lf 1712331)) (node (lf 7584194641) (lf 9002920916466635718676) (lf 7584194641) (lf 7584194641)) (lf 3424633)) (node (node (lf 3825541129) (lf 123156845821996) (lf 3825541129) (lf 3825541129)) (node (lf 1744981) (lf 122608700686404) (lf 1744981) (lf 1744981)) (node (lf 16712130805) (lf 765703203097755686) (lf 16712130805) (lf 16712130805)) (lf 878301994170105896))) (node (node (node (lf 11476885643) (lf 981901277938794580) (lf 11476885643) (lf 11476885643)) (node (lf 1089973376418857106) (lf 9298167932724164952142) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 15101304989) (lf 7674584199774221926408) (lf 15101304989) (lf 15101304989)) (node (lf 3285391) (lf 945857083797553208) (lf 3285391) (lf 3285391))) (node (node (lf 1319061) (lf 12482723856) (lf 1319061) (lf 1319061)) (node (lf 499769) (lf 1098953083654496264) (lf 499769) (lf 499769)) (node (lf 6912794663) (lf 7674584206371291693076) (lf 6912794663) (lf 6912794663)) (node (lf 3162451) (lf 936857581392625734) (lf 3162451) (lf 3162451))) (node (node (lf 417827) (lf 8855446047466539712540) (lf 417827) (lf 417827)) (node (lf 131405666967751) (lf 105014769844266) (lf 131405666967751) (lf 131405666967751)) (node (lf 16443662515) (lf 7674593222366639472676) (lf 16443662515) (lf 16443662515)) (lf 1597475)) (node (node (lf 90068884532266470469812234) (lf 9298276000423524368428) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 134705007206611) (lf 122608834904134) (lf 134705007206611) (lf 134705007206611)) (node (lf 16846250171) (lf 7305739408983605051434) (lf 16846250171) (lf 16846250171)) (lf 1080958479508570156))))) (node (node (node (node (node (lf 548869) (lf 13087653934) (lf 548869) (lf 548869)) (node (lf 129205167038635) (lf 123156980039726) (lf 129205167038635) (lf 129205167038635)) (node (lf 14832804037) (lf 1099000917913403462) (lf 14832804037) (lf 14832804037)) (node (lf 68727329366109) (lf 7231970447087142141994) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1417355) (lf 1080980471888609364) (lf 1417355) (lf 1417355)) (node (lf 11437512781245968597014) (lf 8265123246295321624660) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1826911) (lf 6936723444023752441864) (lf 1826911) (lf 1826911)) (node (lf 3277077) (lf 9003002001051137835064) (lf 3277077) (lf 3277077))) (node (node (lf 1515681) (lf 15033171984) (lf 1515681) (lf 1515681)) (node (lf 581699) (lf 1004396185324437524) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 9002749779680795328532) (lf 15503777959) (lf 15503777959)) (node (lf 3359063) (lf 990900776652734534) (lf 3359063) (lf 3359063))) (node (node (lf 1351717) (lf 94569274638376) (lf 1351717) (lf 1351717)) (node (lf 131405532717199) (lf 1004410480989077554) (lf 131405532717199) (lf 131405532717199)) (node (lf 16309182643) (lf 7674611236765148987428) (lf 16309182643) (lf 16309182643)) (lf 94568939094032))) (node (node (node (lf 1597579) (lf 15033983072) (lf 1597579) (lf 1597579)) (node (lf 59927477723173) (lf 131953610063926) (lf 59927477723173) (lf 59927477723173)) (node (lf 16577650887) (lf 114362027966544) (lf 16577650887) (lf 16577650887)) (node (lf 1153060609606779068) (lf 9002839868166017318962) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 5435957257) (lf 1080987066810892384) (lf 5435957257) (lf 5435957257)) (node (lf 12416639145) (lf 9298167939321234718810) (lf 12416639145) (lf 12416639145)) (node (lf 15101206689) (lf 6936804508817045258248) (lf 15101206689) (lf 15101206689)) (node (lf 3162407) (lf 9002902924058358759484) (lf 3162407) (lf 3162407))) (node (node (lf 1286173) (lf 1135023662652096528) (lf 1286173) (lf 1286173)) (node (lf 1035945575865442498) (lf 1098959680724262932) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 68727060930661) (lf 828743702276407316) (lf 68727060930661) (lf 68727060930661)) (node (lf 3408225) (lf 990906274210873424) (lf 3408225) (lf 3408225))) (node (node (lf 127005338443943) (lf 6863008542915004121128) (lf 127005338443943) (lf 127005338443943)) (node (lf 62128917192721) (lf 1004417078461595704) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104933028053) (lf 7748479277853414228004) (lf 139104933028053) (lf 139104933028053)) (lf 119859854393360))) (node (node (node (lf 1613957) (lf 927843788759089210) (lf 1613957) (lf 1613957)) (node (lf 1071961176664227982) (lf 136353804124246) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 104576584825608357357895706) (lf 120953527591004) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056415) (lf 7305757431078695960632) (lf 2056415) (lf 2056415))) (node (node (lf 7748434236364146507923) (lf 1134992876326060048) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010609527555859234970) (lf 1004392885984198664) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892547) (lf 846751503716155400) (lf 1892547) (lf 1892547)) (node (lf 3359035) (lf 7674737355146901635140) (lf 3359035) (lf 3359035))) (node (node (lf 10551960966120767406094) (lf 7822176177757792567324) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 1663051) (lf 105014367191076) (lf 1663051) (lf 1663051)) (node (lf 16175194287) (lf 882786897804951572) (lf 16175194287) (lf 16175194287)) (lf 3342701)) (node (node (lf 2751782921) (lf 9298239969427482083368) (lf 2751782921) (lf 2751782921)) (node (lf 133605361361107) (lf 891820484734795844) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577880279) (lf 7748569349845961801764) (lf 16577880279) (lf 16577880279)) (lf 954870333855924252))) (node (node (node (lf 7305658333200028598407) (lf 963883583041880142) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 925713) (lf 8265096221399022469198) (lf 925713) (lf 925713)) (node (lf 68725718556701) (lf 6936642379230459625480) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056881) (lf 891813888269008952) (lf 1056881) (lf 1056881))) (node (node (lf 1499287) (lf 1080958476085461008) (lf 1499287) (lf 1499287)) (node (lf 139100906021037) (lf 945830694914506760) (lf 139100906021037) (lf 139100906021037)) (node (lf 7852564549) (lf 936823496532164616) (lf 7852564549) (lf 7852564549)) (node (lf 3342661) (lf 945863681135755332) (lf 3342661) (lf 3342661))) (node (node (lf 270365) (lf 136349911810076) (lf 270365) (lf 270365)) (node (lf 1810641) (lf 122606687453222) (lf 1810641) (lf 1810641)) (node (lf 140753663541456) (lf 9002947938064399990804) (lf 140753663541456) (lf 140753663541456)) (lf 3219847)) (node (node (lf 92919941079177) (lf 8043735273822407524396) (lf 92919941079177) (lf 92919941079177)) (node (lf 46734814781461) (lf 1099000917779185732) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153058410315284664) (lf 7231970444888118886438) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 981891932425502760)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963877534318641198) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8633859947400709554314) (lf 8855256906177794457646) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14295802005) (lf 111063493050442) (lf 14295802005) (lf 14295802005)) (node (lf 114852675792889672658419804) (lf 7305793452179133595690) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1417373) (lf 1008923977362178134) (lf 1417373) (lf 1417373)) (node (lf 100617327796375) (lf 9150593983432754987092) (lf 100617327796375) (lf 100617327796375)) (node (lf 778319) (lf 9002758780282980319240) (lf 778319) (lf 778319)) (node (lf 3391773) (lf 7305793462074738245692) (lf 3391773) (lf 3391773))) (node (node (lf 6107144219) (lf 954863182198259728) (lf 6107144219) (lf 6107144219)) (node (lf 1630403) (lf 1004410478975811604) (lf 1630403) (lf 1630403)) (node (lf 8121098345) (lf 9002758786880050085908) (lf 8121098345) (lf 8121098345)) (node (lf 3490135) (lf 1098987168515063878) (lf 3490135) (lf 3490135))) (node (node (lf 10773348921001831055364) (lf 8855220874082240544808) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8781650092566125265038) (lf 936853737799548978) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727329415253) (lf 6936804524210208047140) (lf 68727329415253) (lf 68727329415253)) (lf 1597456))) (node (node (node (lf 1089541) (lf 16913031292) (lf 1089541) (lf 1089541)) (node (lf 12684992677) (lf 131953878499386) (lf 12684992677) (lf 12684992677)) (node (lf 1761493) (lf 990907373118521426) (lf 1761493) (lf 1761493)) (node (lf 1056887) (lf 9002857882564526833714) (lf 1056887) (lf 1056887))) (node (node (lf 5570207763) (lf 1135030264486920288) (lf 5570207763) (lf 5570207763)) (node (lf 136351858475176) (lf 9298240000213807661152) (lf 136351858475176) (lf 136351858475176)) (node (lf 942181) (lf 7674674271766769500168) (lf 942181) (lf 942181)) (node (lf 3244331) (lf 936852083566051388) (lf 3244331) (lf 3244331))) (node (node (lf 10537361557) (lf 1008926169741606928) (lf 10537361557) (lf 10537361557)) (node (lf 8486466157489704943750) (lf 882810541331480612) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788193594314407980) (lf 7305757411287486660628) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3514795) (lf 1098992666073170000) (lf 3514795) (lf 3514795))) (node (node (lf 100617059360903) (lf 8265069178910537269288) (lf 100617059360903) (lf 100617059360903)) (node (lf 16175079633) (lf 101162318291000) (lf 16175079633) (lf 16175079633)) (node (lf 1135043461982863588) (lf 7305793448880598712356) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 131954482479120))) (node (node (node (lf 1105927) (lf 963872585778118714) (lf 1105927) (lf 1105927)) (node (lf 385065) (lf 131956428636256) (lf 385065) (lf 385065)) (node (lf 9224371956933029609626) (lf 12818677864) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1958111) (lf 846777892263657528) (lf 1958111) (lf 1958111))) (node (node (lf 1243039678052057092) (lf 927833887449874448) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 9224227823600260169882) (lf 1004403881100640264) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925283) (lf 7674728314962298044424) (lf 1925283) (lf 1925283)) (node (lf 3277117) (lf 891820485607211076) (lf 3277117) (lf 3277117))) (node (node (lf 1826977) (lf 9150341751067296202780) (lf 1826977) (lf 1826977)) (node (lf 12175328519691862294538) (lf 1004400584578973734) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040911023) (lf 7748524305053594992660) (lf 16040911023) (lf 16040911023)) (lf 3195253)) (node (node (lf 57727112241161) (lf 8264925065921484406828) (lf 57727112241161) (lf 57727112241161)) (node (lf 133605092909203) (lf 1004417079266902084) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577650871) (lf 9002947946860493013028) (lf 16577650871) (lf 16577650871)) (lf 981891931620196380))) (node (node (node (lf 92368171745412) (lf 1008919579315667022) (lf 92368171745412) (lf 92368171745412)) (node (lf 11289920815357025861650) (lf 8265105228598277226574) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 123709890977949) (lf 9002677715489687502856) (lf 123709890977949) (lf 123709890977949)) (node (lf 17249050849) (lf 9002920936257845018680) (lf 17249050849) (lf 17249050849))) (node (node (lf 12282159239) (lf 819750793317302288) (lf 12282159239) (lf 12282159239)) (node (lf 138551150198956) (lf 105012488110088) (lf 138551150198956) (lf 138551150198956)) (node (lf 16443547813) (lf 9003001974662858768392) (lf 16443547813) (lf 16443547813)) (node (lf 3260747) (lf 9003002007648207601732) (lf 3260747) (lf 3260747))) (node (node (lf 794657) (lf 8043735265026314502172) (lf 794657) (lf 794657)) (node (lf 44535523139655) (lf 1004410480452206634) (lf 44535523139655) (lf 44535523139655)) (node (lf 7852679251) (lf 9002956945263654748180) (lf 7852679251) (lf 7852679251)) (lf 3506557)) (node (node (lf 92919873962120) (lf 8265105209906579554348) (lf 92919873962120) (lf 92919873962120)) (node (lf 64327672045589) (lf 1004417079401119814) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980599027) (lf 882796793409601574) (lf 16980599027) (lf 16980599027)) (lf 878297596391964716)))) (node (node (node (node (lf 1335429) (lf 1135014320159031342) (lf 1335429) (lf 1335429)) (node (lf 3020251173) (lf 8855392014166615818286) (lf 3020251173) (lf 3020251173)) (node (lf 9003002017000365523092) (lf 122609103372362) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139105067245757) (lf 7674737340853250474026) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 5301739535) (lf 1135024764781297750) (lf 5301739535) (lf 5301739535)) (node (lf 9076653869361651925142) (lf 8265123247394833252438) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827023) (lf 7305676339897124077576) (lf 1827023) (lf 1827023)) (node (lf 3490079) (lf 8117450201319434911804) (lf 3490079) (lf 3490079))) (node (node (lf 12550643867) (lf 1008919572671741968) (lf 12550643867) (lf 12550643867)) (node (lf 11953940565910645915652) (lf 1004418175557320724) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315742763) (lf 6936777493816350752788) (lf 7315742763) (lf 7315742763)) (node (lf 3440987) (lf 9003002010946742485066) (lf 3440987) (lf 3440987))) (node (node (lf 8412490009117514285188) (lf 102265856147496) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7583965263) (lf 97863514972210) (lf 7583965263) (lf 7583965263)) (node (lf 13724936103172250681428) (lf 8117396144929766834212) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 107214866432016))) (node (node (node (lf 2483200005) (lf 954863187500105782) (lf 2483200005) (lf 2483200005)) (node (lf 11142328842320922066958) (lf 131955220676686) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1843413) (lf 122609640210514) (lf 1843413) (lf 1843413)) (node (lf 14093889000144529899614) (lf 9002893911361545863218) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 10403094675) (lf 1135043458626453624) (lf 10403094675) (lf 10403094675)) (node (lf 11584825526706189451290) (lf 105015709261880) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 106994141370981130044981282) (lf 828737105475076104) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162419) (lf 945859282820808764) (lf 3162419) (lf 3162419))) (node (node (lf 12684861589) (lf 1117015860944044048) (lf 12684861589) (lf 12684861589)) (node (lf 7047094343) (lf 1004411579561197604) (lf 7047094343) (lf 7047094343)) (node (lf 7584211023) (lf 8117414150532183326740) (lf 7584211023) (lf 7584211023)) (node (lf 3309923) (lf 1098993765584797778) (lf 3309923) (lf 3309923))) (node (node (lf 8486322021408760414342) (lf 9298113868637915480104) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 50033618214931) (lf 1004411581171810364) (lf 50033618214931) (lf 50033618214931)) (node (lf 1135043461982748884) (lf 882795693897973796) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 13087506460))) (node (node (node (lf 10134560903) (lf 1080966176089964602) (lf 10134560903) (lf 10134560903)) (node (lf 7583686673) (lf 138554572243056) (lf 7583686673) (lf 7583686673)) (node (lf 68725987057755) (lf 134148204068959) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067577) (lf 7674728341350577111096) (lf 8658067577) (lf 8658067577))) (node (node (lf 10537312389) (lf 1080956277062172688) (lf 10537312389) (lf 10537312389)) (node (lf 8389107771) (lf 1004410478170505224) (lf 8389107771) (lf 8389107771)) (node (lf 1876069) (lf 9002893888271801679880) (lf 1876069) (lf 1876069)) (node (lf 3440961) (lf 909834884116725828) (lf 3440961) (lf 3440961))) (node (node (lf 1826971) (lf 9297933718055750565916) (lf 1826971) (lf 1826971)) (node (lf 8634058124478159274122) (lf 1004411579695415334) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129722695761) (lf 7674755343157132083220) (lf 62129722695761) (lf 62129722695761)) (lf 3342709)) (node (node (lf 31338833158153) (lf 102266124582956) (lf 31338833158153) (lf 31338833158153)) (node (lf 8929188018558074372242) (lf 1004423676336767044) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13872528070710259515496) (lf 90167202086948) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 1134996726765027356))) (node (node (node (lf 1400971) (lf 1135020366734786638) (lf 1400971) (lf 1400971)) (node (lf 837769598262853778) (lf 9298140911126400680014) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14832853149) (lf 6936714436824497684488) (lf 14832853149) (lf 14832853149)) (node (lf 1157563659344281824) (lf 936849884811231288) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 1237129) (lf 1080959575597105168) (lf 1237129) (lf 1237129)) (node (lf 1564859) (lf 74774039224328) (lf 1564859) (lf 1564859)) (node (lf 7047274567) (lf 6789140490831622602772) (lf 7047274567) (lf 7047274567)) (node (lf 3440975) (lf 7748569368537659473990) (lf 3440975) (lf 3440975))) (node (node (lf 303139) (lf 8265123215508996046876) (lf 303139) (lf 303139)) (node (lf 100949364644900102929465358) (lf 105014769811498) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577896691) (lf 1098959680724336660) (lf 16577896691) (lf 16577896691)) (lf 3408255)) (node (node (lf 1400875) (lf 9298167914032467279916) (lf 1400875) (lf 1400875)) (node (lf 14295916741) (lf 1004423676470984774) (lf 14295916741) (lf 14295916741)) (node (lf 16846315739) (lf 91266713714726) (lf 16846315739) (lf 16846315739)) (lf 981891932693938220)))) (node (node (node (node (lf 1335431) (lf 14228676692) (lf 1335431) (lf 1335431)) (node (lf 59927477723179) (lf 8855446057362144362542) (lf 59927477723179) (lf 59927477723179)) (node (lf 12618104422856248672278) (lf 990906280049344592) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141304224522429) (lf 936842187961401386) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 11745222791) (lf 1080983770423492698) (lf 11745222791) (lf 11745222791)) (node (lf 8120639543) (lf 8855446079352376918102) (lf 8120639543) (lf 8120639543)) (node (lf 12987084341976450695200) (lf 7231925392399170682888) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3227941) (lf 7674737350748855124028) (lf 3227941) (lf 3227941))) (node (node (lf 12550627467) (lf 981901273039798288) (lf 12550627467) (lf 12550627467)) (node (lf 1026937276495052932) (lf 105013293449236) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16846250187) (lf 7453313349478921994260) (lf 16846250187) (lf 16846250187)) (node (lf 3277149) (lf 8117513262709334491216) (lf 3277149) (lf 3277149))) (node (node (lf 88859811084653856798556166) (lf 123156577386536) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62127843434513) (lf 1098983324385181746) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104933028083) (lf 7231970443788607258660) (lf 139104933028083) (lf 139104933028083)) (lf 116561319460880))) (node (node (node (lf 11074084997) (lf 1008913531129298998) (lf 11074084997) (lf 11074084997)) (node (lf 131403384938639) (lf 131955623329876) (lf 131403384938639) (lf 131403384938639)) (node (lf 1794139) (lf 1098993765584724050) (lf 1794139) (lf 1794139)) (node (lf 2105567) (lf 9002947954557074407474) (lf 2105567) (lf 2105567))) (node (node (lf 14161207443) (lf 954848888546885648) (lf 14161207443) (lf 14161207443)) (node (lf 103916399583387) (lf 666607518017028104) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876163) (lf 7453331357280361742344) (lf 1876163) (lf 1876163)) (node (lf 3408183) (lf 9003002003250161090620) (lf 3408183) (lf 3408183))) (node (node (lf 8117414157133615939732) (lf 6420223628153316507676) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 5436383241) (lf 1004418176631062564) (lf 5436383241) (lf 5436383241)) (node (lf 7449731119) (lf 7305793440084505690132) (lf 7449731119) (lf 7449731119)) (node (lf 3195245) (lf 1098999263142969436) (lf 3195245) (lf 3195245))) (node (node (lf 31338833174565) (lf 8855446054063609479208) (lf 31338833174565) (lf 31338833174565)) (node (lf 102158438020455122562727954) (lf 122608163815484) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147447) (lf 891802893152731172) (lf 8121147447) (lf 8121147447)) (lf 878304192388087836))) (node (node (node (lf 13355835527) (lf 1135014320964337722) (lf 13355835527) (lf 13355835527)) (node (lf 7583670289) (lf 9298239977124063477814) (lf 7583670289) (lf 7583670289)) (node (lf 68725718605853) (lf 134155384815724) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658034801) (lf 882806689282687032) (lf 8658034801) (lf 8658034801))) (node (node (lf 1237015) (lf 11543085072) (lf 1237015) (lf 1237015)) (node (lf 8389107741) (lf 909832137216704520) (lf 8389107741) (lf 8389107741)) (node (lf 7047258149) (lf 891787499989942280) (lf 7047258149) (lf 7047258149)) (node (lf 3178821) (lf 936856481880997956) (lf 3178821) (lf 3178821))) (node (node (lf 1564815) (lf 116558702215196) (lf 1564815) (lf 1564815)) (node (lf 14832722117) (lf 1004423674323501094) (lf 14832722117) (lf 14832722117)) (node (lf 7584161873) (lf 7748569341049868779540) (lf 7584161873) (lf 7584161873)) (lf 3449251)) (node (node (lf 7046897705) (lf 131952938975276) (lf 7046897705) (lf 7046897705)) (node (lf 51132995625029) (lf 107764958199876) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130745) (lf 6936804525309719674918) (lf 16712130745) (lf 16712130745)) (lf 878304193193394216))) (node (node (node (lf 13624369291) (lf 981901280086278228) (lf 13624369291) (lf 13624369291)) (node (lf 8929061901273685835922) (lf 9150666037728258162766) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16980353237) (lf 738665112659066888) (lf 16980353237) (lf 16980353237)) (node (lf 3318163) (lf 945857084065988664) (lf 3318163) (lf 3318163))) (node (node (lf 12416360585) (lf 13825064976) (lf 12416360585) (lf 12416360585)) (node (lf 466977) (lf 1099000913752653832) (lf 466977) (lf 466977)) (node (lf 16040911047) (lf 7748371182666264117268) (lf 16040911047) (lf 16040911047)) (node (lf 3227987) (lf 9002947965552190685254) (lf 3227987) (lf 3227987))) (node (node (lf 1351843) (lf 9298167905236374257692) (lf 1351843) (lf 1351843)) (node (lf 114912858267791) (lf 122606955888682) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577880275) (lf 8117315080136474017828) (lf 16577880275) (lf 16577880275)) (lf 117658683621443)) (node (node (lf 102816082665643) (lf 100067235512366) (lf 102816082665643) (lf 102816082665643)) (node (lf 121510330785941) (lf 108864469827654) (lf 121510330785941) (lf 121510330785941)) (node (lf 16846119099) (lf 7453313361573549899818) (lf 16846119099) (lf 16846119099)) (lf 1080971124496269356))))))
set_option maxRecDepth 524288 in
private def p23778 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dd438346f58eea1bd2363c7750d8d1af63ba86bc8e931d243a9471f8e921c7a367c7490d9d1b163a486c48e3b1d6438e46ed8eb21bb235ac7590d691cce3b287328dfb1d9437e46378eee18da39cc77b0c6d1cde3bc86368e6b1dcc31b44b78e6a12da399c733096d1a6639c84b68d2f1cdc25b41478d2e051a34ac699028d1a0634a8146801f1a0400744458916111220ec48d0839107e246841e884312342104375891e0dd21bcc48f06f10d3e184834e86970c241a543bf86160efa24fc489093d126e244849a893b122424e501582de405218fc30d063d14ce24985329fef19147fb4ff583023fd26e8c2f71ba13fee1898ffa9f9305fc7e44fcb82fe3f2a7ebc5191fad3ed62c38fb49eef0c147bb4f9180b63e427bac1851ee915ae17d856a9ed301247b4424385f6090a124c2fb049106660bf8198832b05fc0ca4391892e0e42105c1830415083e0c1820e841b060c1064449892611221abc31106ad0e2e24b838a8713125c1c4438f892e0e3a14ac2f905290a6617c829885370be414d43d386260f4a167c2f7059d0b2617b82c8858f0bdc16341b7830206da0dcc181037108460c1821084ef061413b427b830a09ea1edc31307b50f5618983d4836306040d8432d861e0cb2215c49508550a4e17c8292852f0be414b427f830a09fa13cc18504f109f60c2827c8427060c109432f861e0cba195c30f06550c9e187832686530c3c19443d986260f62228c49308a11136249844c8897124c225444f8926113a254c49109514076187901ca02f0aac80b4ff386263fca7f1c1831fc5409e2778fb89fa305fc7e84f9f830a3e7a7bdc2f91ef5409605d80dc8e1f1cbc38746c18ebe1b02811c5470ac506ce0d881b3002212e40cc50218d121d5280fc5050bcd40760328507065d406e04f809b0059406626380210369405e17c85c501ce0a5a80ac4890cd2127a809c3e91dc540461f883e91dc90506330848d1b660ecc38987150eea1db43928709093e050420f46938dba1a4a6d9c1110bda0ecc2224cff99fe36cc67d83e31b69128e24484a2863f010418f500f892a124421e500d8a86150426a500b85f2039c14950098e521d763af875c99df13c46774f359ae63bbc1f38f34a00f18ec3218622a00b19b43125003965231041f38be69d7334f475c83e71d390b2e17b82caa00305240a8810a8d631b443584fff829e05740854fed9fda3ff60b88151027d3fee05d83d89ff33fc47fa4ff78c7a189a7fac059036d3fce249849507a53fc628285010ca93fbe0ff82c884db05f41364fed82e2042a1ebc31301760f5a7f5c3e71d6937462fa82ca99ff374467f83df1a0137461f683e71ba13e3628b817b043e3e327d1c66d1f453fa618983d69fcf039c14c42cd85ee0b327f2c2f70bea0b327f1c52301020842123c2fb048d066e0bf84ef03353f861218fdf8a9e152c26a4fdd82fe079414b81b8991b32340e48cf09fb70bdc2bc857d059d3f6617b85790afa0b227ebc17b00e207f27eac17f045e3f227e9c4e3062d1b9639186e49fa313c402681989f9f13bc2d74fcd9ee2033a344c7230d113f2e02281949f9301140cd4fc7881216c2345c6d10d1533be026819699d733ac67783e519a116de28385b69f8b19741814f6189c23d827e1cf630d353f0635b86849f7f3eac33586549f7b0c3c24b8495065d3eee03881fa8d6f1d9435b4fb982fe01240cc4fb789d2139477a4dbb9b7213846dd4fb5818a0f6a7d9c30f00be028c1974273805a03ac13982969f6301140cb4faf805a044c0b146b38eea1aca7d6c7270d1f1db43474fab8be217bc26a4fa98a36154a0cbc17f032d06d60c081b48b6f06042db438d892e028c1c64fa78db21cb6397872c9f4b010c05a802c9f47150432a4fa189260bdc2ff86549f3f161c062827a9f1b12dc7c685309f3b137c0c74f9b80fa132426384c30426046c0164f998a8e159a7cbc5f50ca93e5633686229f273e0434f47418be6188a33dc67b0e8214b27c8c4bf09720caa7c7c4b71f1b1cf43b287329f17181c1f7859a9f13155c7c3c5150a593e16048812f0266058a7c1c6e11f031d643a04f7f826a02427bec1d5031919f633e87530b353dee2e780f1052d1bae37587650dbd3de62ac852c9eef139c01c83f1062d3dd62c285ff04f93dce1f480af01a13dc635086878e921a1a7b7c3ab1edb15142b3456b8a8e091a299c5f3089914be03b8090895b14cc256852e8acb159431e856a9ed7145429840b5816e02d40b14f6982fe07940ca4f678d6e1d943a6438d8aa20e32122c2fb048918ae24b8551072118a631486390c553d2e0c28f4a9ebb001c0008f5c9eb3125c1c646ad9eb21ab27b2c7650dd53d8e3b286ac800b0014000851703f53d8630485308e7703a40b147018cfa1c0233cc6790e753d7e2788f549ebb14541a647678dda1d6437f46a98d521d9c35c4f5b8dd63d663b2873c8de31d9c354424185f6090233fc67f0de11a9e3b286a69eaf0c3418f46af8eb21aba7aac17f03353d4e05d83fb01b91a0e3a5868281d703bc075802c9ea30394071802c8b6f01940db45b18b6e12f42d84f4f8abe15747444f4b817215f413d459589b617542ca418d82ee0632409cf4b1026094c3d74f4d8aba157c7604f4b84aa099c3c54f4980ba01840b14f4784aa099c47c4f45808603727a1c16f0605) (q (ReplayFast.packedGroup 6 0x15f413c50db92d20b5451950d9820207ca20ac04b0829435e2ac8a0904a624224aec95d05ae25a2868c50f12151a7634e86790d3e3e0426f82230ab2434286ac0cf1ee21c62869c55903161a7c34e8f810cf2434629684b18962144a867c0471ead433601b8fcc87af108c1eb50cb89da103418f441589da10527e6cfcd031d43263a486a0a18f09e413b90c5897a00540cc50c380963d5a860c4ed063d42fe4c48253119942f601f90bb89de066285cc2f905f601640d850b78bd61cd21e7c4c506560f3a85ac1830302090a1e7c3cf0855161633885628b0316142c046138bd6184a100c02d203608020c4c037031142ce0b2812aa16309141238203034e1352857c5bd0bad1c3631d86f98c96158a318c0970e1a1c1c37c872506f218c485150ad824617fc2264f9d8cb63e72855c17508fb19bc23e42b9821a17ac15c4fe585ce3f92854c47b0cde429e1738626a14b19a4851c16d0746128a143c5c101c20a1a850c465025526de23289b6a07f0b6481f509fa13e07840e98d98a13f32d40ea8c749f4b01dc0c18fa4a05b117c22e8a9092af05a40878459205a127a4aac95513e611644ab495588ae11944aa509d81e210aa84dc5bd0bb102fe06180bf02c5426617b811702c5425e21b8f5694ff18e42b3491b923629ee556893b073a29fa48dc91b074e0e7c53d491b926e0e6c48d50958aa2028c1c7506585d24192849c4830c4d374608b8dd0835f027c0d7824681b7035406d802ca1231c041df508f807a0242843d087023a09da846c051034141fe2a8907ea11709040ac829aa10f3e7c84382788a43148410850898bd2184a843c5850899421637c872a9f3b127c7ce8610a107406c123508186260c44225507f8146091a7c5c0e501c6022c7c54fe3871a3f8c51c435586aa0484227505786a241ea37bd0570ded41f607085c10e7141ee31c863d089e41e60a98f58a0e718ec31e90728ee31dc4095503f821a17ac81f812aa0ef010c297468180860242100c2010489037e36386810572037c1358296a0eb054c2274fe18346090c120864b1fc141ce0d182471fc3056414c4a558a0e01941964a5183fe28e60518fe092cf0e4c2b2490b9216099c52a8967072641d451c854520e6294433a8566a0eb0e644b350378be640da839c3a312cd105620a8f56a0e312ec26585b2a0df12ec1074ff98e161ca24b3c90b12ce099c7fc506d8c8a410a835c7070e4a128a834c1af04e200b282ec10d20b9419e08981150059417616c905ca0cb045c7f249e18c76190c31349679216259c12d808f13c1418e3368562a0c319bc2fa86268b03160432a505f8092066a826c0491ea91cb636c872d094517f62fe82cca05317cc236862694b307fc82181531fc9291e0b289a314630b6482649a388ca196c25049679346259a505c1ff0c7218f416681532085268e48589a3075e282a4d1ca511216291c4d1902914b1282e1338a54934719a40b289a305be119413384a114aa096c12989e1209a282c518854703fe410c0a982cd0c72408a82ec5eb0575416e2768f568e77125439d41738cea05ca374c6e90e55268e485825b1346278282cc0d701a600b24d1c08f1345415e38584208a970904123854b0421415635286e69347268c485505382b2042a828c3af2079268e4d18a47205319b41299028a09303ac14c504581320de2523d04514a9268e4d182f4945317fc22849a3a08a29544b38a5920920bc42b2890b14a2119432d81690726128439482530e16282c2a39043014628e44d181ff0486068c514815902a6069c02e832b209e291c811863b0c724106820842aa09f0c8c2e080e108414136086846502d240b2825c0e7052d41268228a55208f0ebc2b2504584ce242a2fcc5f9023609d4167504383fe0912820cf9f059d40fe30987718d261dc24d1c9a304c2242a149c271052540f60ba84a888fb11ec254417382e611f281dc119089d0dde29b8376a073043c22f84478bd2111a81bc351089d40d67c98530a067048c2ff844ea06300fc0cc502f8b56188a816cfad025540ae7d384a0a053408c5054ff98aca295202bc05700dd3fbe08785e9076611127f3c54704893f862a882449fbb08bc7e54fd3839231fa7ddc7010dc53e8e2f484449f3b1d4c393447d88fa12a2358c6b10d31015e02a805702c51ce60a387389f1702140164f85807e06527bfc65b08ca127a6d9c54704851b2e36587308ef703142c3827c8ef3004400e80dc8eef010c7c247759fba06d2139c2f904e505062de81408ee70be47f3476d85f63f823b5c1811ff11d962708f8a8ebf122c6d947598be23e8a3a5c2fb1fdd1cbe1828fd28e4714647dd471982ee3e7236ec03d1efd06260bb818883f305ec0fc41fd82f607f20fdc17b03f5128624484a0834305e40d0419f82f2067a1a6c3090699063e0bb818e831705dc0c5419182ee0642137c17d04dd0c5e1828316877b0c2c1de43b986160ee21e0c30b07810eee18583ba888f122c2234377891e0dda34ac6dd0d291b6e36e86da8d971b7436546c38dba1b0a0a3c72f028d1a4639786908df71cbc37d46d18e5e1c62007c6d1001d1a9636886a48d771b4435d47218e461c8237cc74b0df11ba63a586e88e0b1d7c382470b8ebe1c2a3a9c76d0ed51c563b687148d931db436447358eea1cd2340c7750d011c4e3ba87128e0f) (ReplayFast.packedGroup 6 0x447e7ff911d8bc6403a88dc495092e2f7a33ec67d0dc5446605680cea2270e6c544510d8206442e2f3900ea1fb02bc06750fb898a09ea876c40317d942761fb831ea11b12542498497211a30dc84e8b1d01760f6c26590d780f20d5a84ec49509260c448468c371f6a2e640568c5306c60d846228bdd07da138c84e508d98a60d8c1b08c4517ba138c1ef908d163a02bc84ec039062e2bee57d86e6a11b0d741b08bdd184a3f06080833f15e525d6248849312ea2a2c22c8a909f77095450e4f97859e0bc27bec493092e316e040852306ad31563108484989f15f413e4c3986622ff2619c01b012130ae2778fc8984f12542498be8984712542498497064e0ca4261801b06ad307e15e82ec8cf700ec33d4c099812306e327863f0ac5303e1f883e718b22fe461b4c09981212545224c0984ce12544814bff81760f6a5f6c49509262fb25fcc57b1fe52fb605d83d497d30c4c7da4bdf80b60ca25ecc97512df115c4b74bcb8bfe048c1664bc58a2a2b0e2718ac282e70ebc0b94b9b830205fc0f64b958cda3e5a5c7c2a705312e360568571019e3f041374b89817e0fe47f44b858c961582295c5f3089112c6258852a96fb041c07c816296ef0a240db4b7189f242325b6c28904f52d862e7909c8d6b081408f82c684d3067c13486b50d552d1e7dd8316968306f40c64b39807613ac18b4b3387ba033a597c0b30aea0efa58fc00b04dd057e0af81908ec7145c29846bb8db61d8a34cc26f0d761a624f2c2df13c9034606886870dc60c5a57dc68b019d2bd622083be8e7f1cfc3a2853095df145c2964ac3862e3e0c296473f8dca3dda33dc15f03190d662ea8598860f0f9c18b415fa1ae1a8a003cb612206001c5618b6121da2e240af83331709057e577800715ea0c1c0af8ac309be1cfc1ac818d17362e3434f85590a2a19ea577c307000e057c01d836517090c1e0038b6121da0c1c8818b8895b3062c324cf930a590c1e561833716c2001c8818b8e800f057c56184df02ee001c324873f008e0d941b0836915b20c1c27b8af5031a1a6c34f8f8115de0cdc6048c1f0a2a3dac39986070aea30ac60d84ed08023d5a577cac315b219241b28aee95b319241b083650e7e001c0af8ac309be2d848768bff17da2fa42ab85150a5a1d1c352818d0376076c85c8ad895eb2b0c0ea815e95a7117c7b54649800e057c56184df16c22bd457d8b1f15a642e40dd818d0d3e3e043244b1f95862d848768bc495f72bd4003815f1586137c57d8f7d02be2b0c26f8b6121da1a7c7c0833d06662fb41ae91131ef12bee5618b6121da0ccc5ff4af582be2b0c5b090ed042a43a457a821706662dc257acb6116da057a003c0070e7f057c1118b7c800f2d84561815f09be1cfc85c81bb000e062a39fc15f006600ec5618b6121da1cfa003c15f00761a7c7c080070c93057c56184df17be3de428b85151795001e561815f16c200cc01d90ed0c9205541b2836106d2113c003873f8e7e2b62003caf515862d8487682f905f601640dc84c5000e14545f4833718112bd65b08ac321da2ffc577c337184d001e34f8f810d362d84561815f006643f401b800709be05dc39985710aea3de458f8c5b187210147fd4ae388760ec2561caef189e2b0c0af84e516c22b8c85c81bb03161a7c7c085310c060be417d8059037213d40bb90ed17f20c1c34d8733098a12e48818b950ae215d462a8c3307f216d2577cb6102be085410b8af495c72bbc5718b6121da2fe457783650672308a57ad0e916ed2b8e88c8bd895bf074c0c64ac38a2e14545bb90fb181d1cfe5b090ed223a0cec19b836515c5057e5b0910b02be2d1c39f910d17b11cfe5b08afb0ca219041b28561184e313c57a855f0a27029c484415f9586442c0af910b16c243b45a08b33165e0d9419b8b3882bf1944320856316c22bec0af85590a26242428b851517960d941b08c09014e2b7a0afcbd902be0d846074513808a2d840f28afb0ca219042b181bb21da13642ac890904b614b439f8679221a13c41b2851317da029c56c415f8ca22d84876815f068e0e44320856317b22fe45778365184615741b780a712312b362068f568a27136427b8f57159a15642894acd867610345664ac396c2446c5a090ed166642e419d8ac2836706040d9511d95a62f1619d8bc4a2372d840c082fb05f206ca885cb6121da442c57d8b4106662cca885cb6121da44648858aeea2332d848768341066a2fe25becb61042a43a410b8b7ca22f15ec7f451158c0e3daa873c60d21cd444e28a8be8a223132c1094b6d842a085c8748b6c97972db487d8bcaa21f14643588fd6a21b43b45e28afb06762b4a885c33306822b62874c2f705f20bec10690e904152bee0f390b8930b094c4c24acd95f6175456651098bce441e2ea890aa20b132c2d7510385ee0be417d910184f209dc262801d037143fe03b8212a1fb43b417c82fb09ea13dc0dc805915b143ee17b82fb21f3148c0408212a1ef43243b250f58d120342879c51906993ee60f28fb8a1e302b486a50ef8aea1cca876c2f905f643ae2838065037143a6261801b0371439e27281911f263daa872c42321c7016c19650e180e214641a750d78dca0c5a810c04d09e23d5a5b2c0cf204216625b0cb650ca2190417d8b610ac6435a0adc253141105360ad814d0215437e26c8f78a1bb))) (q (ReplayFast.packedGroup 6 0x83a25bc1371e89104e532846114ed10162028bec82ef05dc59143ff851209e20bbc00b02ee2c4c1ae8361082505de3ba8b2907fe284400581971606137c0bb8b05061212dc7c08ac1161e0da41b28b19162a181c2ab85288eeb002c560877509da2c3a509c493092e435a508c5150a2e2c4c7be8b068eeb2b045878653808e2b320cbc24d0016065c1b483670827300c58743ff892a124c2b78571162e2fa4584424d8016065c08183671806193c31f83670ac20da4005824d0922193424b8be3177e2e8c5e7855707fe179c5f385d514f50ffe1b483ff17a60c2c09c84910926417c2098c09045612145da8b6f188a180c7c6424d89b213741b48be2832f191c31f81970c460d3431341979616002c327864702c218fc2488157092609340cb8b110eea08ac2b18245059a2d1432984ef0dd63ee450a8c4916ce2f045bf8b9d046a0acc5088457142528560ab8647059a0584327824514362e4c5dd8b7516be156415982351429286e0b0864f048a1244249860d16a6286c5b547758092066c3ba4a1b846a156450d8457143d065e326863f15622eb42f384ef0202065a558c04903362ac43ba4bad845e2d145d886528eeb2d14329cc5f0eea31320cbc653009207cc5a29027032e317c626822f0eeb18345e14653975a193c82f84ef0ca605840ae864d082216d4262857d045609143ba801d011e3d125d8c4110b612eb65a28c5f189a18345888bc2968b2d14303860b16222f025a2cc490c122eec588c22f156304dc17a49fd84f60b3a126cb0b0016193c31f8563049a2ac44fe8c490ab2295a558c64f02c2124c555822b048a3eea4fec215092a124c4fe85590abe2c44614822f04560d745e08b7f182e28740bd830906263ed48768b45173a2f8c2b682b309ba443a4fec491155e309422a80d915290936327863f0ac60124005864d033609342f38ab10ab2317c5d885d504ba27f2558cab10c9e058424989fb1556092c1a48a2318aa3df41224ab1989231345d685590baa2ac2126c0491ed241340ca84bb097a13c40f58b45049a2f5c1a08aec984b30944c0424d82c2193c1238493092e093486b8c5598b2287660b8441187909364f98aab049a2872585cb191646315459486070c8e18fc3118b0b1646002c327863f0ac631662ac89fb04b624f261bcc37130131566158b0b96322c8c005864f0c8e058431f822f04562c2c31382450ac61834629c5591446094c49e43fd87fa2fe2622c3ff0c8e055c5e9856f0aea2f9c5c38c09059a1baa61cc1bb1fa12dee2b785989623125424b84f909ee2dea560cac106662c4261bcaab184b11645574c1f8a2e3de2609c4f900a2073c0cf4c0f89be0632604c13b0922124c2098c5498070d04199833d17de446c57243ff87fe2fb25ffc4f909ee2cae595901d166d2b0624a849706820ca402d8ac0960b125424b84f909ee2c1480e8b1097fb0fdc8914bdd802a3d5a5dfc495092e13e427b8b9996aa40745e44b7b96ce40746014b63892a125c5b4901d180d2d1624a849317fd2cce5768b2fa2362fda58ec63f0c9a4432579c4ed21851cde276831f223d1cce2208b2e8dd715f405c827c876f13bc1dac03f1ea90d3e2eb875d0e6d003e80485da801742346098c530a2a42445ee800f188a0ed461b844107be2ccc1db8c590ade0efc0058003069e1bac39743b7876a30dc0078c45211a304c220909117ba0f7c6298b33165e2e641db8b1d1e962bcc3998b449667145437f87010dda1b8c1a780010e5d2bce1db8b1d204e42445ee815d092a193424b8b8f203a079c5fe833515e51cce1db8b1d21222f740078c45076a30dc1ef908d1826110462984e30a2a00ec39786df0dc23d9437e8f81069e2cbc0388b9916f615f405c827d057a2efc30682270a610ede8488bdd001e31141da8c3707be4234609844118a6145401c80af0e5e1b7c3738f650dfa1a2c1a78b2f019a01c45cc812702522dec5df822d183d0ed60078c4518a642445ee849509260c4c7da8b9906922c7401c83ed015a2bec397434d845e30aa1a4c3fb17d9003e1a483b5001e002c00087330dce1a2c5998348801f1ccc373909117ba303c58e8039181242346098c530a2a1b7c7b2834f184a30dc1db834d0612003c1918bfc801f125424b901d06522d8c0278179001d30968488bdd00721ccc373868b06920f7424a849306263ed488c8b98981f102c1a4473386920f74629909117ba1cbc01c83b588162c721a4d09117ba193c31f849509260d9c6128561181e444c1a483b5186e0f547f9801d098a3ef461c43b598a642445ee8c09076a3f0457987330dbe1cbc01c810116391cce629909117ba138c8468c130a2a0c2424a84971eca0d341b78bfd203a016c5b18fbd02f213d43994fc1a1220cfc5ee4349981e42346098491092e0d248928a66981f42445ee8c0f1f822c72848c369212144961d08a68a227125c2498a6509222a1c327863f184a15848895091a122449461b841518b2314c8468c130c8e18fc2498c450c460f8422086071515424620a8c59224a30dc2b7908d18260f74203840f2252311458e86ef088202bc8485129a24a30dc20a8c59211a304c62986470c7e12442498407188a188c2208607224e2a9c1ca83651849449e28a8441069544961fb84950926448e1ea8ff32243005425e8f56882b13b4206831f082a) (q (ReplayFast.packedGroup 6 0x1c8e0bd8722975b19a47a14b4587522d12126c0c904992e6619b833d1b5d2e4e1778b7f85ea045c1674b7589e23f525b7c4eb07da057a5b5d09f03a2077c63f4b698a2e07ea09dc13b01b902d605a80dc8967137401d84b294f301dc0398244879f018c19440ed803a03b41e749179232245c1cc83a514f1245e48c8917072e24d25b3c51b06ad24661d183a1072a24625b1c4ff06552d7e02f816296bb06a414c4b5583ba427a5a9c3eb07e235c25a8cb5d16a22d5419d8b5296a32d745a88ccf066e334a5aecb5f16aa2d745a94b5f96a233325aecb5506863b1a5a9cb531db92d5619f8b5496b70ccc19e8dbc96b32d6419983311e5d2d66786833d1dfd2d5e27c819e96ab0d0419a8efa96a70d0c19c8ecc96a32d44672833319b12d4619e833119bd1c7638e86fe969f0b544b145498a9213525a2c46b06a22cb682b84a90292052c22786451eb12cae04b839f0a6e0de20afc03b02bd2ca603b8210964718f43228622963b3d440854b19821e05a40954b158cc2426a583c57104d92bd60578af4960b04dc03b822d0d0129ee05780ad17211a1e24a84930af60f6a1eac57d0b5d0a964cd83d5082a2cc426f8b1117a629ec09c8687054a1cde05790cc8d0f05dc080868689eb430c0bb43d5832e032439b899b07aa04e427a868694f7266c1ea8a7b187213d40f08ad695e72f644b84a7b93362bcc53d80c90e6e07545984a7b82ee040c53d4737881a1cda579c1d903c62cc48658ac6959b13bc566440589de1012566c1e503312b26330895694f70f540f081d5159e13d459643d582720f541b28139066e2d6a1eac33316a90a96152813907aa286e199868786762b5a1eac13906660f741ea803709be0a94248849502122e8c0ec818f0d0e1a745f1499b866604e2343c5d308790f56152868713360f5459883f116990f561ee80c9092a124c50d8a7b07e2400c1ea8b6894f70f7424a849316aa2f4c1eac1e507aa43147f94a1b87ba03240ae84950c9a124c53d8b5514362f4a53dc3dd0192057424a864d09260fc48018b6914370c4c7da8ff31ffe0a5c2628acc93371a1c15283dd02722fe41998bd28d0f0a941f383e916622d545f384ef09ea1a1c202c1e5069301140cc42a5854a0f7425e8ff309da0da41a442a587ba0c7c1ee8139092a124c15280c907ba0cec57483e90e6e2bfa1a4c349189a0fa4618434987de0f8c62042a597ba0f5209cc99b080a0fdc1528407061a2bcc5b18ac907ba2c1c53d81390692065c01880c91fa2286c0f28ffe943701342788b0516ae2d7c50d8c230d0a2d6437e8af495e71014206899a94372c1406681291eaa08bc50d499b82720d248108405962a2c1c1a08a7a8693125424b8b2a827310141a48b6302720a945838a7b0066076c26f8b1d02ee2c141f48fcc880b2c1c53d803303b6137c1ee8341162a103c0bb8b051f990d265838a7b03b60d240bb8af3030e104408181f513350d2609c82a501920d241ee83e70e6e2c521a4cb0714f6076c582803321a904e65838a7b0066076c24a849306263ed409c834916c62fe420283dd21e205da1a4c49509260c4c7da813906922c641ee83f107aa3fcc8908b1496332c1c53d81db006643c21a4c34902ed2c5624a849717312c4e05c80dc95e72c1c53d8495092e2c4c80e8af306822f22579c17707ba2fb41528497092a2c4c80e8af316c60f841f28bf706d22f22589c17707ba2c740bb8043160e29ec589834116a92c4e1ee905a96230fe45fc4b05815e02b458282a50b0e04e250dc495092e286a585cf7114ed2c1e88d8b0717de2c26248849718360ec2583c63f0726193c2b4855f0922125c51b8395149d032e351868901952c1624a8493015602bc1ed82a4960704dc3404ac9892a124c2b78571054a3ed409c4a118a22166227bc3e90b3113d60f390bc8957007413d4139892a125c09c402f89ee13e4017810914f62b2427b84f916122d8c5818bbf09561254249803109ea284458286a30d1229945fe82a494cb02bc1f480ce89eb13e427b802f16062efc27a8a65160e2d5a584cb03177e00bc206911c960f07947e84b0583b6063a581c4f709f200bc1a0810914f52b260818176958343240c74a77806e033a50dcbb7203a2d4a362cf810a5104e65c5901d169d00be017868702710a9624a849716ba40745f94139958213e427b8a1b005e29ec0f18a770956191c31f819702ee284405c8f4b0822010c019828101ba063c09b81390d421b1415285d30c4e16c2560c4f909ee286c31f864d22122d8a343c0c91ffd12ce0ec818e805f29dc61384f722362fcc0808b05159200bc05784f9143612ac06786870d121b8c3aa84b316c62b042068b02896712ac2598358960718fc32690c122152b2627b84f907ba0f9c1f48bbf21822d8a017c02f006e2842017c02f09f213dc88d8b57156301640f3806e94ef13e427b84f502ba193414b8a77160a2b245ab8ab1006e00c45088add159b079c7fa4ac989ea2992558ca7715612b0618b8bbe95632c140ae864d052e13dc27c84f50c7e3ffc88d8b5717163fd40dd81e7142243c41ee900f0bce2fe48608bf307ce2efa53bc4f909ee13d40808a7b14ca0d041a18a77177d29ee24a849715ba40745644a7786ca2fba532c495092e0c9a50dc495092e2e9480e8b50942b07a47fa4a11892a125c5ff477580ee) (ReplayFast.packedGroup 6 0x3141ec517388da188a8b8ccb9066a39828a7c90b120e23b447f89030cc2453a8a6d14d005945be85585b09e8f242c14f88fa9223386c21548ef91de244250fc16d0cc20e8c0074a19921a0b7c45e4a0f84a6283a477c25511dd24b649688ec82b7099c0ad492d84aa2422479ca19125a23ca47aca1f11e928661298a18943f099c50f4a1984ce286247ac8f5126924b612a892c943f094c50f4a21a2de3d1c1298a20a2df3d1c49d491d872a247247ac25511e94476322864b22392b6628a8ad8a153194432780bd2151199e3338302a2db07ac0f38298a2d70a5c0f4829a8dd301f48b143458dd20d128b4c6630605459e2d9862299cf3ac42ac8eae99cb33942af855919cd3396672855d19e145962be827aa2c714741095161804609f28afc4ff064d457600f801b002206a4075806684e701945b140ef81de09ca8adc19309e504b60b4812ca2b3256416f8a0ca2af259416a8a2ea28f1944322864f0c7a451a8aaceef1e7a0ccc78451538a1e33b48a8cf07066a3baa7e7c57d1f9d453e0b79084a29b1944327914b80ea01cc0b14f6991aa0e544674e1b80be0caa64dc5bd06463da42104c239846085c1118e231c360cec64d514980fa058a8a3cff10371451679383331df1450e0a982ce9f5b11c422448f98496096c47c4bc388ca3eb45e1454b8036027c2a5514184b624d215bc169021a3f4c36582b6a27f0114297513da27a089410c8e02a27b37ec10d8e4ea277086c6c151398c8a18f4312508b830606040c2908aa10b0e5419184a3210a411289bc01f065540ae04c83950ded2d665ac902a8d77059c16f8fc50d7644a289ac1ed076a07ca3f7c2530fdd44ce5b1842aa263120c591512f82de128a896c3c706a2112214ac181030a0a52895c7690c2118de2468b5d0bd21c5431b45498a9a1522894c6570b2617627d7c3990ded38867a88fae9003069403347fb9002200c26a47f98ff21fec26a4b6b9b7e0cd46db4b5596aa2daa4e7c9cf11c9361e7108d86a24b30c462451239396092c12d8c550a8e23b24e5cc551396094c46f49cb8a8e272a890c0a502c5447e03d820ea23b11440a8842a9c43088c710511381321bde07086f69c43388410b8dcc8def0c8c2e086f6a21f07540de8c8a9cc739d473183331cad2d665ac8ef3066e3b42886d10d1b9606f46f9510d83aa07246be510b83c2071c0e98d80a21313c42778ef4a1e3046423b844e93a7094c4e949cf84a6273a15dc62d0575261614e81f4919319842514259930a232412c824f11b923264c288c90496232a4c2c26104b62612078c0f1053543b6070841ea1af068c0f64fad9f5a127a86ac3311b6d1bde37b8378a1932d6c6e550c588ca0b7c7bc4e179b420ccc6cf4e119c2e0ccc708502b96b23b825adcb5b1b6131f681581e103aa31f285ec44f089204747f4502b9b96074c6724bad8cd240ac5d64fd38cca128a7b4c14506f127467e98f6913a136be1a0833b1b5d42e601d8316a1630b0c0b150a98182058a850c60d0c123a1a58ec4c1097e2c7284fc12302360f62848c0f1053142361d088e4a0d300ec0c7505b821207b2826c909073228da785ccf11de20cd4785503785d2189a296c5170a5a001639e87471ec61a94002818ca05f388c64d83411c2940b601b818c825b11944d18fad0259057e1f8815ea03b0cac04f824094b72a4c14f8a5a838b077c0e28d80a013242c4838905159222f2801c8d7119e3fce1cd88d49fa709748014fbd80c206da666cccd196a07246424ccd83c2071c6f24c7398e63332604cc091bad3df67be8e889b1301d47de4387870e0daa6c2cfd318e131ce12e8ff2984731cc611821b1b120cec6c24fa781363e9a639cc81043631ca6c3cdcd0436361a7dac1531f6a0902671cce319e60ccc66b4fef80c610a41964c559fde3154666500384b6092c47b4ff384b6096446b4fcd8ab23b7a6b2cfcd1ac93fbe12e8ccc96a7351c5a98d769f9b157c2ae8d749acb35942ac8d62986700446194c499bae31246e04fc1857a2ca27dec13101213eee7c1872e9847375c6118c808dd31ba42514fb9806231e27dac2bf00fa152a7d3c07704813e3619184209f1305bc3964f7d9cbe0d0465b4ecf86760d047674f79a02a3e9c5d6472d8cd21cb45d648e984ce23a24fec02300ea27f27b8c02301213da612a826711b932360f08c8c9e87097462a400f801e128a763c1a307f537e61b38da89b7b0cfc7574ce9a012128a66fcdf9038e33ca66cc2fd1d1133364ef8c5984ce237a5fecbfd0ab2315612d890893a3239c12989d0989b441c7124c49866636e2622d0d113bd154e11d855293af278c16b89d69863016c195426f8ae202b41374c25818209ea1bec37d16c5308e19d8dc0982f01240ca4c099b720d046404b07815a2c1a5ffc28909562dda5fec55913bd2e26770834119d12b662728ad896232c445c44bf78612443a100d0b504012fbe7ef90b094ff191453f4bdd830a41a2139c4d104e50d6626d8358860f00e4183469d83aa1a72318c3990c612f6601b90f0978705a4850476ba1721daa0afc4eb02bd2c6622c8b18978300dc0c74af587c62bd25cac2f717292efe26c8f88977711648164b8f88fe40ba5aec45d1fdd03be0778b5c96e3073c5b843fb81ce2e3a15cc2d905710f5e1fd83d6976f17d485449a382d2268a5d8c475206d)))) (q (q (ReplayFast.packedGroup 6 0x14a410a821d0c0e0da43ba8b72967b0fdc5f84b35958a2cd48728b3c95cf0c9c618842315cd30162118c2e942300dc5084be5870a386a5d0c2271ec12d2e1b18bcc961b0f841f78bd107ae2c3238ec71d07752c063b38c5095fb04045804a8f8916122457e43b9891612342b783b88e3b12e438e833f067a0cc45788bfb21c6108c61a848d0ade122c1f283b90e061a2c0808b1b007243f238ec4b917b60cdc1a18bc715aa438c211871d17a1284650887188e3b12240808109086a10bc2198b0d17420fa42ea8a8e88d3122c246856f07c211a438e83b888d3122c244860707c211a2593c07700592bf630384688ecf123c2458515069515d60ec8bc087770eec5f2833d18ad0eee2ba8afd164e010462e83bb0972135c2788c5716960cdc01b8c0500b6438c2118c3f18961c041118e1287773174247848b1eae0d841ee83f7183230fc28a834b0ece0eea625c3bb07c60da46254e138d4206340dd806e8777122c24680af07752bf6080857595fa0d0c62b426d8aea09b2707c48323212d062758b408a3301347af44a18cca12820bdc17b0a312eb60b78bac956300fc5584daf8b3e16942a44c9585f2171432a4c7b80ca31ea63fcf49037131e67078e13067632525b5cc791b5e2daa63dc507065531e663f8c79066631ea290c2c10a4146ae8d582428b03160413c51af905e207c8d6c593121515fe2c1857f0ca946ae04d8210a3530ebc2b445798af215dc32a42e182ca0b8409551a789de16d2896c5f72259183e2f4845b0c1d46961558772931f171476348cb8cd6188a11bc8cb131e094c46b4099846e02628d1c32722be45c62818654a2cf45c473548cb84ce0954465501194aa091c2a8915e822b035c06982fb2036058c08a90589bcb12ec26585f122cd2d4e85a802d2036016412346b18d6240445a949c591b2099c4e241bd837a07446f2504d8302092279ed04d074a0e5c47f480180d6200279bcf1b1e7a110479b51a187660c8c780519f81ce042a6a6c3a90719063e6a68d62819700dc065818e9dcb3bac1f18ee4a33b13142d9519b8206040482f81f493d70c44186836a91c32384133825b13d527e649d825b13f14666047817318a92386491825d11c11ac63588ef2a26f132489b4f8d8b7a3e328cbc4c51c354656037805500b60e3a8c9c05b00dd46461758628a31f11fc314518d8c8a18e42b1518b81ce0a6a8c4c2a50015461e3388568a30b13ac1f38736a30728fc8bdc2671201424628a822321bd35366a083331a9925f65528aaf08be25f2731c9c308be252a530ce6314c239741988e66828311540a045538a3a154a822c4eb22f5171e29f904481db171c0764dd18b9e424234cc2e91ba105f60be8698a30300e45e2517d885e2fa26f0ce751bc2070c6ca4d7f839a07646bf510f9bc63a0c0e18d96a217224c44f83b3110d43ce02d8b629e1b0cc419e8ea29bff13fc1c18c308d633cdc1f38d768a33146435887228aa714042a94dd98a2a145c6ff49c18846031a4d4c9a9053e27026c2c341066a3c326c0c07121e5322e0c1817f04613216885910f1b0931c62738dd883b7346c69583e51a45075e26f8f40838307040eb8c7f18e2073463a41d783ae07640df8c8a83af321465a41c18382078c0e581d71b0107060e08d7b039e36620e0c1db038237928bdc4e309ba375a8bac4df09ca13ac7784c8583863212740d17507e20f9c74051759cc20fa472c514f8e9245362b7859aa28f10f4849c0e908553e767ce9009998e32ec19e8cc09f3b36f41a183411d2536f66de8e989ad306148be45878b0e45d2674c03718d13096272818e962b324410e8c7494c3398c19e83371ca5291e6b483e51a89285e1a8838a941f16f420e49838bd2043c22f84448d97268c365905c92d7260c16b82df12d5260e4c182d514c1281e03681f4940b0b3461282c88d2b038434a8711209d280e3308ce9162928061c080a48dd31944327851d04261ba403d816293ff164c2308f9c92b3094c4ff405380a606824abc2eb0c8a18f484948ef941e23ba496c08f224502560ad8565075e02543598095120d1cb63d5825310211ace1298a068573157c2ae8f4084e73cc42528f3e846f099c1298a168133248c12a88f0812b448c047912302b602644b382b902da242c33084a30e561a0c04a80a900d207d4139822f04561984129823705fa256450689570d662f2c50240958a8a025c04a8a02857302640ad9123011e0ae2359c959148e280215cc29d0c8a18f415c856506ce189c1688f8885730a7411bc25312b24314506409982b6259c891808f0e5a056c48591230c960264117822b0aca45ec330816f09461c943638499046e3d1c825826b05fa22f4486900905722f2c47e427382b6448c8bd8564813312640ad872d173615140fa81ed228e01ac139809901ce00f429a82fd0f1e453c8048b61079a04148a640998e5a07b40ad8545033a448c485866102de128c39286b30a6a0262396c15b12ce448c047829d02b6242c89182370aca04248bd872c846f05bc11b472d8cc205bc25187250d66151429a81ef033a026211bca190e59026647688ff0e5a0264168823703ee08c20adc15b125945fe322863d045e18928a3c1f503da01648a34a0f84ce283a8bed0a9005945ee322863d045e45e61b38626a2ef07d40f6806b037122ee12a88baa2eb) (q (ReplayFast.packedGroup 6 0xd7c00683830812122451e4383871e0e0c1e0839306a21a5c21186ee87830f041af838f09121234542848b152e00341c983510d2e10041b543c1871e1234244835f150a122c2388a96871f0e3c23c843306be122c2468b4515050e3e1c9903c86bf0e4c1af903d071e11ec1af43bb853e1aea1c7c00d07ba0e3c2e985b08247048c2ff82ca871f0e3c1afc35f0de50ee6867836a871f2d141af848b091a0f0a1afc35f08660e0e2458489125e0e947b78aa4863b0ee418e8bda86bf0d7c0a98bb1086a0f742d8800c86bf0d7c1c983cb06be0e3c211800d072610d41c1869708ea3f1a1dcc33d06862b521c7c393142d0d7e1c9835f1eb210cc2a2848b09120f021afc35f07260e3c1ee800d07760ee42118430877310cc1dc438f8a9a0c941c744318ace0cf419b8bc687731224245839301d20ee42b083c1954a0e94497435f878200341af857b0afa122c2438489086603a41dc857905f2001c55a8ab314ba0a0c0818ab686bf00342bd848701d20ee42bc8abb07ce0f8c55c835f15790f061c9838d1eb21514245848908d22a94218850b001a15ec2be856d0781142e234848b1552144404a89ba88d300342bd857d0ada157c1e0c48b091a30445cb8c3501660f0437f86ed16010eee18884ed1eae005c1dd4451823a00b21e5c3511eb10f0e21d8a9a87770d4c26a400d89161224234800d149104ee1c4838b0c960564215400d8bf611a409d800d091a12241dd83c306260f2c2288aa1115a142a228c5fb02760e4c22884750ddd114609d85fb08d20eec1e183cb0a8a12342448423153e0e9449543cb891a12241c98f590712054c2118bb115410f0e1dd85fb08d204ec006848907260f0c2fb830f07963d642ca8153115a17cc22843cb82760e4c2fd846907761a5c24483cb074a11d449c43cb827617ec2a2846907760e4c34b848908ea2aba1e1c3930d2e1234244847515410eee234848d0912290c09d83cb0726003423485fb091217dc18783bb104a16521ddc469078617ec1dd85930e060e9438047038a8a122421a8aac8e03122421a893687970e4c006813b08d217ec24483130de6108c1e583890a8a15243d483a5114d1bce246848914851bbe1c4838b0c8a41d234bc4490896191483c467f824628a22fdc4690912123c51a43c788ea11221e1c469091612245248469091e122451a8393001a04ec23483c709120f0c7ac838902a60c3c2118595089611c444043c382760f1c32285fb07863eb22fdc54508d2122454683a51241142e1e58548878f11a42468489150a12342448469072604ec2478a6f09162a5c00683c712560e9454f847120f615821e3c48d091222342478a6f09162a5c44786450a920f1c7d64469887610cc1dd846908d6122c2468a9b08f211ec5418593153911a6219850b02760e4c59684330776123c2468469091e123453885930cfe29ca2cac3891eb2108c19281530b2a11422fbd11d071116562fb85fb09a914a627483e10c16453209dc48f091a04ec2ca835106c614a4538848914de0eec33f8a730b2611a2294c48d0912123c21d8a6e88d310dc531413b8b2a0d441b1813b001a0eec6218469086614a2234c13b078611a461a4529891e12242948a668cff19bc3a0459586c6142c21983630a1604ec00683bb091612242178529150d159e5fd833117b511a609d83bb08d23142294cc4307d60fbc5ed90c31635142e245848d09120e4c54b850b153219d481e450b8916123426bc3a512510ee6325838308550c7619f8af0861719b42b3413b863a0c2c1dd813b067a2d2c19e8ab90aae136c243876717e23d941a186090e7a2b545d98bbf007a04f410a8091020a03dc8a543598156433218ec36906170c741dd830b09ae0f741fb8c2f0ade0ee437e874d06b20d0c5d5810915d5135e18e830b001a0c7c1a18aea86170d0c00683bb09ae0f741f7831f0615135e1dd84db0276155c3038bf108d20034547871f0e421d0c3aa8529096a165426b836115c1135e18f83f702122ea218ec4d7077604ec19e855709b62f54234860717a22fc45e6834315aa43942628b0d0639135e26b83bb02760cf4006833706862f1c5fa8adb08d22cf418f44d7867a003419b8343178e2b6c203831e827704ec19e8be086970114048431d89161234244842317be0d445418437152d0c2e8618abe827704ec00683bb008e0c2c3778701077230ec1fb8f5686170da46238361182a011c09d83bb001a123c245834b096a0d0c7ab8af7081e0fdc5908c3b15ea1bf43a6835902122eba09dc00d07ba0c7c1a18af6801b0eec25c871d001a314419b834318022bdc8728c3b09e22d2462884d702760da4623413b8ade0f841dc87030dfa1a943a68a1102022c82006c4f1001a2d0c25e84bb09ae0c6418e8361182214543b386ef1eca1c0438f873d17422ef409d8c3506d2310c3038a8f1ed60fbc10a821d16362de47fd9033165104ee245848d0ade11a41dc83c118860fa4055813b1635003627884d7066e0d0c1b08ae708d200341b48c0c801b15bc185848b091a14543b386f30dde19fc352870107720f041f4800d00061a5c2858c2515fa2b12573c55709e212ec26b84b9166a2b9c5f58bf10c0e0da45b94beb95c243945f54bf18a2a1d9c7ad852896e72bac5fa8c0521c52b9e2ab839318162fc428a876715ce3d941c6873d177e) (ReplayFast.packedGroup 6 0x43121a7c50f069d1cae18783130b7a16fc3954835861e0c4c41a8b6110cd1ac618783130d61163624084168ae715cc2c685d89567143c420483d91162d8441e4aad86ce1592554c89b0cfe215254fc8110d060954454473390a219fc445465d8bd2197430846f190322d8441046b9807613ac5a38732816713ac8344053850602cc35c86f100a51d0e8a78742953b13742ac86ac8cf713ac33d41a184f60a040d0495d92ba436a54bcf7508912a3e01984e50c920632546c65b178527ae3f283230fc1268e1118ad8908b13ac0c644fd88824382029c4fd00a520fe1299063102d1fe62a385630c7619b476388448fcf1c042a38391061e0c4c43c87f9108a110c44c80e90fce158a3fcc4d100560a9c3fbc1a31fc2402c0ff827c8d070eac18783110d051fd618783110a8a0eb41c4446d88da149a244c489091a123c437843310cd1f9e31d842a8fbf1f7c33f87e68e5720fc5b0888e8d8f0e4c7cc46b18f262d843d1468d8cc2126a332c30d061e0c4c7838ecd07be3c0a2c7d1451db514ae29588ab0cca22c2295c65f0cc222a2293c311062614aa27dca3113450f061d789ea86ef3adc75d83df1d3105ee268802b097e0c3400c831301ba16cc358412b85b204342f586590a6e0e7c04b848f08ce04ac81f83c10d1a149c36386f50e6a163c82e8377165613ec0bd446f88de2a3a309c2d90c250f1e18883130be60f1a1c8c5510721110e1918631209d0e46187831101460e42054ca970fea02a4221872b061a0c3c18987f70f071fe46758783151a0f9419a8f008f070c3418787828ff30c34187915502020c3418987d91dc60fa46a247f789a212fc2da47d9861e0c4c3e883331e020f9c6a847d19e660f9c6b847bb861e0c442a283908f073c2419a8eee8e5719b424ec6270c8a158a221c4d1097e13342638443011e1eac12d87f888872a3c22a808f0f4e096c3fb40a9952e1fd418883130fa202a423084550fb214ac3e740a9952e1f443c183a302da0c3c1888313093a1c940548f111e3e3be422187c30d0715141c440a98fea1eec54b87d10f0605b41d1849d0e561a0c0158019061e0c4c0548f0107ce03746a840a987561f0c04b87d1074605b419a80a88f772a5c3e8878302da0e8c24e8725061a0c3c18883131dc63b2c769844307561f0a221c7d109120c3c188831306460dcc3e58b61086a1eec3ea91470cc216fc32187350892110c3e74a9b8c86451a54cc3e307be31a254bc67520a12a3e08c9080951b0c341878eeb19a21fbe19d8eca8f131fbc3c4824b0f151fbe12d87ee8feb1f1c3cf808f04b61fd212fc88704be1fd2315c0a30c552a166988d37088234d2541cc4f0ef603042994a758972131423c4a738bd22d7432b85930e2644aa538c58307a529be12d88d494cf05c484c495d85be2572531c3ab18f527fe16b89fe94bb31ec521c3ab0ac928d652a907f17bd28a63389022942f41fc5b18246932319c44dd856291b3264412988d89423016c4fcc03d00dd2636129898c938b0a6428185cf21c51d06332850f068907166b383e71e4906f60de81c50e8126ee2a290f29173431445c49b1a29644824adc8df04c2261a456c95b115a24224adc26304ce233249dc26112790a3e14790b0926f12ec882492b93620e744df4929918a094c4ad46ad95de1ab439149218af60f6247bd175208a36e426c8db691e3167c2d284d491d323a42af8fcc91d33b742ae8ef0919329e484748ad84c22682446c9c504c6098449d488193f209744744825924609844da47719e9a339a004c21b001107ee0c1805b061e00f45934009846a145c5ab800903f50cbe19784c306ad1d9e127826111e11bfe26586fe8eab098c127826111ed1d060de8d7b039236620dec1d503791c862a380948e3f01dc118471d84561dd238ac63b17091c261598b1f03f91c0e0b688c88e0319b481140f18b9e03c237fc2030ed91bce1bd8c7a8ddf3afc1f88e968ddb17148d24531843e14c43568fd68257043416c812a8d7712ec26585b48d2f098c13388da8c5f04a44ae462d846a304a30dc03915f517fe8c485788bf741ac82745f78cea46a22d4c56f015e2d922d0c11d0792112a2cac5f50cde40da136c4b9098a16d2105c20b00f645220edce8103b502ce059826c8aef137c0c5456d9d323a4c19b8e8e8acf0e5c29b86f68a1713ac26f8e5c89af137463844878306413223cd00d0ac511d629f911288d3002c234833706862cca234cc2106ca2f5c234845115d911a60058333165d11461a0800a888b13a4560914c886302bc1f484018ade0efa1e1c11d018d0e3e22d875e86bf18bc31683b3083e111418ec7150e1105562d485a109a900361c98155063a003421d916e863b10dc0aa4121824211420aac48d0912123c1af8a6f085e0d7c1e18401071e003418e8c31098a05541c1891682ab0d7c1e184010912123c18e8c31098a43cc2468a6f084e108c1c7848b14ea003424384310b5a17cc23a865502aa14ca218c35f0912123c246843514dd10061c790cf081a00321e1c48906be123c1c7848d14de00341e1842f086a16ca1e1c489091e1234537857b0aee424a1e0c7710c210e3e00684ed09720d7c2188c3106390e0e338866d0b590d7e1c1835f001a0e4c2f090570c363f1a1c1c38309161224524438386be122c24686750866135c54c435f871e))) (q (ReplayFast.packedGroup 6 0xe541d788b50a1e0c8c7814273828a127c21988ae828b144409d81450916119c2378273028a122c288846723321f3a139c2a109a212fc00785ad05ae14442c9814508b60d3c1394145869e144415085930cae127c12b848f09a212fc00785ad02760c3c188831310aa1cac33f889b0c1e3c3c3b4814506e63c721a7c49f0a2204ec18883130916116c554848b08a6144422d860508ce0a842c9865704ae123c09d83c108de0fcc44f8537069d11be18883130cfe11bc3df448b8a56134425f800f0b5a0b5c28882a10b2614e42c884330b5e17a424545af84ae04ec191831106261cca245c53909a212fc00785ad05ae144415085930916095c2c883730cae123c30887690e6a1bc41504591861e15ce78484a51dfd14ae2958539893e209a295c2df23321eda24fc2a105ae144441784610d1a1c9c3a9849f0cc22afc30882df157a023c3db42578a220a84295859304ae21e2295c52b0a720e4454f85390a56144416b82a10cc2095c230868d0e521d74341857284af0e4440b86830f6a095c45a458d8276216440582570f2d15ce150800f061e0c4c8a3843d0b722d842eb9129053e2aca29cc52b0a220b5c09d82a106220c4c43c884910de19fc230868d10d61ca4392870b0eba1c4c29c88350b7a0ecc20fc41f02863e8a29cc5bf053e44a2295c52b072b144416b84d1097e003c2d6830d061e2d445ac8101072a063a295c51109a212fc00785ad02760a841888313075e0ea443988791092143c2c9867f10d6129479b4511801e207a16bc00f235e134425f800f0b5a0b5a24fc00f235d122e1888f13094a3c5a23bc5f505ce4012239c5bf053e17621e3c4d1005609ec34c438f841e419216cc81b05ce1fc209dc2d9233204ea16cc2d90f6d04ee413800f103e0a8409d85eb02de27fa18ec48b063a0e3a16cc2d9027704ec41742d9801e207c00784d1097e04ec2d682a105b2164c09382b1061a0c4c1e382f11d710f1e00781270ae504ee1e3813a872b0fa4288413b801e04ec23b83af072a1e7c1338886872b04ec1ca849f08f6117400784d1097e16cc239449f893e11dc09d82a1001e11ec1d7852b23321f1c3e987cb0a1e0c8c332452b886604ea24fc4770276127c1d484c7a3321f0a24fc477072a04ec150800f061a0c3c24f886308ba11ec1d788730a1e454c77581010fb1127e23b83a90275126e1d9886688ef050409d4395827605041508395113e003c43f813b08f60ea4435850f0cca0c8c219888a872b04ec1d78141861a0c4423d836a827704ec336800f061e0c4c37c914682770a84007830f062614ac23b88871152227c0a0845511262d84420813b09361ca43ae85bf053e3de42ec82d305aa162c3ff8e0f0fa504ee187831106260e4c09d839488ef11dc13387a688ef11dc413448b876643b223bc52b04ce17b424582a1001e0c3c18883130f3e050422a87a30d6216fc23b87350e4a1a341c9839b02761e6a23bc5370a721e6c1c8878a87e70c3c18985bd0b7e20f2150c49f07e622ac1888313054219fc1e3885b116e196c26384770faa05a416c810d1785131e1f982a1001e0c4c188830f15361122150c4c70542200a263c3f31156003c44488a108aa4054393868f098e22dc04787d505be2c62263c4d1097e133426386030f62096c3fd87b107e622ac007830f0626451c130864b0fda1f9c41f45738056006406e4511861a0c4c76c83f11e490fce24f83c108f611ac4508433112a127c0b987d5001e222445b846709a212fc2d683af0fea21d4186830f06260ecc5ae87170e0a0fcc28883231e0a0fc47644511861e0c441898d591abe0dbc6a743f3893e0ebc3fa8875001e2224187831301920fcc08083231dee0cfc66d449f8f62099c4584473861a0c3c189878282db334466e833319d9003e26684bf09a205b426384730ff6003c21b88ab0c061ec4133826104a622c43f687e7102911ce0b682a184b61ec20b6c2a1085e05b43d1800f04c21f94140860304a6099c40787f911250a860b6843708e610bc00788390b7e1e8c15087e504ce15cc44942a18a220a8450f447382da10bc447416d801e11cc336816d086e408c396447388e610dc0b688a90f560ec41c88257102111ce21b816d115211cc010830d00320c3c188850f16a23bec037832310de0e4404a838888e7127c007416d801e127c3c7825b0f1e003c23f847302da023c3f8416d82da198485187310db616442c687b68b231984501858b0c520b44181458d85fa2b24411449f8726127a1cac395074221ca2b9c66d0a4f1c842b1447388e6149a24fc30d06220dd623f836a801f003c41742d787260c341878b58828b0c441898735216e17a4554400f9576134425f85af0056242c32b842f086e2084413849f100e0e4440e816f072a128c394870b209e2064007829d05461fdc3ed400f87222074191816f0cae0e5425187250dea1ca43858f8d028a0dd482788190de2123455f87350a7a283c39886db0eba1df410a830f1f8a280c007857305ae1644288881b17ee1f6c0ff82a71bf9127e2178821091a10dc4138abf0de2195c2c687b708ca05a455b849f103a1c9439a85390d0620aa55fc311062617ac2f4881b0cfe208a378c30f062616f42df86f0957b0b743f8458d81b20c34189858c95771fc412d878e95732adc341879a956f14fc8424ab58546) (q (ReplayFast.packedGroup 6 0x1e1a00bc805003e005c012811107610096402812b004a00a40a3839d02221eb2012c78d0256024c402826504ce0ac40bf818302221fac16782d104620092167cf89053a2e6a132c80504ce06140c08183216a36cc12086452286215a0a3c01f0302060c6d988708257005c4028111114e099c3d441118302060c6d94093900a06040c18db3100a007c049811100521eb41ce8870822305fc0c0910c8127005c45382650f5100a600b8805003e024c01487a88127005c402801f074e0e7c436402987361e62012c7fd05a6215a00fc0a30aa2121a00bd199100a42d40c181810482054c322907f09a600a401284cf086e005c1ab846b089a10cc7f44017900a42d40c0907f030636cc12080930c96422c21b815902a619142698029003e005c22783d905b204443cc87ad0f22159c3d04111900a42d431e8183030209040a580170952007c83f864502a60df422780930c96422c21b8185059e14d4088848d025605940a3883310c2211c43485c101c2043422e85ed06be1ce20a3c4d300520f647d7883b106e11748d0412b8f823ebc3dc4111900a42d40c0907f0306090421b80170c8a054c00f815909a600a422783d905b220140c081831b66099c4484017900a42d40c0907f030636cc120814b0c96422c21b818502a61914167815909a600a400f817f004a005c22984a508fa11ac1ec82d9061a0c3c048821504620b44088887b112e213c3bf87c902562242088c805216a06040c18db30482192c8458437030a054c32282cf0a6a044442983010f79044610a848f100a42d40c081831b660904049864b211610dc29a81110fae22cc42188a302ca04340a385c101c217b42ad87388223123c40290b50c96422c0c181810482024c29a8db30bd60bfc43e88850f8a20dc088865902ca41f217fc805216a192c8458181030636cc17f87810f9a2274095c16502550bfe3af82ff02221c6c3dc869321650c3e3d987910f2a1e943ce82ff0f410c3643b883310c2219442382ff10d10c06418884b10ae21742e086590c6d051e416810d02ca123c2f586590c261dbc3b486fb028e1cd420d8b2a85ff170418e42d98c9644ca16bd13b1b590b1622f865c854309c4167428f88462952139c5dd0bc2195212fc3ed07ce39ea12bc1c317b108de020806e842711742338463154d07763aa8236828b290416f895e81bf2094133826311a1006600c8cbb06763a6200cc3350666331a007c00f028a037c186830f02122982007c00f087600642aa83b10722204a0bdc33b1ca50066415800f0876095c396800f086a1e3c12980191012203c221817b0a8a20320bdc585001d0516186830f16a1050e29f902a828308b4290402b99560ccc65a4027866a0d047334021962a32da00cc1430032003c37680212032151c21c85c50556405c0ce80df09a200ac186831304fa05140ed881e8033003c155810102821bb401090190a8e0e4421c85c5202e0674187831316c2037c268802b097e0c3400c827d033205148b3881f07ca009a0a2c4d1097e46245ca85b4804f037c186830f1ca632a46c881d313d500860078439202e0aac2e284d10056009c2668019131e04ec010810101ba05140fa91a7041e255c2c24021861e003c15585c501ce263c3c4843b06262d84396816f0cd200848b6919f02961eec40e8807156e2082010c0df061e0c3400782ab14c20e4c2e290170dda10ec4c7872d1f120b440ce813b231219c40fa81050462003c2e282f90042009c2668213058a0a3c5008654828b134401584bf0032037437590650b69050e00782ab061e0c4c5b0814301be003c186830f062610e48858e651cb20ccc73e4143801e405c268802b06220c4c33f827c8283037c186830f0626399472c83351961037e0a080df0f0a051413187ae81bf05040bd839109120c0417f829d001e0bf4188831304c21f8421a843b08720e6404b89eb0fca1fa43f186310886128c3ee87250b8a1bd41bc86350c66108420e81430766037c3ef4145801e19c40a0817b07220c0417f87850f3610d421d81df03ba1e8c3d583230d8e0d120a0c1410876003a0a0c17b07220c0417f800f04be245c0a0826710e610d44c7814482830e4448b800f0f361eac3d78435131e3f4c3d181410f25097e0bd82579452003a0bdc00f102605ec3c584350876203c39683a3214a1c9437a8683101a025c19183790a6a16120bdc81306020bfc0078253086a10ec3d18ab90f55051642088a90bf6224a0a0cff9209d04ee33885e681530d0470c400f8282003c187831302f602a421e8b61028a04ec04783c70fe502a610a8127028a04ec007830d0622120c1b5825701520ba440d42578282051401384cd07620e441c7858c82f70504007843d004e0064048830f062603a421586430c76051400784d1097e05ec2d9862482f708540a2813b05b105062198145028205ec12b814508da0a840078313075211ec1d78863098e21ac439845d0a1e3cca12bc17b028a11b400783a910c6126c435417b828a11b409d800f04ae11ec1d7910b233205ec426879f176e097a0bdc2a10a1e003c0bd4257828a04ec013801904ae0c8c4288bb708f61654048425786260c3c2528f01028a11b4150800f075e4664781850f110e227c22e87d2828b04ec150830f06220c4c2888257093e051442f88af0cfe229413988990766) (ReplayFast.packedGroup 6 0x65c0cd40cd8016095c066819b958e446c1998b36819b002c4cd8197049a002c26e81f107ba0c5c373868b062a00bc229819d019a105c6138fff2236055c1998b8a82af07c41ee9118819b00bc326815d0532065c00584dd03e20f7418b86e70d160334094815722320d345c1415789de00bc326815d053205fc0f8864f092a055c24b857d04f609e400a801d03360ca42848345040e3f9421c83d4819b033405580ad015e1a1c8b28b9084af095c0bb800b005e07c4207829b06822e8a14dc1f104ae05dc152840f0616002c48585d505350c2e20881f0854b00bc0f8863f0c9a10442f34257829e0574034802f0192042a0e9c4c708ca115c4b041a194ee02ac13d8a7a82c308743b14139811e2742027c22303a62a3a017c109005e06740058139009e0cec017819d02720d9419b8ae4809f00bc0ce800b143604e2017c109005e0584563830b03e210342288b30805f002c18581f1081a13d426f830b054a070c0f883dd07f2042412b802f0e6e2f4a017c4df054a070c01781f107ba125424b833321720d0436f8add15961a9c194857d009e00740d044f5861607c426ac41102ed134622b8948899b276c4ee845713c5124e24a8493173a2fa461e44cb8b3612d47b040b3a172415405944758c9e18fc248849706ca2cec2b089168617306c0b0830a865f04240f7430b865e11d4005830b0922125c1d8430b8922125c48b830a88eb002c22986470c7e12442498c1b06ca188c1ed8b3b1852088c2ac860713f62abc555808f08b226021edc491092e245a197c00b09a22d341978be71836124424b8365122e30b2197c1d503e20f7485c86e70d4a0b3c1118c5e85370d045f3416189ea07ac26a824d02c2193c123852b099a19340ae81f108a6105c613829b0016191c31f832f0726188c2b183db0682156423a860717cd11d624a849715462a04511847514bd0f6e1a08be2865f09340f88453082e114c24a8493092e0dac509807909960f6c00e832f16a1133612681f108a6105c613819715fe2b5c56580390ae2133457c452b8016306c22986470c7e124424b83650c46245c6168c290c0e314a291c8c71182115c46144d5869a13d40a7845302ae093409f8197001607ac0f88647081a178c29182cb09aa18bc56883411769148e22986470c7e189c7e744f583e2114c323815d0c7e193427a84ef03323f2c00a85230bc60a6c7e790a7189d13d60f8864d02ba093427a829b0a4710e415744f583e2114c24a849317d23f4420b441389ba00e418b439d8c363dda185cc03179d07c61ce830b03e213b420983e309e907c620983df07c60c2c0ae864d161e040c5d1810115ae002c8c48197039e067414c81f11e962e1c141899488270c2c5fc841317a60fb458b810108a22ba2209c41506170c2c22986470c7e188a185c30b0a46104c4ba45238922124c109852308aa116c4bf452389261244109897b08c225da209c30b0922124c209896f12e1104e248849308ca117c543439d861612442498a3d147611644af430b86160e74248825b120d0e761ce849308aa241412d830a873b0c2c12d890086170e74291853508b614ac229864f0c8e18fc248808f11ca27dc209826713ea188c5fc8b1707da2f4c1b2830a873b04dc1ce45358a561244249808f13e114ae291839d0926118422a8a4d05d6276a291c4930a46023c4f345238a4614ac04789ec8a570e7417589d88a47124422b808f13d114464f6845713cd13fe230845513e50e7626a839d09fe118422a8493149913fe26a839d09fe115c52044ff892628ea209c491092a124c4f789f1076627a21cec4d5073a104c248851108b628f21cec39d09aa114c0a78157027e2fb4047849117723074288836506ba2f4c50e860d13ee2a4411383eb167e417c620439d89aa12441ce851109fe28f2288c4910926292227fc491092e116c26bca7d073224e2209c491092a124c5508aa707662a421cec4970826115422b8a6d073a249a209c493092e135c1ce841289af247c230893289ab114c323863f0c4d134e00d806e89a3136c26f8b4c899f15c427086090a2e166c3a68f630d6e1c22266c4e707d6181c33e872e898f258c22f8a48897f005c129878c89531d8c7ad90e080c7018c5af40818102148c10744a582e204fa050c0a10059128e14f9168893f0e3463d423780b608da24dc39f1fe51236325863d0bcd122e1148518891313fc8b8400f801e23c2243c00f14e911f6007908288f3003c37f4155801e0552238c00f08f10486007812088df003c5a9446d801e419a08ac00f022911ae00790488843003c6d7441d801e35a220dc00f22b90fce00785488403003c10043d9801e2fba1e3c00f20b1036e00780da8783003c7d2439b801e3f7a1cac00f1f150e460078bdc871f003c8064379801e1db21b9c00f1f7d0d7e0078faa81d7003c075434f801e3d42016c00f00590d1600784d4863b003c17d8a791c42423a189c60709590c460b48a8c858b0b7c162430f87be1ae2186c2e714b10c0600385fe85ff00ec5a042d9813e2002077c4d301dd001610e80048543046c15042cf80762112132c669225d092e27584d6828f137c2ba414188e244b2095c077028104460078233002e406a077c5c901dd024e5cc8b5a800b139400240298af62c42012c66f2051007e00f824b002d007e645801704a6))))) (q (q (q (ReplayFast.packedGroup 6 0x381c10d8e9a8bb701d404845d79f4e423a2d6c48d0b09127e33683e7a246158a16bc3eb1d850886335862480c308542d6822105ae01dc24f806107ce08941b28d9f20fe36ac2ed833304763684879824687cf08542d6822105ae01dc24f836500c23024624823b00b6285a11dc1530bf6423a030c215093e0b5c1b28077044216b417d801f047208ec03086110bae36b46cf80390c0a31dc19a8da1051e1bcc63d8da71b460db41f3872f0dbe3d948938df88baf08941108215093e0b5c1b285ad047608e400f8c09007a0164082831c893f0b5c03b85ad042a18bc2eb849f20fe423c8cc8565122d186e00e846e893f16b43178221093e08946d5833d066e186a24fcdd7067a0cdc6dc849f1b8118be1108da5044a37322ebc2210bad186e6cf849f1b41175e30d82250bae36aa30dcc811b9a0d0c6eb461382a6052c09f45eb8c8618e42f342d7844217ac16b4611844234141128cf880c301dc03086808bdb10bc52a42218b5a17b483f822104463b0410b8e0b00ee085430883651d360ccc1a08ea5199243cc0fd908f048e044c2fdc3670bf518467608eb10aca0cdc1a189171d4a33242198a34893f0d8424f4605807a01648478171063917b61118221042e382c2d682391d8201dc17d801f042a17b41b28e9b06660d047528cc900ca295401e908f054b11b4302406180ee0a940998061060d17b61118221042e382c2d682391d8201dc00f82151d620cdc1a18ea5199231ec2f68fe28c1f3a8c1a08cbc8c0b05c439d427584ea0d122ffce9f19820cd474945fb807a052c08880d3027d17b601e908f08130d3c20445ad8b5a17b42fd82250bfe0d9460445ff8b5a17ec1128dd70bda32041a18dcc8bf716b46d585ed18ee17ec1b283411b3d17ee2d68dab0bae17b62d685ed043208946c582150eea130c4e8856507560d9489245ed8b5a08546d6821b1b061dd42618dab13a215941d583651862385a2f5c219044a362a2edcdab068231da2ebcda5068631da2e0cec119920d942d7c3411d3516b62d68223042e088410a8e0b1d821dd426183651d3608544e8834119920eac1b28c311d360ccc75245ad842a15944e8459b82ee06e22cac10501ee02ca2c8c46d0165163605c802c8b030d7c311457f80c627520c4cb0b03111136090844c8af3090c4e8457583a206222b3c1290c1a25a22adc0e3018d1526306860b1e6114ae295890c8a7b13a45e043139f260c4a29dc55d062514c6011847c8a1b147c1ab44d78a2e14c2247c4d707462472184c4e10c0e1d0c18942b58a2a0c24270856f1f1e3e1a142c77b20662fa208fc11f02fb046c01640e19ed20e641d189ae816316f433186f7091e413c14f80e10a7a14ec38887070d861b6c3ad828522d2426c2ed857101620ad4286817c8a7f052c829453985f2039c059452b84c2099c129825b134a295c50689e30a561c8448585f714a60e8c29c82d10ac6282c047895c8a733e2414e829f145614d683990228a57099c1298a571452283227acb7f0591135617d80e902e2045439d810b00da11b2247c48f0d29131e030805d0165125e1158c2a892b10348104493892612546b783eb1a8512561ef83e11a95124e5238d72892301f405944898476458a23ac99500c70a7c485400b8016018a234c00b091109ce005827288a3002c2c0431d80160c7220ac00b136110260058a66880f002c5be420b8016082a08ac00b02290ff6005914a87eb002c2bf43db801615e21eac00b23450f060058c7e80af002c02b43a78016325205ac00b01690dce0058b948617002c84c430780160f0205fc00b017d0a96005877683e3002c3ac417780163fc20b1c00b0ed505760058372829f002c32a40b38016058a017c00b00c60caa005c2a5092e12540a78bdf03e200bc234863f0c9a05dc00580390666057480781090bce0ff45f983e7015e2bec059415d83e2002c24b8495029e2f7c19982a502ee00bc23483dd08120fd4603815d17e5093616f8bac83e307c4126814f005e11a431f8491092a1934203843d0212179a152c101029d0a6e7c98f8684af0e9c4d7424d882a07c60a7800b22362f245848337179d055e7bc89dc829f00bc234814f02ae0d9c5724157829e00bc234836900162c240ab414f8726193c31f814e83870a8c4b541a1845614620cdc22b0eea12ec7e4419784563f2a0aec0af0739055e1a08bce828f101c81040cd9f024242059c4dd060d00be05981f109aa00bc326815d016646240ce8299001603340e184df03e20f745e090cd0d4602ac344868714f615f40d040b3801603340ab81d9028e1934017863f0bce137c0f883dd01660a920abc257005e2b3c0ab810102ed055e00580cd09be07c41ee802f028e2e8c85c86e70d1600ec22980c902ae105c6138b80828f051c017864f0c7e0d945d3814f8ac20f6a0a3c19702ee07c40a7911b0016033426f83dd03b2051c5ec90cd0d4202bc3a4829b0baa16743038492832f103c0f8414f8c9a00bc31f85e704ae002c567910715fd0336017815d029e065c126810b0336432c017819b032e03345d1834d05fa2ed20cdc0cd001600bc31f864d0bce066c5d182a5a20e2f9a0cdc2a522361934017863f0bce066c14d42a5805e446c5d2800b06ca0cdc5d3429b980e002c1b283371859066e883800a832f033423a8b30819b095c00580cd0072) (q (ReplayFast.packedGroup 6 0x3cb231fc2db0c7d050e4ce89951312267c0a189988c9b3a6c66483411d8111d623a82a31215191e4d5829f139118fe16982dd12d918de15681f4873b0fc41ce462f8a4a0d122ffc07d0421175e61b846508ae25e210dcf670ec9018632185fe808f0184023821504b1018610d804700c208547a185650bf601ac01e80f7020a0eac2eb46259cae1754770461f9f223d5230dd01f0bce17140dc45ff8a4a11ba049c093219243546df45d79b12105210dc2151e86127c10d45af86ce2c8a203c67107cd086e2d78f430aca011c10a8259080e07cc28c85d714c6086a2ebc2150bad101e0238f43042a448c2b182590c7216bc2b2806105de14642ff84f504360eac15384068bff08542d785d780c2011c2dfc77509763f522d7c047042a3d0c12c856503de0eac63d83650c49163e7bd8a548a63008c05244ab87b616cc25c85d0880f101c7aa8011002a43ec1954407897212f4255832a8793004400d906f1ea90eee0bb83c0865b3e7c77342f38b7e0eea149c6190b1d03c6874814b01e1045685e83d281e3447c26183c0808f011c07882930a8e04544fc42c189be032a078c29301e236cc0788a39008e085463d862f19de086a15fc46f029d045600d811481e30a4c811866d0aca151c02382fb00c2085403b82f3058203c415f42c18dba00f402b42bf842a0184149902300ee19d42b283930a8e011c1688fdd16060afc1238c850a7e29bc14e8f8881e306bc1b28fdd0aca018410a83ab0c4a0cac1948c7b09863f0407842bf808e0a4c0308fdd0aca0d942db8624852708540238c72851b108c8af425b82ee06da111c28d029d085e2ff8f3e827b0fb424940e389260fc479a4047808e1c0402380e31b66068c0d38a390a8e08542b28585052604f450a836518f6085c12d8f46842f177c10b82231c050a4e02380e31fce36cc02e809b0466005c030821505ea0f1c29f81e50c5d038e023870101c50456008861a81c7038c02385470466005c0308215022a00fc0f381eb145211f42b5815905de0a4c2b290230cea096c1c9806105a23d1c15f411581c6018410a82f505de01b42d7905a81c7011c38080e300c2085417a82ef058204540f942c180c2011c81186750aca0a741c982d104b60afe7c489068413249414f890e81c7011c38081f503de08e417d8061042a0bbc15f8406808f085402380e3027a0b041048215224609140a5809b00c201147ea81371639086e054821b0c6504f60f3813c8583085402380e32246091404d834a84bb003c2464209842a011c07181e5027b448c12140e3808e018410a86370c3e038c31b8215008e1464119801700c20bbc12e82bd04120afc16081f3007e175c0358f55069e00b411e83c70972031c196813d07910b0631b8047022b01142d740e38c6e0854023806103ca0a9c1568fb50a62448c1238159013e05c41198017022a0bbc1608209057a0bec0228fd5005a12e48cc80c70cee053c21280e28c6f085489f80468a63085403082e9008a08cc00b8f550976448c29882108c3f0ba4308c6111fa9175e0f382188b1f187c0a743c9a0fe08542c788e1086e0f241d88c5b06d5163e10a907f0b1e46642eb458f8c6e0ec448b84610b1d0bce15f813105e504f609e88c884bb096c12e893c81c7008c0718521018e053c1fa85d08c7b18f41f683ef1cc118f672d83f11d0d17361f58d2488d311a419545c98b92351c63683351aa517262e48341066631aa2e4cc69067634fa28fcd251d0e0fa473d446f8b9a17241a2431d8242113a0a4c51f029d011e10a9123008e08cc00b8061007a232453c846f026a00740a481ed23320c7431b80a3047224641d88d8682930424023c14903de07d417d8061042a448c53c8047026218bc11c8406808f0bec030821501220bb4023862f0c4a08e415f873b14a905260a5814903ea0bec203463784ba4502317ca3918f6308a312cb6b044618ca308c4bb165117fe1f883ef1dd917961d88b588bbf36446cc83331b2516be11980170472082420444d59b22365c1f68cf68673031c088432d82a6056408889c11f650a962ef85e5029d08ee38e84bb1f610866891824680c3018410a82191f9508962ff8225197a0cc465d422586720cfc747421980c208547e48c2b0976448c11d8775054a44f419682190c2223e42ea8ec50436383210cc219044a3134711432d8b0a2742152c21500c23f2425d823b0eea14640f585af04320894817423b89aa08540308fc9224629e425c8519054a079c83f8247186208ec2b642a5842a01847e4912314f2011404885190972135431282fb003e07cc2d78019034a08e4152832c8c4b07940f5907f048e386c00c44d5844a0854030912314f2146431784d503ce091c11d82fd0c49135610a80611f92448c53c8045012218bc25c8519003e07cc31981a518f60cb405184d48c5f08540308fc9224612e428c81e503d641fc1238e1b0c65181603d80a48bf7190432885628b5f18142fd85af068218ba2b6c56d1e1a3abc1998e9e8c6b384470f46339e163b3c66a833319c102a663c86330152325a319c333066a32622d7c5af1d8118c63188cc70c663302318c6311d460ce475746318c6218ce19b83431979183e07980fd0165006600c860f1d1d18c619d8e9e8c5f086c70446259d12397c19e8e768c23382410d8ec08c0b332410d8c928bf7) (ReplayFast.packedGroup 6 0x36ea1d0c3a112120e8c52743a1874a0e8448341cb80fa072a26ac2f921d512de1998ca0867f12dc26a833d067e33ca17cca3905f118f6808809f01460ca21bcc3790bf21bba17cc63d18f612e480e407ba1f20be202fc07b00be0292341d10108a208fc34145cb8b960a32377c11104811ba60d2802c8d2b07240f08c8e8a631de405a853101b900d601a803918c11a061338a4e86230c444da46699fd63a5a32dc1ef054e43aa323cf89147918f651c8c7b06f2465c1204145828a257412e849287d70fac696459d9a7a0fb474e42a983720aa40da43398482054c0ac83388b07044412244d599ae0d0c77940a187460e8446b409d813a028225bcb891e5d127e8c582ae864b0c94299449d924e0b7c45f44778be629c21d6c973074a22fa1b9c24b1f6d0c4613388d085af331474b83411d750a5616b8e98851b19a44d9425d9796161c16482c70b06427a0e1c6ef1a6d07064bf845b12ed050e2c38bcb0ef5036606c814304ba16120a6c99705aa25020a1c1c30286053404782f0829b036414685450cba0a540a6414381b2070c0a1825d08ee17741b94143838607cc06c86710dda408c21a843908760c441468545091a0eb40e08142875b08a48d3902720023f6a188c0d9086a19c417b814d051a19142a283d5052b0bf400c428d8b0a03620e1c40701b105ee6718d851da20cec779414d81b219c42b185450cba009a06cc1c3011e127c0f986810386053406c80d3096e07cc60b81c10dd21bda0a6c1c3029a05c4800853f0e7605ea12cc4671295070e55681c301fa03cc12c866d204646342fd85631f2a15142088f450ef202dc20a425983e61c343b9847504b215940f983af0d7236cc666828d004d09660f981c3019207042b2870d07261dcc1d782590c8e196c4d482df025909662b2825903e60ebc0e08027051a36cc11681ff0de90a362ce88d88387096455681c30cda0a34117849c851b07cc3408259038619b4811814d03e62ab425f85550aca463438685630c4e3e540f885430a8a0d7411685c7052a009c7be84d5051a37640278cb3153232c20e1c14d200209640f9863d0d7208bc2b2918d0e1a0b343b986f50386191c32d895d0d2a043400c8311075a26a237ac95d0ded18f60f9863d0d031c343b984748c7b07040a6853f03e615942b5918d11b2009c2ce83ad886619d41d683d48b3b0c841c9863d131a0eac38187250dea167412990c51325096612c80430bb61a04039872684b307cc12c47278bf6183a38ec0730c1d1c5e485829f14491c4e485829f12b11c4601c803518cd096629f82588397002c059807b005905ee0b884bf02e605ec21e41c38386072a237c46f0ee51c267dd84ac892301ec24846c58d8a1a7a383c0151ee105ee06c8395021500ae07983fd0d01009e0bd802700551c1630b827284bb12fc2a0854304b91ba637489868dff0d9c09f460ba1423a343058e848df30d0469c46f79c9a39141a08ca682af275c26681568c7b235445c88da8b9b18f468d85cd1a5505ee72e817b19511bc628b8ac28dd30b744d246498bea0bb2268c46509a1171e2d185ab068916764a285c7127d0fd6272864903210f4e1fa83d2835f151c0d7450d8a8e11f2189c4e506260632184c3e10611006e00e801a853331ec14c43cf808e261a17fca3105fd0a666e88327079e140c14c407980f2143200dc01b024a131a2cbc03500723192257c59d095e165a230c45f125d1156109846108a91ade1f18e948d3304d409880b280c3192c03040bd817a1a62346c5430a110966639856b04b1124e346849307de1ada339c6730cde16c236ed0330ef519868b2857d018202f433082788bcf19ac2f345b58afa16d228dc155001e12120a4c51b0291077e2868b67074d07460ef81d11b950cc61988d528d6316940ae449b8d62365217cc38b071242540a581590dd10afe17c82be85870b0c888827e84af400c49590030936095a363c39b048d175e7238e4d066639120d7c1af04010a8e151891a88d71c3423544998932175a331c047153916fe11785be8c2308b430840f1847203c20b0c4e502c111ce331847288fb42d423e4479897611e2361c04721bd0f6625f83d886f312fc1bc46b9845644fa17fc1691efd08ee115823a85b3011c17f40e581ca0b62356c2bd097a08a425d9161042105de0ce81768b530fa42d44269808e09a2317c4e30d59134e22e8a72840f0e843a0411b8236081a14bc4bf0c5d0a563b388d104a6262a009c01309a503ae14b829501d51ade1f1813d1dd11ac60ea8e7488d70a542354207803e081c1664699818202ca34ac9a7053e26b213acb4f145903b613b80ed04f1081e103827505951a4e0d681ee8d1f08ac7ec91a68c5f0e3c317468d9e6a038c8098492890f2e6c33685fb0e1a121c2d681f1001d1a2e1c7814e8d0f19c42434569808e19c42b441e383c6278a341d0a904ed19fe33686268ad3272c2b4467d85aa27920f1c2df12a5072e0f18cc7039637aa0f1c1e3039a321a0bbc00702ed15862b08f6d16cd19de22d89f0839f3a6465d81cf1bcd0486090844a8cd326dc4a3466585ba25a228fc3ef0a3d172e231846112a114ce2e5850887a30f44299466185ee02ca32ec43522bd085e1f682168cb7253c14f894288ab11544bd4659a196179a32ac40d0b6101fe03f812106ad193e77e8edf0666))) (q (ReplayFast.packedGroup 6 0xd946a541ad9aee06b419e83371a963554810842f0c7a056a0d6c03f035a07ac0d981931ace0a5c6bb8ab1078e34ac0358d0f02fe2c9407b810507f6352c1998d55138a0dfc47780b30506047c13b82d887f70d946b342979aee0ec42198bdf052d0f1e83f83b1086618f414bcd550666425c6a541ad9aee28446aa8333035a352a0d9cf85036635dc0f38297008e311214bc439087610d44e8902120fe18f42f241b39f0a07ac6958ab1008e1c342d683fb0afd06b6278903082fb0d6c31541338cea149a097c1ed02ee45da088c57f0b9503ce4ae81ff02b5039624c897c813f119423040838ce2186a032c1030202020c099812f00ca3f2c25f85fb03e6131c38e83c681070194015c5fb00550196081808700ca056c06d822b097e010c07e808302a602dc3748240810712fc06d806502b6020c021834f04563f8451c8193045e17ec05981110172035404f82f901ca079c0d384bf204203e45a8895d06ce0ec41af86270ce618a2072d0d901b5020e2fd812f0266020c1e3800b01c9036e03288ac813f05f404f86f280cb04042b2836501b6040c032870d209608ac06c80f300ba3f9c0d940f3836e12e41a440db832615940818065045608bc25f808f010e0d941ae8367075603cc14b80db00d606b40f94297845e08ac0328103011e15941b2836707564634164867f12ba1c3482585fb008603e407d8ab11b6614c207cc1f309aa0062079d18d059219fc386904b0bf6010c14b80f3081603743bc85b1016e19c4514810101fa03e2205c95d01b610bc035874281e746343868f530b110196081822f017208ac25f85fb0086040407980fd07fa00b40478b130822103c2058439231e036402e80651fce093c20d852b09fe182e3898f468bf717ec17d81dd02060404003819d03e513fe3058e511c96181c72742dd89fe19dc4fb41ab835611ba068c3ed00720342169c2dd13c60b4c51942dd8c060b744eb43898c7a425211ec389047a0e2a2b4c08b08a5034e04780d30ad20bde0478c5481af0ab463940d3822e0bdc25f80d701a6035c1d58171022e1bfc30782e513a1183e06b835d086a1dda1f4cee71dea0fa46a440d788760ec4047840681a7034c06b860e8f0f392475785d51d651d2e13189348de741b43a544f78ade13da329c4ed0ca50b663c48e3f1c820b641a18ca485b31e1c3798e410f1238fc19e83371c6e38ec82d823685371394023829b05b11e26720878906ca38da3c4c6f30f0e0d041998ca51c76416c50846f39c821e347218e410f1238ec37983371c7d1bce1b286f28f131bcc3c483611c7a1e1c6c68e4103aa011c5df873d0f261d1a379c7871b1a39040ea84df008e38dc167869f1f023e1c1998e3d1c76390419e86f31c7d1e4e7b286a518f6303c1b68f5c819b033434f479180b227e23c5c05900dd00ae07e802a8f0f1e2c117878b0a3238dc0228fd51c821e1c6528b9f067a0ccc71f8e3b1f2236241bf85948f0f14643c3478b9c5e1e2c17e8e268f1f0d942b2478d8ab2390a3c5ce41021232941a083431c6e1e261b28e3e8f0f39041a08e368f0b0b7c4a046958d2a337a3c1c66d18e511c62cf8470877718a4313875509de0d7a07cc3bb082a03e406c460f813a183a2f5c5eb0c451e0600281608a9b443c6bf854c8eff46641d8477d897a12e45ff46b19f3e42b484344ab833a001c0c086b0883f1d8438786d1083d0a362d886170955096612c828c88a3053c14584508eef18f43154775802a0074037453380aa0292214c4230a65072e03284290395088e83f855104451cfe646873e8c0b18140f081c9190d1dbe6658e9d06823b0a3b6c4830c511dae16590fe8e570da431447278e4e1caa3b4c41708460a123b3cb711be11d9622084a8844317ac11047638a2e1c923afc95d00311d6e8d689e28d6f0fb435b40658302019401644ab8956053a3acce5b04be34921e0c19d000e467c80083c08c93188c32486288eab12e48ce474383e6295400c473f99e2071c6fb472589c21cfa363c10303e9018e0318a2685b729540f741e385b6078a106c20d09863fba2a6c54d221d1ad62178bde80fb02cc05e807c8a9b374c0df8df4849f1534127468f84a627321fac03707e919960d1907e85b70b6c3324687a246274417d814e88a712fc0168453012118ee03980a48b973e244ee449b87c639620e8c1d1093509662e582591385180630082728c0b331c0e38dea82fb0b1c35a817c8a9b098485f424f919a093c47644cf84a6283222ac2390c0907360e68dca873f29ac492839f1525114e23680c68587115461540098392002203ec07d058504f625f86c681c7038c229813c87a3087c267411d823a0f4228ec05d0e490c962a6832481e3054c07844c989921a1a23cc4bf08f108f628e823c8b1b06142c644ab8c7612aa22ac22f0d1d038e18a80e2827b0c5409e41c195e611540e0474193c6254c23289dc8e77448c2bc423d847a447a39cc2a7233d18960d18dd08b27164c44640b58c4a3b72024c049016909de05e82768e4f1c9c1f783e11abd1cce0ba80bc8e5b02741f98f58872f248c1cb89148d2f1a5c49d89c68e571c9c78f83e91ac11c9e6b38f2507c63caa392c23903611c0e22089308403069410046f7802a2db42628b768deb25742b643eb87de0faa1b9cea11d760ccc74b4331867a0cc2125c3730496) (q (ReplayFast.packedGroup 6 0xd3c02a810503221bbc127419184761ae4115830b0a95036e0ca8c850376064406d819f032e0fc402290bb0d29067e06d8195032232140dd804521761a5403283f118d9036e06d8195990a06ec0ca81e1038e3f446f74195990a06ec0ca81c91fa232220cacc8503763f446694191990a06ec06d81950c0a06440cb819f18d9065e64281bb0392067c6314195990a06ec7ee419181b6011c64281bb0322011439f90bb0d2a065c30487631931064606d8047190a06ec26e81c908261b847c081970e7e307c64140db808e32140dd81e1038e01147ee8deb1bee065485d81970d2a3774304851701b61c946864179830600b41028f5480030acc272860d0a2e0b8c36686cf1ec61a840fe8001032102760f2877d0331020684a8081047901f669c829b013a01f469683691a7601f46968d3706c205e469982c501c6181c3148041003e0cdc697805b08962a140908a4c858b01f48658d2c853734cc0bcc07d06ca34b204ec34318cd01f669c807d067a34ca03ec6f918ce01f45588cf91a7201f437c8c671a76011c2ac81d506660b3c697869f0a0e0f2c7c0840b1a6101f668586f918ce34ec0238d39039215641998d2f00fa33e414d8d31067a34cc6ff837b07960d6c5ef8429013902ce7b186a7001101f669d8d0b00fa344c11a8d390cc634c41998d2f067a0b141bd8d3280fb050c37c8c671a1634e41998d2f142207ac01f805b09f234ec2ac804702f2138c182801f058a41fc19e8d3301ee04141bd837f138a124469880b300fa00b428a840b0186345c39e90ef1a690b1637c8c671a720ccc6978a1103d6346419e8c31053243cc5ef8d330972131421a8433085210bc1d88d350ac6106c1c180e2856b03640ee421d843a2bba104d08d11cd0596035810a821f07fc1bc40df87320e94534400da08e466421b83ad04120e4c8558437001a0e9454a400d841205941c5843b086e003415a8a930cae0b7c18180df14b6199408742b5874a0822006c209071610dc00683a5041210dc5448b45021f0e64534400d8daa1d4c36c86d10d221b4c1c9843b001a043c2f4845f088e260c1708347071a0e7c32b83a5110629a416f82c506e2422439a85bb056908261c9843707ae247c8558927233222fc1c583971a9a0d1c81c871b0db6249c45f849d04110f5e21b8b45072d08260b3843b1f8a037c1048665072d0e2e21b8098858f07fc16381530de50cb60a1873285f701ac036811e85130694377426f8baa038a134c6a10e9213da0a1c6510c820bec2b1815a819f01ac036802c814f15ec1eb409d9a6e34d41ef867a80a302741c540318bc6195200ac0a71c2a01441378e9b0286005471a82b3132e098447e4015828609a46a480511de21dec77380af002a0fa401880cf0d0a1a9c0848cd50512431a00ad0bb002a313a0a1c051028644241a44143814e09bc5e582b104d235240288ef10b16136c26584eb1c6a00c419685d3021233540a18ee7015e033c34286a7055e0a2614082890ecd050e8be8142865b242c2d482ab065900c613480311a9113ae5c68031806213ca265c3dd04ba0fa2134c051033f036c60b40a7832e01461378ef1037607940f58df119aa014427c84cb0192029c275823304d2067c47444eb89d6066c70a44eb814e07ac66a8ef103ca37c427c8051008e06ec11a862d04d21aac29388e8814f132c0648ef103ca37c427c81eb19aa014402381bb04de029c76f819f033616220cfcdf10466067c35586af09d6385435c822b06ce448c309824689d708cc02384ea8b13385411a862d0d56149e35784ea89e7042466a426f84de0d3477a426f9fba011c0f58cd503ca37c4778822f00ca448c6a4826f1c2a090c11a862d11ba1aac05386af1dbe13ae391835d1dad09be7ea85bf0c221ab411982b11c6a304c354826e8997040c6a444c18c12138426544998566135a230c90b08760e8222ac0410f15112e84e84b921c911261af862688370f9438b441181be164c34b440f80060642205c4e31f0d0c1e2fd8306861f19bc187440380ba1152003c4bf033a001c336868a828b0b440a243fba2061a0a1e3c47b0c510c7e00788ca861f17cc8b942d9855a121a025c04b0806409214bc78513490a0e1418dcb09ba36c2141c4df09d63b7213bc21d1c0906ce2b2838d02b506b65ef8433122d038e0718d67063e06b46a540e381c631bc6bb831f078d038e141803d097e09dc1b38d73063e038c2798d071a962c940d98d5500b6041407b83fd005a0a5c1bf80bf017a35bc18782d887970dec618431f86ca35dc1fd8c6f1af2359c2ab8361081e0da46b98d5d008209dc1e5831f0972130419b8d5521ca438c6b78121088224c4219840a881f359c02d83371aa90f2e1fb8d6706c235741b48d731ade11041fd8c6f008235dc19b8d5500b6103c22581210892054c89b86450795103e6b38d771af2155c13b8931086e102e1d18aa487f735dc1a183fa84ef09dc6378d770f1e0f1e1a08d4a85070d746ae42778aca0a0c6aa836504ed0a0e141878f1a950a0e14181ad1acd0a0e5088a6301c6416a13bcd4b066635da0fccfc303f106b619e8d7681c706b46bb82831a960ccc6aa89bb021216b455880f7138a34ac13b8d6707562f7c618842f08521c5c1b380e2850709dc6b381ad204206cc1d586b51aa909de4b381ac836735dc19b83331ace) (ReplayFast.packedGroup 6 0x5e1a6857d0c42187430b80f50c061bac13e801d0e0e08b400b8365004602541d783a9041e10dc13e87750ef604745aa83ff190904761888cff03ba02a431982330f01025601180f50afa09f400b835d06ca1c1c116857d04fa007413c877b0c3a185c08e8095051609b41be8b6103ba15f40c2814f071e150c00785ab0879047630e82f90c56408c1d840958afa09f43ba801d056a05dc0da40238afa09e40118701054e121c04a90628047005c2be827d04f20074011834d023a0a440d180fb027a0ea4052832c827b06141d884210129047615381ec802f03d42be827d0e0e08b413c834d0c3a061408e84ed06c2018407d8017071e04f415381f50cb2025209ec4ed002e077208ec34d01ea15f413e8707045a18841b5861d1506008c2b0857d04fa008c3108a8304f2187430b8185029204fc0b2811d027a10841d3413d8afa09e430e8617012a04f407d411d80460d5c0ef84bb023905967f0822316ce09b20a4c01d0eea052451c81dc8293083c5a8413f8afa09f40118621150609e430e8617030a16ac09f83f306a60afa09fc35716ce052409ec26d052207b209bc0930196063a098c4bf071d005e1198017073503d607a8370825f3fb47fe8613056503ee30e861701f503d64968171027e04c4175808f185604bc30e81830c2e03ec07a81b105d20a9c86e813720c604f40b281ef084a08042b4416582e206c415390dd055a04dc25f81e900da01ac0168453078a41c45948578827b0bac30e81830c2e03ec17482a7055a023c13885d10b56130c09e89d081eb0ab415380f501d2174428281ee825f04fc098813705d6185c30e82e9011e30ac0b884bf23320dec0b2823b0a720e0453c812e8703281c1a741658c2e187407d8183097e0564039853f02ca01b4126802d070207b40bb81a30ba20fec212855a8703185c30e81ed025e0a442e7855b07f210f21bdc13f026204dc175808f090630ac0b8837b02b214fc0b290cb071607241c08386871708fc0f6437b86f604fe09f82eb011e466a1c1c103016d04fe24189e11fee0bac0478c2b02e2466409f86131ffa046408b811305663fb41568383124241c45948245055a196c8a34383890605c409f82eb13c2023c61584bf0716053c045846d070627421c5c1710906184c7fe82b3027e0bac0478c2b097e171c045869308d90e0e0d2806b03dd0de633585ea841308241d183a513e90bae1bc876d05d631521bdc4bf072a08ea1bcc66d2262158a1b8c08f18e61e0c1f3433f87d61672185c6390cda2e4a183c6710b4a12fc238430596b230c419f43018b1e135203ac07300ea084a171c4350b610b860ea867a858b011c56f42b3897e01b40358196855712fc1bf805b032d002e0058328854b00b41e6844c8537139481a818c852727842848448851b448c12289d084ff3e045df413d834e04f206fc0df072d073623d866f06ca40f20dfcde1039a06fc0ec8df2839b07346be42739a0600e46db414382861242138c143051909b60a184508447050c11141cb8286072a024c1430091096e0a18530849b050c382423d82860f4a00dc143003502f60a180bc8477050c34c41498286052210cc1430525084e0a18594841f050c234420b8286096a102c143054908060a184c6805f050c017400b8286002a0f8c14304e507260a18414838f050c10541b182860ff20c1c14307b505760a183d480af050c02b4029828600a205fc143017d053e0a181f08247050c0ae40fb8286053a064c5b100ef048c09d822b00ee02de08081f480ef071c0918043162601dc09d822b0246010c06480fb038e08b410a8183036202dc13686bb052e190c31c864521fe07247d0843b0a3506c609181c70ef104b621d8484816f010c03b8183005a02dc35d876a81f7036c5aa80590362163480b40c9838e048c09d822d045608540ff8a290dd6405c06480db16aa147402c80fb060d0326064895d03920d8c1b3838d08761dc412b894d137e04b44e341c98ba610ec12c8ebb1b523af426f90d2824716c4091813b045a071c21d8653045607d45aa8259052e0722091c5b1087604ec115822d04021aec13685b1202e00f40e38183218208140ff812322ee146c0e091931fea153414b8372840b04ec2d8820104561aec03b803d21fe28a408288ad028617840c1834f02ca07b4016819d0472122405f83c306021802100c5b1027608ac10081ff040a09c43ba826d22ed081601e8077030600b402c86ed22c908062be803d0b6201dc0c18201005a09fc02c86ec840316c43ba86bb21ba263c87f41fd8252032a0e4c2d706ce3e720e3c08f027507060e08bbb04262a2c2328a86827701dc2d8826d0d76125c09d8b29041e034c83b8c33211e14fc0fa81b70431047601190710b6604741ab40d782b22442003c00701ae179a050c0a111aa0e944df400781ae001a09ed1ab0279001e2d2800701b644d41e74007800e12ac4e881a718e5001e0a1859f087616942d3866b027612fc32285010736001c224859b090630ca09dc1c90556171409d81c68393448c0a18273231a071a003c501097e18842d28421000e0e6c7d483b1077106f631f81bc838f31cc4c789d0837b19f44a9419f8d66241a0cbc14302e216420cac20108f90346232824c815b02b40684191a0961c5a06dc0db021206f40dd80db007e12fc009877500de)))) (q (q (ReplayFast.packedGroup 6 0x4240708ddb15621c343b985ad0c163a320dac15b01c2376c5588f4120fe06d421b8433204218f477a83331e1d06d61d889171e6106a60238f410352277c4e882b90a1e41fc7988ae3110106a68918e8d008e161438687730afd03860da83611e3a0da479f81a91e820384020806f037612fc080807501c600b40558bc106b20b0434d8127025211747b280911d8a43841168e24836b3d0407089f9037600f477a81870496040425f807501c600b41ac821706ce0cf479840e180b63c3c7a083371e620d941998ef481430e4c05081b701c106a627281d6813b0c9c19484c50369004604e80110ded066e08884a48167145c36180b30e7904fe25f813e82e7034c07a82ee82ab0554759413580a61592089c48d230d0446047807381f2040c080806503e900be03980f92246011425f8085005e044401681a9079104463c7856506ce014c09a802f231a1c34039808502e60eac07a80f9008e01141c98065003a044c7aa8c2b033612e425d832b0422455412f8417018a0b2c76382d1022106a601681a508f904d60398173008e15941b3835d231a40ec07a84cc805f01cc2b28367008a0d748c6903b224605cc07a80470f1e01940de84f5185600bc0d4826d082e03142c1402f808e01cc2b28053075606f408b918d059a04d40228f55097200bc07a8c2b09ea0d9c1ae878f00ca455412f8417085e0a120dec0730aca0d9c1ae918d207603d43c7806505de06f2136c04704da0ad20dec17301ea011c7fe86131fce0ad40de826d82c20aa422b89d2837b03d407c82b305a60b5a039c0470aca1e3c022852f0122176c1b3826d075e01cc161918d056a0d5417a8955059a06f410982d6858746342b2866d20c645e41a685ae857f17546e7414987c2052210ec4e504390a2600882888577011c2ba403380660b120b2c03b02c9061615381848397088c35b866882ff05fc1dd41818302072a15ac047139d0aae5ef82da8553011c347429f99fa07646b140e5813e0e940724291852235c46a383df1ad50a4677283ed0fa1050625f8393122e0d440a0831906d505061a885a102821cb418d836a8517023c07c427f80ca01f213ec2ef01ea0bb213dc27f0d3d09b68918a790695014625f805083670e140d9426983c60bd4111425f8eb62762111c1092196088c1b285650ee2011c456815b001e242c79e878684470d941b081b2841f09a429e42018b422a5a0a6c4ef069104360a6856c81631d6412f849a806b00ec01a4097807200dc7dc400f841e277c1008a5701ea2594484816b04da289c058819d001e0a1c04b86bf0d7a154451c86c90da60c340fb8a2f22ae043415d8302801f069c20c826d144e277c25f82231472080c14f890b0402295c335800f14aa0e24315835b0bd5088e1368a27146e0a7c11140b1a0fe025e4848a37012e05ac41483990162088e111890a84db277c11dc1a308f212fc237819321ad088e484898f144e10ec5278443041f10d45224201840210ec52742018c06263c513890905ee259421a8a4518aa110c10081ff147228da100ca5705fe28ba0efd0f70a7906de2a29194829f053c79c83ef1ad906d600e8fe8836318f487f41ab806e089c87341a985ba14444f4407ba12a01ea0bec4e1095e1664303856f1e3d055675886071d59006e00d81b68243115406d400982fa346c69481ab19ee01140908d211a4e0d040aa8c650e7a2ac47b186a71a120ccc0048d1d1a221ae411581a901ee466415583b08357011c68d803b1a4e05540ea8f93181d05560908d21008e15640aa417d82420d94690412182fa346c1c9812083531554694804701f206ec6938565075600f41ae83651a3e346c20587470d4a0b3c1998cf70c3e34720c2c4bf0972130c0d5417d867a349a0aac40b06ba347a090c15518ca349c2b283611a5234842af80471a3e2efc19b873d1a3a3d941b48d2502420e64893844b1a45048668f8d25097e010419b8d1d0896016c69181210e05055669383431a4103e6023895a81df3ca43048f2a81d70f845bd40c989d215bc29484410e9a1d5c37e86a5081e0efa060c0470a75020e0be83b080a7101c047836706ca061402985ad020604243388563097e13248c68541063e28a410a85550c6605ec2e48083003208bc1168b6b036202a2041ca190c12133a029c0c1055a030425f84c90ce2158c2a0815506ce463418f808f06ca032402981f303ea020c11782c30352257407c4053830a0ebc0468087097e13241b3918d0ce2158c2a0831f02aa030421a81bb1452023c1ae83ab0a6601ac08282130052020c18e841d05f607044ae82f11c56392c7508de900a63ad2060ca29049d020e514808309920aa2041c08d010e12fc01683ab145201743388083060e13243868563036a06e42a080ef01d605548d380c1042607d202ec05d0c7506c628b83f4830b19c41d5865d0ac505860b0809e8307139429e86070d8905960198ce8829300dc0a4409f8a46027c4998459127105860238173011e23ac4718457139d053e1f083e301c5052629e86a30d121a6c37e84450862117c7b940d788560dfc06b413f88da072209ec26711750476168811d029a098c8ab411d98e607740ff8230812b056c0ff8c5480473e0c0b040178046005c30e82e707cd008e07a801705ce1c1c2be827b0c3a185c01182910d0d008e17382bd0e75) (q (ReplayFast.packedGroup 6 0xbc4ef408180ca33240118559008e01f4026836706ca331465d83ed0e221bc2026cf9d1982020463b804d09e214642b29021028e12548c78cc5011e425c07240818046039c0ea8cc12012061c04082151992155c31883690ca60a3c6628ccb0612330a073c56500462ff466440b98aca2682056c4ed081a16ca03ccaad00f21c04127407980f2418a053c1371c6638c419d8c9e80f31c84029830714fe232a027c07906d500ee117802f18a900e60238f4f13bd00ce0ef84b50305008e027835d009e008c1b28e988047029c70483151d82013c1b38ebb007201f40328dab007600cc76182950c0e008a01ccebb1c1202b47268ec100720fb439786e11f021b7c7b184e31d52013c02380e7178a1c8c761823504a237ac33d84051b5502b6760815900fa05c474c8039009e0d9c75d83ed0e5e1b9c35280b9009e0d9c75d8ec102e23a640ac807d00720fb439786e11f021b7c7b2835d1d52138c0768ec3027e125c70484fd21c23adc21f83f90b0e24847168707015a0854569417186ca013a0acc06502b204044c24159809e01941b28e99014e08c407c40a7814e013e027822302b206ec1074159809e00f41118e9902b236ac757801f00ee083c03a805b020200b403e8109020a017c0d691851d6e06cc05f404f9d8205c466381591b561dc4027851506c23aa20b8cdbd198d05662b28eaf02b2088c66387710a2505667608f9d041e011c3b88e991f3a138c0f38deb02b23824577823500ca1d14317807d0dca3aa401c831706c60fb475d4159808e15943b8822b13bd02e615d8daa814f3b0427183671d760c540538ec3052a039c7c180b8814f011c1b38ebb006601f424b8b6f1b5500ce0328dab1d82138c1b383150066040400c4033862a00cc35186e51672029c1bb4033808e00cc1678cc70376284209fc08f185503b6032807d09ce3ddc3708f8101cf011c1b3835d1d763aa488a8ec081732ce47bb827f1b55008e011872e814b15540c78db480bf017c521829880bf15941d58f9101ce30c428184c517be31ec4dd806d00d6034c25f9063231a07b41da80a501da257408f8a0502f20b2c05c805e81db31ec7268e4f1bbe02cc0768dfa81cf0eac4c880470afe039c076c10100bf463463d89bb1862140c5ef80e900da017c0ca856b02b2054c07689c080bf01b4035805f1f36084a073cf4705f21c4a052c4bf05e208a408f815913fa029410940d381a60a2c03584bf00da11b402381710222290c04785650dfe05cc2bf80e70a6a04fa069c56502220024145806b097e01b42368047037605c4093836507561bfc0478085039200bc016870103fe23dc055870d03da31ec2ef8037205a034c35183dd21e9034e145806b097e01b42368213208e0bbc10883e701a6100c1858587228d084607c802f03d907260b884bf072a07220e2c5cd222e02c20aac1c507ca0fc46af40ef81de0552107c03d232601da008c1e50021083633783a9207907fe2b2918d06ba43c20b6c16d22a20d043f741fb99560dbc65641f989d2083a0acd04303fe054c0ac82f92081077614c90ea838f10fc73184d108b225420dfc0470ab212c2077c54901dd06de2ac89a0810315940f78ce5134101ee62d838501020b9403d40cb811230e40654121853e0022065cc7d03760484044c56502b63b7403b81b71dbe23a426c81bf038e075c11581ff045a36c4749808903f602ac0dd80ff1a82032c8ab4089836e075c1168e930456056c0ff8edd00ee23a40e384bf03de069c0d282391fde02248ab41d780ee072e17c815a800b001410e41c780ee28444d081e1199d06fe72b81b700ee056c17e8e93045a0be20deca2f12ca295c27d8a4e836f3b7c76e856517f906d62b284f10a322dd404782231562432c026872b00fd065e7418e851bc602cc70041418546095a092c20d038d015e0c58d6280271dd402b8013024903960a080e4816302c4004418980fa072c0c487171b1d025e04b8cfa831f370c68091811ba9062e6e58f2f1e42052479340898112065a0afc1a720fd012e088804a813b0fdc211809c828709dc746413d820a050c0674137826e12dc6514137866a0d0471c410d89de16d2065c127019501de5a880770f22159406d810c80ef01dc05a410d816a2d4401e808f00ee1dd43c881dd0dde07fc116810c816b2d440808137016a063a09bc1370aca2d4403a803d0122011c8cc8208826f03e40dd8b51020201d401e8091024e12fc035802d015604dc5a884bf00ea00f407c806b005a02ac2b2804713be23a41ce83b716b102d619880b4821f1e440df40b5831e34fc19b8d46812704f449440778aca06ec5a8810914c201dc30190ab021e024c05a822d02b60e84119864f0f0218d2087cb510212298411780b585fa15b203bc08f16a201b42b280771562064c117856d00ff056c087895c80ef024c2b281bb16a20424080821500fe23dc84a807716b2062c79e818f0c9e057c05a869d1db901fe2b2815a80ef023c5a8806d00ee2ac40c9822f021e1bd203bd095010e2d44035806d0aca040408490d700ee3f1c2d8836b07f224dc25f802d06ae01fc358855a80ef024c84a8233011e2d440848a610202085421d843900ee245c118818f0c9e18d417882bb0a2e0ac40fc4137850604da0d4d0cb03e9038608480e11bb62ac40d481b5036e08ac6d941b7836a) (ReplayFast.packedGroup 6 0x2746584039808632cc0108ca9196e01343068073195a00e465c84e10096019404b800919220fbc1e8821f09521d9464e843f19620fdc2c3404b807232e40108ca9196e01cc65680431966013463a81ab044e0024042804b1961025e01081a1195100e665b8073195a010c659804d0726025c00481ab18ea02e4648822b0aca00e205cccb7008632cc0268073195a32d426c860d0932087c26b8765193a0ac465880c5189d025e1c98cb7196a155c032808383ea2d5405c407380420d84654404380420da46544021996e020c0328c750042013411380e70106010c06b8cb3062a0f741ef8073196202ec04780dc8043020c0328c7501ae32cc18a8b050042025c087867b07be009c1478cb0821f01945aa40d7862a035a041c315021e0024654808319720fc47bb86e30dc21d247c08119009a08bc0178bfd1969046602384c08107043c65485970012035c1a68cb3009a0fb402380830c1a1c22087c04718ea32a400480d719660fb4073cb550cf501ce654807301ae32ca039c3ed00e6002206bccb519520d9c19e8cae812f036465a80db03e606da041c5591969013e0718007009e0ab41bc404f809e0b6400f8619043208142e1813d02b62954041836900ed013e00382ad0919007e07182ad0442001e00f80070c6e038a00fc5a50b3e178c032804503323d5418380070a7e0f640ad400780f2007c07381f10be6432c08c8007009d007e5718007807e040407381f10be217d42d285dd01ae09342f181190cd6001c087801f012d043e01f82310f22057c87f40e78b4a167c07381312196043a08cc3690b3e169408c813101ce043e21d865d021d046630a81f0822f1a0448340f181ee04da070c47b0419007600e82888193038c446408b81c233d2007c2ad001d02161f080c88003087c000406f81c61042036c08f000901767c4819e800b011c07c912300da0a741568c550266418c002806f00ba02140cd8119022e055a042c0f92246418c02381e3009a008c19d874105ae3a8428c8a5d03dd01765568c54800b01b4084806d01f231542b283ab04fa448c83182f50aaa0a9c0dd802f010a0d9404581ef025e31ec078805d0c662dac0548233000901be084806d80da448c2c28c5480db315407c814718aa011c07c806d0a6a15fc38081e305ea01bc02f82690bad01be03780f880db03e44e8806d028f034c037c02f03e901b607c814703ea01b40374147805e27420a1c42f0e85048e0b3816f024504fe19f81c2827b07b401f81f28243096403086dd0401044613388d2821f0ec403b40e3826a22b202bc05701c503f608880fd04b5038e4d080230ab217043b84057809a07840114003807e000c02b813d028e04fa001c03f0006038c6e48dcf1b8e372c26d84f70e9e1d4433c8f811b9a181c0df80eb807e06ec08740e3807e000c07181d10315038e01f8003006e137c07181d91ce216a473c40e389be00fc0018727028600dc38c86a10e9207e40be8f2280071c9c00480e31ac2358c6af8cfd0242136c075874d0eae1bf435287190966000c044840106c211046ab413d827a372a0a3c727007e015c26f81430baa39c40a48e7282871cdc792413f84de002209ec2bf1b2904ee7418e8b001239f40a48d98818f031c016412382d6230a04bcff7024500d601a8165012d04e6130874a826f12fc09e40cf897e033a097c4bf0811048e25f8292823f12fc224411b897e047a079c4bf0b0103b625f831c81d312fc23740e7897e0fca06bc4bf024502d625f835e814712fc1a7402d897e00b2049c4bf0689024617c807680f715c410d8b0680c3071c4de84d1137101560a18d9c807f018402a814706ce00fc07a86b903ad00fe03a806100aa0d9c0a38109020200fc558807b0122466424080b5008e04e44ef873b11c2082431e88e90276108c0aa407b80aa0d9c0a3807704560be40ad8061955a01560238109020200fc55880750146018402a807b13be024c6b2407b801208bc17e807c80c30d940da4055814601d402a806b0212040401f8ab1097e018406b89d10122448c39d8093048e18f4097852106d60a9403d40d7814608ac0e54061814601d402a803f156201dc049819300c1024e4e8809120fe1dfa030c0a300aa0424080803f156208bc115812f00c2175c049819680c312fc5588109045601dc1ae80610146035c571907f02b501860308772812701fc0948ff70486024a06bc063017b099c7a340a3897e015403a80cf00d6042401f8ab101a6411c017918d0aca1c3402f805300f211ac35c8193045e0d941ae868d1b66046c18e895d06e6175c389816080df01d40484055807e01bc02a8ab1115a15ac127401f94220204097805f0866007c31483a103da31ec0ad8c5505f2028c2a8904301e606f4295802309fe1564147842f086a109c05e8191029e3af200fca11003e108c040401f9422020407389e101d2432c0f68507003e2f9406b836a803f284404080e713c207b42178435086603a402f812f03760c84034801f042602f417d916b0602242c838813d0bfe02ac10a818904ea455c0b7820681cf2844040842f14220b8c04040bd820a01b400f80bd019e060438f828c810329540f6404d809a02041b28cba8103020463b802303aa011c664804d059e1a7c7c0835d212232fa072c3ed158502060118cc9008e15640408c930456))) (q (q (ReplayFast.packedGroup 6 0x2412782c71472038c025824300220e4415c806303b5012e12783930a9e0c12021c22f078d00f600480c90456093c51c80e3045e050412b813904c2098c04788c5156a118c34b8f7922720c3416a8912807300241158039013100be0178032807328e406f40338012460a018d021045e18a41158065007e023c0a282ad086a1d0a017c22f00ca04fc11786290456019404781448043243448388bd0d9623f2005c175021500260058009007a1e443ba80208017002c03c80090062040c2b2805306ca0abc140806d06ce0ebc1ae83ab005e00cc17882f5045a02348c680388067002403e804d00460064326876f05ae0d0463d807b039e0484714403180f204d42d8800b00120abc018842f00da4634017803305ea08b4178808d00730a840d7824e8067006431e824e805f0a5c1308a18801704d4005802f0f1e03642f68026805f00140058079001215941b280d9086e023c046835d07560d9c63d918d02da093c2a3802f0a7e4004122844f0d722d54030402f801203540d784748017002412785470bee1c3407c856500f2023c04683ab06ca0d9c06c8c7b02da451c21e81c104b20f345aa822b0b050026005800901a607d4047802e801300cc004822f005d002600581f500be04f402c803d208e00cc2b2800900a601e4386918d06ce0d740768005010e08b48a380cf0b0e030c7cb4033801604f42b2800900a61c3401981f5208e017c1d58005046204148a380f1080602fa019c00b027a1594004836500a601e4017822b00ca00fc2d883ab06ce31ec0a28018801701b42b2835d06ca0d9c1d7829d0012014c03c918d0726002c01f802f045e08ac022806503ca16c4025813f0c8d002e084856506ca0d9c004805300f206ec2aa81ef14ba18cc0b68b6b008e0e0c2d88035062605ea004c00900ca1b1c004806501fe02da004c00b007a0f742b2918d06ca01d40358109000a033c02f836706ba03b40044003800619ec2ef40098aca0d741b380ab01a600fc47b80530266011c03c81bb0a56002417e81d3014a0dcc1168047006606ec2aa80390aee433434f8d151a923e0410e400980120d642ef400b8aca0d942b283ab0aca01e41b3800b03e607d463d802f045e18cc0b685c9011e159c00c400b8aca014c0998047000a023c046829d06ba0d9c1ee8079231a00cc0dd8555054e002c2178107008618cc0b685c900a200d45b5831317b205ec33080a680a308bc11581e500960062021c08f011a0d741b3839318f618f4155822f0456012c02e400b8aca014c0998047000a023c14e835d06ce1c842b18079231a0e4c01981bb0aaa054c0a5844f085e002c319816d09b2027c021825300a208b401d80a90a5a2daa028ca0b0ebd010e04f825322b20172019ca430aca010c019805100aa07cc63d805b06ca01e40178065045e0d9c04785c90046159c0b6405b86ca2daa02ac0430aaa00cc01f804706ba0d941b38dc51b6e374c28a81011a0609cc0724043806601446eb803f0aca07cc1d58c7b06ca18ca019c05b008601e402a8033068e061c02881bb042a15940f6808d075e0d941b381f5231a01647788f3b01da19ec1ee81c080b7010c02d807905e9016e028802300aa3362021c051030e010a02ac5550376268c019c03300aa3c62019c03300ab0d742b24033808e00cc5568f148067061c0198d5b00a202da019c051030e06ec2aa8b6f00663b540d48f1a80a31e3c00281bb0aaa08542b2835d00a223dc02a8ef11daa36dc28a8f87151e1d1c66986a501fe40b46a3405580a215941b38215037601546eb8f3b0cf60fb40818d7480ab014447b856506ba0d9c10a855500aa2bbc7c384ad1e2a3874306822d00450156028821503761d1c35282cf00aa29740f48b6a80ab0cbc028d18d0aca014c1ae8367011e023403c803f03ca0194115822f0046012e4ae82c9059a3f3c0a88153023605143b480668087034c0fa404198f6386c1244039808e0b82010c50d049d000e0018021007239746c881d51cbe15640208565134207b4023850b00ee0404147808100121064816869f1f021a6c37e80091cb202bc72f85591b22011c36184ad0d3a12d430185d3077a0f742d881da8083397472f8d9103aa011c2858101001240b434f8f8121220d7472a4039807e0082001c021007e008401c836506c2432c0018e8b1cf2010419b8e6a8083432c6ce8101001239bc73c83691d0e06ac1118075006e3a2c020919300b6112c0dd805f020a03dc02181ad042a01541c68453057a0492001c1010012000c02580cb1cea365473680cd0a79012e1fb909d097a0da4028903d086618e408a400386d20404865804b0196000a025c04b086e01462b283a08097432c080804b008201cc0dd80eb046e1dd422a800d00a2153448b860700f2123a039d0cb0082000c09d8557147e411c0898715014210f407b805f0855012e28f8008807300841b28e771d12432c0458101007208dc19b8e688073366c0048037037614f43518689007239a42258a651cfd00e619b8e88804300e4657802106ca32a201cc393196e32d42ab80390105010e26c827b031900e60108ca90086122c01c4043808632dc1c98cb50aae020a021cc91004232a402183611959010e01c804b00860d3465c4043996e010c0608cb280970d1c0218cb3004232a439e8f651b0243841b681fb0882) (ReplayFast.packedGroup 6 0x44036800f00262404002800d00060a747a38ec720e63f840d1864303ee01ac10180e9171e0082008c013001e10e4480400f801a011c62c808f001e003413388bc801f003c1198038800f001c295400f801a000c09380470022005400988df005e003c178802103ee0072007c00f1216263c47d804711be294447f843500be05a4006800308c61284394870b209e240a00ac00f009e242a008c00d04ce23b2007c02f00220a74007805f001a000c00988fb00720bf40d18fe1201607dc035826b056e23f2009c26700190046006804718b2017c0b4800d0006118c25087310db600448b48267000d0046006800300be0344295400f80be174c0b4800d0006118c25087310db61ca43ae84730946099c002803d000f001c16a88fc801b0184023806f001600e4017800d001e00c407a804700de001c02b8f8900bd001e1738006801f00440078054802300bc01c800b00be034427d829d00c601440358fe0801f011c047806e801b0a7411d80628017011c071800f0071001e035801c8007019432f83a500c200044868003120600242878b45120a00342de85d3235a116c1d9841f215d000e2198060800311ec0008003003e10dc855866f233207345db80250c4e3fdc4f085f1094e10cc11e801d21fe023400881b10016065476383830156004c01980b1000e018a009c383037623dc08480190b9205b40fe8b6a8017004c00a4007a2f64344148400181f2000c00f8437215619bc8cc86290c4e3fdc8308de502fe1d542f7811f09da01741d48b290082090c12281a3013609e4847802b0001000e0038003086e19bc3018109087610cc0818a5501c20734023802f03760a9c0f2803516d605b431985c9006e0a6c0bd851704e2016c0544007887619bc0038623164604ac0164007a1560ea43378003086605d421b81032156162c084829d0726036c00380fb04e216e439c890b00e2197c2ec87610e1e1bec005853719360442005c07104ce233a003c0170212192c24f803b03dd000e21b90ab0cde000c21d8433039a001c1d4800b0c2e057409e80db08ea019c01381010eea0712005d1990cde073400190ab0752188c5918433086e04ac03a808d048603f403c8032800f402c3b98017200d000e0058003039a01f40d380388007073403d800b009219bc30b8177000601640d281750781000e337800b00f6185c0bb81b9000e012400d81bb086e05d42198a5500ee08fc01480470162009c034803f00050126337861702ee001c21b91990ef206e40ba8433020201dc11f804903e9006e003807b017a018a005c07b086e19bc8cc801b0c2e05dc10581631f7a1de4005401b80f619bc31185f5061e16dc0e6801b08ea1e44013401ba15619bc8cc901f094e006a03ec66f233203cc8ad864880f700bc0d1803880f3188c23b849280ef187413840378c0e00dc0ef84b5053501d633786488013002479e4073801228fa038c009134101be00489de80c70024031400f8012003a035c0090129019e004831080cb0024230406180120e8202fc009022d017600489d080b700242a940578012455a02ac00912c9014e0048a2680a30024517404d80122822025c009146d011600489088087002452240318012295a011c009149500760088230802b002408e805680032dac00c85c902da02a431980a702520002008c015045e0044115801f231e0074011847f1fee00b612180388047168c277802306c201dc283809306a631ea011c5a3015a0dd200ec009002a08bc008847f1fee01148c790bb0b4613bc115835d003a008c0d3815a8047463c27785a308fe3fdc00e90bb003e090c0048a210726162c07a802311e600b41d488f5024604f414e8a02805b10dc00483b080470024192842d0761007605a8525012500561158045045e00bc043808f002a00e40048193003a01fc4ae802d034e00c200ac0150096010c017822b045e0854011813d03ce0134326855909b20d040448e0706ba2bbc748873d00e23d8c7b28b691b020cec119836d03ba3a3a00ac043005e08ac11781e503d601440268023002a0d0470380b31bcd01460048045005e064c04781e500fd012e004808f008600bc0c98045045e01440f2807f0095014601f8009011e021c021802f032600441158045045e050c03f815b12ba069c00e80310059012e1c981eb1f3900561a080148063046c01840438022103401c822f045628e41b4800906ca14ac79e80ee806317e42fe80928023002400884ef045601141178065010e010c00f804b0b6615ec2be8031159a0ce40ad40318012056c00e80a30061012e0a680108087004402290bb001200440868065010e08ac02291a70b6215ec0ad801d01460ab4018c03f2002031a008c011005f00244564011801200c4047822b008a08bc0c9801103ca00e4121917f00fe008c0178033007b46b4295402f9d8a38340598dec8023002401f803100ca400429f815b011e0044115822f048a19148bf82cd12ba008c01e836506ce00ba01eceb3220e3922018c009011e08ac117806501c6007c018812d055a00fc1b48bcb0a7e0d9c21a815b12ba090452a82248023004411580450072064c1c98f57012100e6004815a8023023c0048065045e08ac01c824f007a010c0378233008a0854043801112ba3b14706855d1fa204fc74e83630c5e3aaa008c25d1fa2)) (q (ReplayFast.packedGroup 3 0x6142198043001e00240258327064610dc00085b100e646b42338572801f000c8cc8055000200c45a28023086e134c039400d80060004018919900aa242c029806305e601cc006842d00850036002816b0006000401882df09461b5c360870b050e413c0ce804b04a641fc026400784c20016002843b00050016002890b00060004486806d117a001c48085b1005e003415382f311f500364858003000224348d680030002286445e8045121a098c1798255119a23ec47686650c4a3f8447f8299120608b41918ea6800f10dc001c00f00be004c03688bd02d20014006800304ca1cc436d90c5000e199a007c039005e) (ReplayFast.packedGroup 0 0xa099c005890b000e01c400180010062466402a82df001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23778 : (runProg 6 (evenMask 217) (s23778,get4 s23778 0) p23778).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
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
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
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
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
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
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h32 h36 h70 h72 h76 h88 h90 h96 h100 h102 h108 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s23778 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4306,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1052,(R (R Z5419 u26 26) u90 90),Z1052,Z1052⟩,⟨Z2170,(R Z6595 u118 118),Z2170,Z2170⟩,⟨Z3175,Z7430,Z3175,Z3175⟩⟩,⟨⟨(R u65 Z239 65),Z4658,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1341,Z5836,Z1341,Z1341⟩,⟨(R u102 Z2392 102),(R Z6762 u118 118),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3327,Z7677,Z3327,Z3327⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R (R (R Z4819 u26 26) u72 72) u90 90),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R u32 (R u24 Z1624 24) 32),Z6103,(R u32 (R u24 Z1624 24) 32),(R u32 (R u24 Z1624 24) 32)⟩,⟨(R u113 Z2633 113),Z7049,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3703,Z7783,Z3703,Z3703⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5191,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2013,Z6404,Z2013,Z2013⟩,⟨(R u113 Z2953 113),(R Z7185 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3955⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4400 u26 26) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1087 24),Z5506,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R Z2214 u44 44),Z6640,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3222,(R Z7472 u118 118),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z344 79),Z4704,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1403,Z5859,Z1403,Z1403⟩,⟨Z2478,Z6809,Z2478,Z2478⟩,⟨Z3493,Z7701,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z659 79),(R Z4885 u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1765,(R Z6163 u118 118),Z1765,Z1765⟩,⟨(R u113 Z2744 113),Z7111,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3747,(R Z7820 u116 116),Z3747,Z3747⟩⟩,⟨⟨Z941,(R (R Z5232 u26 26) u90 90),Z941,Z941⟩,⟨(R u36 Z2047 36),Z6455,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2994,Z7239,Z2994,Z2994⟩,(R Z4026 u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4460,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1176 u88 88),(R (R Z5571 u26 26) u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2300,Z6672,Z2300,Z2300⟩,⟨(R u127 Z3252 127),(R Z7631 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4763 u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1482,Z5960,Z1482,Z1482⟩,⟨(R u113 Z2529 113),Z6832,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3575,(R (R Z7730 u116 116) u118 118),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5059 u26 26) u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u36 Z1834 36),(R Z6222 u116 116),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u127 Z2834 127),Z7130,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3813,(R (R Z7852 u116 116) u118 118),Z3813,Z3813⟩⟩,⟨⟨Z973,Z5308,Z973,Z973⟩,⟨Z2109,(R Z6528 u118 118),Z2109,Z2109⟩,⟨(R u63 Z3037 63),(R Z7263 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4158⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4622,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u32 (R u24 Z1199 24) 32),Z5707,(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨Z2360,Z6731,Z2360,Z2360⟩,⟨(R u63 Z3270 63),Z7651,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4792 u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1520,Z5999,Z1520,Z1520⟩,⟨(R u49 Z2546 49),(R Z6854 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3635,Z7753,Z3635,Z3635⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5110 u26 26) u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 (R u70 Z1957 70) 102),(R Z6282 u116 116),(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,⟨(R (R Z2906 u116 116) u118 118),Z7154,(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩,Z3863⟩,⟨⟨(R u24 Z989 24),(R (R Z5338 u26 26) u90 90),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2142,(R Z6563 u118 118),Z2142,Z2142⟩,⟨(R u108 Z3109 108),Z7336,(R u108 Z3109 108),(R u108 Z3109 108)⟩,Z4224⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4320,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1063,(R (R Z5428 u26 26) u90 90),Z1063,Z1063⟩,⟨(R u108 Z2174 108),Z6602,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3195,(R Z7441 u116 116),Z3195,Z3195⟩⟩,⟨⟨(R u70 Z290 70),Z4668,(R u70 Z290 70),(R u70 Z290 70)⟩,⟨Z1369,Z5844,Z1369,Z1369⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6769,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3418,(R (R Z7685 u116 116) u118 118),Z3418,Z3418⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R (R (R Z4823 u26 26) u72 72) u90 90),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6120,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2645 u116 116),Z7056,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3718,Z7793,Z3718,Z3718⟩⟩,⟨⟨(R Z885 u26 26),(R (R Z5208 u26 26) u90 90),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2024,Z6414,Z2024,Z2024⟩,⟨Z2961,(R Z7199 u116 116),Z2961,Z2961⟩,(R Z3988 u72 72)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4411 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1107,(R (R Z5519 u26 26) u90 90),Z1107,Z1107⟩,⟨(R u108 Z2224 108),(R Z6648 u118 118),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3228 u118 118),Z7578,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R Z375 u6 6),Z4712,(R Z375 u6 6),(R Z375 u6 6)⟩,⟨Z1429,Z5866,Z1429,Z1429⟩,⟨Z2504,Z6819,Z2504,Z2504⟩,⟨Z3500,(R Z7709 u116 116),Z3500,Z3500⟩⟩,⟨⟨Z690,(R Z4889 u72 72),Z690,Z690⟩,⟨(R Z1813 u100 100),Z6168,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2774 u38 38),(R Z7116 u118 118),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3760,(R Z7828 u118 118),Z3760,Z3760⟩⟩,⟨⟨Z951,Z5243,Z951,Z951⟩,⟨(R u102 Z2058 102),Z6471,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z3005,Z7244,Z3005,Z3005⟩,(R Z4034 u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4484,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1181,(R (R Z5577 u26 26) u90 90),Z1181,Z1181⟩,⟨Z2342,(R Z6696 u118 118),Z2342,Z2342⟩,⟨(R u127 Z3256 127),Z7636,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z459,(R Z4768 u72 72),Z459,Z459⟩,⟨Z1495,Z5968,Z1495,Z1495⟩,⟨(R u113 Z2533 113),(R Z6837 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3591,Z7735,Z3591,Z3591⟩⟩,⟨⟨(R u79 Z742 79),Z5068,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1886,(R Z6227 u118 118),Z1886,Z1886⟩,⟨(R u127 Z2846 127),(R Z7135 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3823⟩,⟨⟨(R u24 Z977 24),Z5312,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2116,Z6536,Z2116,Z2116⟩,⟨(R u127 Z3057 127),Z7274,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4166⟩⟩,⟨⟨⟨Z141,Z4630,Z141,Z141⟩,⟨(R u24 Z1205 24),Z5820,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R Z2369 u38 38),Z6738,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7658 u118 118),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4797 u72 72),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1536,Z6008,Z1536,Z1536⟩,⟨(R u49 Z2550 49),Z6868,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3656,Z7758,Z3656,Z3656⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5114 u26 26) u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 (R u70 Z1968 70) 102),Z6292,(R u102 (R u70 Z1968 70) 102),(R u102 (R u70 Z1968 70) 102)⟩,⟨(R (R Z2910 u88 88) u116 116),Z7159,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,Z3873⟩,⟨⟨Z1004,Z5399,Z1004,Z1004⟩,⟨Z2146,Z6570,Z2146,Z2146⟩,⟨(R u63 Z3127 63),Z7349,(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4240⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4356,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1074,Z5449,Z1074,Z1074⟩,⟨(R u108 Z2178 108),(R Z6619 u116 116),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3200,Z7446,Z3200,Z3200⟩⟩,⟨⟨(R (R u70 Z294 70) u72 72),Z4682,(R (R u70 Z294 70) u72 72),(R (R u70 Z294 70) u72 72)⟩,⟨Z1382,Z5849,Z1382,Z1382⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6781,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3456,Z7689,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z634 15),(R Z4835 u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6136,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u36 Z2667 36),Z7070,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3724,Z7799,Z3724,Z3724⟩⟩,⟨⟨(R Z889 u26 26),Z5220,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2029,Z6428,Z2029,Z2029⟩,⟨Z2976,Z7228,Z2976,Z2976⟩,(R Z3998 u72 72)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4422,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1124 u88 88) u118 118),(R (R Z5530 u26 26) u90 90),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u108 Z2274 108),Z6660,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3234 63),Z7588,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u1 Z423 1),Z4724,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1447,Z5872,Z1447,Z1447⟩,⟨(R u49 Z2514 49),Z6823,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3525,(R Z7716 u118 118),Z3525,Z3525⟩⟩,⟨⟨(R u70 Z705 70),(R Z4895 u72 72),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u36 Z1819 36),Z6196,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2778 u38 38),Z7120,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3764,(R Z7832 u118 118),Z3764,Z3764⟩⟩,⟨⟨Z964,Z5289,Z964,Z964⟩,⟨(R (R Z2081 u72 72) u100 100),(R Z6488 u118 118),(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨(R Z3014 u90 90),Z7250,(R Z3014 u90 90),(R Z3014 u90 90)⟩,(R Z4044 u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4492,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1189 24),(R (R Z5582 u26 26) u90 90),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2347,(R (R Z6703 u116 116) u118 118),Z2347,Z2347⟩,⟨(R u127 Z3261 127),Z7642,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4777 u72 72),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1500,Z5988,Z1500,Z1500⟩,⟨(R u113 Z2537 113),Z6844,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3613,Z7740,Z3613,Z3613⟩⟩,⟨⟨(R u79 Z747 79),Z5072,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1899 102),Z6248,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2852 127),Z7141,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3845⟩,⟨⟨(R u24 Z981 24),Z5324,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2128,Z6547,Z2128,Z2128⟩,⟨Z3068,Z7279,Z3068,Z3068⟩,Z4176⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4638,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1273,Z5826,Z1273,Z1273⟩,⟨(R u102 Z2379 102),Z6748,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3295 127),Z7667,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4806 u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z6019 u116 116),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2577 113),(R (R Z6881 u116 116) u118 118),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3668,(R (R Z7766 u116 116) u118 118),Z3668,Z3668⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5174,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1980,Z6314,Z1980,Z1980⟩,⟨(R u49 Z2921 49),(R Z7167 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3879⟩,⟨⟨(R Z1020 u116 116),Z5408,(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨Z2156,Z6579,Z2156,Z2156⟩,⟨(R u127 Z3152 127),(R Z7360 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R (R Z4260 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4372 u26 26) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1078 24),Z5496,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2189,Z6627,Z2189,Z2189⟩,⟨Z3213,(R Z7458 u116 116),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z320 15),Z4692,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1392,Z5854,Z1392,Z1392⟩,⟨Z2454,(R Z6790 u116 116),Z2454,Z2454⟩,⟨Z3467,(R Z7694 u116 116),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z648 79),(R Z4880 u72 72),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u102 Z1755 102),Z6156,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2719 49),Z7107,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3739,(R (R Z7815 u116 116) u118 118),Z3739,Z3739⟩⟩,⟨⟨(R Z914 u90 90),(R (R Z5227 u26 26) u90 90),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u36 Z2037 36),(R Z6440 u116 116),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R Z2989 u26 26),(R Z7235 u116 116),(R Z2989 u26 26),(R Z2989 u26 26)⟩,(R Z4018 u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4448,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1167,(R (R Z5564 u26 26) u90 90),Z1167,Z1167⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z6666 u118 118),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R u127 Z3248 127),(R Z7602 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4751 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1470 u31 31),Z5915,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2525 113),Z6828,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3555,Z7722,Z3555,Z3555⟩⟩,⟨⟨(R u70 Z715 70),(R Z4900 u72 72),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u36 Z1825 36),Z6206,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u63 Z2815 63),(R Z7125 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3774,(R Z7842 u118 118),Z3774,Z3774⟩⟩,⟨⟨Z969,Z5303,Z969,Z969⟩,⟨Z2104,Z6512,Z2104,Z2104⟩,⟨Z3018,(R Z7255 u118 118),Z3018,Z3018⟩,Z4138⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4504,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u32 (R u24 Z1193 24) 32),(R (R Z5586 u26 26) u90 90),(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨Z2352,(R Z6708 u116 116),Z2352,Z2352⟩,⟨(R u63 Z3266 63),Z7646,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u76 Z498 76),(R Z4782 u72 72),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1510,Z5994,Z1510,Z1510⟩,⟨(R u49 Z2542 49),Z6849,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3618,Z7748,Z3618,Z3618⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5088 u26 26) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1951 102),Z6264,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u24 Z2872 24),Z7146,(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3854⟩,⟨⟨Z985,(R (R Z5333 u26 26) u90 90),Z985,Z985⟩,⟨Z2134,(R Z6558 u116 116),Z2134,Z2134⟩,⟨(R Z3094 u44 44),(R Z7291 u116 116),(R Z3094 u44 44),(R Z3094 u44 44)⟩,Z4188⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z4648,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R Z1283 u90 90),Z5832,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u102 Z2385 102),Z6754,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨Z3320,Z7672,Z3320,Z3320⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z4811 u72 72),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6024 u118 118),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2598 49),Z7042,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3684,Z7778,Z3684,Z3684⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5184,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2002,(R Z6339 u116 116),Z2002,Z2002⟩,⟨(R u113 Z2943 113),(R Z7172 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3883⟩,⟨⟨Z1045,Z5415,Z1045,Z1045⟩,⟨(R u108 Z2165 108),(R Z6590 u116 116),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3163 127),(R Z7396 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4298⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4308,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1053,(R (R Z5423 u26 26) u90 90),Z1053,Z1053⟩,⟨Z2171,(R Z6596 u118 118),Z2171,Z2171⟩,⟨Z3177,(R Z7432 u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u70 Z281 70),Z4661,(R u70 Z281 70),(R u70 Z281 70)⟩,⟨Z1343,Z5838,Z1343,Z1343⟩,⟨(R u102 Z2394 102),Z6764,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3395,(R Z7682 u116 116),Z3395,Z3395⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R (R (R Z4820 u26 26) u72 72) u90 90),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z6104,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u113 Z2634 113),(R Z7050 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3706,(R Z7784 u116 116),Z3706,Z3706⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5192,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2015,Z6408,Z2015,Z2015⟩,⟨(R u113 Z2955 113),Z7191,(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z3980 u72 72)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4404 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1089 24),Z5507,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R u108 Z2217 108),(R Z6642 u116 116),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3224 u118 118),(R (R Z7486 u116 116) u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z346 79),Z4706,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u32 Z1412 32),Z5861,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2479 u44 44),(R Z6815 u116 116),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3495,(R Z7702 u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z660 79),(R Z4886 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u36 Z1770 36),(R Z6164 u118 118),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2745 113),Z7112,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3756,(R Z7821 u118 118),Z3756,Z3756⟩⟩,⟨⟨Z948,(R (R Z5233 u26 26) u90 90),Z948,Z948⟩,⟨(R u36 Z2048 36),Z6456,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2997,Z7240,Z2997,Z2997⟩,(R Z4028 u72 72)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4466,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1177 u88 88),(R (R Z5573 u26 26) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2312,(R Z6691 u116 116),Z2312,Z2312⟩,⟨(R u127 Z3253 127),(R Z7632 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4764 u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1490,Z5962,Z1490,Z1490⟩,⟨(R u113 Z2530 113),Z6833,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3579,(R Z7731 u116 116),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z731 15),Z5060,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z1837 36),(R Z6223 u116 116),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u127 Z2837 127),Z7131,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3814⟩,⟨⟨Z974,Z5309,Z974,Z974⟩,⟨Z2110,Z6532,Z2110,Z2110⟩,⟨(R u127 Z3050 127),Z7268,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4160⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4624,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u32 (R u24 Z1200 24) 32),Z5817,(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2361,Z6732,Z2361,Z2361⟩,⟨(R u63 (R u32 Z3271 32) 63),Z7653,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4794 u72 72),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1525 u26 26),Z6002,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u49 Z2547 49),Z6855,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3637,Z7755,Z3637,Z3637⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5111 u26 26) u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 (R u70 Z1959 70) 102),(R Z6284 u116 116),(R u102 (R u70 Z1959 70) 102),(R u102 (R u70 Z1959 70) 102)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R Z7155 u116 116),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩,Z3864⟩,⟨⟨Z990,(R (R Z5339 u26 26) u90 90),Z990,Z990⟩,⟨Z2143,(R Z6564 u118 118),Z2143,Z2143⟩,⟨(R u108 Z3113 108),Z7339,(R u108 Z3113 108),(R u108 Z3113 108)⟩,Z4228⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4324,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1070,(R (R Z5429 u26 26) u90 90),Z1070,Z1070⟩,⟨(R u108 Z2175 108),Z6607,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3196,(R Z7442 u118 118),Z3196,Z3196⟩⟩,⟨⟨(R u102 (R u70 Z291 70) 102),Z4676,(R u102 (R u70 Z291 70) 102),(R u102 (R u70 Z291 70) 102)⟩,⟨Z1371,Z5846,Z1371,Z1371⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6776 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3420,(R Z7686 u116 116),Z3420,Z3420⟩⟩,⟨⟨(R u76 Z612 76),(R (R (R Z4824 u26 26) u72 72) u90 90),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6128,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u36 Z2657 36),Z7057,(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3719,(R (R Z7794 u116 116) u118 118),Z3719,Z3719⟩⟩,⟨⟨(R Z886 u26 26),Z5215,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z2025,Z6416,Z2025,Z2025⟩,⟨Z2965,(R Z7200 u118 118),Z2965,Z2965⟩,(R Z3992 u72 72)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4412 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u70 Z1108 70),(R (R Z5520 u26 26) u90 90),(R u70 Z1108 70),(R u70 Z1108 70)⟩,⟨Z2241,Z6650,Z2241,Z2241⟩,⟨(R Z3229 u118 118),Z7584,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z406,Z4716,Z406,Z406⟩,⟨(R u76 Z1430 76),Z5867,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u49 Z2509 49),Z6820,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3501,Z7711,Z3501,Z3501⟩⟩,⟨⟨(R Z695 u6 6),(R Z4890 u72 72),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R Z1814 u100 100),Z6172,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2775,Z7117,Z2775,Z2775⟩,⟨Z3761,Z7829,Z3761,Z3761⟩⟩,⟨⟨Z952,Z5246,Z952,Z952⟩,⟨(R u102 Z2059 102),Z6479,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z3008,(R Z7245 u116 116),Z3008,Z3008⟩,(R Z4036 u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4486,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u32 (R u24 Z1184 24) 32),(R (R Z5578 u26 26) u90 90),(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨Z2343,Z6699,Z2343,Z2343⟩,⟨(R u127 Z3257 127),Z7639,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R Z4769 u72 72),(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨Z1496,Z5980,Z1496,Z1496⟩,⟨(R u113 Z2534 113),Z6838,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3596,Z7737,Z3596,Z3596⟩⟩,⟨⟨(R u79 Z744 79),Z5069,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1892 u38 38),Z6231,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2847 127),Z7136,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3830⟩,⟨⟨Z978,(R (R Z5313 u26 26) u90 90),Z978,Z978⟩,⟨Z2121,Z6538,Z2121,Z2121⟩,⟨(R u127 Z3061 127),(R Z7275 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4168⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4632,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1235,Z5821,Z1235,Z1235⟩,⟨(R u102 Z2376 102),Z6739,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3291 127),Z7659,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4798 u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1546,Z6015,Z1546,Z1546⟩,⟨(R u49 Z2551 49),Z6870,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3661,(R Z7763 u116 116),Z3661,Z3661⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z5136,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R (R u102 Z1971 102) u118 118),Z6308,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),(R Z7160 u116 116),(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩,Z3874⟩,⟨⟨Z1010,Z5400,Z1010,Z1010⟩,⟨Z2153,Z6571,Z2153,Z2153⟩,⟨(R u63 Z3128 63),(R Z7350 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4360,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1075,Z5450,Z1075,Z1075⟩,⟨Z2181,(R Z6620 u116 116),Z2181,Z2181⟩,⟨Z3201,(R Z7450 u116 116),Z3201,Z3201⟩⟩,⟨⟨Z300,Z4684,Z300,Z300⟩,⟨Z1388,Z5850,Z1388,Z1388⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6782,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3458,Z7690,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z645 79),(R Z4846 u72 72),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6140,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2669,Z7071,Z2669,Z2669⟩,⟨Z3733,Z7802,Z3733,Z3733⟩⟩,⟨⟨Z903,Z5221,Z903,Z903⟩,⟨Z2030,Z6436,Z2030,Z2030⟩,⟨Z2977,Z7229,Z2977,Z2977⟩,(R Z4000 u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4438,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1129,(R (R Z5531 u26 26) u90 90),Z1129,Z1129⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z6662 u116 116),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u63 Z3238 63),(R Z7594 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4726,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1452,Z5883,Z1452,Z1452⟩,⟨(R u49 Z2515 49),Z6825,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3536,Z7717,Z3536,Z3536⟩⟩,⟨⟨(R u70 Z708 70),(R Z4897 u72 72),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R u36 Z1821 36),Z6198,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2779 u38 38),Z7121,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3765,(R Z7837 u116 116),Z3765,Z3765⟩⟩,⟨⟨Z965,Z5294,Z965,Z965⟩,⟨Z2084,Z6495,Z2084,Z2084⟩,⟨(R Z3015 u90 90),Z7251,(R Z3015 u90 90),(R Z3015 u90 90)⟩,(R Z4046 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4494,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u32 (R u24 Z1190 24) 32),(R (R Z5583 u26 26) u90 90),(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨Z2348,(R (R Z6704 u116 116) u118 118),Z2348,Z2348⟩,⟨(R u127 Z3262 127),Z7643,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4778 u72 72),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u32 Z1502 32),Z5990,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u113 Z2538 113),(R Z6845 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3614,Z7744,Z3614,Z3614⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5074 u26 26) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1900 102),Z6252,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2855,(R Z7142 u116 116),Z2855,Z2855⟩,Z3847⟩,⟨⟨(R u24 Z982 24),Z5326,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2130,Z6548,Z2130,Z2130⟩,⟨Z3071,(R Z7287 u116 116),Z3071,Z3071⟩,Z4180⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z4640,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1277,Z5827,Z1277,Z1277⟩,⟨Z2380,Z6749,Z2380,Z2380⟩,⟨(R u127 Z3296 127),Z7669,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R Z4807 u72 72),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨(R Z1550 u96 96),(R Z6020 u116 116),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R (R Z2593 u116 116) u118 118),(R Z6882 u116 116),(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩,⟨Z3670,(R Z7767 u116 116),Z3670,Z3670⟩⟩,⟨⟨(R u79 Z788 79),Z5175,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1989,Z6335,Z1989,Z1989⟩,⟨(R u49 Z2926 49),Z7169,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3880⟩,⟨⟨(R (R Z1021 u88 88) u116 116),Z5411,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R Z2158 u44 44),Z6580,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u127 Z3153 127),(R Z7380 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4268⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4376 u26 26) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1080 24),Z5500,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2209,Z6630,Z2209,Z2209⟩,⟨Z3215,(R Z7459 u118 118),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z340 79),Z4696,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1393,Z5855,Z1393,Z1393⟩,⟨(R Z2475 u44 44),(R Z6791 u118 118),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3488,(R Z7695 u118 118),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z656 79),(R Z4881 u72 72),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u102 Z1756 102),(R Z6159 u116 116),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2738 113),Z7108,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3741,(R Z7816 u116 116),Z3741,Z3741⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5228 u26 26) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2038,(R Z6442 u118 118),Z2038,Z2038⟩,⟨(R Z2990 u26 26),(R Z7236 u118 118),(R Z2990 u26 26),(R Z2990 u26 26)⟩,(R Z4020 u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4450,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1168,(R (R Z5567 u26 26) u90 90),Z1168,Z1168⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z6667 u118 118),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u127 Z3249 127),Z7604,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4753 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1471 u31 31),Z5931,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2526 113),Z6829,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3561,(R Z7727 u116 116),Z3561,Z3561⟩⟩,⟨⟨Z716,(R Z4901 u72 72),Z716,Z716⟩,⟨(R u36 Z1828 36),Z6208,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u63 Z2820 63),(R Z7126 u118 118),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3794,(R (R Z7849 u116 116) u118 118),Z3794,Z3794⟩⟩,⟨⟨Z970,Z5304,Z970,Z970⟩,⟨Z2105,Z6520,Z2105,Z2105⟩,⟨(R u63 Z3023 63),Z7256,(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z4140⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4508,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u32 (R u24 Z1196 24) 32),Z5635,(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨Z2354,(R Z6710 u118 118),Z2354,Z2354⟩,⟨(R u63 Z3267 63),Z7648,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4783 u72 72),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u32 Z1514 32),Z5995,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u49 Z2543 49),Z6850,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3619,Z7750,Z3619,Z3619⟩⟩,⟨⟨(R u79 Z752 79),Z5099,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1952 102),Z6268,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u24 Z2874 24),(R Z7149 u116 116),(R u24 Z2874 24),(R u24 Z2874 24)⟩,Z3858⟩,⟨⟨Z986,(R (R Z5335 u26 26) u90 90),Z986,Z986⟩,⟨Z2135,(R Z6559 u116 116),Z2135,Z2135⟩,⟨(R Z3096 u44 44),(R Z7292 u118 118),(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R (R Z4200 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4650,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1285 u90 90),Z5833,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u102 Z2388 102),Z6755,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3322,Z7674,Z3322,Z3322⟩⟩,⟨⟨(R u76 Z602 76),(R (R (R Z4813 u26 26) u72 72) u90 90),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6026,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2608 49),Z7043,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3686,(R Z7779 u116 116),Z3686,Z3686⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5186,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2004,(R Z6340 u116 116),Z2004,Z2004⟩,⟨(R u113 Z2946 113),Z7176,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3885⟩,⟨⟨Z1046,Z5416,Z1046,Z1046⟩,⟨(R u108 Z2166 108),(R Z6591 u116 116),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3164 127),Z7423,(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4300⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4314 u26 26) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1057,(R (R Z5426 u26 26) u90 90),Z1057,Z1057⟩,⟨Z2172,Z6599,Z2172,Z2172⟩,⟨Z3185,Z7433,Z3185,Z3185⟩⟩,⟨⟨(R u102 (R u70 Z282 70) 102),Z4662,(R u102 (R u70 Z282 70) 102),(R u102 (R u70 Z282 70) 102)⟩,⟨(R Z1364 u31 31),Z5839,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2397,Z6767,Z2397,Z2397⟩,⟨Z3412,(R Z7683 u118 118),Z3412,Z3412⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R (R (R Z4821 u26 26) u72 72) u90 90),(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6108,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2635 113),(R Z7051 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3710,Z7786,Z3710,Z3710⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5193,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2016,Z6410,Z2016,Z2016⟩,⟨(R u113 Z2956 113),Z7193,(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z3984 u72 72)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4406 u26 26) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1091 24),(R (R Z5514 u26 26) u90 90),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u108 Z2218 108),(R Z6644 u116 116),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3225 u118 118),(R Z7488 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R Z349 u72 72),Z4708,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R (R Z1418 u12 12) u26 26),Z5863,(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R u108 Z2491 108),Z6817,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3496,(R Z7703 u118 118),Z3496,Z3496⟩⟩,⟨⟨Z669,(R Z4887 u72 72),Z669,Z669⟩,⟨Z1808,Z6166,Z1808,Z1808⟩,⟨(R Z2750 u118 118),Z7114,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3758,Z7822,Z3758,Z3758⟩⟩,⟨⟨Z949,(R (R Z5234 u26 26) u90 90),Z949,Z949⟩,⟨(R u36 Z2049 36),Z6460,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z3002,Z7241,Z3002,Z3002⟩,(R Z4030 u72 72)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4468,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1179 u88 88),(R (R Z5574 u26 26) u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2318,(R Z6692 u116 116),Z2318,Z2318⟩,⟨(R u127 Z3254 127),Z7633,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4765 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1491,Z5963,Z1491,Z1491⟩,⟨(R u113 Z2531 113),Z6835,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3585,(R Z7732 u118 118),Z3585,Z3585⟩⟩,⟨⟨(R u15 Z735 15),Z5065,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R u36 Z1843 36) u44 44),(R Z6224 u116 116),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R u127 Z2840 127),Z7133,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3816⟩,⟨⟨(R u24 Z975 24),Z5310,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2113,Z6534,Z2113,Z2113⟩,⟨(R u127 Z3051 127),(R Z7269 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4162⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4626,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1201 24),Z5818,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2364,Z6736,Z2364,Z2364⟩,⟨(R u63 Z3272 63),Z7654,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4795 u72 72),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1534,Z6004,Z1534,Z1534⟩,⟨(R u49 Z2548 49),(R Z6866 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3639,(R Z7756 u116 116),Z3639,Z3639⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5112 u26 26) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 (R u70 Z1963 70) 102),(R Z6286 u118 118),(R u102 (R u70 Z1963 70) 102),(R u102 (R u70 Z1963 70) 102)⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),(R Z7156 u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩,Z3866⟩,⟨⟨Z998,Z5362,Z998,Z998⟩,⟨Z2144,Z6567,Z2144,Z2144⟩,⟨(R u108 Z3116 108),(R Z7340 u116 116),(R u108 Z3116 108),(R u108 Z3116 108)⟩,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4340,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1071,(R (R Z5430 u26 26) u90 90),Z1071,Z1071⟩,⟨(R u108 Z2176 108),Z6615,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3197,Z7443,Z3197,Z3197⟩⟩,⟨⟨(R u102 (R u70 Z292 70) 102),Z4678,(R u102 (R u70 Z292 70) 102),(R u102 (R u70 Z292 70) 102)⟩,⟨Z1376,Z5847,Z1376,Z1376⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6777 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3451,(R Z7687 u118 118),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4825 u26 26) u72 72) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6131,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u36 Z2661 36),(R Z7065 u116 116),(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3721,(R Z7795 u116 116),Z3721,Z3721⟩⟩,⟨⟨Z887,Z5218,Z887,Z887⟩,⟨Z2027,Z6418,Z2027,Z2027⟩,⟨Z2966,Z7226,Z2966,Z2966⟩,(R (R (R Z3994 u26 26) u72 72) u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4418 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u70 Z1110 70),(R (R Z5528 u26 26) u90 90),(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨(R u108 Z2269 108),Z6652,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u63 Z3232 63),(R Z7585 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4718,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u76 Z1440 76),Z5869,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u49 Z2510 49),Z6821,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3517,Z7714,Z3517,Z3517⟩⟩,⟨⟨(R Z697 u6 6),(R Z4891 u72 72),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R Z1815 u100 100),Z6188,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2776 u38 38),Z7118,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3762,(R (R Z7830 u116 116) u118 118),Z3762,Z3762⟩⟩,⟨⟨Z953,Z5256,Z953,Z953⟩,⟨Z2064,Z6480,Z2064,Z2064⟩,⟨Z3012,(R Z7246 u118 118),Z3012,Z3012⟩,(R Z4038 u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4488,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1186 24),(R (R Z5580 u26 26) u90 90),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2344,Z6700,Z2344,Z2344⟩,⟨(R u127 Z3258 127),(R Z7640 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z481 u12 12),(R (R (R Z4770 u26 26) u72 72) u90 90),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1497,Z5982,Z1497,Z1497⟩,⟨(R u113 Z2535 113),Z6839,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3598,(R Z7738 u116 116),Z3598,Z3598⟩⟩,⟨⟨(R u79 Z745 79),Z5070,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1894 u38 38),Z6232,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2849 127),Z7138,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3842⟩,⟨⟨Z979,Z5322,Z979,Z979⟩,⟨Z2122,Z6539,Z2122,Z2122⟩,⟨(R u127 Z3062 127),(R Z7276 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4170⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4634,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1259 u26 26),Z5822,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2377,(R Z6745 u116 116),Z2377,Z2377⟩,⟨(R u127 Z3292 127),Z7660,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4799 u26 26) u72 72) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1547 u90 90) u96 96),Z6016,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2575 113),(R Z6878 u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3665,(R Z7764 u118 118),Z3665,Z3665⟩⟩,⟨⟨(R u15 Z767 15),Z5137,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1977,Z6310,Z1977,Z1977⟩,⟨Z2912,(R Z7161 u118 118),Z2912,Z2912⟩,Z3875⟩,⟨⟨(R (R Z1018 u88 88) u116 116),Z5402,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2154,Z6574,Z2154,Z2154⟩,⟨(R u63 Z3140 63),Z7352,(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4364,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1076,Z5451,Z1076,Z1076⟩,⟨Z2182,(R Z6623 u118 118),Z2182,Z2182⟩,⟨Z3209,(R Z7451 u118 118),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z308 15),Z4688,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1389,Z5851,Z1389,Z1389⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6783,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3460,Z7691,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z646 79),(R Z4876 u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1712,Z6144,Z1712,Z1712⟩,⟨(R u49 Z2706 49),Z7072,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3735,(R Z7812 u116 116),Z3735,Z3735⟩⟩,⟨⟨(R Z911 u90 90),(R (R Z5222 u26 26) u90 90),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u36 Z2035 36),(R Z6438 u116 116),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2986,Z7231,Z2986,Z2986⟩,(R Z4002 u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4440,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1130 24),(R (R Z5562 u26 26) u90 90),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z6663 u116 116),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u63 Z3241 63),(R Z7595 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4728,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1453,Z5903,Z1453,Z1453⟩,⟨(R u49 Z2518 49),(R Z6826 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3547,Z7719,Z3547,Z3547⟩⟩,⟨⟨(R u70 Z711 70),(R Z4898 u72 72),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R u36 Z1822 36),Z6199,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2806,Z7122,Z2806,Z2806⟩,⟨Z3769,Z7839,Z3769,Z3769⟩⟩,⟨⟨Z966,Z5295,Z966,Z966⟩,⟨Z2095,Z6496,Z2095,Z2095⟩,⟨(R Z3016 u90 90),Z7253,(R Z3016 u90 90),(R Z3016 u90 90)⟩,(R Z4048 u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4500,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u32 (R u24 Z1191 24) 32),(R (R Z5584 u26 26) u90 90),(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨Z2349,(R Z6706 u116 116),Z2349,Z2349⟩,⟨(R u127 Z3263 127),Z7644,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4780 u72 72),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u32 Z1503 32),Z5991,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u113 Z2540 113),(R Z6846 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3615,(R Z7745 u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z749 79),Z5083,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1906 102),Z6256,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2859,Z7144,Z2859,Z2859⟩,Z3848⟩,⟨⟨(R u24 Z983 24),(R (R Z5327 u26 26) u90 90),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2131,Z6555,Z2131,Z2131⟩,⟨Z3086,(R Z7288 u118 118),Z3086,Z3086⟩,Z4184⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z4644,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1280,Z5828,Z1280,Z1280⟩,⟨(R u102 Z2382 102),Z6752,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3298 127),(R Z7670 u116 116),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4809 u72 72),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z6022 u118 118),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨Z2594,(R Z6883 u118 118),Z2594,Z2594⟩,⟨Z3680,(R Z7768 u118 118),Z3680,Z3680⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z5177,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1999,Z6336,Z1999,Z1999⟩,⟨(R u49 Z2932 49),(R (R Z7170 u116 116) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3881⟩,⟨⟨(R (R Z1022 u88 88) u116 116),Z5412,(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨(R u108 Z2163 108),Z6587,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3154 127),(R Z7392 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4288⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4392 u26 26) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1083,Z5502,Z1083,Z1083⟩,⟨(R Z2210 u44 44),Z6632,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3216,(R Z7465 u116 116),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z341 79),Z4698,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1394,Z5856,Z1394,Z1394⟩,⟨(R Z2476 u44 44),Z6806,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3489,Z7696,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z657 79),(R Z4882 u72 72),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u102 Z1757 102),(R Z6160 u116 116),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2739 113),Z7109,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3745,(R Z7817 u118 118),Z3745,Z3745⟩⟩,⟨⟨Z917,(R (R Z5229 u26 26) u90 90),Z917,Z917⟩,⟨Z2039,(R Z6444 u118 118),Z2039,Z2039⟩,⟨(R Z2991 u26 26),Z7237,(R Z2991 u26 26),(R Z2991 u26 26)⟩,(R Z4022 u72 72)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4452,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1171,(R (R Z5568 u26 26) u90 90),Z1171,Z1171⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z6668 u118 118),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u127 Z3250 127),Z7611,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4754 u26 26) u72 72) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1478,Z5939,Z1478,Z1478⟩,⟨(R u113 Z2527 113),Z6830,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3572,(R Z7728 u118 118),Z3572,Z3572⟩⟩,⟨⟨(R u70 Z717 70),(R Z4902 u72 72),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R u36 Z1830 36),Z6211,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u63 Z2823 63),Z7127,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3810,(R Z7850 u116 116),Z3810,Z3810⟩⟩,⟨⟨(R u24 Z971 24),Z5306,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2107,(R Z6523 u116 116),Z2107,Z2107⟩,⟨(R u63 Z3024 63),Z7258,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4142⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4510,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u32 (R u24 Z1197 24) 32),Z5643,(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨Z2355,(R Z6711 u118 118),Z2355,Z2355⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z7649 u116 116),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4784 u72 72),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u32 Z1515 32),Z5996,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u49 Z2544 49),Z6852,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3620,(R Z7751 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5103 u26 26) u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 (R u70 Z1954 70) 102),Z6272,(R u102 (R u70 Z1954 70) 102),(R u102 (R u70 Z1954 70) 102)⟩,⟨(R u24 Z2875 24),Z7151,(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z3860⟩,⟨⟨(R u24 Z987 24),(R (R Z5336 u26 26) u90 90),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2136,(R Z6560 u116 116),Z2136,Z2136⟩,⟨(R u108 Z3100 108),(R Z7304 u116 116),(R u108 Z3100 108),(R u108 Z3100 108)⟩,Z4204⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4654,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1286 u90 90),Z5834,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u102 Z2389 102),Z6757,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3324,(R Z7675 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R (R (R Z4814 u26 26) u72 72) u90 90),(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨(R u32 (R u24 Z1617 24) 32),Z6027,(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R u49 Z2610 49),Z7046,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3697,(R Z7780 u118 118),Z3697,Z3697⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5187,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2009,(R Z6342 u118 118),Z2009,Z2009⟩,⟨(R u113 Z2947 113),Z7181,(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R (R Z3918 u26 26) u90 90)⟩,⟨⟨Z1048,Z5417,Z1048,Z1048⟩,⟨Z2168,(R Z6592 u116 116),Z2168,Z2168⟩,⟨(R u127 Z3165 127),Z7425,(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4302⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4316 u26 26) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1058,(R (R Z5427 u26 26) u90 90),Z1058,Z1058⟩,⟨(R u108 Z2173 108),Z6600,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3194,Z7434,Z3194,Z3194⟩⟩,⟨⟨(R u102 (R u70 Z283 70) 102),Z4664,(R u102 (R u70 Z283 70) 102),(R u102 (R u70 Z283 70) 102)⟩,⟨(R Z1366 u31 31),Z5843,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2401,Z6768,Z2401,Z2401⟩,⟨Z3417,Z7684,Z3417,Z3417⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R (R (R Z4822 u26 26) u72 72) u90 90),(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6112,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2636 113),Z7052,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3716,(R Z7791 u116 116),Z3716,Z3716⟩⟩,⟨⟨Z864,(R (R Z5194 u26 26) u90 90),Z864,Z864⟩,⟨Z2019,Z6412,Z2019,Z2019⟩,⟨(R u113 Z2958 113),Z7195,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z3986 u72 72)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4408 u26 26) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1094,(R (R Z5518 u26 26) u90 90),Z1094,Z1094⟩,⟨(R u108 Z2223 108),(R Z6646 u118 118),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3227 u118 118),Z7577,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u24 Z372 24),Z4710,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u76 Z1428 76),Z5865,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u108 Z2498 108),Z6818,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3498,Z7704,Z3498,Z3498⟩⟩,⟨⟨Z671,(R Z4888 u72 72),Z671,Z671⟩,⟨(R Z1812 u100 100),Z6167,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2764,(R Z7115 u116 116),Z2764,Z2764⟩,⟨Z3759,(R Z7827 u116 116),Z3759,Z3759⟩⟩,⟨⟨Z950,Z5235,Z950,Z950⟩,⟨Z2050,Z6468,Z2050,Z2050⟩,⟨Z3003,Z7242,Z3003,Z3003⟩,(R Z4032 u72 72)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4482,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1180 u88 88),(R (R Z5575 u26 26) u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2319,(R Z6695 u118 118),Z2319,Z2319⟩,⟨(R u127 Z3255 127),Z7634,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z455,(R Z4767 u72 72),Z455,Z455⟩,⟨Z1494,Z5964,Z1494,Z1494⟩,⟨(R u113 Z2532 113),(R Z6836 u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3589,Z7734,Z3589,Z3589⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z5066,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1871,(R Z6226 u118 118),Z1871,Z1871⟩,⟨(R u127 Z2841 127),(R Z7134 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3817⟩,⟨⟨(R u24 Z976 24),Z5311,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2115,Z6535,Z2115,Z2115⟩,⟨(R u127 Z3056 127),Z7272,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4164⟩⟩,⟨⟨⟨Z139,Z4628,Z139,Z139⟩,⟨(R u32 (R u24 Z1202 24) 32),Z5819,(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨Z2367,Z6737,Z2367,Z2367⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z7657 u116 116),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4796 u72 72),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1535,Z6007,Z1535,Z1535⟩,⟨(R u49 Z2549 49),(R Z6867 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3641,(R Z7757 u118 118),Z3641,Z3641⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R (R Z5113 u26 26) u90 90),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u102 (R u70 Z1965 70) 102),(R Z6288 u118 118),(R u102 (R u70 Z1965 70) 102),(R u102 (R u70 Z1965 70) 102)⟩,⟨(R (R Z2909 u88 88) u118 118),Z7157,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,Z3868⟩,⟨⟨Z999,Z5398,Z999,Z999⟩,⟨Z2145,Z6568,Z2145,Z2145⟩,⟨(R Z3119 u116 116),Z7343,(R Z3119 u116 116),(R Z3119 u116 116)⟩,Z4236⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4348,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1072,Z5440,Z1072,Z1072⟩,⟨(R u108 Z2177 108),(R Z6618 u116 116),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3198,Z7444,Z3198,Z3198⟩⟩,⟨⟨(R u102 (R u70 Z293 70) 102),Z4680,(R u102 (R u70 Z293 70) 102),(R u102 (R u70 Z293 70) 102)⟩,⟨Z1381,Z5848,Z1381,Z1381⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6778,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3452,Z7688,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z622 15),(R Z4831 u72 72),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6132,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u36 Z2664 36),Z7067,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3722,(R Z7796 u118 118),Z3722,Z3722⟩⟩,⟨⟨(R Z888 u26 26),Z5219,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2028,Z6422,Z2028,Z2028⟩,⟨Z2971,Z7227,Z2971,Z2971⟩,(R (R (R Z3996 u26 26) u72 72) u90 90)⟩⟩,⟨⟨⟨Z35,(R (R Z4420 u26 26) u90 90),Z35,Z35⟩,⟨(R u70 Z1119 70),(R (R Z5529 u26 26) u90 90),(R u70 Z1119 70),(R u70 Z1119 70)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6659,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u63 Z3233 63),Z7587,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4720,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1442 u90 90) u96 96),Z5870,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u49 Z2511 49),Z6822,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3521,(R Z7715 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u70 Z702 70),(R Z4894 u72 72),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1817,Z6194,Z1817,Z1817⟩,⟨(R Z2777 u38 38),Z7119,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3763,(R Z7831 u116 116),Z3763,Z3763⟩⟩,⟨⟨Z960,Z5288,Z960,Z960⟩,⟨(R u102 Z2070 102),(R Z6487 u118 118),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R Z3013 u90 90),Z7248,(R Z3013 u90 90),(R Z3013 u90 90)⟩,(R Z4040 u72 72)⟩⟩,⟨⟨⟨Z88,Z4490,Z88,Z88⟩,⟨(R u32 (R u24 Z1187 24) 32),(R (R Z5581 u26 26) u90 90),(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨Z2345,(R (R Z6702 u116 116) u118 118),Z2345,Z2345⟩,⟨(R u127 Z3260 127),(R Z7641 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R Z4776 u72 72),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨Z1499,Z5984,Z1499,Z1499⟩,⟨(R u113 Z2536 113),Z6841,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3602,(R Z7739 u118 118),Z3602,Z3602⟩⟩,⟨⟨(R u79 Z746 79),Z5071,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1896 u38 38),Z6244,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2850 127),Z7139,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3843⟩,⟨⟨Z980,Z5323,Z980,Z980⟩,⟨Z2125,Z6544,Z2125,Z2125⟩,⟨(R u127 Z3063 127),Z7277,(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4172⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z4636,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R Z1260 u26 26),Z5824,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2378,Z6747,Z2378,Z2378⟩,⟨(R u127 Z3293 127),Z7666,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4800 u72 72),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z6018 u116 116),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2576 113),Z6880,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3666,Z7765,Z3666,Z3666⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z5173,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1978,Z6312,Z1978,Z1978⟩,⟨(R u49 Z2920 49),Z7162,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3878⟩,⟨⟨(R (R Z1019 u88 88) u116 116),Z5404,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2155,Z6576,Z2155,Z2155⟩,⟨(R u127 Z3151 127),(R Z7359 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4256⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4368,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1077 24),Z5491,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2187,(R Z6624 u118 118),Z2187,Z2187⟩,⟨Z3210,Z7454,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z309 15),Z4690,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1390,Z5853,Z1390,Z1390⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6784,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3465,Z7693,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z647 79),(R Z4879 u72 72),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1737 u38 38),Z6148,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2707 49),Z7096,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3737,Z7814,Z3737,Z3737⟩⟩,⟨⟨Z913,(R (R Z5223 u26 26) u90 90),Z913,Z913⟩,⟨(R u36 Z2036 36),(R Z6439 u116 116),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R Z2988 u26 26),Z7234,(R Z2988 u26 26),(R Z2988 u26 26)⟩,(R Z4004 u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4442,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1155 u31 31),(R (R Z5563 u26 26) u90 90),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z6664 u116 116),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R u63 (R Z3247 u31 31) 63),Z7596,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4732,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1468 u31 31),Z5907,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u49 Z2524 49),(R Z6827 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3553,(R Z7720 u116 116),Z3553,Z3553⟩⟩,⟨⟨(R u70 Z714 70),(R Z4899 u72 72),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u36 Z1824 36),Z6200,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u63 Z2814 63),Z7124,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3773,(R Z7841 u116 116),Z3773,Z3773⟩⟩,⟨⟨Z967,Z5297,Z967,Z967⟩,⟨Z2096,Z6500,Z2096,Z2096⟩,⟨(R Z3017 u90 90),(R Z7254 u116 116),(R Z3017 u90 90),(R Z3017 u90 90)⟩,(R (R Z4136 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4502,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1192 24),(R (R Z5585 u26 26) u90 90),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2351,(R Z6707 u116 116),Z2351,Z2351⟩,⟨(R u63 Z3265 63),Z7645,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4781 u72 72),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u32 Z1504 32),Z5992,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2541,Z6847,Z2541,Z2541⟩,⟨Z3616,(R Z7746 u118 118),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z750 79),Z5087,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1923,Z6260,Z1923,Z1923⟩,⟨Z2871,Z7145,Z2871,Z2871⟩,Z3849⟩,⟨⟨Z984,(R (R Z5328 u26 26) u90 90),Z984,Z984⟩,⟨Z2133,Z6556,Z2133,Z2133⟩,⟨(R Z3092 u44 44),(R (R Z7290 u116 116) u118 118),(R Z3092 u44 44),(R Z3092 u44 44)⟩,Z4186⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z4646,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z1282 u90 90),Z5831,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u102 Z2383 102),Z6753,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R Z3316 u96 96),(R Z7671 u118 118),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z4810 u72 72),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6023 u118 118),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2597 49),Z7041,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3683,Z7776,Z3683,Z3683⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5183,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2001,(R Z6338 u116 116),Z2001,Z2001⟩,⟨(R u113 Z2940 113),(R Z7171 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3882⟩,⟨⟨Z1023,Z5414,Z1023,Z1023⟩,⟨(R u108 Z2164 108),Z6588,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z3162 127),(R (R Z7395 u116 116) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4396 u26 26) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1085,Z5503,Z1085,Z1085⟩,⟨(R Z2212 u44 44),Z6638,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3219,(R Z7471 u116 116),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z343 79),Z4700,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u32 Z1401 32),Z5857,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R Z2477 u44 44),Z6808,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3491,Z7698,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z658 79),(R Z4884 u72 72),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1762 u100 100),(R Z6162 u118 118),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2743 113),Z7110,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3746,Z7819,Z3746,Z3746⟩⟩,⟨⟨Z940,(R (R Z5231 u26 26) u90 90),Z940,Z940⟩,⟨Z2040,Z6446,Z2040,Z2040⟩,⟨Z2992,Z7238,Z2992,Z2992⟩,(R Z4024 u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4456,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1174,(R (R Z5569 u26 26) u90 90),Z1174,Z1174⟩,⟨Z2295,Z6671,Z2295,Z2295⟩,⟨(R u127 Z3251 127),Z7617,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4761 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1481,Z5959,Z1481,Z1481⟩,⟨(R u113 Z2528 113),Z6831,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3574,Z7729,Z3574,Z3574⟩⟩,⟨⟨Z720,Z5058,Z720,Z720⟩,⟨(R u36 Z1831 36),Z6212,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u63 Z2826 63),Z7128,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3811,(R Z7851 u118 118),Z3811,Z3811⟩⟩,⟨⟨Z972,Z5307,Z972,Z972⟩,⟨Z2108,(R Z6524 u116 116),Z2108,Z2108⟩,⟨(R u63 Z3025 63),(R Z7262 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4144⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4512,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1198 24),Z5651,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2358,(R Z6712 u118 118),Z2358,Z2358⟩,⟨(R u63 Z3269 63),(R Z7650 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z512,(R (R (R Z4785 u26 26) u72 72) u90 90),Z512,Z512⟩,⟨(R u32 Z1516 32),Z5998,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2545 49),(R Z6853 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3632,(R Z7752 u118 118),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5108 u26 26) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1955 102),Z6280,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u24 Z2878 24),Z7152,(R u24 Z2878 24),(R u24 Z2878 24)⟩,Z3861⟩,⟨⟨(R u24 Z988 24),(R (R Z5337 u26 26) u90 90),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2141,(R Z6562 u118 118),Z2141,Z2141⟩,⟨(R u108 Z3107 108),Z7332,(R u108 Z3107 108),(R u108 Z3107 108)⟩,Z4208⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4656,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1287,Z5835,Z1287,Z1287⟩,⟨(R u102 Z2391 102),(R Z6761 u116 116),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3326,(R Z7676 u118 118),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z605 76),(R (R (R Z4818 u26 26) u72 72) u90 90),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u32 (R u24 Z1623 24) 32),Z6028,(R u32 (R u24 Z1623 24) 32),(R u32 (R u24 Z1623 24) 32)⟩,⟨(R u113 Z2632 113),Z7047,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3701,Z7781,Z3701,Z3701⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5189,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2010,(R Z6344 u118 118),Z2010,Z2010⟩,⟨(R u113 Z2952 113),Z7184,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3951⟩,⟨⟨Z1051,(R (R Z5418 u26 26) u90 90),Z1051,Z1051⟩,⟨Z2169,(R Z6594 u118 118),Z2169,Z2169⟩,⟨(R u127 Z3166 127),Z7426,(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4304⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23778 ok23778)
