import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s35885 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211577) (lf 945853783786012708) (lf 57349)) (node (lf 10537361549) (lf 1117012567442522202) (lf 10537361549) (lf 10537361549)) (node (lf 110514274869385) (lf 8855337980866691924032) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449960523) (lf 990907379560972370) (lf 7449960523) (lf 7449960523))) (node (node (lf 9739988966106397196292) (lf 3309923) (lf 8560090984400371990570) (lf 9739988966106397196292)) (node (lf 10847144907794593103878) (lf 7600761203478323494936) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 131405532684431) (lf 1004423672310235144) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880275) (lf 765686707202113544) (lf 16577880275) (lf 16577880275))) (node (node (lf 18143082815497) (lf 1116982327450206224) (lf 1062964968028782648) (lf 18143082815497)) (node (lf 92487031319406406267060242) (lf 963856087936040988) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 119311441666201) (lf 122606686879780) (lf 119311441666201) (lf 119311441666201)) (node (lf 2056411) (lf 7305676342096147333132) (lf 2056411) (lf 2056411))) (node (node (lf 5838921751) (lf 119857706909748) (lf 9003074085033454960744) (lf 5838921751)) (node (lf 12953542813) (lf 1080963973643681844) (lf 12953542813) (lf 12953542813)) (node (lf 1876131) (lf 105015306289202) (lf 1876131) (lf 1876131)) (node (lf 3178761) (lf 801722101290909716) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335431) (lf 3227973) (lf 945863679390810148) (lf 1335431)) (node (lf 221199) (lf 7084252365015470014480) (lf 221199) (lf 221199)) (node (lf 128107668906121) (lf 9150666030031676768320) (lf 128107668906121) (lf 128107668906121)) (node (lf 1639371844329750628) (lf 1044957723861254236) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 13490069641) (lf 3277173) (lf 9002893906963499352106) (lf 13490069641)) (node (lf 3959808043) (lf 864774695634239512) (lf 3959808043) (lf 3959808043)) (node (lf 63228026216531) (lf 122604942196748) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712114419) (lf 1098953083654176776) (lf 16712114419) (lf 16712114419))) (node (node (lf 1187981) (lf 783715955829489692) (lf 972892981386952772) (lf 1187981)) (node (lf 31339638464533) (lf 900805693018800156) (lf 31339638464533) (lf 31339638464533)) (node (lf 12765561280206010400794) (lf 14967046180) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 2105565) (lf 1044912086343680012) (lf 2105565) (lf 2105565))) (node (node (lf 31337759285257) (lf 927848738104918074) (lf 31337759285257) (lf 31337759285257)) (node (lf 11806492703664705568800) (lf 927851479636181044) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315693637) (lf 1098983324385181746) (lf 7315693637) (lf 7315693637)) (node (lf 3293461) (lf 1098959680723943444) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483200005) (lf 3359055) (lf 1098993765584617508) (lf 2483200005)) (node (lf 1564815) (lf 963849490866274320) (lf 1564815) (lf 1564815)) (node (lf 8634058124478159274122) (lf 1117024657037197396) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943823) (lf 7748263089678137262088) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476787339) (lf 3408255) (lf 1044932977064607794) (lf 11476787339)) (node (lf 164929563033612) (lf 7379562404179991855128) (lf 164929563033612) (lf 164929563033612)) (node (lf 51132995624981) (lf 1062972117002059788) (lf 51132995624981) (lf 51132995624981)) (node (lf 9150697582724241866934) (lf 1098997065461956616) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12013756563) (lf 981891931620196380) (lf 8560235114981610897478) (lf 12013756563)) (node (lf 1107989974220161174) (lf 900815587817979950) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6241869909) (lf 891817740720455718) (lf 6241869909) (lf 6241869909)) (node (lf 2056439) (lf 8560235083095773691916) (lf 2056439) (lf 2056439))) (node (node (lf 972865490711134344) (lf 981890282822516800) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 11953868501719538221060) (lf 7379562420672666271798) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 6912794663) (lf 1004411581708681284) (lf 6912794663) (lf 6912794663)) (node (lf 3440927) (lf 8560235087493820203028) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764917767) (lf 3539287) (lf 972875387187380262) (lf 4764917767)) (node (lf 12953329817) (lf 7896071233846752313360) (lf 12953329817) (lf 12953329817)) (node (lf 15906611397) (lf 122604673597448) (lf 15906611397) (lf 15906611397)) (node (lf 16175177961) (lf 9002677715489687502856) (lf 16175177961) (lf 16175177961))) (node (node (lf 1140973579) (lf 819744752043212816) (lf 9003074055346641010738) (lf 1140973579)) (node (lf 8781505959233624260750) (lf 8855419023669752184856) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1540295949585793046) (lf 1004411578487455764) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 136905641238745) (lf 801717702841630732) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 83418980840616371656237060) (lf 963865988708352046) (lf 1044953874899468370) (lf 83418980840616371656237060)) (node (lf 11511308769138242387992) (lf 7896071250339426730030) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 23623368736) (lf 105014769418282) (lf 23623368736) (lf 23623368736)) (node (lf 1056833) (lf 945837291111481364) (lf 1056833) (lf 1056833))) (node (node (lf 14698373275) (lf 981897981551394894) (lf 14698373275) (lf 14698373275)) (node (lf 118210990497927) (lf 864793388674187322) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282196222757368004680) (lf 1004423676470984774) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3391789) (lf 118758396182564) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 155655) (lf 3506491) (lf 1062947375842476068) (lf 155655)) (node (lf 121506840682645) (lf 684626311687372816) (lf 121506840682645) (lf 121506840682645)) (node (lf 128107668906183) (lf 8043708263219759530048) (lf 128107668906183) (lf 128107668906183)) (node (lf 16846266603) (lf 1062972121699680338) (lf 16846266603) (lf 16846266603))) (node (node (lf 9740205143287027277830) (lf 3309929) (lf 891806189405798442) (lf 9740205143287027277830)) (node (lf 15503581351) (lf 8855139800492854706200) (lf 15503581351) (lf 15503581351)) (node (lf 1695889) (lf 1062972116733624328) (lf 1695889) (lf 1695889)) (node (lf 16309182643) (lf 8560054936911655288840) (lf 16309182643) (lf 16309182643))) (node (node (lf 1224996691971784712) (lf 878297595049787416) (lf 129756868476984) (lf 1224996691971784712)) (node (lf 133603213598867) (lf 7084369465202851627036) (lf 133603213598867) (lf 133603213598867)) (node (lf 119311374549144) (lf 122607492284452) (lf 119311374549144) (lf 119311374549144)) (node (lf 16846250203) (lf 9002776796880513089548) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429659287) (lf 878304194132918326) (lf 14429659287) (lf 14429659287)) (node (lf 12886425756) (lf 927843783054671924) (lf 12886425756) (lf 12886425756)) (node (lf 1892515) (lf 1004411580500721714) (lf 1892515) (lf 1892515)) (node (lf 3326217) (lf 972875385979420692) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597579) (lf 3162439) (lf 1062957271447273508) (lf 1597579)) (node (lf 1319067) (lf 9150287701274697891856) (lf 1319067) (lf 1319067)) (node (lf 50033081278475) (lf 1117002666804412488) (lf 50033081278475) (lf 50033081278475)) (node (lf 1974509) (lf 1062977068226936936) (lf 1974509) (lf 1974509))) (node (node (lf 1812045835) (lf 3375481) (lf 972892979642122282) (lf 1812045835)) (node (lf 102816082649227) (lf 963853888912785432) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438002440724053245970) (lf 1004411577950584844) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147479) (lf 8707745983091911983112) (lf 8121147479) (lf 8121147479))) (node (node (lf 1204243) (lf 819744752848519196) (lf 990910678431400004) (lf 1204243)) (node (lf 11363716797751741415444) (lf 9150485866255372320796) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 138003542139091) (lf 127558314950692) (lf 138003542139091) (lf 138003542139091)) (node (lf 1941725) (lf 7748515293456293724172) (lf 1941725) (lf 1941725))) (node (node (lf 10330428900450345582600) (lf 981891933633462330) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 2105537) (lf 1080973869248479284) (lf 2105537) (lf 2105537)) (node (lf 6778560549) (lf 122608834625592) (lf 6778560549) (lf 6778560549)) (node (lf 3424537) (lf 8117450179329202356244) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10000343173) (lf 3539279) (lf 134154915053604) (lf 10000343173)) (node (lf 2214830097) (lf 7084369458605781860368) (lf 2214830097) (lf 2214830097)) (node (lf 1663117) (lf 122606687084582) (lf 1663117) (lf 1663117)) (node (lf 16040714415) (lf 8707493781512778776584) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624500363) (lf 13086654499) (lf 9002893911361545863218) (lf 13624500363)) (node (lf 11142328850567594852366) (lf 8855301930079440338968) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327672045637) (lf 122605478903828) (lf 64327672045637) (lf 64327672045637)) (node (lf 70926621122665) (lf 9003056017858387312648) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1220629) (lf 95668450787374) (lf 1098997069622706246) (lf 1220629)) (node (lf 31339772813337) (lf 981880382318608430) (lf 31339772813337) (lf 31339772813337)) (node (lf 1567303803656110108) (lf 1004418176765280294) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 2023663) (lf 1062968268711362572) (lf 2023663) (lf 2023663))) (node (node (lf 6107144219) (lf 1116998271643877440) (lf 6107144219) (lf 6107144219)) (node (lf 15369576645) (lf 8855301946572114755638) (lf 15369576645) (lf 15369576645)) (node (lf 15638257831) (lf 118760410701892) (lf 15638257831) (lf 15638257831)) (node (lf 3178789) (lf 1044953870738718740) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208302727) (lf 3244381) (lf 972885282792177702) (lf 11208302727)) (node (lf 352291) (lf 7896107262643771342864) (lf 352291) (lf 352291)) (node (lf 1695823) (lf 1004396184519131144) (lf 1695823) (lf 1695823)) (node (lf 1974505) (lf 882780298319003656) (lf 1974505) (lf 1974505))) (node (node (lf 5301723147) (lf 864780748316999696) (lf 990899676335603768) (lf 5301723147)) (node (lf 12953444497) (lf 6862972507520915324956) (lf 12953444497) (lf 12953444497)) (node (lf 135804250415303) (lf 1004418175557320724) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153058410315284696) (lf 909804095509135372) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 702645114753925252) (lf 1116988376039227438) (lf 8707854110164899299410) (lf 702645114753925252)) (node (lf 11585104751532957909018) (lf 7896107279136445759534) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 876647) (lf 891817740988891178) (lf 876647) (lf 876647)) (node (lf 17249018097) (lf 1062930883167944724) (lf 17249018097) (lf 17249018097))) (node (node (lf 51129505521685) (lf 117653516222531) (lf 51129505521685) (lf 51129505521685)) (node (lf 8486430125394151096454) (lf 7896107285733515526202) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712016103) (lf 1062972120894373958) (lf 16712016103) (lf 16712016103)) (node (lf 3506479) (lf 93462246801444) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 111055640920100) (lf 77978150488493595035746308)) (node (lf 121506572181645) (lf 684626313834856464) (lf 121506572181645) (lf 121506572181645)) (node (lf 15638012101) (lf 981890277923520576) (lf 15638012101) (lf 15638012101)) (node (lf 16040943787) (lf 120960776134748) (lf 16040943787) (lf 16040943787))) (node (node (lf 10268778631) (lf 3342701) (lf 990885382684344362) (lf 10268778631)) (node (lf 127005875364007) (lf 7084333434206809341976) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646737) (lf 105012755988492) (lf 1646737) (lf 1646737)) (node (lf 66528306045013) (lf 9002812823478508863496) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 9731956877) (lf 878304192119652376) (lf 1062977062656868408) (lf 9731956877)) (node (lf 1089973376418857106) (lf 837755298235498524) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 136354006106264) (lf 122608700391460) (lf 136354006106264) (lf 136354006106264)) (node (lf 16846332125) (lf 8707664920497642422284) (lf 16846332125) (lf 16846332125))) (node (node (lf 14429642887) (lf 927848737836482614) (lf 14429642887) (lf 14429642887)) (node (lf 516151) (lf 1116994970222805044) (lf 516151) (lf 516151)) (node (lf 1990819) (lf 118760075051058) (lf 1990819) (lf 1990819)) (node (lf 3375377) (lf 882786895388934164) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1089541) (lf 3342663) (lf 1062958370958917668) (lf 1089541)) (node (lf 1826977) (lf 783705505637187600) (lf 1826977) (lf 1826977)) (node (lf 12175328513094792527882) (lf 963883575726997582) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584211047) (lf 1099008066416705644) (lf 7584211047) (lf 7584211047))) (node (node (lf 5033287691) (lf 3506553) (lf 8707854088174666743850) (lf 5033287691)) (node (lf 1053944579064422562) (lf 7084369463003828371480) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 133605361344659) (lf 1004418175020449804) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130791) (lf 9002902895471056437256) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570256915) (lf 864780749122306076) (lf 8560280149878373056580) (lf 5570256915)) (node (lf 93696104730989123407855638) (lf 981870486714220572) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 120410684874907) (lf 134155384815652) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007727) (lf 9002893890470824935436) (lf 1007727) (lf 1007727))) (node (node (lf 88520954912905) (lf 900825483422728227) (lf 88520954912905) (lf 88520954912905)) (node (lf 614467) (lf 117653516222516) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 120959097602104) (lf 16443613413) (lf 16443613413)) (node (lf 3375389) (lf 8117459186528457113620) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221666949) (lf 3293523) (lf 1062977062656868388) (lf 13221666949)) (node (lf 4362346521) (lf 9150404794865009737744) (lf 4362346521) (lf 4362346521)) (node (lf 14832722061) (lf 14967046207) (lf 14832722061) (lf 14832722061)) (node (lf 13577380161132323242088) (lf 666607515399782408) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9887580933094851559428) (lf 119859854393379) (lf 972892980178993202) (lf 9887580933094851559428)) (node (lf 16040452267) (lf 9150485864056349065240) (lf 16040452267) (lf 16040452267)) (node (lf 12544308438262509879364) (lf 1004396185324437524) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 13872528070710259515496) (lf 7231790286609372577804) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 46731190542357) (lf 837765199141748782) (lf 8707908146763358076998) (lf 46731190542357)) (node (lf 66524279136281) (lf 7379517380278345973806) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810589) (lf 1004423674323501094) (lf 1810589) (lf 1810589)) (node (lf 1958079) (lf 8707908114877520871436) (lf 1958079) (lf 1958079))) (node (node (lf 10537361555) (lf 109964249694280) (lf 10537361555) (lf 10537361555)) (node (lf 1630279) (lf 9150485880549023481910) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 1062957277017636932) (lf 16577781927) (lf 16577781927)) (node (lf 3309861) (lf 8707854076080038838292) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208417415) (lf 3440993) (lf 1044953871946678310) (lf 11208417415)) (node (lf 1466531) (lf 1080943082922999824) (lf 1466531) (lf 1466531)) (node (lf 1504262753983447054) (lf 882810539452432392) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 7852679219) (lf 118756382900232) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745222795) (lf 927848735286345744) (lf 118760543928376) (lf 11745222795)) (node (lf 131954281660560) (lf 783712102706954268) (lf 131954281660560) (lf 131954281660560)) (node (lf 118211661586583) (lf 1004423673115541524) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056315) (lf 1044912086343516172) (lf 2056315) (lf 2056315))) (node (node (lf 85772108734596) (lf 102265520603188) (lf 1062970472834891868) (lf 85772108734596)) (node (lf 16845856947) (lf 981880382318870574) (lf 16845856947) (lf 16845856947)) (node (lf 942187) (lf 990896932791222314) (lf 942187) (lf 942187)) (node (lf 3219847) (lf 8117315071340380995604) (lf 3219847) (lf 3219847))) (node (node (lf 85837127537679366701088780) (lf 119859854393428) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 57729259987013) (lf 981886979388637242) (lf 57729259987013) (lf 57729259987013)) (node (lf 16712016101) (lf 1004423676739420234) (lf 16712016101) (lf 16712016101)) (node (lf 3277107) (lf 945849385739436068) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 127550328602660) (lf 1335429)) (node (lf 270363) (lf 6420169578360718196752) (lf 270363) (lf 270363)) (node (lf 128106595131529) (lf 8855401031261475225664) (lf 128106595131529) (lf 128106595131529)) (node (lf 9224444023324234301610) (lf 129757339123820) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10268778629) (lf 3457393) (lf 7305793452179133595690) (lf 10268778629)) (node (lf 15637733513) (lf 8855220865286147522584) (lf 15637733513) (lf 15637733513)) (node (lf 50033618231379) (lf 1004396184787566604) (lf 50033618231379) (lf 50033618231379)) (node (lf 13724918087124272185396) (lf 118756383064072) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 9731940489) (lf 107212584943640) (lf 8560181070686570725444) (lf 9731940489)) (node (lf 64325255864371) (lf 7896071240443822080028) (lf 64325255864371) (lf 64325255864371)) (node (lf 67626206978123) (lf 122609103093796) (lf 67626206978123) (lf 67626206978123)) (node (lf 17248985325) (lf 909804095509299212) (lf 17248985325) (lf 17248985325))) (node (node (lf 13745439023113) (lf 1080971125167358006) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564855) (lf 963875879145439284) (lf 1564855) (lf 1564855)) (node (lf 7852597349) (lf 1044940128856637490) (lf 7852597349) (lf 7852597349)) (node (lf 3490065) (lf 118757188370452) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630585349) (lf 3244363) (lf 118761349333028) (lf 4630585349)) (node (lf 1826971) (lf 864770297587728400) (lf 1826971) (lf 1826971)) (node (lf 15772278987) (lf 981902372551442516) (lf 15772278987) (lf 15772278987)) (node (lf 7449731119) (lf 630578718380752904) (lf 7449731119) (lf 7449731119))) (node (node (lf 9597722763) (lf 3244411) (lf 9003074050948594499626) (lf 9597722763)) (node (lf 2885984269) (lf 8855256894083166552088) (lf 2885984269) (lf 2885984269)) (node (lf 1089990970752647314) (lf 1004423672578670604) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880247) (lf 9002956938666584981512) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013707411) (lf 89620667334684) (lf 9003074065242245660740) (lf 12013707411)) (node (lf 135801968418967) (lf 9150666010240467468316) (lf 135801968418967) (lf 135801968418967)) (node (lf 9224371956933029675162) (lf 105014500982822) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105591) (lf 972888579582279692) (lf 2105591) (lf 2105591))) (node (node (lf 720660063086346376) (lf 927848738507571264) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1663171) (lf 1080983764853276724) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 129757338239032) (lf 1892455) (lf 1892455)) (node (lf 3490077) (lf 972888580119150612) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1543577607) (lf 3408215) (lf 7231889380094826070054) (lf 1543577607)) (node (lf 532513) (lf 9150422809263519252496) (lf 532513) (lf 532513)) (node (lf 1613965) (lf 1004379691844468744) (lf 1613965) (lf 1613965)) (node (lf 1657395039200706664) (lf 972858892499451912) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 10537279629) (lf 878287698908119056) (lf 1098997068280528946) (lf 10537279629)) (node (lf 96218744414351) (lf 981868287690965016) (lf 96218744414351) (lf 96218744414351)) (node (lf 65426781003847) (lf 122605479067668) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775554777) (lf 8559955859918876213260) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 83417800140907063963435012) (lf 900827139535339566) (lf 1062968272872112202) (lf 83417800140907063963435012)) (node (lf 66524816023577) (lf 8855274920576303972398) (lf 66524816023577) (lf 66524816023577)) (node (lf 23623368796) (lf 1098983323579875366) (lf 23623368796) (lf 23623368796)) (node (lf 1056889) (lf 801722100888141844) (lf 1056889) (lf 1056889))) (node (node (lf 12550627475) (lf 1117002671837872200) (lf 12550627475) (lf 12550627475)) (node (lf 98531217785703672605851654) (lf 1116992771199762486) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642341) (lf 1004413780866187334) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309863) (lf 9003074038853966594068) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122313) (lf 3539297) (lf 801734195918815274) (lf 1122313)) (node (lf 1368103) (lf 702645108243398680) (lf 1368103) (lf 1368103)) (node (lf 16040714439) (lf 1004413776705437704) (lf 16040714439) (lf 16040714439)) (node (lf 16577896691) (lf 1098953083654012936) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892968591) (lf 981874338628845584) (lf 118760812396600) (lf 13892968591)) (node (lf 63225878470707) (lf 819740897712701468) (lf 63225878470707) (lf 63225878470707)) (node (lf 9076798002144061571222) (lf 1062972117538930708) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8255135803) (lf 8707610877302113878028) (lf 8255135803) (lf 8255135803))) (node (node (lf 5838675991) (lf 113262784528436) (lf 1099008065946943596) (lf 5838675991)) (node (lf 102816351084699) (lf 837769590141796404) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892581) (lf 1062954526829281322) (lf 1892581) (lf 1892581)) (node (lf 3318163) (lf 972870987932844052) (lf 3318163) (lf 3318163))) (node (node (lf 10478164982626875768844) (lf 981902379597906006) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1477237857281687620) (lf 7600959383852160712768) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 9150666052579048063176) (lf 1099000918181838922) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3359031) (lf 1098971775351734308) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 90117) (lf 3277113) (lf 118759201587236) (lf 90117)) (node (lf 14832345243) (lf 1117024659922944112) (lf 14832345243) (lf 14832345243)) (node (lf 14564270279) (lf 9150485886046581620800) (lf 14564270279) (lf 14564270279)) (node (lf 8255266891) (lf 1004423677276291154) (lf 8255266891) (lf 8255266891))) (node (node (lf 79791760533807327459983364) (lf 3342691) (lf 8707664936990316838954) (lf 79791760533807327459983364)) (node (lf 10847144912192639614982) (lf 702645110390882328) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8781650092016033906830) (lf 1044940126038065160) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880243) (lf 7231889363602151653384) (lf 16577880243) (lf 16577880243))) (node (node (lf 10035172900632860393480) (lf 1116999919636250640) (lf 1098993765584617528) (lf 10035172900632860393480)) (node (lf 102816619585683) (lf 981870486713958428) (lf 102816619585683) (lf 102816619585683)) (node (lf 136903762043033) (lf 105014769303588) (lf 136903762043033) (lf 136903762043033)) (node (lf 2056379) (lf 972870987395973132) (lf 2056379) (lf 2056379))) (node (node (lf 10268893331) (lf 119859854393396) (lf 10268893331) (lf 10268893331)) (node (lf 1581243) (lf 1116992771199516724) (lf 1581243) (lf 1581243)) (node (lf 1925351) (lf 122607492333618) (lf 1925351) (lf 1925351)) (node (lf 3211529) (lf 7231925398996240449556) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597575) (lf 3260741) (lf 118760409694244) (lf 1597575)) (node (lf 188431) (lf 7379400270195359711248) (lf 188431) (lf 188431)) (node (lf 8560262138234951729288) (lf 8043708267617806041160) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175177963) (lf 1062972122370768988) (lf 16175177963) (lf 16175177963))) (node (node (lf 13490135177) (lf 3309941) (lf 972886382572257322) (lf 13490135177)) (node (lf 32438747488267) (lf 900803493190074392) (lf 32438747488267) (lf 32438747488267)) (node (lf 50033618214931) (lf 882810539720867852) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712114405) (lf 7748515291257270468616) (lf 16712114405) (lf 16712114405))) (node (node (lf 10805715081) (lf 878297595318222876) (lf 8117513256112264724548) (lf 10805715081)) (node (lf 64325255864357) (lf 7896107269240841109532) (lf 64325255864357) (lf 64325255864357)) (node (lf 12765696388745191374874) (lf 120959097602084) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16443613405) (lf 1062926485121597452) (lf 16443613405) (lf 16443613405))) (node (node (lf 10330320810210796666888) (lf 102265520816186) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1441222253865320480) (lf 109956800512052) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7315693605) (lf 1099000916571226162) (lf 7315693605) (lf 7315693605)) (node (lf 3326229) (lf 7305793440084505690132) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630683653) (lf 3440975) (lf 120960775323684) (lf 4630683653)) (node (lf 1826959) (lf 981863889644191760) (lf 1826959) (lf 1826959)) (node (lf 1663173) (lf 9150566962934502342742) (lf 1663173) (lf 1663173)) (node (lf 16040943791) (lf 972854494452875272) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624270987) (lf 3506559) (lf 1062947375842525234) (lf 13624270987)) (node (lf 164933992267812) (lf 7600923333064909127704) (lf 164933992267812) (lf 164933992267812)) (node (lf 64327135158341) (lf 1098983321835044876) (lf 64327135158341) (lf 64327135158341)) (node (lf 2039929) (lf 8707854069482969071624) (lf 2039929) (lf 2039929))) (node (node (lf 14161240211) (lf 1080953531236483100) (lf 990910678565617734) (lf 14161240211)) (node (lf 1107989974220062870) (lf 927837185984856110) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6241869853) (lf 1004411579695415334) (lf 6241869853) (lf 6241869853)) (node (lf 2056431) (lf 9002956940865608237068) (lf 2056431) (lf 2056431))) (node (node (lf 972865490711117960) (lf 981891934036115520) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 11953940559313576148996) (lf 7600923349557583544374) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040927463) (lf 1004413780731969604) (lf 16040927463) (lf 16040927463)) (node (lf 3473695) (lf 8707809040083765051412) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4765048839) (lf 3359067) (lf 9002812839971183280166) (lf 4765048839)) (node (lf 864779649611399312) (lf 8043645186436697161744) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 14832672909) (lf 860278797419986952) (lf 14832672909) (lf 14832672909)) (node (lf 16175177961) (lf 765686706262540296) (lf 16175177961) (lf 16175177961))) (node (node (lf 1140973575) (lf 878301992559493136) (lf 891820483057057848) (lf 1140973575)) (node (lf 1581231) (lf 9150666008041444212760) (lf 1581231) (lf 1581231)) (node (lf 119311441748167) (lf 909832138022010900) (lf 119311441748167) (lf 119311441748167)) (node (lf 141303956185305) (lf 76969572335628) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 86321931657363) (lf 963877534318641198) (lf 1062968273408983122) (lf 86321931657363)) (node (lf 1531963) (lf 8855301942174068244526) (lf 1531963) (lf 1531963)) (node (lf 843877) (lf 122606955462698) (lf 843877) (lf 843877)) (node (lf 2105593) (lf 118757188206612) (lf 2105593) (lf 2105593))) (node (node (lf 8043618171440365453450) (lf 1080977171206242382) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 118211393151111) (lf 8855301948771138011194) (lf 118211393151111) (lf 118211393151111)) (node (lf 13282196226605860028488) (lf 1044943978019749958) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3359023) (lf 1062940778772611108) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 286727) (lf 3522875) (lf 1098976173398310948) (lf 286727)) (node (lf 10805813389) (lf 6715299469142098378768) (lf 10805813389) (lf 10805813389)) (node (lf 119310502125705) (lf 8855365002464456196160) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906726091) (lf 1098993770618060882) (lf 15906726091) (lf 15906726091))) (node (node (lf 9740205143287027277828) (lf 3178861) (lf 909820588183715882) (lf 9740205143287027277828)) (node (lf 12282290311) (lf 9150287705672744402968) (lf 12282290311) (lf 12282290311)) (node (lf 16174932169) (lf 1099000913752653832) (lf 16174932169) (lf 16174932169)) (node (lf 9224480056519836713138) (lf 8707628889501600137224) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1224996691971768328) (lf 107212584681496) (lf 134154915053624) (lf 1224996691971768328)) (node (lf 837769598262853778) (lf 819740899725983772) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 136354006220952) (lf 12818251812) (lf 136354006220952) (lf 136354006220952)) (node (lf 16846250171) (lf 801717703244398604) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282159251) (lf 864791194952532022) (lf 12282159251) (lf 12282159251)) (node (lf 1564735) (lf 102260219002932) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 909832140035276850) (lf 1990891) (lf 1990891)) (node (lf 3244301) (lf 8560090972305744085012) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335443) (lf 3211591) (lf 1098986069003108388) (lf 1335443)) (node (lf 1319063) (lf 783705503489703952) (lf 1319063) (lf 1319063)) (node (lf 58829174300683) (lf 8855401035659521736776) (lf 58829174300683) (lf 58829174300683)) (node (lf 1941733) (lf 1062977070374420584) (lf 1941733) (lf 1941733))) (node (node (lf 2885787659) (lf 3424633) (lf 8117513241818613563434) (lf 2885787659)) (node (lf 129205167055019) (lf 981868287690702872) (lf 129205167055019) (lf 129205167055019)) (node (lf 102158438020455122562727954) (lf 909832137485139980) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147447) (lf 9002893888271801679880) (lf 8121147447) (lf 8121147447))) (node (node (lf 3422724115) (lf 878301993364799516) (lf 1044953873959944260) (lf 3422724115)) (node (lf 1499191) (lf 927827290783072284) (lf 1499191) (lf 1499191)) (node (lf 121510733439131) (lf 129755190755364) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153058959936815324) (lf 972885281047347212) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 84122774184073) (lf 1080966176089964602) (lf 84122774184073) (lf 84122774184073)) (node (lf 1597507) (lf 113255335444532) (lf 1597507) (lf 1597507)) (node (lf 15906709733) (lf 122609640030264) (lf 15906709733) (lf 15906709733)) (node (lf 3473689) (lf 8560172037099036901396) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13221568645) (lf 3162451) (lf 1044956066809085988) (lf 13221568645)) (node (lf 4362346525) (lf 7379517363785671557136) (lf 4362346525) (lf 4362346525)) (node (lf 14832722117) (lf 122608834625599) (lf 14832722117) (lf 14832722117)) (node (lf 8855513644349823500462) (lf 9002641686692668473352) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7453250302387237781643) (lf 107214866432035) (lf 972886383109128242) (lf 7453250302387237781643)) (node (lf 11142328850567594819598) (lf 9150449835259330035736) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51132995510293) (lf 860278798225293332) (lf 51132995510293) (lf 51132995510293)) (node (lf 70926621122617) (lf 666609713080860684) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 46730922074131) (lf 107214061076526) (lf 8560280150977884684358) (lf 46730922074131)) (node (lf 66524279136309) (lf 1080959575597154350) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810651) (lf 118760074952742) (lf 1810651) (lf 1810651)) (node (lf 2023647) (lf 1098997065730392076) (lf 2023647) (lf 2023647))) (node (node (lf 6107127827) (lf 1116999922857476160) (lf 6107127827) (lf 6107127827)) (node (lf 13490495621) (lf 9150449851752004452406) (lf 13490495621) (lf 13490495621)) (node (lf 16040911047) (lf 122610043617348) (lf 16040911047) (lf 16040911047)) (node (lf 3195173) (lf 1062968269248233492) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355786375) (lf 3318163) (lf 972886382303821862) (lf 13355786375)) (node (lf 417827) (lf 8855337954478412857360) (lf 417827) (lf 417827)) (node (lf 61028197556295) (lf 860285394489851912) (lf 61028197556295) (lf 61028197556295)) (node (lf 2105585) (lf 891787497707962376) (lf 2105585) (lf 2105585))) (node (node (lf 5301723143) (lf 878307490117713936) (lf 1044942872669356088) (lf 5301723143)) (node (lf 1581201) (lf 7084333436405832597532) (lf 1581201) (lf 1581201)) (node (lf 119311441649815) (lf 118760074805268) (lf 119311441649815) (lf 119311441649815)) (node (lf 1121531563521933528) (lf 945832893064970252) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 85772108734610) (lf 1116999921649516590) (lf 9003002015344788996178) (lf 85772108734610)) (node (lf 11585104751532957843482) (lf 8855337970971087274030) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 942183) (lf 1004411579963850794) (lf 942183) (lf 942183)) (node (lf 17249018049) (lf 1098959680723779604) (lf 17249018049) (lf 17249018049))) (node (node (lf 51129505521677) (lf 117660831105108) (lf 51129505521677) (lf 51129505521677)) (node (lf 8486466154191170060422) (lf 8855337977568157040698) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257865) (lf 1099000917913403462) (lf 15638257865) (lf 15638257865)) (node (lf 3522863) (lf 882798990016725028) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 115454224302116) (lf 1106053)) (node (lf 14832345237) (lf 8043465042451602014224) (lf 14832345237) (lf 14832345237)) (node (lf 13490495625) (lf 1080969471202066496) (lf 13490495625) (lf 13490495625)) (node (lf 16846250187) (lf 122610312216668) (lf 16846250187) (lf 16846250187))) (node (node (lf 110511187370119) (lf 3285391) (lf 1044928579018096682) (lf 110511187370119)) (node (lf 8486322024707295297670) (lf 7379481339386699038744) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1974417) (lf 122604942032908) (lf 1974417) (lf 1974417)) (node (lf 66528305913909) (lf 882780298319167496) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9731956873) (lf 864780748853870616) (lf 1099008059235991608) (lf 9731956873)) (node (lf 8929061901273685835922) (lf 7379562406379015110684) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1794139) (lf 108864469516324) (lf 1794139) (lf 1794139)) (node (lf 2056437) (lf 9002812825677532119052) (lf 2056437) (lf 2056437))) (node (node (lf 14429905047) (lf 107214598209590) (lf 14429905047) (lf 14429905047)) (node (lf 516143) (lf 900825483422728244) (lf 516143) (lf 516143)) (node (lf 8929278100447367282850) (lf 122610043469874) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408145) (lf 891794094777892884) (lf 3408145) (lf 3408145)))) (node (node (node (lf 872488965) (lf 3424585) (lf 1098987168514752548) (lf 872488965)) (node (lf 1269911) (lf 9150368766067990708240) (lf 1269911) (lf 1269911)) (node (lf 12175328519691862294538) (lf 981897974504915022) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584211023) (lf 5460866824533992112136) (lf 7584211023) (lf 7584211023))) (node (node (lf 2885902347) (lf 3539321) (lf 9003001993354556440618) (lf 2885902347)) (node (lf 1053937981793255562) (lf 7379517368183718068248) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1089990970954113218) (lf 118760074739724) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130775) (lf 972888579313844232) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570453523) (lf 878307490923020316) (lf 9003002007648207601732) (lf 5570453523)) (node (lf 93696104730989123407757334) (lf 1080949679992766492) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407855771) (lf 1004396186532397094) (lf 138003407855771) (lf 138003407855771)) (node (lf 974959) (lf 972886380558991372) (lf 974959) (lf 974959))) (node (node (lf 119307817394325) (lf 900825483422752832) (lf 119307817394325) (lf 119307817394325)) (node (lf 680003) (lf 119852807913524) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 122610311200824) (lf 15906676933) (lf 15906676933)) (node (lf 3391773) (lf 8560181044298291658772) (lf 3391773) (lf 3391773)))) (node (node (node (lf 882786900221427845) (lf 3342675) (lf 1099005860212703268) (lf 882786900221427845)) (node (lf 270361) (lf 7379535378184181071888) (lf 270361) (lf 270361)) (node (lf 15906463885) (lf 122610311200831) (lf 15906463885) (lf 15906463885)) (node (lf 1657386792662171752) (lf 7231790284410349322248) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 86321394720907) (lf 734170311808974864) (lf 9002956961756329164850) (lf 86321394720907)) (node (lf 11745419407) (lf 927825091759816728) (lf 11745419407) (lf 11745419407)) (node (lf 12544200348022960848916) (lf 860285395295158292) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 13872528070710259515448) (lf 7748299120674179547148) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 46732801155093) (lf 878304193596047406) (lf 9003056051943247773766) (lf 46732801155093)) (node (lf 35737953542169) (lf 819750795330633774) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827035) (lf 1044940128051331110) (lf 1827035) (lf 1827035)) (node (lf 1827007) (lf 9003056020057410568204) (lf 1827007) (lf 1827007))) (node (node (lf 10537361547) (lf 963880284506996808) (lf 10537361547) (lf 10537361547)) (node (lf 47834058006599) (lf 9150512902146787754038) (lf 47834058006599) (lf 47834058006599)) (node (lf 15503777959) (lf 1062972120760156228) (lf 15503777959) (lf 15503777959)) (node (lf 3326245) (lf 9003001981259928535060) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355901063) (lf 3473761) (lf 1062968270456193062) (lf 13355901063)) (node (lf 3557072901) (lf 1116971880478834704) (lf 3557072901) (lf 3557072901)) (node (lf 13893198023) (lf 1004410478170505224) (lf 13893198023) (lf 13893198023)) (node (lf 7986896947) (lf 990866690986508296) (lf 7986896947) (lf 7986896947))) (node (node (lf 13892706443) (lf 89619862028304) (lf 1044943972181000248) (lf 13892706443)) (node (lf 1466419) (lf 7895990175650529263644) (lf 1466419) (lf 1466419)) (node (lf 135804116066455) (lf 1044940126843371540) (lf 135804116066455) (lf 135804116066455)) (node (lf 8255332443) (lf 1062926485121433612) (lf 8255332443) (lf 8255332443))) (node (node (lf 1237015) (lf 107214866432052) (lf 1098999269853921372) (lf 1237015)) (node (lf 12550758555) (lf 1080959575597416494) (lf 12550758555) (lf 12550758555)) (node (lf 876579) (lf 1004423674591936554) (lf 876579) (lf 876579)) (node (lf 3227907) (lf 9002758786880050085908) (lf 3227907) (lf 3227907))) (node (node (lf 10478164982626875818004) (lf 131952334995540) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 40136939708425) (lf 1080966172667183162) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241481) (lf 1044957722653294666) (lf 15638241481) (lf 15638241481)) (node (lf 3309875) (lf 118758664650788) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 129749620293668) (lf 1597573)) (node (lf 270359) (lf 702640710196887568) (lf 270359) (lf 270359)) (node (lf 15638143177) (lf 9150548936441364922432) (lf 15638143177) (lf 15638143177)) (node (lf 1941613) (lf 134154915668084) (lf 1941613) (lf 1941613))) (node (node (lf 110511187370117) (lf 3482023) (lf 972885283060613162) (lf 110511187370117)) (node (lf 1908873) (lf 9150368770466037219352) (lf 1908873) (lf 1908873)) (node (lf 63227757764691) (lf 860285394758287372) (lf 63227757764691) (lf 63227757764691)) (node (lf 112434528969722038816768052) (lf 990866690986672136) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 9731940489) (lf 963859940656201752) (lf 8707755023276515573828) (lf 9731940489)) (node (lf 29140480991253) (lf 8043645193033766928412) (lf 29140480991253) (lf 29140480991253)) (node (lf 51133398212635) (lf 115461539381284) (lf 51133398212635) (lf 51133398212635)) (node (lf 17248985309) (lf 945832893065134092) (lf 17248985309) (lf 17248985309))) (node (node (lf 31337759301653) (lf 864793393975787578) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564847) (lf 981890277923356724) (lf 1564847) (lf 1564847)) (node (lf 7047258181) (lf 1044957721042681906) (lf 7047258181) (lf 7047258181)) (node (lf 3522833) (lf 990873288056438804) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1409392645) (lf 3260747) (lf 990907372917112868) (lf 1409392645)) (node (lf 1237135) (lf 900799095143563280) (lf 1237135) (lf 1237135)) (node (lf 13893197963) (lf 1080981565829988436) (lf 13893197963) (lf 13893197963)) (node (lf 16175194347) (lf 7231754255613330292744) (lf 16175194347) (lf 16175194347))) (node (node (lf 10403029131) (lf 3416479) (lf 882803388063350834) (lf 10403029131)) (node (lf 7315218469) (lf 9150404799263056248856) (lf 7315218469) (lf 7315218469)) (node (lf 8929206034056095482002) (lf 1044940126306500620) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781975) (lf 990910674404868104) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161191059) (lf 107212853379100) (lf 972888583474593862) (lf 14161191059)) (node (lf 135801968320663) (lf 819750793317351470) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956933029609626) (lf 122606687027238) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105583) (lf 8560199054298754662412) (lf 2105583) (lf 2105583))) (node (node (lf 7969714099905612644488) (lf 105564055699520) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1728707) (lf 1117012562409111604) (lf 1728707) (lf 1728707)) (node (lf 7986815079) (lf 134153237332024) (lf 7986815079) (lf 7986815079)) (node (lf 3522845) (lf 9002920916466635718676) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617319431) (lf 3424599) (lf 7305676356389798494246) (lf 2617319431)) (node (lf 10805813401) (lf 7379562399781945344016) (lf 10805813401) (lf 10805813401)) (node (lf 1941725) (lf 860268901815189512) (lf 1941725) (lf 1941725)) (node (lf 132507192107241) (lf 8117233999950018412552) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10537246853) (lf 878297594512916496) (lf 9003001997752602951730) (lf 10537246853)) (node (lf 131403384971431) (lf 1080947480969510936) (lf 131403384971431) (lf 131403384971431)) (node (lf 47834326425623) (lf 882810540257738772) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775456473) (lf 8707529812508821061644) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 83418980732527781374738436) (lf 927848737299611694) (lf 8707908148962381332554) (lf 83418980732527781374738436)) (node (lf 11511056563710617616408) (lf 7379562416274619760686) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 23623073824) (lf 1099000915765919782) (lf 23623073824) (lf 23623073824)) (node (lf 8658034753) (lf 81367618846740) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698111123) (lf 113255335444515) (lf 14698111123) (lf 14698111123)) (node (lf 98531217821732469624815622) (lf 9150666024534118629430) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642313) (lf 1004418178912763974) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326247) (lf 765703198936973348) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13745036271623) (lf 3162467) (lf 7231925411090868355114) (lf 13745036271623)) (node (lf 30239724199943) (lf 6715317487938654404632) (lf 30239724199943) (lf 30239724199943)) (node (lf 13893165199) (lf 1004418174752014344) (lf 13893165199) (lf 13893165199)) (node (lf 16846332147) (lf 6272640657369000624136) (lf 16846332147) (lf 16846332147))) (node (node (lf 7600842263877932630150) (lf 981891930814890000) (lf 1062960569982206008) (lf 7600842263877932630150)) (node (lf 92484965266054652776169490) (lf 864776894657495068) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 9076798002144061472918) (lf 1098983322371915796) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13946292525157864652858) (lf 6567806579146423091212) (lf 13946292525157864652858) (lf 13946292525157864652858))) (node (node (lf 3691175955) (lf 13086916660) (lf 8707908158857985982556) (lf 3691175955)) (node (lf 138001260109979) (lf 864791188308672564) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925349) (lf 1062972119015325738) (lf 1925349) (lf 1925349)) (node (lf 3326211) (lf 8117333085738890510356) (lf 3326211) (lf 3326211))) (node (node (lf 86322065875085) (lf 1080981571400237142) (lf 86322065875085) (lf 86322065875085)) (node (lf 13490512069) (lf 900825484228100160) (lf 13490512069) (lf 13490512069)) (node (lf 1925227) (lf 118761349333055) (lf 1925227) (lf 1925227)) (node (lf 3424567) (lf 97860293378084) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155653) (lf 3359035) (lf 990889780730806308) (lf 155653)) (node (lf 88521223348365) (lf 1117024662070427760) (lf 88521223348365) (lf 88521223348365)) (node (lf 15638012103) (lf 927847081992372288) (lf 15638012103) (lf 15638012103)) (node (lf 7181262891) (lf 1044957723190165586) (lf 7181262891) (lf 7181262891))) (node (node (lf 9740205138888510980100) (lf 3178857) (lf 9002812842170206535722) (lf 9740205138888510980100)) (node (lf 12282355879) (lf 7895909108658213191704) (lf 12282355879) (lf 12282355879)) (node (lf 1695945) (lf 1044957718224109576) (lf 1695945) (lf 1695945)) (node (lf 16846315731) (lf 7305676339897124077576) (lf 16846315731) (lf 16846315731))) (node (node (lf 1224988445433233416) (lf 878287699444989976) (lf 120960775323704) (lf 1224988445433233416)) (node (lf 133603213631667) (lf 1080949679992504348) (lf 133603213631667) (lf 133603213631667)) (node (lf 136903761928345) (lf 122606955348004) (lf 136903761928345) (lf 136903761928345)) (node (lf 16846315739) (lf 8117333081340843999244) (lf 16846315739) (lf 16846315739))) (node (node (lf 10268893319) (lf 131954482479156) (lf 10268893319) (lf 10268893319)) (node (lf 1532061) (lf 864793387331960884) (lf 1532061) (lf 1532061)) (node (lf 1990887) (lf 882810542271004722) (lf 1990887) (lf 1990887)) (node (lf 3227913) (lf 7305712375291212873748) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1204363) (lf 3293509) (lf 990899676335603748) (lf 1204363)) (node (lf 516119) (lf 702640712344371216) (lf 516119) (lf 516119)) (node (lf 1663051) (lf 981894675970031688) (lf 1663051) (lf 1663051)) (node (lf 1941739) (lf 1098999268176199772) (lf 1941739) (lf 1941739))) (node (node (lf 7379382255801213173892) (lf 3342709) (lf 8560181056392919564330) (lf 7379382255801213173892)) (node (lf 58827831894059) (lf 927825091356950552) (lf 58827831894059) (lf 58827831894059)) (node (lf 102158438020456222141603906) (lf 1004410478438940684) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 136355885498596) (lf 972885280778911752) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1187977) (lf 89620667072540) (lf 8560235113882099269700) (lf 1187977)) (node (lf 64325255864341) (lf 8043681221830785957916) (lf 64325255864341) (lf 64325255864341)) (node (lf 12765696388745191309338) (lf 122610311200804) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2007277) (lf 1098955282677432332) (lf 2007277) (lf 2007277))) (node (node (lf 10330428900450345598996) (lf 107214866645050) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11806492703664705568800) (lf 963880277192015924) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852564549) (lf 107764957872184) (lf 7852564549) (lf 7852564549)) (node (lf 3375385) (lf 7748515297854340235284) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630814725) (lf 3457359) (lf 127557845188644) (lf 4630814725)) (node (lf 8191210140627507527822) (lf 1080943082922737680) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1810635) (lf 122604673818632) (lf 1810635) (lf 1810635)) (node (lf 16040911055) (lf 8117197971152999383048) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476885643) (lf 3539327) (lf 1098976173398360114) (lf 11476885643)) (node (lf 1433647) (lf 864774696976515096) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 1099000914021089292) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528440393833) (lf 9003001974662858768392) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14161436819) (lf 1080971123422527516) (lf 1044953874094161990) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 95663149187118) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398294557) (lf 1004413778718703654) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056415) (lf 990910674673303564) (lf 2056415) (lf 2056415))) (node (node (lf 1269787) (lf 1080969474624847936) (lf 1269787) (lf 1269787)) (node (lf 97926681115941660810297348) (lf 864791189650931766) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577798375) (lf 945863686705791044) (lf 16577798375) (lf 16577798375)) (node (lf 3490079) (lf 9002956945263654748180) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9597689991) (lf 3391835) (lf 118758396330022) (lf 9597689991)) (node (lf 303139) (lf 9150449830861283524624) (lf 303139) (lf 303139)) (node (lf 15906414733) (lf 1004393985495842824) (lf 15906414733) (lf 15906414733)) (node (lf 1974509) (lf 801715503818375176) (lf 1974509) (lf 1974509))) (node (node (lf 3154255887) (lf 837759150552727568) (lf 945863679390810168) (lf 3154255887)) (node (lf 1433745) (lf 783712100559470620) (lf 1433745) (lf 1433745)) (node (lf 135804250415315) (lf 1004413777510744084) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445854497302812360920) (lf 882782497342259212) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 86321931657349) (lf 981891932828155950) (lf 1098997070428012626) (lf 86321931657349)) (node (lf 32439015923739) (lf 9150449847353957941294) (lf 32439015923739) (lf 32439015923739)) (node (lf 942181) (lf 882810541734133802) (lf 942181) (lf 942181)) (node (lf 2105585) (lf 990873288056274964) (lf 2105585) (lf 2105585))) (node (node (lf 1286173) (lf 1080977173353726030) (lf 1286173) (lf 1286173)) (node (lf 8486466157489772093634) (lf 9150449853951027707962) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136905372803303) (lf 1044957722384859206) (lf 136905372803303) (lf 136905372803303)) (node (lf 3408175) (lf 1098969576328445988) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 155659) (lf 3350935) (lf 107756703383588) (lf 155659)) (node (lf 14832378013) (lf 6862873421732043227152) (lf 14832378013) (lf 14832378013)) (node (lf 128106595147913) (lf 9150512907644345892928) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726059) (lf 1099000918718709842) (lf 15906726059) (lf 15906726059))) (node (node (lf 84122371432583) (lf 3244397) (lf 945849385739550762) (lf 84122371432583)) (node (lf 15503646887) (lf 783709901536215064) (lf 15503646887) (lf 15503646887)) (node (lf 13893181585) (lf 860268902083624972) (lf 13893181585) (lf 13893181585)) (node (lf 2007157) (lf 801715504221143048) (lf 2007157) (lf 2007157))) (node (node (lf 79724190736521) (lf 878301993096364056) (lf 1062970465587003448) (lf 79724190736521)) (node (lf 1089973376620322978) (lf 8855256896282189807644) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1117012018962432152) (lf 14965735460) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16846119099) (lf 972875385442549772) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429642899) (lf 878307492667850806) (lf 14429642899) (lf 14429642899)) (node (lf 532543) (lf 981886979388424244) (lf 532543) (lf 532543)) (node (lf 1925315) (lf 1004413779524010034) (lf 1925315) (lf 1925315)) (node (lf 3293453) (lf 8707664924895688933396) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597587) (lf 3227975) (lf 118760543928356) (lf 1597587)) (node (lf 1319055) (lf 6862972500923845558288) (lf 1319055) (lf 1319055)) (node (lf 12175328519692063694914) (lf 9150566955237920948296) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1957999) (lf 1099005867393450088) (lf 1957999) (lf 1957999))) (node (node (lf 5033271307) (lf 3449251) (lf 990910676686569514) (lf 5033271307)) (node (lf 129204361715851) (lf 1080947480969248792) (lf 129204361715851) (lf 129204361715851)) (node (lf 120410953375891) (lf 1004413776973873164) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986667575) (lf 972886380290555912) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570207763) (lf 837759151358033948) (lf 1062968272469459012) (lf 5570207763)) (node (lf 31339772796967) (lf 7896134290838605381660) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139035) (lf 129757338239012) (lf 138003542139035) (lf 138003542139035)) (node (lf 1056891) (lf 8560172032700990390284) (lf 1056891) (lf 1056891))) (node (node (lf 119307280507029) (lf 1080971125435793466) (lf 119307280507029) (lf 119307280507029)) (node (lf 565315) (lf 981897974504865844) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 14497079352) (lf 16443580645) (lf 16443580645)) (node (lf 3490073) (lf 9002893894868871446548) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10000375941) (lf 3227987) (lf 1062970465587003428) (lf 10000375941)) (node (lf 270365) (lf 819734302656217104) (lf 270365) (lf 270365)) (node (lf 15906463941) (lf 122609103093823) (lf 15906463941) (lf 15906463941)) (node (lf 1974385) (lf 666607514057605128) (lf 1974385) (lf 1974385))) (node (node (lf 1155085) (lf 107215269134371) (lf 9002902918560800620594) (lf 1155085)) (node (lf 11745452199) (lf 900803493995544600) (lf 11745452199) (lf 11745452199)) (node (lf 64327672045589) (lf 1004393986301149204) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528306077753) (lf 6272559594774731063308) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 29139004465171) (lf 819750800632234030) (lf 8707854103567829532742) (lf 29139004465171)) (node (lf 35737953558553) (lf 1116988373152989230) (lf 35737953558553) (lf 35737953558553)) (node (lf 14832853149) (lf 122610043371558) (lf 14832853149) (lf 14832853149)) (node (lf 2023615) (lf 8707854071681992327180) (lf 2023615) (lf 2023615))) (node (node (lf 6107127819) (lf 927851487487967304) (lf 6107127819) (lf 6107127819)) (node (lf 15369543813) (lf 900819986669961270) (lf 15369543813) (lf 15369543813)) (node (lf 16040911015) (lf 1004423676336767044) (lf 16040911015) (lf 16040911015)) (node (lf 3227941) (lf 1098997066267262996) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208351879) (lf 3375457) (lf 972892979373686822) (lf 11208351879)) (node (lf 1368227) (lf 9150485859658302554128) (lf 1368227) (lf 1368227)) (node (lf 43435743043599) (lf 105012487716872) (lf 43435743043599) (lf 43435743043599)) (node (lf 1990771) (lf 909801896485879816) (lf 1990771) (lf 1990771))) (node (node (lf 5301985295) (lf 900827137522073616) (lf 1062957271447273528) (lf 5301985295)) (node (lf 1974465) (lf 7379481341585722294300) (lf 1974465) (lf 1974465)) (node (lf 135804250415255) (lf 122610043224084) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153058410315186392) (lf 118756651335692) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 83572884127876) (lf 100066497314868) (lf 9003074072938827055186) (lf 83572884127876)) (node (lf 12550824107) (lf 9150485876150976970798) (lf 12550824107) (lf 12550824107)) (node (lf 843843) (lf 1004413778987139114) (lf 843843) (lf 843843)) (node (lf 3162371) (lf 747678905762365460) (lf 3162371) (lf 3162371))) (node (node (lf 51129237020685) (lf 119852807913507) (lf 51129237020685) (lf 51129237020685)) (node (lf 8486466157489704943750) (lf 9150485882748046737466) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803301) (lf 1004418179181199434) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162419) (lf 891806189405683748) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1138821) (lf 3473729) (lf 14495973412) (lf 1138821)) (node (lf 14832345229) (lf 8855121781696298680336) (lf 14832345229) (lf 14832345229)) (node (lf 128107668906181) (lf 1116998268757901376) (lf 128107668906181) (lf 128107668906181)) (node (lf 16846250155) (lf 127558315868264) (lf 16846250155) (lf 16846250155))) (node (node (lf 13490004103) (lf 3375473) (lf 1062942977796014122) (lf 13490004103)) (node (lf 1368201) (lf 7600842268271616311320) (lf 1368201) (lf 1368201)) (node (lf 131955221397648) (lf 1004393985764278284) (lf 131955221397648) (lf 131955221397648)) (node (lf 13724918087124272316500) (lf 891787497708126216) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1187983) (lf 878307490654584856) (lf 972886384317087812) (lf 1187983)) (node (lf 31339638579237) (lf 7600923335263932383260) (lf 31339638579237) (lf 31339638579237)) (node (lf 51133398278219) (lf 122608834625572) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056429) (lf 882782497342423052) (lf 2056429) (lf 2056429))) (node (node (lf 7896026202252887867526) (lf 981891933365026870) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1581247) (lf 927847081589604404) (lf 1581247) (lf 1581247)) (node (lf 1876069) (lf 990896933328093234) (lf 1876069) (lf 1876069)) (node (lf 3440913) (lf 909808493555810324) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1409359877) (lf 3162443) (lf 118760812396580) (lf 1409359877)) (node (lf 1269903) (lf 819734300642934800) (lf 1269903) (lf 1269903)) (node (lf 99740291233317385788735498) (lf 1080977167783460942) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584210991) (lf 630578717038575624) (lf 7584210991) (lf 7584210991))) (node (node (lf 5033385995) (lf 3187075) (lf 8707908131370195288106) (lf 5033385995)) (node (lf 1053944578863022218) (lf 7600878297068635340824) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 981902380672499858) (lf 122610043158540) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130743) (lf 972892977360420872) (lf 16712130743) (lf 16712130743))) (node (node (lf 10134659219) (lf 927831143905607708) (lf 8707908145663846449220) (lf 10134659219)) (node (lf 100617327796375) (lf 1116978477548601372) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675210) (lf 860285396503117862) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14093889000144529899582) (lf 8560181039900245147660) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 119307280490633) (lf 900827140743299136) (lf 119307280490633) (lf 119307280490633)) (node (lf 1614019) (lf 131948912214068) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 127558314950712) (lf 16443547845) (lf 16443547845)) (node (lf 3440925) (lf 8707754996888236507156) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1105927) (lf 3424597) (lf 1099008059235991588) (lf 1105927)) (node (lf 4362346513) (lf 837748701165731856) (lf 4362346513) (lf 4362346513)) (node (lf 1810629) (lf 127558314950719) (lf 1810629) (lf 1810629)) (node (lf 1657395039200723052) (lf 7305577260705321746440) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 10537246859) (lf 878285499884830736) (lf 1044953872751984690) (lf 10537246859)) (node (lf 16040452263) (lf 8043708241229526974488) (lf 16040452263) (lf 16040452263)) (node (lf 12544308438262509879316) (lf 1004400583371014164) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13872528070710259417144) (lf 972858892767887372) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 29139004465157) (lf 864786796906020910) (lf 9003074066341757288518) (lf 29139004465157)) (node (lf 66524816023605) (lf 9150404811357684154414) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827031) (lf 1044957720237375526) (lf 1827031) (lf 1827031)) (node (lf 9445859000902036996286) (lf 9003074034455920082956) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12550643867) (lf 981894683016511560) (lf 12550643867) (lf 12550643867)) (node (lf 56630687948871) (lf 981884780365381686) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870068535266164902) (lf 1098986074036666436) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162407) (lf 8707908119275567382548) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13356032135) (lf 3490145) (lf 1098997067475222566) (lf 13356032135)) (node (lf 6778429477) (lf 9150666003643397701648) (lf 6778429477) (lf 6778429477)) (node (lf 16040714443) (lf 891817738707189768) (lf 16040714443) (lf 16040714443)) (node (lf 8255332435) (lf 1044909887320260616) (lf 8255332435) (lf 8255332435))) (node (node (lf 11745222791) (lf 107212048072720) (lf 1062958370958917688) (lf 11745222791)) (node (lf 32439284441139) (lf 8855220867485170778140) (lf 32439284441139) (lf 32439284441139)) (node (lf 9076798002144061571270) (lf 1044957719029415956) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8255332411) (lf 1098955282677268492) (lf 8255332411) (lf 8255332411))) (node (node (lf 1677910035) (lf 105564055535668) (lf 1062977069904658536) (lf 1677910035)) (node (lf 16845856939) (lf 1116988373153251374) (lf 16845856939) (lf 16845856939)) (node (lf 942147) (lf 1044940128319766570) (lf 942147) (lf 942147)) (node (lf 3260675) (lf 6567806583544469602324) (lf 3260675) (lf 3260675))) (node (node (lf 10478164982626875817996) (lf 131954482479188) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 57729259986953) (lf 9150566947541339553850) (lf 57729259986953) (lf 57729259986953)) (node (lf 16712081641) (lf 1062960575552520266) (lf 16712081641) (lf 16712081641)) (node (lf 3326259) (lf 990885382684229668) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 134148203675684) (lf 1138823)) (node (lf 270351) (lf 6715317483540607893520) (lf 270351) (lf 270351)) (node (lf 14564270217) (lf 8855419045659984740416) (lf 14564270217) (lf 14564270217)) (node (lf 7584194667) (lf 134155385634932) (lf 7584194667) (lf 7584194667))) (node (node (lf 13490004101) (lf 3506545) (lf 8560172049193664806954) (lf 13490004101)) (node (lf 15570616456) (lf 819738698689445912) (lf 15570616456) (lf 15570616456)) (node (lf 47834460741651) (lf 1004400582834143244) (lf 47834460741651) (lf 47834460741651)) (node (lf 13724904574675183108148) (lf 1044909887320424456) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10805715085) (lf 963877532842246168) (lf 9002902928456405270596) (lf 10805715085)) (node (lf 64324987412517) (lf 8855301932278463594524) (lf 64324987412517) (lf 64324987412517)) (node (lf 67626072694859) (lf 122609640030244) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105589) (lf 118756651499532) (lf 2105589) (lf 2105589))) (node (node (lf 31337759301641) (lf 878307492936286266) (lf 31337759301641) (lf 31337759301641)) (node (lf 1581121) (lf 1080969471201902644) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 1062954527366152242) (lf 7047258149) (lf 7047258149)) (node (lf 3178773) (lf 1044916484390191124) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483134469) (lf 3293515) (lf 1044950569250865188) (lf 2483134469)) (node (lf 1564823) (lf 927820693310439440) (lf 1564823) (lf 1564823)) (node (lf 15772377291) (lf 1080983764853276756) (lf 15772377291) (lf 15772377291)) (node (lf 16175194343) (lf 7305541231908302716936) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476770955) (lf 3359103) (lf 118759201636402) (lf 11476770955)) (node (lf 7315218445) (lf 837753099212242968) (lf 7315218445) (lf 7315218445)) (node (lf 51132995625029) (lf 1044957718492545036) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577781943) (lf 1044953869933412360) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013723795) (lf 963877533110681628) (lf 972892981521170502) (lf 12013723795)) (node (lf 855784546461073558) (lf 837765192095268910) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9224371956382669815962) (lf 882810541465698342) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105567) (lf 972892977628856332) (lf 2105567) (lf 2105567))) (node (node (lf 972865490711134356) (lf 107215269298240) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1613893) (lf 1117024657037197364) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 134155384815672) (lf 7047274567) (lf 7047274567)) (node (lf 3359007) (lf 972892978165727252) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764803079) (lf 3473751) (lf 972870989140803622) (lf 4764803079)) (node (lf 10805813393) (lf 7600923328666862616592) (lf 10805813393) (lf 10805813393)) (node (lf 1810573) (lf 1004384089891045384) (lf 1810573) (lf 1810573)) (node (lf 16175194345) (lf 8559955857719852957704) (lf 16175194345) (lf 16175194345))) (node (node (lf 702640716170477700) (lf 89619861766160) (lf 8707908135768241799218) (lf 702640716170477700)) (node (lf 131403384971407) (lf 1116976278525345816) (lf 131403384971407) (lf 131403384971407)) (node (lf 1540295949585891398) (lf 1004410478975811604) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 141303956283625) (lf 9002677717688710758412) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 83418980840614172431630340) (lf 95663149137955) (lf 9003074068540780544074) (lf 83418980840614172431630340)) (node (lf 11511308769138242404404) (lf 7600923345159537033262) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 193522637176864) (lf 860285396771553322) (lf 193522637176864) (lf 193522637176864)) (node (lf 1056881) (lf 882786895388770324) (lf 1056881) (lf 1056881))) (node (node (lf 12550627467) (lf 113262784577614) (lf 12550627467) (lf 12550627467)) (node (lf 118211393167559) (lf 7379562422871689527354) (lf 118211393167559) (lf 118211393167559)) (node (lf 13282196226605860044900) (lf 122610043633734) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162411) (lf 801731996492808228) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13745036271621) (lf 3228003) (lf 7305712387385840779306) (lf 13745036271621)) (node (lf 56628540203047) (lf 7084252369413516525592) (lf 56628540203047) (lf 56628540203047)) (node (lf 16040714383) (lf 122610043125768) (lf 16040714383) (lf 16040714383)) (node (lf 16443662547) (lf 972868788104249352) (lf 16443662547) (lf 16443662547))) (node (node (lf 1187857) (lf 1080953530431176720) (lf 118761349333048) (lf 1187857)) (node (lf 92487031301390908245950482) (lf 900805692213329948) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9076798001593970114710) (lf 1099000914557960212) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056435) (lf 765688906225369100) (lf 2056435) (lf 2056435))) (node (node (lf 5838659603) (lf 117660831105076) (lf 9003056064037875679324) (lf 5838659603)) (node (lf 138001260044443) (lf 900819985864507444) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990885) (lf 1098983323848310826) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 8707628896098669903892) (lf 3350935) (lf 3350935))) (node (node (lf 10537361557) (lf 1080983770423492698) (lf 10537361557) (lf 10537361557)) (node (lf 119310502125765) (lf 7896107289032050409536) (lf 119310502125765) (lf 119310502125765)) (node (lf 7315742795) (lf 118761350226002) (lf 7315742795) (lf 7315742795)) (node (lf 3473719) (lf 882803388063301668) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 548869) (lf 3391803) (lf 1044932977064558628) (lf 548869)) (node (lf 10805813397) (lf 5756068777307456864272) (lf 10805813397) (lf 10805813397)) (node (lf 13490512009) (lf 7896134310629814681664) (lf 13490512009) (lf 13490512009)) (node (lf 16040960235) (lf 1062964973599031378) (lf 16040960235) (lf 16040960235))) (node (node (lf 9740205143286557491204) (lf 3211625) (lf 882798990016839722) (lf 9740205143286557491204)) (node (lf 11745419399) (lf 8043483061248158040088) (lf 11745419399) (lf 11745419399)) (node (lf 1974479) (lf 1062954524547579912) (lf 1974479) (lf 1974479)) (node (lf 16846315699) (lf 972870987127537672) (lf 16846315699) (lf 16846315699))) (node (node (lf 1224996691971784716) (lf 783715955561054232) (lf 127557845188664) (lf 1224996691971784716)) (node (lf 133602945163411) (lf 1116978477548339228) (lf 133602945163411) (lf 133602945163411)) (node (lf 136354006221000) (lf 105015306240036) (lf 136354006221000) (lf 136354006221000)) (node (lf 16846315707) (lf 8560054939110678544396) (lf 16846315707) (lf 16846315707))) (node (node (lf 12282175639) (lf 837769597188259894) (lf 12282175639) (lf 12282175639)) (node (lf 1581213) (lf 900822184887795764) (lf 1581213) (lf 1581213)) (node (lf 1892547) (lf 1004410480989077554) (lf 1892547) (lf 1892547)) (node (lf 3293449) (lf 7748434233061047418900) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335435) (lf 3342661) (lf 1044942872669356068) (lf 1335435)) (node (lf 10551816850932691550222) (lf 8855139796094808195088) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 58829979639883) (lf 1080973869248577608) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175177957) (lf 1099000919389798492) (lf 16175177957) (lf 16175177957))) (node (node (lf 1138699) (lf 3252619) (lf 8707755008982864412714) (lf 1138699)) (node (lf 90068884532267569981440010) (lf 83568521281560) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 102157552558725185994768402) (lf 891817738975625228) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2023543) (lf 8117450172732132589576) (lf 2023543) (lf 2023543))) (node (node (lf 1319057) (lf 107212853116956) (lf 9002956971651933814852) (lf 1319057)) (node (lf 64324987297813) (lf 8855337961075482624028) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510733439179) (lf 127556167467044) (lf 121510733439179) (lf 121510733439179)) (node (lf 2007261) (lf 7305793435686459179020) (lf 2007261) (lf 2007261))) (node (node (lf 10330428900450345598984) (lf 963877535123947578) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1581217) (lf 981894675969933364) (lf 1581217) (lf 1581217)) (node (lf 7852564517) (lf 122608700391480) (lf 7852564517) (lf 7852564517)) (node (lf 3408153) (lf 972885281584218132) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9463472261) (lf 3490127) (lf 129756868476964) (lf 9463472261)) (node (lf 2214830105) (lf 1116971880478572560) (lf 2214830105) (lf 2214830105)) (node (lf 1941707) (lf 122605479125012) (lf 1941707) (lf 1941707)) (node (lf 16040911023) (lf 8559919828922833928200) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624369291) (lf 107212852977692) (lf 972885283597484082) (lf 13624369291)) (node (lf 11142112669538808283150) (lf 8043645190834743672856) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 64327135158293) (lf 105013292859412) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528440295481) (lf 8707908112678497615880) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 7748434236364146507923) (lf 1116999920441557020) (lf 1062968272603676742) (lf 7748434236364146507923)) (node (lf 35737953558581) (lf 963865983540690990) (lf 35737953558581) (lf 35737953558581)) (node (lf 6241820701) (lf 945860936248999974) (lf 6241820701) (lf 6241820701)) (node (lf 2056383) (lf 1044953870201847820) (lf 2056383) (lf 2056383))) (node (node (lf 3959660571) (lf 1080971125838446656) (lf 3959660571) (lf 3959660571)) (node (lf 11953940565910645915652) (lf 8043645207327418089526) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257863) (lf 1004418178778546244) (lf 15638257863) (lf 15638257863)) (node (lf 3522847) (lf 990910675210174484) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10134560903) (lf 3178845) (lf 1062940778772758566) (lf 10134560903)) (node (lf 319523) (lf 900799095949033488) (lf 319523) (lf 319523)) (node (lf 1062970471896088716) (lf 860280996443275272) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 17248952553) (lf 74770549080072) (lf 17248952553) (lf 17248952553))) (node (node (lf 5301739535) (lf 878304191582781456) (lf 118760409694264) (lf 5301739535)) (node (lf 1974447) (lf 6715398554930970476572) (lf 1974447) (lf 1974447)) (node (lf 119311441748119) (lf 945860935041040404) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153058410315284712) (lf 891789696731217932) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 702645114753925252) (lf 1080971124630487086) (lf 8560280157574954451026) (lf 702645114753925252)) (node (lf 11584834533905444192282) (lf 900815588623450158) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 827427) (lf 1004410480452206634) (lf 827427) (lf 827427)) (node (lf 2105537) (lf 1044916484390027284) (lf 2105537) (lf 2105537))) (node (node (lf 51129237069837) (lf 1117005970372755534) (lf 51129237069837) (lf 51129237069837)) (node (lf 7896134315035445444742) (lf 900822185693216826) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835915977) (lf 1062958376529264710) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457327) (lf 801734195516096548) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 286739) (lf 3375425) (lf 108856349229092) (lf 286739)) (node (lf 10537312397) (lf 7084234350616960499728) (lf 10537312397) (lf 10537312397)) (node (lf 14564270277) (lf 963875879145603136) (lf 14564270277) (lf 14564270277)) (node (lf 16040943819) (lf 120960775323711) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731907719) (lf 3309933) (lf 118758664765482) (lf 9731907719)) (node (lf 100617059360903) (lf 6715398552731947221016) (lf 100617059360903) (lf 100617059360903)) (node (lf 1974473) (lf 1004384090159480844) (lf 1974473) (lf 1974473)) (node (lf 66528306159701) (lf 972875385174114312) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 9731956877) (lf 837759151089598488) (lf 1098999263142838328) (lf 9731956877)) (node (lf 1089971177395601554) (lf 9150404801462079504412) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1117012018962432152) (lf 107764957872164) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16846332141) (lf 8560090967907697573900) (lf 16846332141) (lf 16846332141))) (node (node (lf 12282159239) (lf 900827140072210486) (lf 12282159239) (lf 12282159239)) (node (lf 516155) (lf 1080966172666970164) (lf 516155) (lf 516155)) (node (lf 1990851) (lf 1004418177570586674) (lf 1990851) (lf 1990851)) (node (lf 3326221) (lf 9002812830075578630164) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 1044943972181000228) (lf 7158066364012550996100)) (node (lf 1564833) (lf 7084333429808762830864) (lf 1564833) (lf 1564833)) (node (lf 12175256455500754599946) (lf 9150666034429723279432) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584211051) (lf 1099008064269221996) (lf 7584211051) (lf 7584211051))) (node (node (lf 2885804043) (lf 3473785) (lf 1062968270724628522) (lf 2885804043)) (node (lf 837765199679471754) (lf 1116976278525083672) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 133605092909203) (lf 945860934504169484) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130803) (lf 8707754990291166740488) (lf 16712130803) (lf 16712130803))) (node (node (lf 5570224147) (lf 878304192388087836) (lf 1098997069488488516) (lf 5570224147)) (node (lf 31339772796951) (lf 963856087936303132) (lf 31339772796951) (lf 31339772796951)) (node (lf 138003407855819) (lf 134153237332004) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056879) (lf 8707745985290935238668) (lf 1056879) (lf 1056879))) (node (node (lf 119307280507017) (lf 1116994973108994106) (lf 119307280507017) (lf 119307280507017)) (node (lf 581699) (lf 1117005965339246644) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 14967046200) (lf 15638241477) (lf 15638241477)) (node (lf 3522841) (lf 972886381095862292) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13221601413) (lf 3277139) (lf 1098999263142838308) (lf 13221601413)) (node (lf 2214797329) (lf 8855256889685120040976) (lf 2214797329) (lf 2214797329)) (node (lf 13624713357) (lf 122609640030271) (lf 13624713357) (lf 13624713357)) (node (lf 70926084186217) (lf 6567707497755597504520) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1946296333) (lf 13086916643) (lf 9002920932959310135346) (lf 1946296333)) (node (lf 11745452175) (lf 8855337958876459368472) (lf 11745452175) (lf 11745452175)) (node (lf 64327135043605) (lf 860280997248581652) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926621024313) (lf 666609714423037964) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 29139004497941) (lf 878301994572759086) (lf 9003002008747719229510) (lf 29139004497941)) (node (lf 66524816023607) (lf 7084369475098456277038) (lf 66524816023607) (lf 66524816023607)) (node (lf 14832853149) (lf 990896932522786854) (lf 14832853149) (lf 14832853149)) (node (lf 1958111) (lf 9003001976861882023948) (lf 1958111) (lf 1958111))) (node (node (lf 6107389979) (lf 109962102210632) (lf 6107389979) (lf 6107389979)) (node (lf 1026930679425286276) (lf 8855337975369133785142) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577781959) (lf 1044957722250641476) (lf 16577781959) (lf 16577781959)) (node (lf 3260709) (lf 8560280123490093989908) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355835527) (lf 3408225) (lf 990910676418134054) (lf 13355835527)) (node (lf 1400995) (lf 981863889644453904) (lf 1400995) (lf 1400995)) (node (lf 1504262753983479822) (lf 122604673761288) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 7852679251) (lf 945830694041714696) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731956875) (lf 927831143100301328) (lf 1098986069003108408) (lf 9731956875)) (node (lf 1974417) (lf 7600842270470639566876) (lf 1974417) (lf 1974417)) (node (lf 135804116164807) (lf 990896931314827284) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153058410180968664) (lf 990868890009763852) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 85771907383428) (lf 107214597963828) (lf 1044956074325377116) (lf 85771907383428)) (node (lf 12550824091) (lf 963865983540953134) (lf 12550824091) (lf 12550824091)) (node (lf 843811) (lf 118760074985514) (lf 843811) (lf 843811)) (node (lf 3187075) (lf 972868788909555732) (lf 3187075) (lf 3187075))) (node (node (lf 10477894764999764770828) (lf 119857706909780) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1646665) (lf 927843783457488954) (lf 1646665) (lf 1646665)) (node (lf 136904835899593) (lf 122610043666506) (lf 136904835899593) (lf 136904835899593)) (node (lf 3195187) (lf 909820588183601188) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1204357) (lf 3506497) (lf 120952453529636) (lf 1204357)) (node (lf 8117288054694580748428) (lf 9150269686876188377104) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 119310502109321) (lf 8043744292016778559552) (lf 119310502109321) (lf 119310502109321)) (node (lf 15772246187) (lf 129756869156972) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731907717) (lf 3441009) (lf 1098971775351849002) (lf 9731907717)) (node (lf 1908903) (lf 783709903683698712) (lf 1908903) (lf 1908903)) (node (lf 1728595) (lf 860280996711710732) (lf 1728595) (lf 1728595)) (node (lf 13724918087124272316468) (lf 945830694041878536) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 88520417976457) (lf 900827138058944536) (lf 8117459212916736180292) (lf 88520417976457)) (node (lf 31339638579221) (lf 864776895999770652) (lf 31339638579221) (lf 31339638579221)) (node (lf 51133398278171) (lf 111063492804644) (lf 51133398278171) (lf 51133398278171)) (node (lf 2056413) (lf 891789696731381772) (lf 2056413) (lf 2056413))) (node (node (lf 1253401) (lf 1080963977066709046) (lf 1253401) (lf 1253401)) (node (lf 1564859) (lf 105558753935412) (lf 1564859) (lf 1564859)) (node (lf 7315726437) (lf 1004423675128807474) (lf 7315726437) (lf 7315726437)) (node (lf 3457297) (lf 945837291111645204) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483101701) (lf 3195211) (lf 1044946171204288548) (lf 2483101701)) (node (lf 1564827) (lf 837748699420852240) (lf 1564827) (lf 1564827)) (node (lf 14698537163) (lf 1117005965339295822) (lf 14698537163) (lf 14698537163)) (node (lf 7449960527) (lf 6272523563778688778248) (lf 7449960527) (lf 7449960527))) (node (node (lf 5033517067) (lf 3219847) (lf 9003056036550084984874) (lf 5033517067)) (node (lf 8633913991695749628042) (lf 819738700702728216) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1089988771729391762) (lf 990896930777956364) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880279) (lf 8117513223126915891208) (lf 16577880279) (lf 16577880279))) (node (node (lf 10403094675) (lf 927848736091652124) (lf 9003056050843736145988) (lf 10403094675)) (node (lf 135801968418983) (lf 8043744272225569259548) (lf 135801968418983) (lf 135801968418983)) (node (lf 8191345281055680184474) (lf 1004400584578973734) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105595) (lf 8707754992490189996044) (lf 2105595) (lf 2105595))) (node (node (lf 119307817394313) (lf 927847087293972544) (lf 119307817394313) (lf 119307817394313)) (node (lf 1630403) (lf 981902372551442484) (lf 1630403) (lf 1630403)) (node (lf 1099008067021611204) (lf 129755190755384) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3473693) (lf 9002902902068126203924) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1006706695) (lf 3359063) (lf 765703199876530214) (lf 1006706695)) (node (lf 270353) (lf 8855274904083629555728) (lf 270353) (lf 270353)) (node (lf 1941701) (lf 860264503768612872) (lf 1941701) (lf 1941701)) (node (lf 1657395039200723048) (lf 7748299118475156291592) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 86321394720901) (lf 734172510832263184) (lf 1062968271261499442) (lf 86321394720901)) (node (lf 16040452239) (lf 9150512885654113337368) (lf 16040452239) (lf 16040452239)) (node (lf 1761367) (lf 105013293023252) (lf 1761367) (lf 1761367)) (node (lf 136905775554793) (lf 8117234002149041668108) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 46732801187861) (lf 878307492130979886) (lf 8117513259410799607882) (lf 46732801187861)) (node (lf 66524279119897) (lf 837765193840148526) (lf 66524279119897) (lf 66524279119897)) (node (lf 1827023) (lf 1062972118746890278) (lf 1827023) (lf 1827023)) (node (lf 8658034801) (lf 765693303332306964) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698127515) (lf 1080973874818842696) (lf 14698127515) (lf 14698127515)) (node (lf 47834057990151) (lf 1080963973643927606) (lf 47834057990151) (lf 47834057990151)) (node (lf 1908841) (lf 1099000917779185732) (lf 1908841) (lf 1908841)) (node (lf 3211559) (lf 9003056024455457079316) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7305658333200028598407) (lf 3514795) (lf 9003074048749571244070) (lf 7305658333200028598407)) (node (lf 10773348927598900822020) (lf 6420169582758764707864) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13893197967) (lf 1004411577682149384) (lf 13893197967) (lf 13893197967)) (node (lf 7718199347) (lf 1062924286098178056) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892706439) (lf 963877532305375248) (lf 1098987168514752568) (lf 13892706439)) (node (lf 63225610018867) (lf 9150368772665060474908) (lf 63225610018867) (lf 63225610018867)) (node (lf 8191327264458147414166) (lf 1062954525352886292) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8255266907) (lf 6272640659568023879692) (lf 8255266907) (lf 8255266907))) (node (node (lf 3691192343) (lf 109964249595956) (lf 1099005866923688040) (lf 3691192343)) (node (lf 16845856923) (lf 9150666020136072118318) (lf 16845856923) (lf 16845856923)) (node (lf 106994141370981130044981282) (lf 1044957720505810986) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3285391) (lf 765693304271880212) (lf 3285391) (lf 3285391))) (node (node (lf 10478164980977407000588) (lf 136352529055828) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 57729259970569) (lf 9150666026733141884986) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712016073) (lf 1062972121162809418) (lf 16712016073) (lf 16712016073)) (node (lf 3424565) (lf 1044928579017981988) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 891820483057057828) (lf 1204359)) (node (lf 221207) (lf 6862891436130552741904) (lf 221207) (lf 221207)) (node (lf 15638012041) (lf 9150566950839874437184) (lf 15638012041) (lf 15638012041)) (node (lf 7584194661) (lf 1044956072647655516) (lf 7584194661) (lf 7584194661))) (node (node (lf 10268844169) (lf 3539313) (lf 8707746001783609655338) (lf 10268844169)) (node (lf 1400875) (lf 837753097467363352) (lf 1400875) (lf 1400875)) (node (lf 63228026200147) (lf 105012756152332) (lf 63228026200147) (lf 63228026200147)) (node (lf 13724918087123332661300) (lf 1062924286098341896) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 10805715085) (lf 1080971123154092056) (lf 972888583340376132) (lf 10805715085)) (node (lf 64324987412501) (lf 9150449837458353291292) (lf 64324987412501) (lf 64324987412501)) (node (lf 50033349713947) (lf 14497079332) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105581) (lf 990868890009927692) (lf 2105581) (lf 2105581))) (node (node (lf 31338296188949) (lf 900827140340645946) (lf 31338296188949) (lf 31338296188949)) (node (lf 1441187619047669792) (lf 1116998268757737524) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7852630117) (lf 1062972119552196658) (lf 7852630117) (lf 7852630117)) (node (lf 3277077) (lf 1062930883168108564) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630618117) (lf 3342667) (lf 1062964968028782628) (lf 4630618117)) (node (lf 1826967) (lf 79170474770448) (lf 1826967) (lf 1826967)) (node (lf 14698504331) (lf 1117012562409111636) (lf 14698504331) (lf 14698504331)) (node (lf 16175194319) (lf 7453115184498247565320) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624254603) (lf 3383707) (lf 990889780730855474) (lf 13624254603)) (node (lf 7315169293) (lf 8855274908481676066840) (lf 7315169293) (lf 7315169293)) (node (lf 64327672045651) (lf 1062954524816015372) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577650871) (lf 1062968268442927112) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161207443) (lf 981874339434151964) (lf 8117513257211776352326) (lf 14161207443)) (node (lf 1107989974220161190) (lf 864786790262145070) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1810525) (lf 1004410480183771174) (lf 1810525) (lf 1810525)) (node (lf 2105535) (lf 8117513225325939146764) (lf 2105535) (lf 2105535))) (node (node (lf 972861642219094152) (lf 963877535526600768) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11953940565910847266882) (lf 837769591886659638) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7047274535) (lf 891820491177246788) (lf 7047274535) (lf 7047274535)) (node (lf 3408159) (lf 8117513229723985657876) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764852231) (lf 3490135) (lf 8707628905994274553894) (lf 4764852231)) (node (lf 10805780625) (lf 864770298930003984) (lf 10805780625) (lf 10805780625)) (node (lf 1941645) (lf 105012487553032) (lf 1941645) (lf 1941645)) (node (lf 1974511) (lf 8707529810309797806088) (lf 1974511) (lf 1974511))) (node (node (lf 1171471) (lf 107212047810576) (lf 9003056040948131495986) (lf 1171471)) (node (lf 131403384938639) (lf 8043744270026546003992) (lf 131403384938639) (lf 131403384938639)) (node (lf 1540295949585891350) (lf 891817739512496148) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 141303956283609) (lf 747674506507878412) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 83418980840616371454885892) (lf 107214061338670) (lf 990910679370924114) (lf 83418980840616371454885892)) (node (lf 11511308765289750364184) (lf 864786791604420654) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 193522637176864) (lf 93462716678186) (lf 193522637176864) (lf 193522637176864)) (node (lf 8657969217) (lf 891794094777729044) (lf 8657969217) (lf 8657969217))) (node (node (lf 14698111115) (lf 963883583041880142) (lf 14698111115) (lf 14698111115)) (node (lf 127008023060679) (lf 7600923351756606799930) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282160193960349040712) (lf 990900782491205702) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3375405) (lf 91263223513124) (lf 3375405) (lf 3375405)))) (node (node (node (lf 40133852274697) (lf 3260771) (lf 972875387455815722) (lf 40133852274697)) (node (lf 10847144912193109418018) (lf 7379400274593406222360) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 131405532717255) (lf 990896930509520904) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662515) (lf 6567806576947399835656) (lf 16443662515) (lf 16443662515))) (node (node (lf 9346855575561) (lf 1080971122617221136) (lf 990907372917112888) (lf 9346855575561)) (node (lf 92487031319405306755432466) (lf 85767544537116) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 136903762043081) (lf 105014500835364) (lf 136903762043081) (lf 136903762043081)) (node (lf 2056427) (lf 7231889365801174908940) (lf 2056427) (lf 2056427))) (node (node (lf 5838659591) (lf 119852807651363) (lf 9003074078436385194076) (lf 5838659591)) (node (lf 9224227823600260169882) (lf 100061195714612) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876163) (lf 1099000916034355242) (lf 1876163) (lf 1876163)) (node (lf 3482023) (lf 9002776801278559600660) (lf 3482023) (lf 3482023))) (node (node (lf 121506572230805) (lf 1117012565295038554) (lf 121506572230805) (lf 121506572230805)) (node (lf 128106595147973) (lf 8043681241621995257920) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315742763) (lf 122610043732050) (lf 7315742763) (lf 7315742763)) (node (lf 3506487) (lf 891810587452260388) (lf 3506487) (lf 3506487)))))))
set_option maxRecDepth 524288 in
private def p35885 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x442c225866f21fa15d42b880a7004a16542bf857d09e21ddc40e876f106a475e219851309711f568ef910b089619c485e810d004a1f5488491e9057a423a225c44b221216cc87383ad202a099408691df221616542788777103a1dbc43d87d51e3a02fc05e90f9211e181490047d58b2a477c885810d0b66439c2788777104a1de43e8901504ca47e401285810afa47648478277063a479485e444b889640523bbc3ad078600fc78e80bb23ad112e8ee810da3be442c2ca85810afe1f5480a826523fe47f487385b300964424017810d1f320104902829520ca16fc8f887c90f9e1dbc3bb887b1142480c882844b076217f42bb52058cde19c487e81452179480e266869c8897112c87c410da02a1f542c0857f23fa439c025802f0b66043488452018aee16fc14a9064821b36b46d782bf021a3c728ffc5810afe0c9c18e8f99217a012409c802ea3fb405402283ad04ca477c885859523fa01247cc832723a620943bc87d104ed47f680a804504ca1f548ef910b0b2a16042bf802f23f620943bc87d104ee0c9c18e8f99027242f28fdc3ad23a60f1c7cc84c3027643f28f9c25b0379043608b820f026a043406e47d58faa405401e91f31e3947e62d99015008a439a8fbc0dd03f6081412251f580ce01940098117236b0dcc122488d914e22323eac7d5236a40528f9c06700ca004c6d68daf23e5045e105811701b947ce08c80dd0416080412251b580d24194133806700ca007c00991df221616542c0857d1b5a36bc13b8327063a3e6485e831106da0dbc8478245057206c410391b51e3947c613391df221616542c0857b0b6640548848277057620a618e91f1211d1f5680a801f00aa01ac878882921ce16cc88487d523cf0aec84748298fa21de441287c90ede20a42de83af23be442c2ca857f0afa0fc41ed83c509ae130c25b90fc8fab15ec2c0806b21e216f403490650f921dbc3ea805504ce0a0416282b2a3bf16542da901521ce0eb402291df23ce1f443bc8825078547be12d82610711479e8f390150b6a439c02282650b6244242ca85810afe15ec6d68daf057e0aec78e908f05660ad4167836d217a09dc18d8f99009a083c8da80dd2332097c08c81c0a3bf479c80a85b521ce011413285b1221216542c0857f0af615e41f783f107ee47bc8788e991f3201ac1f4847321f217f48ef82bb211e09dc18d91f1856a0db485e44f187de13c28efc7d10ef2209480a85b521ce01141d6859523be3e641e191ef8b6a439c2d691070b0215fc2bc8dad1b5e0fbc1f883f721e23a6403583e9009211ec01781350362048c05251df8fa21de441287c90ede20d480a85b521ce01141d685ad220e16542bf857923be43e41e383c309960fbc1f883f7220a43c474c806b07d211a421880ad08ba3c728efc5b521ce47bc26591dea3df40542da90e7008a0eb42d691070b2a15fc2bc83c507de0fc41fb90f11d3211cc03583e8a3db0afc80a51eb8d7e064c1a051e98b0215f48f2c36d062113c627890f9019202fc8478f1d23b30ae480a44f1a3ca476427888250ef21f4440e876f106a0eb42ca8579014e00a400e80151b5a36bc1f883f721e23a641f483eb08d203cc21885730c0a17f48479109018a16c480a910b024a02940c48277048a0c9c0d88f98a3b336b46d7803f008600e478e8f991d3202ec8ec44f189e2442c8f3c5b123c513c61d68595078e474c26484c31f32441487e84f123ce43c2278c0290afa009425c81df096e15e400e80151b5a36bc1f484f101e60914104816ea3cf0fc48f2d1070b56478e80a91dd2211478641a88b51039477e2229104a3bb0aec15f908f017a3c728edc2bf1e39476600e80150172046c8ea80a4a3af0eb48e98f99004a00546d68daf077e0f0c264803f0072441478e8e99042202e40b491d5836206ac12251d38b4a010c26783c6a3a31afc0c984f8a39f0934113855d0f7a22fc43651cd8f9e1e7e449879e8f7f1494113886511761efa8e5c6d70dba1d523d6c7ad10ee22c20b8c7010a7105ae0b8801702d5472605e80dca38f106c2fc91c58db61b8c3aa51c3876a10541e751c1817a46fe16682b2a36b059c0128135023a037209ac137026a09128d8d1b50fa946362ab864909051f6e138918c800f001c00191b08efb1df43ed482f90d620ba8dec7350cae22f48ddc8bf112946e645a8834a36f1dbc41451b5916a22127f7c5ff0bfa3fba3eec8b50fb920de012816e905720ac41b51b383120912427c777109d221e2de83d88ee31dc444347f18eee1fc2415c771105546c62fe8430a35f20e4453884ca35b0ed41e751a5807200dc0198031234a3b9477891ab876a10441e747d7916e1f5a8d4c6550eff22643bf88730ac1469e09c816e907b1de441e51a59dca16bc77851a3916a1f528d0c5bf0bc1467e09d816ea33b21cc3cbc89b0f2d06460c68191005d466e0c7818b005d46660c28183005d465e38081d70a7146560728108a3270e341d1409782720c3a047c08f012e00ba55dcabb23260d5c1a58ab0a3272aec5e5834915952aee1aa834706a62aea16cc26d05b20aba8c8d0e7097a43f28c7c3eb090a0fb28c6c1390cfe0c3a8c5c25b030e07028c4c4c9097a440a8c3c3f107ee3ab28c2c06d00e209128c1c04d02dd38ce8c18e33006600dc7654e33a306393401e8e32a30700d401d80411c69) (ReplayFast.packedGroup 6 0x20343e9478f901a1e3a3c4c80d0f111fd640687f48f1b21ac3c6485190d6214244cc89b1131211644d88448fcf226c3f34855915a21523fbc8ad0fed216e456885a906722b4419486591762192403c8bb100d1f8645d87e090ff22fc43f477b917e1dea431c8bf10c5215e45f8856908322fc4204805917e20123fcc8bf0ff1224e44988a09007224c40146fb914e1bea434c8a710d120e645388388f17229c3c54801916e200243dc8b510f51db645a876c909722d44254735918a1cd2441c8c10e692206461873490ff22f439a46fb91721bea2bbc87f0aed21f643e857690f721ec2bb47c7910615da3e2c8810aed089e3e282268f871f0c11347c18f8e089a3dec7c1044d1dee3de822680231dec00847758eea00423b9c77300211db63b68010a54311cc2204367871e0d9a1b4c38f06d10dae1c7836a885f0ec42174433876210ca216c3b1085912ae1d984aaa50f09bc943527784b249da1e7c3b5079d05c62a98170a48f09bc923523f877648fa2afc2570abd4a7e3b083a4a4131a2490451d3875a474a8ebc38f23ad1e0e1d78782a53b16bc8e151978a9e465a170c39b05c1120e2ab8482855f09bc15742b384de0aca158c26f056114d62a9853488830ee4220409784e2025a19fc399067d0d0e1cc8342868b0e641a244b3877612ca1bfc39706fd0a4e1368292856b09bc15a42d981820b62185c27106150c3e138830e89770eec25d44b5877612d21f5c3b707d513f62aa84fc89f7155427d44f98aaa13e219ec39906790d061cc8340862709c4189430d84e20c32188c27106210ade13782b687db0edc1f643e9876e0fa21f2c3b707c90f9e1db83e689730eec25c44f58aaa13d227bc55509ed14f62a9853c8a73154c29c45378aa614da29dc5530a7549f61db927ca4730eec91c522384de488a8e8c55523a146fe13891bea3d70e648f5529b842605aa94cc1a5252f21c43d4c8ad0f513dbe7b79074a52b07f4122529380860f1242fc87710bd1fee45687faa52301b4122528f91461a6a946c69b25170f14451c82511454a26095924ea50f0b3c06082b2a50b199c45152838ba2172437352818c46189c2c9527f80d201d421142df8eaa0b7c122527d80ea174c1f640f581ea03c4017527ba3f249521e2c3ad078949e61cc86b5030e0d0293bc7610ab949d693a84c709863e9a93acfbd099e448225bc3bb096d3dbe83484cf1edd49ce2a39268a4e3131c891526f8eb2499c24c886310ca22fc45d886d10b2157410d84dea4db1d64935c54724aa1eee126887903e6206c3dd526984b24922933c1cf0df21264291526584be06e2931c0cf23be07c2917d22f20423d742609024879f012c1e752618aaa141a92fd12b1f92132c8b7525d8c7a18ec2c9525b8732061c19e52598eb21574368925790e222ae45688aaa4ab09342a3855ca4a70b34158516b9fa644cc262916aa4a31ce43a0872aa49f0eb4021815d1d8a0f1225bc689096d493667e8e0d098a375a25bc145096d492e211847307d949263b0855d23ba464a923c3b90c2e164a922c04d2391490e114823303714906118823f037148fe09d84b8a47b40e425e9022a477155428552398aa6155425952378ba217343aa42fd84d60bf291ac25b037148ce1dd813b096d48c675d84c11d6948be9178f61097a3d92917c4cb098a40ea916c3bb096d48ae2de805d0bc2021c914c8890f0f21ac3c3522784be07028ddc3b70812171c1f447e3a3761f8a912c0e50595488e30b80c9056948862cd85e0a43f191c321859287830eb41e0521ba43644ac1fa9114a43b463c211521b87ee0fcc8a2521987ee166c1e24b8388ea1102557cabb155e48645bd8359170548661a68351173d2abe55d8aaf153a0d3c55052178e821cdc3765215807e484e2d083c6904b21ac41247a1845208cc0e0466790d61e8232ec6670cba1d52414c3ad03da474c4148ec5904e1e8e40687a29d6f3adc76284c31d4d48460ab81f2a41f18d41c980e505910e8e1c682590745157e3ae855ea41b47943b18754a4170edc2ab855507d91fb645a87ec8387070c2d385a32271070e814859f205506fe0df822b038548260a284ba86630e44198408380720f0c04192078dd6207a1d2c38d0749481601c83c2a4070edc03780f907d948062aa8191005e074412251ff901e47f645f87e2a3f7157c0f891f990de1ece45d87b2a3e309848f6c189038147a63ae863308e2195c8dd8840a3cb1bfc37e8592a3c7183c32551df8442041a8eec81710eb21dc43a43a584b20e928ecc18704c207028ebc6f9039e0da28dfc689028a0c3a41ac6790b261ac43524829863e133c095815e8fab167413b47838b82018c1ed4779810a1dde3e586eb916e1e0a086c6eb0fa21de4412810d220e16bc87385ad0b5644248f68f1d075a4054022910b0b2a474c7cc804d041e47ec0b7476f82721bbe026820f02dd1bae08691070b5e439c80a804504ca16b488585ab221216542c0857b04ee0aec8ee8828821b175c086829d202a1bac2d991090b0215ec15d91dd237e423a375c5d723be18ac2db45758e061d52278c6ef0e721baa225c7650e550436086844b21ce16cc8f1444ba3be442c225866f21fa15d42b8810d014e00942ca857f0afa1ddc88284c909e20efc40e876f106a1f5478e80bf23ae43e23bbc777088a43e23bbc10d23be)) (q (ReplayFast.packedGroup 6 0x467498f53bd8ebe4eee12a92cc895f16141f484af09f94ee612c825714b94c563439314a6cf1aa436853518bae4d44211531781da4c5a42ec25701ce4d9c2b0484581ce217442b884510da11c4397931ea76f00dc2d38323276b021c9d9c77704ed4ec602d8039010e4ebe90383c0a75b05e43ac93ab84a64ea60d287a910e215829d3c1e10e1a14e29d2c761263d4cc612b9330a74705e435484de9107201c44153a1849a07242a192b4a7330d449cc539f86a20cce0bb86ab06654e760c984fca7371aa4369539982ee4e5209fc143027e09129cbc04902d14e563ac8b0784a62c1a0eac39703aa09129c9c1d7087a14ea992c07f26492eee14282e090272eec40952c384b2203c96148a391461a529abc18126ad4e4615092e6a71f17e414e538d80a205b29c5c25905421be40e792c306d620464038810a7134d1c1e153878c1a0aca8ffd1ff05914e1612c92c29723152c5c85383868e29429c0c67f0d494dfe0da829ca6fb07242a29210a69b1be49a6532190fe4c829bdd19d020d1dd63ba884f09554de63e18106a603095c9808108a6ef011c06e52a7a54e07ba90cc179243215829b6d36d03b60c2a9bac05b05054dce03f81a6a6db46fc9b6830ca6e3185415a536f829e091c0f9536d8d0e14e29b5c04901494da60c5833ca6cf11bc9b2c84510e54d8e19e86b906214d8617a91d6a6bf227432a535d82720c2a9adc19309f54d660c484faa69b0a84907934d06d54d5e3568330887f10fc0ef853aa6ab007c0b347a78f4e07ba421cbbb10854d4e3e08848a6a301e4084534f8f7220229a6c8070fc91ef63d487bca697013406e534985e60d02986c47108de16f498684328ee720e43b953478bc24d163b8881ea6870124909802ea6831ea4409838ca67f173c1f552d98e024b6299ec18703794cee2bd858b0d494ba615982af0c2e4ba299cc85b10e14cde2d686a4a66b219443753338f72205a998c0e7020d4cbe98283c4a65b215c4368560a6571a0c360408f83a2074c04747f18fe21dd2994c7e30ca94c9e0e881d3005d4c960bb81a68f871e5c3e1532390824c8644a8654a63f095c2b041a98ac24a5c0d4531d88ce16d4352531b8ac24c4631a80e510da21cc8fe87971132483c9888106a6331adc3aa53178c7211ba98ac6830ea94c4e31c82c8a6230af432a530f8bc21dc43e5530d907a1f12985c615056d47ee072863523f54c269558106a5df039408352eb8c1a0ac2929c5b5235946ce2aa91b2977b05940b1802e973f0a841b54a47948e4b2c5cf4a4785da291a5ddc85b09c12ebe03f8108948f2ef43ae8a47070e2e7c12c92c725a12e463808b4d83ae4b62583c561252e069a523cb07049a2e445de82ed05de0b9c5cf8a47169a033c3b092ee97232c1c1268b91148e0b941758389169a2e7c381863525a6492440b853f0a8620345dd92eb03c22ebc29d80ed084a11ba5c8cb070eba0934984853f0a862eec3808b91173e033c9294b91960e0b8c1c18b4d17224bfe06792fea6134afc58347958f521e52929c389259a4bac929530784ee4c163e98826a60701fc0859301a33a158297fc0e50542041c90792fda3fa1e4297dc23b03714be68cd8342a5ef03b423852f58e1a14f295fc24d019e157c95f887304421e5c08352f387a61ab40c084e0a57b18cc95e52f181ce11c41fa8656a5df0394966d193259a041a976d2b10ca94bae21b92e983c214ea973c1cf0df20daa781cf03057e42ba972c1f5254a041a971c18706854b863dc87fea5bf075c29d52dd8c6611ba96dc5d307d54b6621b853aa57f093495f52c1a58211ba96bd1fd05914b5621b865983c21c3429d46538cb21cbc32952d384964b463af9192a59f0a8416452cd8f32205a965c25925931d848c992c7902e4b1643a8560a5871d848c952c1884a119a95fc55f23f207d295ec0e708dd4aee3cb81088eff1d74319877f0cad4ae644c8656a56f071c0fa52b583ea47e42ae52b38e0214ea958c819113d1e9e3d987a6a55f18cc32b52ad90ea22728fbd1f702114aae4208790a55318e416552a782164a963cb87b6a547213c411526f84760702931d19d0211494e0738baea4970f0c915c8250f89489643f886ca4331dec436521380ca019c1225205844e22028fdc1070caa47de3cd889ea3eb169494651c1912615da8c7c3dd09f52e0e07381089017202c43c47e1828a1a2418842c38fc20b0a462c013003e05ba16fc39b05bd230e1249262918301348fb48bf8772492a45ec3b9170522ee00e91f491731aa493748b787ea48aa45ac24d23f5020e1d68082915b1d642ae48a780724862450c26d24a5226e1c99224910f0eb49094877875a4812414c043105121ae1d788868fab09943ea4117808e045a423c26f23810bee13582fa85930e4c16442a784d20a9a21ac3b1086910c612a919487b70ebc1ed433387220cca141c267050509fe133827e8503099c14042cb87260b2a163c393058d0e861d8843084ef099413b430184d60c0217fc26b05fd0e361c683a0873f0e341cf481b876e463a1e1c3ad07850efe1d683be878f0eb41e344a9876612a21ecc3af07b112961d984a4894f0ecc25347c190361f0240cc81b1031202e40d880a8fd7206c3f547af90361eba3cdc81b0f35089e43b82268f7321dc3dc480d90ee211a3ccc8770f31004640680108fa7) (q (ReplayFast.packedGroup 6 0x509c63a845708b250246ce82bf19355026a0982c698d70b1ca098c6aa80f14542194c6b98ea31ac163540187ea508a63acc75284e0b1ca159401280e0ae415f84571af1501e163942b284e325c15d8457197d500622c8c75858e31d4a00943b058e50aca1382b928195006a138c75058e50ac6b28d750b3a501c6f14d6599460ae46b24c75858e0a54a009441058e50aca138d750b3a4fd463a83c3280e319c15d845f190d501e41387d3058e50aca0094271aea16749fa94090faa35a4a0c82bb280d5106163942b284e359415d845f1ba150ee14a8c56a8030b1c14a9427006e00f40228c7108b2315a6bad401287635d422f8e289aeb509ca0082c7057635d2a1dd4011976509ca0082c7057235d6a158d749bc7509c01b8de30785509e1638295284e510462f80331921509ea13944128765142a23d447007200cc651544798e200fc62b5441a88e5104a28c4591a1d513e64b94051955513620791aca89716f42ef5447a88e3244695944b057a340aa25d42b058d5126638805d1b7d511ea2084571a1d20ae41583a0a88b31c41fa8dbea887004c8d65441a802349c2cd82c727ea0a5463a83c3103e1dc44138789103a46dc6898c5f00ba16f4631942307b61b0c0cb84d70a16347a6f1d401058e4fd41fb83f31bc550fe33e922ca38716b48e1543d86460c9c66b530584ee4c141e1543b808a00e462f543997820d4460154378dc217e2a1ac12b025a341c9ed8d1aa867481c1e25431864609daa17c039078a481c04246618cc217e2a16c039104e207c3c48771010e0d449104c7587e20fdc63a542b872e0e641cd93ef85624fbc157542987ee4882a13c295058d509602481b5083a02923d6c17927361eb40d25289899e4a22a0bc045282e09daa11c05d010d5086373941f8d9a291a9dac04103424ed2a0cd4132832341c685831928371c946975419a832506c18a87251b755076009801f02d9506ea0987251b415066a09831d06463602a0bc7cb0ee2318aa0ad32f04ed4fe602e81a1010d4fde1cb839b2826341c6ce93f90b060aec9fb4c6b852a31aa9fcc39707320e6c149801d05764fe2a09c39707320e6ca08c30d0616161400f8292a81f0e5c1cc8dd519fe3612a06c29518cd502e1fa87d1104a21daa04c0370b7a0fd402e839b072a209c40f87890ee202142ef80fd0c9a0bc2a03c397072a1f5415c831b197e34e467b5405872e0e6c30b80c9056d500e42f8880a8030a5c16353ff8c0a0e829fec76d258b1f2413b47ffa58a1ffa987c59d261e1f529fdca0b069e283a9fcc2af1ab94fde1588d5c9a7b04ac18d8d3ca7eb0e641cd93f38ba601d414953f180820c840d08d3ca7df160c00e8292a7db048417853eb8fa609da9f4c6c30a214f9e27193e580d60faa9f1c0b70c0a10ca9f0c4e30a114f7e2da8413079d4f765a7835115214f6e1cb839927b305143448312a53b014494e53d398420d445e453cf87360e549e5c66905e14f1e1cb839b1a8d4a161cb839b25d535661a7834d02ba4a1434d4d39841e0e2267fc67f06190b1e1638cfe9a6b0e5c1ca8388858f4f2c69a82c7062a34e26a9c2112305351e05e82ae9a7b05748e687d4953f0fd42de805d07b50b1e69c82c7153e34f46a38a47278e354c14e86cd014635649e4c5b5079d4f1e11e822f1a96028c20a81c0a76f01040ae8d4fa39a09da6a3cd470bee352e2d7823d045e4f1a6a3c73f0e9a1b9c3768ccb8ce60a72631c3f10b7a488254fca9f199601142d482770fa2199c1638197279205742678d590996318a6a0c39b072a0bc254fc0450b5209dc3e487ed058e34e49e58d35072a352c9bf8a9f1ab21b842d68a470d4a19b433e8d4702660bf41a78b97097a318e3938d4e953f0b1c9e58d350b52011413b87c90fa220943e78d4b036a318c9bf88930fda065c69c8671153e0fbc1f98d410cd2171c9db86c30a061a6c1f584c30992004c00f8d471a9e467c2a684b4a76f171c52385f90afa19c41ca8b791a8e04cc26182fd069e2e5a5bcc4e324652a7e02285a9078a4edc261805500ba351c6a08a9d89c610243e1c5c707d51bd614d86ec858f34e41cc8395155e4f3c16386e11a95106609d816c858f0e641ca8d39155e4f3c20c86c3279634d439f874d1aa61bb414e859d0faa1f243e887cb0fda199c3b893d3058e332a339c5b506cb105c1e742c7a79201e41cc8395155e1b0c1cb838b073604941638aa1153a2a7c5468a0902b20cbc07282550212071c3e142c7872e0e2c1cc839b0336067c163834d16f22cec17e8a350ad61bd433980e5021217743c886350ebe21fa163c39707160e6c1ca8b3f170a28e407281090f2247f43bd8365058d4f5e5be8aa3069a2e4a9e9c04902da007c9e88d3d27a64f5609280a4a7a70fbc20592210b7a35029e8c0490b6a105c8d644198e7e1d340188037008a318c69e85b5235a106420b86eca79f0e641ca8d39155e1cfc3a686e90dce4f3c0188045253a34f29e7cd391ab20e641ca8aaf279634d433885a70d864f3613b87cf11261a5a9e5c39707320e54186830b237e4d7433f81291a8e332c6ac84c7064e01042d382770fa21f3c333889302ba4f2c0cb86c3155e34e29e1c41927854f2e1cb8399061a19b433f869b1ab14f261cb8399025204ac1858d34a78f46b49e193c580a206e29e1c5af079d4f0633e923ea77f) (ReplayFast.packedGroup 6 0x47fe076863923fd512615f8d288f17133c2628e2d27da38123c2c78b0f094ae63af863304aa4ae41c654218eba157ca07d2ad0cad4ae695c88149d173a2c65e54078aaa154c9ce53ed8cfa48e29cec13b09694b6e1dd92089d174e7496d859b0786207c3b88e8b27da32829fec32704ed4fb63668725198932a6654927d19294e760228c92a5b715542ab83ef07ee0fc462c8ca9254701ac1f34e8b8b3615542ab8c63195249f464a85bf0bc20fbc1fb83e700d63162727c07525b538963b486ec8aeb1d942ba4e1f82461252700c59b092a19341df8ddfa68a177a6eac13f245937261b182b49b8b018c1404dbf815a501a6d8c2b91d1536966d2831d063e39326d2ce4f064e39926ccc5710955365633a867706d1362e2e383e890a30db491147f390a21fca6c2c4a900120f6a6c0c36d0569357638085349a6b0b349c34cf3881e39c2677c1970a15149e29382fe81530ecc09880a90ed9339e28886b30a11338e1b6831099b702b466d4cdf8b7a0fd402e83d899b717f41d04cd787ea451a669c5bf26e932ae2de83f50bc132363d1815c98ff135c361850c98e31afc9ce4c6b807a00dc71d427b993609ec18a8c9e98b74a8c1e3452785f609da13dc727196e16a402282c70a4e513c13d8caf0cfa32cc5bc8c9f194e0cb42e08063177f09dc14187d70f9509ee25e813304f5149e65b8747046e109429d93c1195e12f4a0744518b5209f60228276842b1df415282151b0a328c66d8041063604ac6e4827d086a375422887c904ee168c3928dd088a30b1c1cd839523461fb417e856b0cee0a0c6e2805500b6018c6388d5d1b7d10d62d3867104ee0bf417dc7ed0f9109f61528d85058e0cb46d242158efa0a9416380450b52085464d8c8d063604ac13e8c97193e0cb413b87c923461fb417e856b0cda19dc1418caf00aa016c0318c57194e32cc1cb839b0816138c1f5922d0b06009415b427d82560c6c13e827a85471dec407427b858e0e5c1cc839b16fe2e2c13d8b4484fb04ac18d85a9008a131426584cf195e32dc6598cc30cfa327c163832d04ee1f248d187ed23720bf417d85710ad609fc14182a300aa016c0318c57194e102c27183e7096611a42898527086a32aa10ac27d042a334c26584cf1b2a1c9c6d0421584fa31ac62d82150996132425e8cf319f6339c5df8cea842b09f46358c5b08a2131426782151c4a387c7008e11177f16b433e86e10d49085610a8d3488a333cc6778727177e33ec67584c319ce16a402282c704ee11443e485690b7217048dc8cdf0812138c1f283eb08d2007c25a85130a4e338c05b843498b70b1c2df8c7f18b633bc228872719f511462d48045075a0b1c1338671063a09dc3e4887b0c0a11446714c5b858e16fc2d4804507360e5425e8ce719d6335c196831504ee1f248d182831b1601540318c5b19be357608c840b09c60f9c667c48705e131fe2d48045063604ac26582770f921f448d186671a6a079410a81591c22065c16385bf1b62362c1968c7f0506011c02a80631bbe046420580a498d74f1c66784cb099e35c43938d7c84fb4f1c2d4804504fa3574667831b18d509f69fe827d1b0236641cd83950cd24fb26c0ccd31b420c9c39f874d0bae50846c053fd84fa2efc6fa427b854609ea6fac5a9008a31aa5dfc31d063633ea13ec27d177e0aec3928cf6977f02dc163839b057637d418d812b177e2d1413dc5a9008a0eb4133827b27f92efe1cb839907362efc1508b529beb1c946ce427d84fa1c9415d8df484fb0aec2298cf71b3a16a4022831b04ee0eb413e543d9a9e057a17cc13305f109f613e87c885f319dc255427d858e099c1cb839907362dfc5c58b4505f209f2a0cc3f7010d1df61528d0f0efa342a3e3c2ff0fea1f1aa07c51517651df6648877d2832346c1cb8395281e348c10a8388a81f132c663804d281d506626184bd1a5e1c9c691540f841e467a705c51509551df6648877d198e2fc61cb83951a711df668382c7065a0e6418b8b7e8ea71df441342a5854a32449ed839707320e6c185935d061a00942c5867f056e340c68d8d0f198e13143a383970ea61cfc1cd8395071208548cb8d230e56114c68b851517e20a845b84dbb83420fdc92742a585e60a942d485a7281d0a96a0c82a5287a4f6c6dd84c5099e509c7054dbb808a36ec19382770fa220948e94dbb808a31ac1cb839906420c3433f8dbaa87b4f6c1cb839919fe339c0228cfb287a130c635cc6b04ed51161a88359178951062e393f68cc316ac3305427872e0e6467f5419854a4f6c1798dc519b60104a0c942704ee19bc26387cf2877224c34e542785e6503aa0cc327281d504e0f280dc854b0e5c1cc935c84fb09f4152887aa7d74fac452540d869e0d645475409858e501613c829ca7ef19a42fc53f580b6021a9afc4c30d35378e366869a9b170b1c2eb827900f20a726bac017003e4f5263ac4c5078d31ae3e8838b904a0f1a163c2c728260e2c63a82c71936117c9fb438b98ea509c1c58c6b280a502415c8d5c98d731d416394131b150e2ea138c750716502415f8d9c871702b41d8940d284e31ac01b807918ea35d42ce8265058e4fd41c5861b28321f543e487d10f9646dc3c388250ee2378c6c28dbf289251149ed85bd07b60f64a11876d010a177c2f08dc502fa18cc236824f02621d5c113935ea81b)))) (q (q (ReplayFast.packedGroup 6 0x1c9423340eb8eba46a2008c05f0b6a01448d683ef08ae103c20983fb0922123c6f793ed076202b47098dff09b2386463e8ddd0bfa00cc02e85bd1b7e03ac41f882d07b612743c2801081d720e407544d9815a15542a985570a2a30cc4f68c3914de30f412b80e70c661d746ee83b109b2314470c85610b2e17f4436884110fe19d4986478584ca3482250c2cd052511b6392842999f20afc66443d78b6a0d949208c42839b145417c416182720c42075c5fd1b7e0afc68e40af9042223412980af28c502ce3c2808480bf385402f91bd1b9d017e0b093ed1c0a017c25e87271c41017e059805f008a34a2059c5a91a51017e0b093ed1c0a03ac0cb805f025204b40998cf51b3619fc188816d009a32f4a2c8d2880bf3854a389215078a2074a398de502c215549f68e050766154c2ab805f186627b461c80e907ae1db40e680b3016a27a20e6c5530aaa30e4075825318aa48643ae848f187906763e088790ab5017e70a9471078a2074a398de502c24fb4702805f039a03ac90a825302c236d49f68e0518aa10a428a846d0ab610744368c85033a1dea214c0eb04a6212c8db816127da38141d98c551be651a46bb826901d210a4254856b0cda19dc1ed8d9b094219d403087be894315542a18b2f070a2ec41888139166d10a61d984a10851017e70a921501d636d402f8cf50342107464240af8eba188202fc16127da38142ab8555186203ac0bc8e1528e637941298c55029202bc02f805d03461e943bd81cd8a2e303c71040af829203ac2ab8555186205e44ed9471078a2074129816127da38141d98c550eda0734a3b81a30f4a1dec05880af13d327a46f954778aae155461880eb04a651c462a942f01c248643ae8761186a0bb4602547580c617041ec547388064852214c5530aae0f5c1ea876d10f6029c21485fb088237ca90ac0eb032e155490a547181d6065c2aa83ef242b142470a51bd81d6065c621c555188538b62aa8553096a48e400f85852415310e2078508981f147c60749e9a8d235da365d2570da9058607581970e7a1d2c62140eba42a37cc0b085fd01d6373c3658e2113d2381428a84bd28de46f4716866f09560034002843323c2221a8ded1bd1a5151be2fe884d109e20e441184330006221a8ded1bd19ea03ac6e786cb1c4227a470284bd242a37cc28a81610bfa0114443881d2372212c21982f9016e366c6bb93138cfe04e467151bd81d6373c3658e2113d2381425e8161008604b444388270f46057469483211b6927a63658e2102c203ac6e785550aa60eec9048d9b280e33d402184cb0256221c41387a302ba0c6c694478b80d6482a365c0eb1b9e117465e803f242a37cc05681610b4217f44f48c550e4e38b49898887103a208c41091b9112622342198cdb0c4218cc6da878b1c0a19bc28e86950d521b2c8de478b81d6373c98981610b4227a42aa855307764824a03878b1b3633d418f869ca627133c261931319e903ae22a80eb02c2186c3a2873d0e5503ae2da80eb1c2a0d94920946d8b6a38ae028944c9aab15542ab946c82c3058465e845f1c55058671592151be603ac11f85550e96154c2ab81610b62116c71084571b9e00fc9f68e050a2a50ec25e8cf51c2a06d46da8c8528de0fcc6f2927d1aaa0d0c3ed8bd5065a366aa37d3ed1c0a154c1e08c25103a1414425938105f2366aa36c06b08020f9aa1dc0cd046208e42a9814903da085c28a84c11661058671581610e5238826a7c66f2876208a0b0ce2b02c200fc22b8dce82c338b40b08457262638b46e784c90b4a0f1c40e884b237248546f980ad0cde14546df842f0956180c09892151be614547168dcf099227a462a873d0aaa1d2c6a78e1528d71b9c2834d4f8aa6123c2488c3d14de1d7412b80e728c647a20b0ccf503da133469485a7064e353c0b04c8d991a209aa34c5530aae032430b8440a8cf04e4a32c67f0621518e26d84d908da11ac9025455803a0372989d4071c091e2e2aa8553094219c470292091b3503ae989855128ca33d4a318e2b0a7e155c222845d08aa37cc65e8dcf0bfa00ec05685a10f160f1c5418ad3104e20843c7888d0c424afc319945481d303a4075876ca8cb4a6c989546388b64c4aa2ec55328b951862aa855325b5517e1b68388a8b704e40b653138e7a1d2c9898c438dce310a966c25701ce4b32989d31328b5517656c85431505516e71085531556150455353139b6a4c4c6948321062a33d46cd820f0cfe04e465e831128b30db415c8d76a62734a46da832102d633d2621c5550a16385259bcb3719e9305e0769312966f0c846944adf8c5212524f4cdb513d251647108adf1c4215542a985410a8e2cdc60b84591b9e1e2c1078cf4982f155471085410aa6151c59b82310472085ca038165070e38145db8c17097a12fc1aa8dcf1c5a385462185b50a0a46b256fc5550aa6150456f545988aa373c4f4878b19ea501c70284c30e4e38b2a2bc40b254527a6a2b89e91b9e1154a2bc5530aaa30e43a2873d046208e47108543165e48546f985151c0a48e4a03867d042e512622f872aa42b11242238cbd289238aa4f4c9e9181f11146f949e98a7e154c2aa8c390aae30c44f48429181e30ec319845b08ba38ac65e9215007e209c3c7942128ab1d740689453849a5146a07855c981f155429f926905da303a762cec502b5) (ReplayFast.packedGroup 6 0x4b6c66a4c3f8f5a0efa61cc3f11b95308e64c946919592cb60da923a93db0c3c1bf49e986a64d040d249db9bee145470446c59d16115c652400f801e111c3624785a7da33a2362c7850d8a003ca34885f857a34123d6d34524411e163628d2c8e6b19bc34d40618aaa155c2df85bd00c11bde0128166802300441f88ce08d8b003ca3486c50d930afc15c8d7a8d8b111c00746018272059a2efc0a7085202b40558d6c8ae70fdc43b40619bd249f46ab400f8ae6003c03087271a5a36e402f873d0e9638c437386cd0646291a059c3f7285901860078455057e017c2cb800f00c2177ca03805f1a2234743938d3101661804261866f1145177e22a803d0bbd18063668d0c8bbf00fc688457388b6003a214c60d056902ce39e874b0dce02ca1ecc5bf0b7a07ae680927d1a2902ce1e180b307de49820bdc2590ec20e348ee92768167372c70e8dff09860f1a030c00f08b610a2008c5550aae0fbc1fb83e700d63172007c0cd00be155411882390aae00440598cf119ca311c10b8cfd076202b42cc800f19ba00fc26483c7103a209c40f91a323721e243c7877119da18dc03084330ae6180430183d919c249f46078ccd18ba016c1fb81eb0eda4884043828302f61b1436686c90e6a06921ecccfd19e2337406682310472085c0308cfd19e2337426483f1019a08c411c82170aa62cc46128491019e29ba030c6370992166401f83c71046224c40e91b70762311c2aa85530a2a146467483bb2412335413586710bbe1b14364887b0c02109c440885f0dee137426f83f100c20f6237bc5550aae150c59646378aaa155c2df85bd199a49f467045df8ce21a6c18c8cd885f30be461f400f99fa017c0078cec8a2f27a417cc5431669003e2cc82f919d219bc25f840f0a2e33842de800e8a2f15542ab83e50b72003e00784570bfa33e217cc5550aa648e425a857d03cf005ca2640b3802202cc3a2873d0263115c39540b385f2004402f8785280e27b41d6859b007e02cc0988ded1bf212f433783c7103a079c43d82651a31079e2aa85570b7e16f46a2927d1bb104c601f805f0b360eb4a0385550aae02b431b8c4f1c1a079c26483f7114e04c440e8827103e46dc8d191b90f121e3c3b88433074207ac28c85171bb649f46a485bf00b6334c14093b10bc2177c355863502ee1b244ed45178b7a017423585168c6f00fc25e8dbf23c20f1a0f3c05f0b36501c2aa8e0d18f613240da8c0f078e376c40f8771083a143c3618c6281670be4008878513da017ca038569016637b470680ad0bfa18043018e0903ce1eb463d41e7807e166c26483c7103e1dc44138789103a46dca038c4f0aae0fdc0f380fd0cca12542018ddb00ba145e1ed85e1010e1b1436494032745079e2648131007e166c1e388270f1e07ac1fb881f0ee2313c06881e7285250bc36286c900b24812098c3f70b36015c61c40b38ae20be4008878513da00fc02f859b097a0f1c40e8827236e212c3c780b3189a37e46228c7907ee145c255800d001204bc09886f70c6e07ac6118c3981fe50ba611d35308dd07ae01f81eb0202034237bc5530aae337c6288c228a2f0fdc626803f0b3612f41e3881f0ee220748d191b70ad215542ab86f70a2e30e466f8dd924fa351402d8cd305024ec42f0942f0bbe1aac31a81770d9203fc08092049873313461c4c518806376261cc6370dee00fc2cd84bd078e208c44985710d2a1b14364887f110221b461c821d0ac1311600887ad0f0930e6406846e8e6b1ebc39a47ad883a06d439e85550e961eb2607c5550aae515a059c2f900221e144f6803f00be166c25e83c7103a212c2b885690e7a15543a580ad0a2a12942558009181e34c40598c8b036a10743d6c6e70a1d02ce40f8771104e1f4c3c4803f0b360fdca1487d50bbe02cc043875706ae1eb2607c57100220be43c289ed097a00fc02f859b078e20744258515095604c4252817d001246e4056842f1046224c60786950b360f1c41387890d9a30e40cb941918dd30e636486cd0d861554287849107de154c9d68a1301ce095c2b0808710da31143bd4c3181ce4c02607c695036a1554361841d0a1d27b602f8dc31bae27b43668da6801f14541d88dbf107620f442787c5001e12aa59bc5550aae16fc2de8d3f24fa3702059c1eb020202cc06849ed9bae501c6e384bf0a2a1cf43a586e713d11e163c28dca93d3154c61f49db8a36146490247858e96004439e86e505f2017c70e87850d9a36ba41fcc7d105b01742de83f10b36155c70080fd285d1efe2aa85571a9a49f46ee47a58aaa155c6ad927d1bd51e1670e803f0b36154c26483c71046224c3c28c3f0a861a5459a866d0ce219bc1c281611b1d1e16264859b0aaa154c1dd9209027612ec336869b1a420c746c942f980220be2251c125092911b66408d551bc10be617c803d1a490be6713805f019a0be42338e130e7a1d2c20783fb8dce498217cc2f908ae373217cc785280e380c33783fb0b3237c405683b1047e1d2c26183c7103a212c43d85fb0c0a11b46b982f90956365c094836d11420d0c185446da80e380c1d885550aae128c2138c3087f715542ab85bf0b7a354493e8de0802311b400883fa8947128c3b687a51bc2017470984d919011e9602a85550aae49f41f38d51080e016c640478584ca349226cc555036a107428443fb819a)) (q (ReplayFast.packedGroup 6 0x4a32642c5550aa648e425a857d18cb005c8d647bf8aaa154c096812b1a924b6c69b442b808a34020f3c1e718ca10ac3df83211b4e4fb4625c4c51b551efe21593ed18ca079c0ae8c850f7e371c2608dcd1896372a3dfd3ed0082167426287bf1bfd321621593ed18ca16740ae8555195213146ff94170d863212654cc65008216740f38dcb04ee32f43618ca8997b1f2c3b8859d00c2155c2f085dd07de19342514ca98aaa321628580a30a0d10ae63281e70856375c1938dd70e7a1d2c2eb86e7283e369a215cc65008216740f3814902ba01842aa85530aae133c9268e1d0776482425a92391b4604a4012866d0b160c6c2208df9282e1b0c28585070856028c645442b8b3a09941d7805d04ee1f248db876d10f610ac66f4c6583ce319468884cf1a6131966328c77a7da34723dfcdab029231ec92087be98cb079c2628d109897312c2cb845b1ba5312e6398035029249046d387bfa476068436188b683cf079c2be92390b6a115462541e788aa05243df81e707ae312e6258e27098e380a625c4cd098238320f3c7bf0aaa154c0f384b48f7f1efc9f68e13166f133470e47bf9c2613046ff47a58e7a15543a5924119791e2e9f6814909820f5c6ff415d82ba07ae2aa855703d515be2fd85fd18aa35120aec15d0bae003c64280110aaa155c362856f24fa37a415d820f1ad60484922456f8bae0574008800f190a01346ab82bb1a661186090820f23910a8e10791a682bb15542ab87bf02ba15bc15184c7098a13043d2846124fa34fc1fe85b50ccf510c1f3456f8aaa154c9f684b524721e9400f8585099a133c90584619bc237042318461190a0afc6f4415d82ba15ba31bc6c324750576096812b0c6e0a8c344815c8adf15bc63b93f1195115be2b78d288c6f15542a98129025a12ec15145e3841e4d2a2b7c407106115b602093fc87b31fb4135887b05fe17ec6e4419f841e05aa030c5b90b7e16f40cf8c770f1601843338ca880c316fc2de806107b20c84654415d8aaa155c0ae419f8b7a16fc030823f0aaa1d2c2ab85d7195218dc3d2819f00220f6418a866724fa0d0c2b1c7db1a6d067e2de85bf195201e40a49241034216f42df86370f4a1efc6258b3707ee00e40cf85630ada15bc2a9855727da48ec15186c3098a04b41e28ad315b22074413881f01d21e8c3c4877102b6021c2f181c90a8601643ae91ce989716f42df85b90b7632a431b87a50cce21860a483d68ccf01842de85bf0bae003c0088c8507b20c543b78d888c6f018419183d88b7715542ab83fd07c9067e2aa8557189649f462440618b7a16fc03087be82bb362493e8d3680c316fc2de8ca90ac60184a30815d18ee067c0a49241054616ec6218b368b7704b42628dba854715542ab8d4924fa376a0cfc5bf0b7a01842eb800f00221dbc642419b8aaa0524920850a82bb057403085bd054618dc2df8ca90bae0fec59b94610b7a303c6ed8c650cce04b462585bb0ac615ac2b6856f0f3e0fbc1e2924f103a209c0cf819b10961e8c25584a902be13840e488610f8203a42ab8baa8f3f1554284415d80c251842de8c0f1bb60a8c31b8c650cce04b42b185d7032e05743cf882307f60f1c59b43fb882e1cf43a5867307f531962de85bf098a131c59b86730f490a8e0da8cd280c3018431b82a30ccf01041ec42a387b2018431b85bf0b7a32a42b185b90aaa155c13b87d10f0e0a8c93e8c0f18ca068467a42a38b7e16f4654856304ee1f2c3b887cf10061f443c386670f921fb40308d050c6e15ac2aa8c4b1b1204ac17f82fd065e350c63b81a102b248ec28481c70d860fbc2f1836101164ed43af824b01c60a8c8c94d438b7e16f4694c2951a85341631b874b0b7a1cf42eb81972482303c6c480a307b234f493086e727da19cc6ed84c5166d018611f874b068216fc2de85630b72175c0a4800f07b232146698197036a31dc01b82770fa21e1c67a8d4300c234a41fb8d049a53155c043808b00aa03f414982e7092901862df85bd0b72175c0a483d9032e06d463b803719ea350c0078c8507de021c02a8293059a35ac15d845f00c133d62aa855707ca482c1f78055010d31de2aa855718ee49f46324cd38b7e16f42eb814907b2003c642855519a6142467a8045006e2cdc1fe93d118ed33d61f7856304ee1f444128cf51a0b116459b4cf58ac60f0a669c5d70e7a15543a58cbd8dce142a654c5550aae36a493e8d3a990b15542ab8ca898a3065c0b64c4f808a5052140c5e123620a021ecc5550aae0f62623d4071b560c543b78d8e906315542ab92a28f8b12f46e547858f1220c2362c00f08be1b122ffc045260909fe7458ca48023003c647801108be33e2008c00f191e313c02f800f191e09fc0088c5084ff332413285ff04fe33f4623805f0c6e16741d887c5104a1e1466e8c4d808a0f0a3c2c00f08b2323a13fc00f191e017c13f8011189a16d466e427f8bfe017c664859d04ca18dc0078c8f0f0a15ec2da8cdd075a01141e1881d104e468c43d87d3057633444238ccd04ee02f415a82b3058a0db466a82f704fd31562a98557017e11022ffc5fd0bfe3394a348cd0989b0fbc0088cdd009e46b23c2c7851992003c647805f189a314622c8cdc989f11246724c4d84ca167431b83b3008a0f0c40e887b0cda207c3b892210d861a92623c5550aa619bc3388c4599d2) (q (ReplayFast.packedGroup 6 0x366e095856e9b334fb46ea41a984a606a26c4c253243135ee1279302917b183c45e4d778b32378a13dc2a504f518de2a0863698eb010c63a4435863a10d269ec0411a7935b62cd94169ad70c849da4d67849e4c92634c5c318d1246e126891a8c9f150c3274d5782324dda230c04108c1079e26081e6815f166c0574d55883a387a2bac3970ae9353601f83c69a9309549774d4584ae4922626c5a9189930e60c78c3898d701146354d438a9a4e4a69fc54b25b12d362a68b4c914f0eb44534d3b8aa6465a2b9c59b0ae534de109816e9a6704d40b74d29809206d40b64d058b3609f2680c6bf26b533d62e185c50ea90cc6355833099df15749b284709997075c29c4cbda28644f428a913a99530c841928e789933161c2bf85f8992b01cc1f34c89846608ac10b44af803e06342574c798c1e1102634c6070b56164a624c5cb07d1311e037824498730a2c1a14bb782da085a596c4c9099e3f3a4bfc97f063a0c6c7db497f9f0a0c9c866427b84f6328a48ed3150621246e2a1855c90c3246c48e8592907f2a2c0a98b34905b151c7e347c78f8e20b45cb814f158920b60ab815115411f1e53e8afb02a62c5a3e2c63301ce205c40a8799101a226497881088f7f19042c947a381ce18cc238476f817a0ad2362c73b0e861caa34dc7630dc919d68cc81b88c9f07240fa4637a4ce4cd42ad4571849a07ca0fac24d03e915be33882fc8ac71d64129932d2745127e193831f1a1102be1f892928017002c05793ed093e32d46ff84550bae003c709943b088637ba24fc459015d079e0968e0a815f05741e885d70016127c0f3800f0022501c0578563052a108a2b1ccb51bfe30e4030855708ba384c3e2882d1c02046c63e44d98a8629ba0f3c1e7052a02ba0f3c49f001605741e885d70846079c005883f02b9127e0058dca885b04b49db400b885a002c24f87251ba5129e020943c893f002c2168d110b3a4fb46e380af02ba0ebc030849f025a099415f82bb194a359c05e82cd108e0abc2fd836306da361c33b831b0f8d127e2eb800f0022329409082bb1ace126e1079244885b21842da85d71c5600421fdd469057632620adc36d055d002e216800b0bae129c24f84d9085a0fec005815d07e2166c03081e7008604b41e28827103e1e8c3e9877108c2178424d815a89b3136400844a782ba166c2eb8039094e003c00886c519263304a058277062a0aec64e93131931129e01c815d07e2166c0f3943327f1127e0ae83f10b36175c62c8c61001e00ec23081e7265d056e0ad835702bd126e3938c9303da3492216c00b1a1a328415f87251b710fee00593ed196236ac2eb800f007605741f8859b03ce0f1441387d30076126a005c15d07e2166c9f6800b07f6079c02183c5104e1f4c216849b9a3a11861908276885b002c215d3ed1b550fee2cd85550bae0044a038d1d008a311c13b941728161b0c63d81b50a15002e0ae85d7001610ac00886c51a5a36e41fd83150ede367a215c00b0e4a05741f8859b0086079c1e288270fa634b413b83211b710fee1f8859b0aaa175c00886c51a5a011413b94170fa21b0c3c3850b032e06d4a118c8883d31d649d0400b82ba0fc42cd80af00c2155c2eb800b03d2004402183c5104e1e243e983fb1a1a0484700841d27f231821fdc27706420c6c15d8d831ac60db405e82a3859a0aba0f4c3f10b3607a462782a30072136463042a387e2166c03083c5104e207c3c487710bc21b0c91d84d9032e508c63041e987e2166c03081e91a1a0efc413881f0f121dc42f0835709b2318401c942283d301341f8859b00c201141e28827103e1e243b885e105761b0c91d8197036a508c2308c68801705742eb81e7097a004402681e900160fec3938db3062a0a8c6cb43fb8e4e34920f4c039008a318469281b5042205aa005c3f10b360ebc030855303d20fec8db842b10f6002c1ed849912fd10ae2aa85530936127c5db43fb903a0f0a0f4c59b0bf617f462a8d19282e09dc361940b165a31e2057c15d075e018411f874b0bae02bc0078011192a3404a0382650b3a35240f483fb085a0d0c3ed8d370cee129c69f842b0d8a09dc6ab87c90ade21ea253c5d7015e3534008800f192a501c6a483fb199610b66ad84c3097e34fc2318d5087f70fec2eb80af002234040f4859d02ba10b469f83f108565052216c5d7199635321fdcd4d0bae02bc0088d0103d216740ae8d5b1a761b34a0b8d3f07f60a720f4c1e91ab60c8c69d41e9847e1d2c69d8343062a158a057c1e91ab602bc3938d5083d3079c0ae8cbd1a7e0fc4215859b078a208c4498ca91a921efc6a6866f03d2493c34d81970c6d07a61928d3a815f079c0ae8cbd1a7e0fc4215859b078a208444688270f46207442591b9195235243df8c4919de33d46a28515094e12ac2b88675086610b405a845f1aae02bc0ad81e928c6193c3104cf583ce32a46a48cbd1a7e10ac0ae83f10b360f1440e91b910961124677c7bf192a334c6a294691a660ae46804cd38a2a36646df4cbd829235341eb8d4d0e7a15543a585d7081e51aa654cd4d195232f42078d3e997b32a41f785550aa60eec9048d370f7e079c6a6859b08564fb491c8d5b0cda0c7c946924f0d8633ba654c1e71a9a05746428d3f0b3610ac1f88c851a7e15542a983bb241234dc28393ed24721b0c6ad866d063e) (ReplayFast.packedGroup 6 0x537ea6f94f4aa0f04fc25a54df86b2537aa82c2a1182d3ed69cf85db281d1d462ed86568e9f1d443a78fb4aa073efc2618fa88ae307242a18570a30f16a48c3438d8ebe0e32956d2ad0ca53cd61f98f34aa0309b414e482d82a220b2a7fc5bf261d53f695892d0a9f70ae482154f98ebe1952a7bc3b7076a108aa7acb0f069a2a2aa79c53d17fd4d3e8eb934f26f953c61f98f2aa9df08cc11d80cb233153b63f08c708ffb018c14143dd87ba13f23f3c7e70ff9091e128824714414a4612c8560a29f1d443a7914f25220a4aa75d2a502051b2e3ac86a90d955386a708ac0a9d3051425c54e79d420fcc87754e5a9ca539c5328357141d539e1a98355142d53965238a3906b22822a71c355069e2cea9c1c34716a94c0e9c1930314c94e0e9c18355069e28d29c1d383148d4fee02380a494a329449fd835906a22922528ca65142e0d345284e13848e053c709514987e64522a70c3571725526679983f51e8d50b6a4c942ca8970fc4a2554df94fa0d3c53d54dd838e07d2a6dcf63007a3b52883d0f1220e0fc487353538ea21d3c09e9352a9b3144408654d7808a01047d354d5827605a2a69cb99170a2e6c9338b96a9a319fc18753fd95720d3c56453d3a7fa4f4a8a7c071229d533e02e805b20d5533612c824d04a629f2a65d1291d760fcc8a15325a64a4112a64caaf0219531e30882b6a98b150c2a38c24a98716b4a4052d9a5b22e72a60c5cb07c9524e2bc9492a97f40b473883f5208952f62df906aa9770d641aa8aa2a9730d545e854b78eb61d7c61754a98b565202a49c57b0c952fd60e481c717e94cce2d08dd48497092ca49933303dd453e3a887430e9e1ceca545133a26645f41f8914ea96b02ec05c8244809f013c06e51b58ea21d3ca4e946b236952ce009801501f552c60a0836f061552be03783e8a4371aa41e9921b09c152b630882b2a6af0bd49ab54ab818a0912a54d2370525529e26288a6a94b0bcc8eb54a384de09c44e0924d1335528600e83e89bdf37bc48d549f86a22ceaa4ec6110561526e0338194a933053c0a98b0a901709340e3939f10160d9a936d299043e0544936549787a615849b292f6804300841f45495813e061c913549384960e32a48c35502f5523e2c2858b0c9552361a98a46a91718a43955489880613f2a43c1c724215216119837ea90709b4138833ea903170c2fc47bf8c8a1efa94bd297034551fe350872a9c3f05dc12983491c3d37662ed8dd8a8fb062404f8503244d51ee13883bb0d12164a6ecc34f1bb151e618f9002a533094c0a8929924a951de81783f3204d51ce33e86a499df0f44677547181f60912454c24d14411fe62a5853a84371aac6ec82f50d9622a410d87f9066107d60fa855aa7e313ec9f884f4a8d70304159546382a60544572484381da06041e986ad108551662a792dea8af0db415854558eb21582a26c025003e03ea8fcd1f90ab550f694c855a868b064c1a2543b8302137aa19d43b28662c12a1dc14f02a22ed2a19c15316651eee3dd855ca85b2be40a88b7ea833486458541f5a3f207d2764c05d153e1e163c2808483f307e476454178e761d24373541587060c42a05d1bd1b8920fe0cb814f107d210e4218470a807126426f53fd86b20d345ed53f984a64e4a9f8c18d09713ebe7d38faf07e23f225dbc02503a62eda9e8c177160d4ade12692b6a76714ec29a81db24591e9e0a787a6a73f1d742b04f5f8eba15624bfc97f1ebd1e9e12387a7034947068e0869ca437088c23847ff8ffe4e7a75ed21b1d79407e1fb83f5203d02069d98080a76f01141e353b586f209129d6c4590b6d4e4e3ae86510ac11ef63de81a4a6b71d8458353538282091233ac5810afe19d29a2c19306854cbe00f80a4a65b3d4472483f51e6d45463ac932c9d8f3b1c89a83f322a14cb612b8561233a040a6e2c5c11b894b0643a880d0ab2158429f821d25814c967e4831b21a948960a092249f6b04fc25c4da59f6a0fd47ea42199d7e44b41f9914683f33694730831b1d2107de0fb821903f14c360e3930582ae49b2981ca49069628e2980d301260628241a58a0aa6070d441ab8a34a60329445238349142d4bc69788a4717020d4455652f1a5e20d5c1a58ab8a5e32f6c1a48ae2a5b32b241ab8c209ebf40cc7af831f1ffd473e05d91cea58f012c052529380ce13f2946c7590d9549de2a5872aa49b07841bf5207a40e022a8c3c05b1ba93b266d28e789d7b3af48c38ea49d633ac476483f11d55492603984eb07d548961b78310a433094c35581770eb2158443887a90ff622ac19881a5063e1b4a90ac7810109482e7d58b2d1fad0ca60a98693065148263ac920584a615828f0c01328a9446e806911b1ccd473e10080dc9bd301346f451bd8fb220bc3c14dc9802a37228d8ce7907e640ca8cbce7120460fcc816511b87e6403a745c0351cd138861b982b49c3f053c9d44e1587a61382709c1a5043e07ba702c2591c09382e09a81669c130fd41fb911a9c0b1d84700d2c7253d37de91480849be71b348bc4def8df2489237dc6fb10f937a610781671bcb009406e46cb8d9615826f1c2850685377e14292e29bb31aac36a4dd580723752206c40d00d6362a6eac0851b9f481c43b465190e6226432842db85b6192a6e4c01d0149370609e830e9b7701ac1f44db59bbe0f0a6cfc7530785))))) (q (q (q (ReplayFast.packedGroup 6 0x46c33484948a4f0a8c15f87251c4511b61ec8dcd07de11b464088311bc20fc414d805e88db0fbc2aa855707ee0fcc02f95a71bc10f6622c8cb9057e115c71142a3854635cc15d82b92b590a8e71385a728d237c46a78041064e0a8c65c82bf015a388c1ec8dcd099e4c1c6a643d98c1a0c9c020812b2b5e169c13292c528d237c41d887ed0eda0f644508d5100c6016c23643d986c60db417f8d968547389c6a78327025651a46f883b12b5e169c05e85271c06365cadb87ed07b20bfc2dc888706c60a8c6a855b7864e01042d392c49c0702f4193804128d237c41d895af0b4e09941b682b5055e17ec2c182cd1aa2221c43d92c4910f15542ab80610b82017c6f083ff07c9149e05e8e271a9e0c9c02085a71b9a133c2938d9706da10a444345279a9e389c2678327008204acad785a70a4e221e7119307110d149e19380410b4e10a41b185269a9f389cadb8cf10b4e117c65c84571b9a56e46a794071c05353e2618d4f1a9956e61918db2a7d7169c9f59536ab6f33c471182bf197256d605e95b3841e56c6090934aab5b32e422f8e22825704b409595acab5f19c433795ad9b2e518470151dd8cde12aa7c3d1dd1f1e130c7c351dd899e1314869438daafa47741c655ab81ca4de2432c6b309e921664328858ab530e6c3238754a56b093495a55a78b8e0f92ad1c54b087d077e0ef95a2ab33011cacc518f8d6613fc8c755a58b6a46b400c8592ab47076c01752f583c24bd2384c7050e12164aa45c7652915568602891ac8def005437b559f8b8a1adc2c953e788164f9aacec40b2b3701240da80a4a9ab081ca6a5599817e00ba433d1b910cd565e09d802ea44f19dc17e408d811a489aacac5fd0865564e0198084816716fc02d881d0166468c9ba55918c66151ca29558f8a060222270d39f26721382ac6c6a10d461efaac5c3990d6a1d52ac4c0752b11561e35986e6a30b46141495099ab0e0c9c18e8f829d07426484e83f51d0551de1118102a03f3cac79983f11e8d39ae735901f28ed56262e983e89cd739d473483f11cd513ee35d84faa6e30dd49b855879eba0c7c7fe5585a62a0c32ac1c6850d021d52810c4bf204140ee261903aab0313242678f648cf719ec33c8754a5531c0c1bf4daf81da4aa26d6cdaf1b5a0912abfc81710ea4c7a9b9c7330da94d062d585f8a55f1ac435785929acf09541a693411acd4a063b492810d5e1a84373469b8eba4aba2f7c24f26e5179e2f385ee87bf1c0437e874109fe1a6c35193f107be4792abec75d263d55ee14d84f08bdf17bc8f255798ec61caaabbc757263e21c443988ab11321b443998656811742f4885831d2029022635984fa8003022c00080888a6314c42a455758b5e46b2ab9c3e5298255c62e78754aadf33d42fc54e78b6646b28a4d12f22923b0287bd4e721ed55b60b28163073603d412281d3177955ae13682e0aad3488c170556787720ed4233556580de0f9aab1cc890379464e12a91928f8b09543af87c523251f8e31a86550fc60b2a3a8c7570ea15586150880ca39b061c0dc4159808209dc8e68158aabf0a6c0dc538f84da16242c0938eaabb16b42fc8585266d4ef633e84b280431624010531781ce4ef25dfc353069a2efa7dac7571f69380614a81b88bdb1d6c12c8e008bcb17b42f291e4901b305c98b880d0fd1556e005805ea5db1d7c97683a4885b16a4262842ca5732ed45cb8a3f25722eaaa29c75d28a550de2e19436aab3151c2a08b1a9173150445c42db8c220b6aaa2c5a92a8954ee108953aaa3b186ca8e4247849e091aa54c65b29514bde31c92f6895f1adc2575557806e1f52a2cc70128b14d1635f93449a871c246a14d59868e356290ed4f724394a4e0359292aa27544c9cf529788f231227f5c2bf1fd13d4612992969dff3bfc15f82bd1fd53bfe77f82bb1dc939de8288e771ea155560358c48aaa7170c3254869962e150c60848218b660f3a298c8691041031e063853103c517fe2d485feaa7f554ca9f8f6aaaa7130c2678f60a517169402184cf25161a7a781cf032aa50b6e2e682daa16b406415d90928ef316741fa805d0ef1425680d8f2305724252731ce6321693c0e7818ff3057a3bb2731c2bd057e398aaa9d0af1e920ae482355518b9611e4325543d84a650f2a7cd4f925a1391e26483c69c7b38f41f88e46a2a70fdc1f99152a9f34ac4a7c53ff816e4ffa75cc4c9097a3ae2aa7c1930a15553681d8f65098e413aaa5c5a520a555267c88fa109863e5a927c12d098a493aaa3c4c323e955162d0859b20a1550e2ce85a30b5244d2aa0c03923e9440eaa084cf098a440aaa0d0ef098e4392a9fc4c5208154f6338869caa770134a6a5539903a46e421955378cde1a72a9ad0211eba131c8155533849a07d2a98c5110a0e062427e50b59c6e0aec71a4ab5869e2ad273bc2b9216936c67248db11ced54be02d87789e070aec781552b80b654aaa96c5a30b2e4112a95c5a30ef154a67b181a120291de601b877904ed549e8cc81c0a40f21dc01c9206aa4b44b48bc84c322c5548e02184cf23e953a634494e8aa430104729551f8b4609daa8ec5a10385546e74082bb1ccd546684382bb2019545e1a7817aaa2b184432555138eba503aa88c24d29b951463ae9450aa1f106c14e550da3fa305aa85c50123d954260dc81bf0312141aa7ac3511785) (ReplayFast.packedGroup 6 0x123c4dc89b5029621b4439887510821dec3cb847108de05cc1e989bf0aaa13f435387410e9206744e587591102147406783b50776040c1f98f28937b006c01481f50aa203720fac9bd0c5223ac3c095671386033424382570a8226e4af28933039207d2af2c0cd11d601ec4ab838525fa0a844ce55e384ae041aaf0c88110ea15629bdc25726f61572aefc07b12ae18d431c89c7090e26e2aeec489137101ee172807aabb70ed41dc80d92bb3154423355d7abae0e1c4a355d78b1e00b41c389051256505493c49d587720eec4cf92f513a95756952864eaba71d740e4814f2b6d574630d8654a9ef238c63888f6a2971d642ac5141870e037288cc3b5076e0eec8a59119097a45024c6c7590eba281248ac25701d501ee171807a919b24ac638893c8fff413c8028319202d1e061dc83bb1ab9165e31980ea833b562c359898d137e06040ce449d84ae156c0bec8730f2e4cc20a5c53f0ab501ee173807a80fb3ed44e5407b938e4bcc4dc88eb058a574424a875d04ae01e431988cd07560ed41dc83ef02fa1b0c2fb94f709fe14142b091a910ba26fc48a89bd10e221b4439861b00f601f442a88410f2e22643d193310cae0f5406680ad0b2e17843d68467110a14fc3b6814b093a134a0bec3ef0eba095c31988cd0756272c3ff819726a226fc354856110ba21c4436887310b621043cb87a3266201740568033010e1e044de876d02fa127426f5351876e0eec0c4850109ed1ffe4e583ef0eba095c31980e7076a0edc1dd8915241221b443988410f2e22643d1865726a2142c26b8c7128161ffc4c655d191d6271c97989b92b9f039cae6c2570212572e3cb88732af94bce32495ca908b0f4c42292f2ab970edc1dc80f90905459e1da83bb2b91448e1da83bb22ce448c2638fa8a2cf0edc1dd916707e244fc2628fb0a2cf459c2628fceab93457c89484c322e5571e15092fcaaff1d84abf51178dc24cda753c3b5076e44c475383f5222d4bf699892fd182d463607c918caaff55fc8c955c5932631c44f555c385ce0acaae0d4650fc205040b855bf84b60752adec017002a080c0f155bb8eaa14bc6c855b9830e56e41a154b388f652caadcc5cf0d7e4f9295ac547256956de12685430f7556be3b185090dd956b62e786b327c9426623483a08c7f18fcaaa4d25a1323492304c6070c121d52a38d4b528e1565e7e68f63063a3e229dac335276955aea198a8902ae2ab2aa5c7630dd952ae2a5817095732ae4a55834d06922e72aa4d023207213147b153db831a4f6aaa2c67d0971550e3a4873b0dd940a6aa195452052165c81354ed8d421a8c2c954d3a08a1b348244df39be645d26f8c76b1be152ae5568347159151561a48b54a81f096cab681bc95732e0455c835317913cf679e84c31e950fb62e786b307d94f6e35984f8a6cb166c2df8db4958b064c1f64abd957a2b12627c5a9189d4cd63f091eaa6370624359850309f14c669b2957ca60f218ca6952d784ae51520ccc671063206621a2c6bf06891eb61fb87ad0ae53496692902a9c3709848e6421b8bb6086a70bc5d323d60a4a708c01d002a4f526fec123036e372230bc0c90c2e0aca6c8d583097135be2bd93f69a3f16142be85f899d7141443b4cb3a9da47aa232c46525ae385a232cd1f250a35bc675883108ca0ae46594ceba5ae385c3928ceb1c3535662648d4c99d7347c6758d5917e232ca6acd2d71c2e4a1415c8d6e99d7347c6ac8d9125ae385c1de8ceb042a20a43948e109ab30e5c1cc94271c363564193935d19d535669ed8dfd284e386c33784c3008a16a411e8397048208bc11b8399072a4d741858ceb02522dfc5cb8d591b594bfe3938466a5af347c96b8d6f278e0afc65952d78576347a962c55526314ab698a831286cf071c1b35295826a05b40b781ad2529489e2079252a2c70dbc1894e27897a389a881d3d315c5389e2d48d4c82170124acb4105820a0874085421b8eba086a1c8c39102ee1f02292c55d266a149255ece2705d628441c38a8305c62a5c6e68abca13f10f49d94abd87062af2797d2ad0abd389e1768ada9c47087496b88949c070abc06094aa9be31ad43764de98c6a37863ae940f2af937463ae931a9b9b092497f4db38a5212ca6cbcf9f098a43b26b9d1032a913596a748c709aa312649d14d4f8266489a69cc5e90be2164a13dc27b192116262c485810bf1349684c90c906363eb2687c5a90b3a43aa678c59b2a9532e687390fd098a3e62651c5830af617e2640c26f2ad517d62fa8e2498a71ad41a048878d6a4b8a43bc0a3037d210e77f909f20520ae47974831908620c410a4843872e0e544188d39194520c668780cd057e35949428dd08a4f04649fd446d826a0124699816d03fe47521eccfcb225a13148b142a38c72210a140c063050106662df832d0bc222148d187ed0506002417e412b8dc2141a058c0b11a4902d602891aa816302c42938cb88163221c6f88831190211b41ec8dcd0b5201141d682a304ca314c066845f1c4621dc40e88270f12353c09080872666065c1278de919e204ac0cc876d016a02c49bc4d4f80b6556c14b8d50910f51a46b982bb0572388c2298cb89063155c4188de10aaa101c9514831854620c4aad806300be018423683d91b9a16a462685ff103a207c8d18771050617841a58db29063107c2ab85271972)) (q (ReplayFast.packedGroup 6 0x4bd44fc43019aae3c0a17dc2390ea909d64b78c7112f9073602285a9039904be1da812f04ea405487385a9008a0bea13ecf3d1e5509d6475812f07760ed413a805719720a6c80a83b521ce0edc8838c4e84eb04bc13e831b04ea23ac7cc427584fa09d4139812f05f70ed41dc83bb21ce43f487c91052322073662d81cc84fb4054097c0290b1a0ed41dc83bb04fa0c5c18a8f63204640d481c8723026619dc4759043025e0734429884d28de1fd441c904727c63fcc9c382b500f60d8c1a3830084fb15a402b82fb0fae0a5413e47d785f615a402b83b705361f5c3e4888508a240b463190448faf0edc1dd91a30fda1d4c6a7913c85f7015c1968295116e0a6c838427d87763f8483685a91a9e0bec13e456980ae0ed43eb832d0ad11f5e1da83bb22420edc88a80571a9e1fbc3eb87530ad122962d286711a9e1fd4452935e922f1ad419f48b7876a0edc7f090691ada41aa0bec17d2af922060fb824929d520f685e831d22151f661dd90fc8e4700b41da801b077648f4aa4816f0426410a2b4c29520d104be1dc83bb206a145481c40578b1e00b41da83b700ae3af414b812f065615a4878906b065a0c3c8654569825e0cac1da83b700ae3af414b858f005a15a41f990e720d20cb418790c68ad30ed41db80571d7a04bc19582970b1e00b474c8e7d065a0c3c747412f8ad20edc1da80571d7a04bc3348297193200a42c683b9077622dc10c872307e6447c8908dcb20d2116c3a991290fb2145441e93e321360acc15a82d125ea1c0c3b1958b13291c8e1db8057076a22dc10c85691d7a465c14b83bb1d4a3ad473e88810b521d4c3ec8825078e12f426194cb0e463b0245bc569076a0edc02b8ebd232e0a5c01683bb0b4622dc7528eb51d3239f44408753057e1f648d18e43104a1f241e38461097a39646a994ca916f168c01483b507e6439c834875323461f2415f84611e5656cc7d34569876a0edc02b8ebd232e0a5c756911520d616a42b49147057e3ccc22e83b7077244ec2fe83b5222a00e41dd913d228632f425e946f078e20748d191b926ea10cc2b5800d095515a61db906b077644f41da9115077244ec22d845f22863ccc25e8d4d103a468c8dc93750ad236fa417c5bd0f591476059857280af04bc1da83b712ee015c88a8ea5204600dc28e827521ce245c1a98355116e44ac1da8297105e439a28ec3b512ee163c016898f061e431c18d82f512663e9a02bc12f12ee163c01683b507720eec02b9035207214744c7830f20060bd44ea8515208623acaa489d091d700b400d8d368a3b04bc1db8057205a23ac4408977202a245c1a9882f06aa0a5c28e9044922f04bc03d807d05da0bac4ce88ec8beb083c06e439f8d6a17d202bc12f00ae0b9c17682ef12b201f44768917102e0e7c43a872f2521245e176938500f90e7e072807d102e203c3cc91fd05920ae46a44057825e2204475895712ee275c02b92f300f60b9414289cd11da20bc98b8633057e4bb202bc12f13ae220447583b70776255c63889d312ee16a44ac8635133a23b4175949500fa245c3af825102f20d4c1cf89e9101e054c8fe942f00b6015c165499d825e25644eb80fd05e2476448b824f1ba1255e2c7802d00360edc1878957219626744da8c51284526d63c48827189926761dd90d11f1213144e849578b1e00b4187898f12ee0ee41dd831b05ea27544ab95971f723ef428a87271f8d255e4c7897705ea24ce4cf802d00360e140b748eb9ce23a641dd8eb5025e25dc2c7802d076e0c54747830f062231c41b189d313aa12644e8488180720114738482f86a60d1c1aa8917131e221c4ec47fd8986313a3c0c6350c66279c235d2f312d50f066e7808683971d0439b86e8825f22041db83b5084619a41f780290b1a17dc14b846b05660f04097909b05720aec795845f225904be1f7888107820ee41dd8c4d103a46e40978eb51d0e3acc75d81758a2a4f8a097cc4d104e1e2440e91b9234601142ff826507560edc1dd94cf010a021c127878105720aec3fe80b727fe4f8c0ba876d01ce383c8af81cb025e4de23fec3b922b2117c79c4175849e46e41d583bb016e4ffc9f1876d01ce145428d81751bf64de23c0d08f214641741a487538b821ff21e0c3b507720eec81c9023206a410c738923d1fe6145401c83c1016e1814a9c446b87de0ed41db83bb058a1e04235902d20463f84738923d1b8a00e43a983c088d701ec16283b7076a108c2eb83ef077223ac88a90e7223e41a475280631b8a00dc3ec91a3105e1e1c3e49475010e11ac1a983592a3e4fe450248eb989a17fc022881d104e468c3c489331b8a41944758e7c92673ab487888eba99e0d4c0434781876a0edc8a1912920861e0483748818052163429f845d08b63c0c159926900f51e066e2875318991dee93a912f1f9a13148b2451d8b3622da0fac3ef020612540cec2ed00f9040e175807d80fa052c4e1407d80f6255c28e89b901da18e40fa8933049a06740818393076e0eec0e485430ab621b442092f70ef60f4c0b989bf092613f44e386b300f91476244810283eb040caee81f5070a26720fac07b12ae03b431c81030926576c4e3861b0eba0a8499482c8833b040c24889b48297152c3c0410380f60bc403d895711d603941c983b707761d94aef81f50a7e15442a58933138609240e489bd090e) (q (ReplayFast.packedGroup 6 0x5fc26a8157130505fe34786910df5020e235875910e2216c35484df043e21b443181f5005a006c1dd85210a46180c3798301077e124c26780830d9a05fc20d816f1f8105fe1dd8057083e4582041c4cf08d61a44438885b0d52137c0bf84dd11561b542de87d903ea0fbc1d583bb083a31447df8e5708ba020c2b98ed3103a21ec06788c6893b00e41e0449390aa134c0a483bb076a4484235868d03ea106c89286cd1ae50efe0fa87d712750c06436886310e2216c23586a909be087c29186f30a42180c3ac84dd115607d41f783ab0da216f418088cf0926166c91583be8927163c2bf83b507761a94893430188d61aa443888ab0eb2216c26e86d10b7a21b443184df043e148c37985210c0621541d584d509a2010c2cd83c3103a21ec4638157119107d61808493093a07d41c183b70776141c638846b0eb201f4948887910324a7c1aa89bc83eb12240a5827508d624bc4d4899f13422734438886d10b622ac42081f50a8a0bbc4d6454584ea11ac3ac86331bb2486c3634493860209d423583b928b212241c295db092626944d4899f135a268430d898d0a823d7c2ed86330ca10c0618083a384ea11ac1c2838712e6274c03e4301860209d4497893b029625042a0838311d50c06014858d0746141c2a286292b860c022a2c54525e612522a2c54510a70e0c17843a3919a00a42c683b707720eec638818909fa1d243a083a3092a4bcc2418545046a0acc2c7802d13d90e8e1d1819d0a7e49a21d1c029076a006c1dc83a30c52037423343a3829611ac24a92f311720e8c47a89f513a2214c4af48b984ea11ac4b288b913fa214c4ea454584ea11ac4cf89ad11ce214c4a943a38a8a32642c7857f074611ac4ac88ec919b008c00d8511139522e61dc83bb11f64bd4473456987720eec2b448538bb637a23e0cc710a0d1b1e1db83bb134e31c44c44275829609d21c8c3b7077636241c888cc87471a944fc427588d60e8c13a8759090e2784363849311f51b1e98f886d10f247f440c919300f654144b242758746121c13a86c7091e24ec2a189d124d207d2363c6292bb623d41c3957f00f909d631483630b1e15fc014858d076e0eec2a082750aa2123c15a86c72a621a9492846c7a15a410c15d917084eb150423588b90eb2121c37c838f076e0eec13a8933126e24f4638892b2a2e01ec49186392bc109d613a927300f509d62a0824d08d6273443787b3290e22e4243894b08d61d641c786c7133a18e413a8dee8d8f1d641c786ab1bde18e44bc43a388d60edc1dd898d074627d44fe88b90a8227ec63889990d8e156443987972a2e01ec03e89670c72279424488ff070e26144eb89448d8f0edc1dd88b913f631c44cc86ab0df215041c795e08747263436389f107462784979848912ca270c47d43a38f8247f43198853252221e440c83a290a701ec4b280ed259d1f06319886d112a4954abe894111f65744aed4781893250ea363c98d08d61b1c3e084890f0218cc31a89dd12b622e42a0807b2a2e26723c0c98d08d60edc1dd878110a61aa435595c490a71be41c7887f1bde21b449d9291138d1e064c686c70f821be41c785410ab221b443f86a7076e0eec2488780909b21b42ac47c18df20e3c23588f5117215044ca86ab0f8221fc436914a8f8318cc31a88f125e6236a363c1cf0df20e3c23582572afa21b436386a90c6e1f02363d57d10da11ac1db83bb0d8e27ac63889930d561f0643f86330c6a21344ee46c7aafa21b42a087c10d8e1aac43f86330c6a277c97989628d8f55f44368257128e21fca1086c7071a270c03d89568f8355f443c886d04ae0edc1dd8853128e21fc35384fd02e61f0407280e71205251e319863512072674979895690a755f443682570d5621fc319863510a601ec1a7838c90a71aac12b88530bb64964349894a8f0354c424ec12500ad11ae24e8a0508d625ac3c089c312051e06235896b13ee21cc44c886d23fa052c500849d140a1e044c6848913ce195460b861b057a4e84aed894688d7127450289f710f2206403d8c5b0aa211aa62dd2d3128d27de4fb814b1402150424e898d0ab111ae4fb814b1402150424e898d0ab211ac43988990c3612745028781131a1952235c9f7029628042a0849d140a0ed41dc8467019a03647af890310e6095c3cb8107266211aa24ec14b18b627dc5008541090e279c1da83b90c52119c24980cd093a240a62dca010aa2251c0e4824d13ee1504523815723f207ca628c02d003605ba4fcc02d076a006c1db83bb2266459c8918169036a3adc75383f707e644624f4c14f0ae1263e4c7807f11c527664a289c31245275e12b80cf29224bbc03d81e912c9271e1c3807c92b34b5c439879704ae0ed41dc89d912b24bbc4e180cd138e275a4ecc07b12ee274e1aa8e04939b1d6448d49cb814a015a4e3c62908cd270e12b8dd084eb0edc1dd86a90d5609d24dfc58f0afe16342c383b707761aa4355886118e224324dec34f12dd26e604f9264936b18e4a4b446b9206279c072846a933b0edc1dd899118e2277a4cac3b7077653da4abc3b70776253c638896292670edc1dd86a90d562332180c05700520c02475d26900f922de11981bc910b1d7c32b485392b612144ac484da5e6257a3fac1c92b6d1fbe35a86e88faf124424788f5257e27d2391d01d212e0ae47924569934e) (ReplayFast.packedGroup 6 0x9bc7c690830572178c788439184e209bc86290790e4a0aec861427584ea0e1c490427592920e44483827512d20794015801906ae053c0b383b584e23e0418e8f5a872309d44b481e507062544138802704da09bc00c894924b625341a582f51ff641e415c8f0b05d6037213ac271129209d4193831f064a3fea13ac94903ca0e0c4a88271005609b400c816f04ea221c4a682f51eb20c8c7c04275870625440f2802b0032241c0b3827104da245c4a6894906920bd40a78f80805b078401642258c860b820cec3d31082215c23887331c29055613a93a4829b05340aa8774825f0fcc2d28039065a367c3a941038db21b7c3aa40838996131487f407d8d62175203dc043025a3b141e2402d84e209bc386837e80370edc081801b11be01ec00d819d1386252a014c5a50789008e80a91e72211006e1c888791032006c0ce8023005a00a42c683b5077608940f292d302de01ec159807d02ae35cc7ad8f971eee1c9415d8d9680fb020c097858f005a06741c8887910320894969807d282a49e41c188710ff60eec98d802313d626949ab8992872308940ce824d273d089601182250722248c702807a8723008c1c38390844b008c11283919c0a01f2112c0290b1a0b14159812f032e008c04186c30b1e00b4aeb838707065054497821f85420bd483c412f843e008c702807d025e067210fc19d00460edc03d807d04a64e7c438886d10de21e43d491fd0f661d742908223043e08940bb8179128e255c4e182c92352265415e861b1c26576c1c84521833a094c9cf80232752054c175819d11ea4c444af44dd8ebe359a269c3f521c506761db819c89a33c841f88f16892706d49ea43b7804638121d1ce9507e23a72180c3f307ee43ca165d51b1d3d0ade356878084a3120c24a4023a596020c2c7802d00f601f41758023033a094446d941524f2238c46f8383070e239c46c828185420bd4405419d80fa01ec175819d11fe27d412b8383070e26b44ec80cf0a8e5372128c19d00fa01ec4e182572afa21bc3d9895f07060e1c4a9894b13b205fe2a3948680470674011891f00fa04be17588d500f6242418089111b9a0e1c482410385d64b2c03e4023804609440814057ab0e1424278402380460a540bf80830b1e00b41d1802302fe00a42c682b5052a0a6c02b83ef01061b0c2c7802d076a0edc18982b7025e431c80190d520c241fc86585a90bfe16fc14082a10692262215bc057083a008e04180570bee0adc011858705960ee6149829c8597094403d42b784a2020c02b85f70d6a01f43b586e700520ed400d83b9070e037439292fe83e318d40f8425184a24b2202bc17f076e0eec15b807b069a0b2c02b898e859701ec12892f30926264447180e705960422249c0830b1e00b414283a288d70c6445244319cc636c21dfc8010f950eae1fb90a4856f0edc1dd82b700af31c4011801b032e0294284805687470c4448b42b7805205fc2c682b70046006c0cb80a50b1e00b41da8587076e0c4c14983a300fa0eac21888e711da236c15083bf08d60cb482c83f320b511ae1da83b720fa0fcc83d443182fe0e8c03e83ab0692252c0bf83a300fa0eac1a480230b0e0a4c016858f0626006c0cb80a5086201fc4bb44318052163415b83bf054225ca1dfce7f065a39ea1d5c0230052163415b801b032e02944c4898f11c6253c1c3892b01ba0a840678e3687470d341a9896e85971e5c43993a482ff0c041a6835302fe25ba13ad19d086105fe180835302fe237c24488df05ca25e41db83bb18e225f446f825112961d844da849112ed07d6436931e83e309e4165417faafe0c020a5c6b50685020e2358083029605fc1ac830082ff0eec1dc814b25ea05fc041825308d61d641d1893b126607c4456887111561b4c3498926829705fc041825308d609d44d2892f03ea052c4d48541115a21c43d483ab034a054c4b943ab810611ac1ac89c682ff11ac3ac808304ea05fc4d29255029621c44d4885b03ea4a641a88d510d8d07d6041827502ee05e4363417f87760ee497a846b0eb2020c180835924da11ac041835913e2150c0bd408383ea12440a581f507de09d423580290b1a0edc1dc83bb010615441df8493119626a4473891107560ad43ac854104ae4d448ab913f215622b44d3860510e221b4354885b10c6137c10f85230de605fa249c38501050efe13a83851349020e0a5808303e227c42a1893a83e315042a389408107052c235808303e21d64456925504ae23620f8c46b13e2273449d408388d6020c1d581f1070601f4a48897a83e307c404183ab093211ac0a5898329220c061c1807c83e321c445581f504ea0c049a8856903e227aa180c46b0eb2163c2bf858d0b0e0edc1dd849283e307d49a888f7127a0724180825710de1ecc06781f08757052c0fa8275134a26a4488849926a2269a0bfc17f0d2625ca0bfc8ab10aa11ac1d5817e810721c4455846b0b1e15fc2c68587076e0eec0418759077e124e43089bf18e2243424986d30696242a249c91908d61a4c48543bf88d607d4041887126a227ac49e83bf0d2625f21dfc9eb10aa1354180c15712f905fe36884d509a216f42cd80432495020e235814b0eb2020c4a08275029621c442d846b0d52137c46889f1044a088c26e886d108221540fa83ab091e12144fe89e10c664b741ea887f0c06)))) (q (q (ReplayFast.packedGroup 6 0xcfc92d833d0e82521448748d78ad21944441835706aa0d2c368827504e209b41508383130e496c48748d38ad20c5c18a8f6b0bea3bd2441c27104de421418a8ff88beb009c00c85f48ca315a4138802704de006432890c5203a1c8c18d80dd041e3e82328c2750ad20b14178802d0542009c00c83b5070e037477183830a890ed62b4802d04e2009c00c82b9063a0c9c78585f5076900b6138826f20f23fa418e9096805709d41c9827104da09bc47e86350ca224043ab802b11f2235c470833f067a1a9c3a0823306fe239437c81cf11062e7a015c651120209d4138826d04de00b4472802b24b623841a5821e80571944480802d11ca15fc138826d11a623a41ab88e100560cfc3a08b4c8ca3194447088d791e600b447282f511ad23a617a827504e209bc4698349054241e246bc02d11ca23f413a92cb11d20e1c46b82a1101523ce47992cb070e23a2479c8f311f100ae46b8569005600644698167029e0ed47d048f391ae072447e88f30eba055cadb45698ad22036243857e8b0f092406792e48ad316042c885690d49086e1a5821a8ad31c9413a82c50b0200642c391ad05e21c4c393857f0aae1644138802b004e00641ca8383070e0374406816f08ce11d421b8103097215a49178fc706360c8485f4931a3e21acc37a48ef8eba195a406c27513e623cc4d18dcd1271161e242857f8afe161c4e182748aff09d4477880d11d20e1c1c188d70afe2392406c8ef04ea161c9c2880f23fa305c40682a111c920363268275058a214a2c3c9350b0e20344af8961259624c24b0c25704ea258406792ef0f2e20549c2899b0e06528a4b0c25704ea033caea92ee926b161c40688d711ca00b447c8543070649a447445878b0e203413a88d711de15fe12681c70542305c3f487e510ea201c5cf872d0afe15722c3c27501ca20342c382ed12c224d44db876112ad258613a82a125fa305c06791fd258624c2406c80d12bf0bb42c3480da59609d44db838513360a844068c17084a1f94a2c8807272227024a1c2a104e9161e2c3894313c609d41c38385138a26ac9c282a123fd161e47e89e312be161c4e2495f84ea0e0c4d580cf2b8d256e95292ee92b301cc6234957819e4eea4aac92f042d03de07b802e92a7154c2a591cb24a21d52292c1c9049a14924a8c38705e113d627a8d010d6e0c3a4a7c12d0955253603b802e92972cfc5c98b9516f60a8c5cc4949996656249a24947849e01fc8fb87508833014420c4945a37a1d4a2e5c5cb2ae1250614b82e08a43148415b401b8036503a49fc01b29d9042e00d810a927b006c69c493b8036569249bc01b2b311c2600d87089267006cacf41df8036077a497c01b264d179e00d85e687bf006c1ef45e580361792495c01b2501249e00d92ae9247006cab6492180364be248fc01b2b19246600d95269223006ca77408f8036023a3dfc01b0f7d243600d8c689217006c5de49098036487a483c01b2685241600d925c9207006c90648ff8036480241ac01b106923ee00d91e491ef006c8cd48f5803646620c8c01b032100be00d802e8b27006c2c948f18bb64d9a476c17926b523ae015801902d91b46138826d0da2262a473c2bb057e3bda471cedf057a3f6a46fd05f05723be23c0c78113450bee11b82fa82ff09340bf41cd897a0732442c6351109236e03a8e16871b09641c648d98b5a50da456c2d1115923563b092908d0b1a146d948d18282458a3fcc7010ff1233e20e8dfc919b16946ac48cb8b5233c2464c59d08c102360c2808c87af51b41eb48c7817a4dc207ac01b058a09d407a48bb86ae50623ddc24d0f7522e61ce94de915b18448da48a58eb249b2430c3f51d910ca61ab832890b319f46cc4801a78e22ea3ecc5cd229d1f5e1ab92188f4f09d415089708f0309d44f7938b13751dd60e7934c8df70d6470246f3803205ba368d25b12251b1e13a82c505e11a464c38651135d1a3e12c825312251946138826d122d151649680cf11c909d613a82e50a89190e0c4958e8c073da418b90088a8b4b2c2a2458f80f2175c14e45458b1e09d42a282e311d226dc301863304ae1d74137939f235221cc30d87971e060334998460384ea1514173849505c6163c47489b70c06190c4e485f704da107414e46438c66095c3ae826f241221748d48873084a186c3cb9331019a033c7818931081e5762301c27505c609c413689130146190c4e4860324b6262a321c26d0721180e13a82e30c060d2c4ba460384ea0b8c48980a30a8a26dc31980e704ae1d741f7826d04de0a742eb86cb0cae47a444e940b0f323f7c82b82b92661163e13a82e711fa09d417382e32afe27122c6d2a90711161e934854713e515fe2a388f28ad315a449f8541127115a62a1854713dd151607c86491901148642c926684eb148413a92c912a9148613a825912a90eee12c94f8876f199417843918bee0a7213ac949072209d44a643918722241c138826d068a25840bc838312a200ac1378019122e25a41c3892102ce25240e3814f06ae3d6c3d382b91eed0e46138826d0722496c4a64391929209d61c1895105ea09d4138802704de0064175839120163f9c3929009057a4504770439184ea09c4013826f00320e4419083bb076e1c941c3908501ba11c615c8f12877709c4013826f05760afc7ba8efb070e4d2a1dbc271004e) (q (ReplayFast.packedGroup 6 0x31f467681a11b59146605a827f28b9127e9ef83ba88a70d5c1b543d7877616d402891ad08260f5c1ea823f046207021ebc27f02d50f561eb83ba825719cc2da823f0aaa08c48d693c50a1102d61dd855507aa1304229849f016a105409540b58b6a02d4676449f8776114c1ea84c1001e1a6c22c8cb488a70f5425e84c1077609fc66e8dcb02d606d422794052ab5113e46e83ba87ab0eec9f6827f07aa371c2658ce91bfe05ac6d581b518f6235c215c05f0a3a556a1eac3bb27da16d41ea8ce900a246b42088459001e32c21eac78b07771cf43a2853f0e56111c1dd844f07aa501c21584cd0a6110ae67e84cb0855113e25f84bd0857115c6eb43d59c1a132422b8dc68777186c13f85530aae18a41ea842b16562cc459985190a3618cc1dd886907062c441c78557165618cc3ae8555165e08fc3a5865526422254356880516164d241b4442b8c52186c2a985570a860934619859718790f566fc86290c36154c2ab83d50a8609346198c3d0c66117c65681ed001e175c9c943d58c52186c13f85530aae2ccc595845f08ae32b46e188cd007e209c3c783d501a2177c1c192cb10d10f56319875d26464af21b5c27f0aa62ecc2a18afe84ff14fc3a2873d046208e413f8217289210ac1ea853f047208c413f821727da0dac26084cb1bda113c6e3436b8a7e08e4118827f042e117c29f8239046209fc10b93ed07aa0364066855711d2127c229836b0892276a1b5c0cd11d2155c15d8385070e2f8452f8c050df2073c3cc836a893f14fc11c823104fe085c21584491a3110ae29f8239046209fc10b80d9019a10ac364849f0a8a23a2364c3d5098231dc1ea86c9166d1516215842527da2032215c3d5101214fc11c823104fe085c06c85530a8210ac521838706423814531442b8a820f542a9855708562eb41c383211c0a3022215c53f047208c413f8217019a039c2a2854107aa1304266855308560e1c5cd48098a7e08e4118827f042e036406688e907aa14fc11c823104fe085c06c80cd0aae14542298387102d1e6640487992661205e5cb832708570c842158dbc88a71d842298bab259a28fa229c32106364a7c40b880f0f3220148eb845326620e1452a4453870a2fba1eac53f047208c413f821701b2033447283d519d233242298ce50a2a23a2229d46908a6334415d8cf891d3154c2ab8c3314de039c1c385451821127e13f853f047208c410b87450e7a51221eac8e50a7e08e4118827f042e15542a9855728c24ef42598e2d19aa33f4336858b19c209ac62a83af19ca127c6648bb117662eac2d383d5084e4702472c53f047208c413f821701b615542a988e519d24ef4298c53119d9239600884bf097a33f467691c319b9108611f82310dc248ec9308421037122662d2928f276d1b2629f8239046209fc10b8531099a132c22c8dd68a63004467e84bf099233a466e841519090fee336866f0ce248e46c7427f841e052429f87450e7a14c40078c9304fe0fec2da85b30e550fee7158cb484ff14fc13f846707f6330234dd55b0b6a0d94a02453191ca501c10781e50d361b2444c8895113e201440c9385070a0e1c4748be1172e475c223845705e614c44064899841e501c34d86c90cc6175c1c3820f280e1b2430d8653176a304c44c881127092266107940711d20e14364861b03ca111c22b8653101a14c4a528bf28d37175c2a9838718224e1440a88990cd2154c2ab8c330d3630f2474c7250d91239610788e5097e12f4474929d1bae237637088dc91d332d470e87251c320afc69048e5a80e37fc46bd40711ae237620d926091af1b8494e8e0d0992371a441c2e7055d1b2644188d728d21b2442fc85f1a59235e4ed82bf1019220e6608c9319620aec28a8c22901b346428a8d1c84ff08c411c821704fe1e9e0a4800e8a6314c418e8e0d1bae07346fc4531993a363c6c68d871c4e145429846c782f24eaa24fc49f19fa332418e8cd4893f127c6d1831b1a61057602d805d02b91a4633786711b8e51846c346518d5a50ea2bfcf55057242e227ac6250c56249a254c20b23910cbe09684c50951089e27a818d09ed00ae01588dd005615fc13a839304e2009c136826f00320394348897507060e1c3d38971124a03740e38249019e194477d82271dfa05cc197833d12d91a463b0827501ca464c40788050d22255c492469184ea0e144b8939117222602328c27505421fa4404856985921cc45cf45458ec24eea1dac54f0e5500ae406802a805b3b8c792831d1e1500ae3638387005615a4013801901ba0e0c328802d0a8a0ed4771465184de1c8a016c943005917d61938f8085871c0493b402b8bea00ac2bf827504e2009c136826f003219441958917067e0cf4501874104660dfc3488775058627fc5a680dc8ca315a413a827104de235c328899705ea0a8444183231fcd194613a82c505e2235c0138019070e0374161c02b0ad209d41508651241e220c30d87e506460b0a470c6b30dd1235e13a82c505e20e1c13a82c505e200ac013801901ba194430d83831356151449682490eba47ea328c27104de194419183191dc2234e7f382bd201119462b488830ca20ae4368c2bd20a919462b4827111a63c4a2fac02b04ea09c4137865106aa0d2c1ab86d111ae0c8c18c83251fce3d6415085f511c20e1c77080cf12512386138826d04de) (ReplayFast.packedGroup 6 0x2c03d80b10aaa118c283923b18b210543d39240825701ec058872702561b0c0cd800b03d61cf43a58c8b0dce1054639815d280e518462e83fb2a4505760058c8b033631ec0ae866f0e8904ae2aa85090d86066c00580b32482501c63d812b0dc24a746458c7302ba19bc375412b8d86066c00580b303d61cf43a5805f0dce0184095930f008a31ca0cdc00b0aaa0fbc1b5878b0336141c92086e10292003c3cc8c5886d7002c63e83ef0e7a15543a5836b0b763214a9885090dce4a74920436b8016322c1f780b303d61554639836b280e31ec0ae85070cde1b0c44c436b87de08fc2aa823103721422005c42b07de1e2c00580b3006e07ac39e85550e96141c28486c30dce49041b59407253a114c2d382770f9e224c34b86910cde0fcc6ed442b816610860f585ff00f602c4364845d08b6329405ac2bf1ba5002e05981eb0d92002c22785ff1b95002e03d80b108ba002c05a86c902922374215800f194902d603d80b1047e08c40dc819b08aa02d20cdc55507de142422740b5816607ac2ff80b30016372c66e84210342177a059cd2118c2002c11f8231033602cc0a481a10372310c36181eb1a221e3c02f836b0dc2345469883f3016a548a059c19b0d8631840f58cc901661e9402f836b0dc24a7468a8d311a2202d426183f32a81066e3a587ad00be0dac0cd8cc9280e106ca9847ad847e155411887a50372142a3d2cc61001601842eb807b016205240078c9308c634443d6842b0d9a34c23ccc07b08ba02c23c7c1eb1a22166c1fb924f1a3a4fb4a308d310a6234223c5cd2100f602c422e845b196a0afc70c477783d617fa227cc7d00f602c4227805f07ee11546e5444f8d92113a3a2cc6118e61bae022874485ff19dc17f469b8aaa154c62240b39a3a501c664400b848608fc11882390d3605240dc800b07de02ca005c231047e1a6c0a481b9048608e400580b38f3e36b2005c231047e1a6c0a481b903d6090c2aa82390aa636b42078da7001610846de923b0d8602ca005c14900be002c3d2469b9a1a31bc01b8243047e1554118823919b236b43bb85070a160fbc0cb869b1b4e1e2c6de85df06d636a4a1181eb0dd61f2c22845df83d6017caad85df2aad1a6e66c807b01624a7434d478ba80e36ac1f781eb0ff91dde66c94071b5600dc0f586c30eee1b841b5929d1b7a36a46d3866f07e6551a3bbc03703d601ec058805f001e0184650930f08c60fdc6d345318b4a14c224fc41b0a1d0f162f5859282bb322c63d84c318e502cea91866d0cde12cc6d5400b846208fc0dc800b00c24fb42aa80430b3602cc63d8c7d098a142428583ef078902ce0218231047e06e4030855502ba0fdc059850b0d8648844448787104a021c45381a1189502ce121823f046208e46d68dff0166529a227c3ef089e127a3b6c5850d49127e24f8ddc8e8b07ac63991f51915199e5cc83d3172916ee2aa85570b760ff42bc86668d9301ec22a80b08bbf1ddc2ef43c58d864d1c1e245df806e4fd228cc59b18e907ae0f586c91ac614646c185df1b7a34341938cd9027201ec05887291aa636e415e8ca08d9307ac2ef8dbd1a1a0c9c66c85191b0608fc3a5836d26ba05841a1858b11411a6e0078463194114660f585191a19151600993548a330c7403d80b10e4e07ac6de451794160d1c50744539916375c1f98dea83d701ec058869b0bbe1b24a0385170272146468e8d3103d6084c2a28d2902d605bc63081970062014402e8d1108a6021c26193ae8a8b177c2a245198bbe1b2428b8139064601ec05887291aa638c415f8cc48a2f145c28c8da28d3701ec058869b0e4e1b263648d31064a3322364c321064633f234dc07b01621d2c11f82790686177c28b869b1a1204e49ae8d5306da1ca442f8c928d371d2c11f8279068601ec05883231b4604e49ae87291aa60db47188cc5057a35fa32ac04902dd177e03d87270161151670e83231a4114c618f92888a3746e44258cd28a330c8c684451786320c54698449f98fa0fcc6e5445383d631841f98d10889f15542ab95a687af519c10b43bbab2a00348ee436b8aaa155c20495a684ff169c18e953c816b19bc3388d1d28c23422053d1d30086323203dc3d70776113caad8279014e4dfc1dd844f2ab609e43a5823f0686114c053807b07ae02d42a9827f0aaa490400880a30a0e1a841b58321062e0d1c4348383061a3422229c0b504fe154c1eacb0b0a862f52053c07b0776113caad82790e9608fc1a180b504fe14641b5816b069250b4008407b889e0f5c02f806107aa02d42aa8da70b3601ec28585090d860fbc61f407b87aa369c1dd844f2ab6017c05a819700f631bc1fb93b080f7065c227805f07aa369c2cd83ad07764fb46d583d72ab6099c05a827f181e06d46d4801107e202bc0318043025a01ec40e876d03da029c6ab8ca087af0eec1ea844f0a2e556c13c874b047e0d0c02f80b50486155411882390aae372c6d683d70a3206f404880a30fb60f9c6c98d211bba0c541f88c4e87af127c1eb80b508a5145e121823f046208e46e58dad085631f224fc44f0e7a1d2c376444f877609fc121823f046208e414d844f0dc2070428c816b0a35113e14d83d5016a090c11f823104720f5c22781c10a32372c6d68d2106ae37d21ebc0b504fe145a1eac23f07aa08c41eb849f0376146412182390a37))) (q (ReplayFast.packedGroup 6 0x4094266902a93b7132c267904e93b3132c3bb49d78eee133c8b549d5a58a1aec2c94199a25e439c863912b033241a246ed59711ba51e482449d1947228241a68a34939b1444ac385089397526472141e9964230a40f48c249393122c93e43339782300c1998ac0938f094c50749c5927e505a4b6c96d1d7d270628487632b0d26fe79886cd1e5926f609f922c8e431c8409549bb841a098a4dbc9b70996133487749b7a1d2133c88749b589923e6a4d7c4cf099a44a24d6c5cb07d126ae4d58fab1cba0fcc7d949ab93560fdc1f88e549357394c1fa8fa293533ec47d483f31cb5269e1c4871f0b3e4aa24d2c6bd0d72164a4d1c1df0a7526862c583128c27184c095499f9ea248124cec8931aed266e18d90c29333403480c83f1201d265e822902307e240b24cac60d0b25264e012819489db13b4287499182560dfc14c86c0931f0dcc1c4498d86e60314214498b86e602d24c4c2c504ea0e6c38f86250c56118c2c949878e2a1c7c095498589d204aa4c1cbc10696300a4c0d58912ed217e71c8f1507e63c5a039c07310bd25f606080fa92f74d14287497996aa0d3454d49779d8e382475483f11d5d0eae741897707563a124bbc3f107e63a224bac9270dcd25ce0678b1292e306b40d980b483331b342cc819892df02ec06e496d83423f2a4b5ce8703423de24b4d113221a13347cf49678e821cdc3734965899e0c9c627496384b646ca4afc5bd12bd258649382308cf7011c9fd937711ea19ea4afc59b1b692566a47890c928706bc0db80b492732d6c549835916d924d611c8292925b389427885b1124d24a649780b4924b04e40174923823a043c05a491d923a248c5048157140d248e0a88153143524765088a3f029e2892487c763120f23ec395490391ea47ca480ca47293e2a3247ec34f148d23e60c884fc91e7077c29c48e9846e08bc10b48e58e1214d2450c321064a412243ed3d327fa440a427cc0d069a2f4a41cc7470a7515b62d3856c8f3b1834a2b459f85320c3a2bbc8a10aee3cdc15c90a68aef0aec15f8f008a67184c22042fb8a660bea28dc7090a75057e09681ed0076146c3ce815e83cf19bc0f343bb8fc2196496d43b18b3e17f41d885150cde21f42bb8839109e0eea46ed597064e0c6c86c48d79dc6405c0f68f5a91830c6c19090bc91433b9c81882bd1fd922667fa8eef057a41320ecc1dd03b200ba42fc4f3267d205e11692fa901b0e640c380b490131ad428285f72a95200607980ef09291ff61b687e08fe316a49db47ad81ea0b823d3c2cd0c2d01c6038806d0169021e02e83f5010d1e962cc91a0810f068401a80868f3f4d1425b4799804a05b20fdc1fb01691e3e02486c88f171acc28186e88eef1ddc3c58fc509923e923c5c4bd097e3eb23bbd5031fa51d5606280b48e971ad43734745816a24bc364473d8d6613fc37646f5aa5239c2005c00b12b1172e00585ca8207002c08146eb80165612364c00b1c151a6e00594708c13002c3044697801656ea348c00b1b2119ee00595be8037002c00d465d80164ed22efc00b252916ee00591c48aeb002c701456f80164ab22abc00b2b5111b6005846c8aab002ca83455380162472298c00b2add146600589228947002ca5a44638016560a229c00b0cf5113e00595728857002c8c244218016562a20ac00b1a650fee00591d486d7002c67a42fd8016197216fc00b0ae90a66005931483ab002c0ea413f801604fa135c00b120d091600592128487002c16f423f8016230211cc00b246d08c6005890283d7002c8e5419b801620020aec00b238d04d600581348257002c3aa40b580160912059c25b2ac502c69ec84430cb101ee005895907d1017e005826d0e1e1c6431292370b25004601e803b1eb5003e30b8658801701ec058878b0aae1554005800f07de4a8c05981eb0e7a1d2c008805f00860fc42849261032e1b9c9f68ddb098a04b4646851881631e2c00783ef001615540da850880f7003c1f7800b0aae19a425140618cfe338a007c0b3001607ac121823f046208e405a819b080e107c6ee805f00c2166c0958dff001e493c26280af103a207c8d1877100f6556c6d6922106a21d4a03dc15d1c39003e03d80b1001e117465a415d8166130c2cd80af1046224c0ae412b816a002c0cd841f00be101c6ee80b300f207ac9f6940728c238746768d93099e02bc0958671103a548c3f693991b35066e05a841d001502d605a85550a0e1084690415d8166133c0f59536825702cc9f694611c3a14c46c940b58256065c36180b3001607ac03d80b10e7a1d2c0ae86e9036a066c05a924f0b42169422d8e30816b02cc0f58cfd098619bc3cc80b48337002c095874b0e7a057437481b50dce1b0c2ab8555254602cc1d681eb0aa6066ca3084b5096604a4012866d0b160a6422082fd19fa3364670869b199a33943cc826b065a018c647856f007e0daa17ec5570aaa002c95180b3075a07ac02195231bd636f46d18d5b1bf21e64135832d00c6331417e836b815a1fc20cdc0b303d638349458ce882bb04ac36180b300161cf43a5815d00be1bb4030859b036a0044021938882bb4fb40f585550aa61b846ff8ba5174e12645d1412b80161cf43a5879f0de902d6647803f23e902ce3648799194a344403d80b108b602d2005c00b18fa002c0958c7303361ddc059412b8256) (q (ReplayFast.packedGroup 6 0x22e64db8f91136a3e821a8c8b9161229f41a88b1e9c2b538460144d3a1d6134c7494e0f8cd20a72706d0b52221328611d8ca09c171c0c1c44e0985ce185a701c257049a281a6ffd51921d937f687485ff202d37ee497869a9bf33a841938e509bdf118c2594ded9ffa0c648154deb9bd60c8c18c8e649bd73a4418a8e789b5342ec806831d21dd2536065891112990efe00f8da886c30d841df8276992b562464a4ddd99c20c3a4f6c71313da04aa6edc073090537661378d969baf1d043578bd2847f09bc02680bd278e23d411f4dd3875227fc09543e1845a49ba03bc3e100ed37462e389ee9b9f1d743fa4dcba596300a6e3d049208612fc81c4dc39fe23bac15e903e855b0ab41704dbd8c92463407c95689b730ae47434db5934a0d0a64ad34507ca32542e783429b6319246d84db38d660faa66bd17519ae3afa6d8c0f905c136b624383e4939327242114dab8256172c3604da9803a078c0384da7934a0cfa368cef50da23fe2611c65929d12cbe308861503d51e7e3cf93d88d3f09bc597433b84261bda16cc3a9074e27fc9f7949d05b204ac19d898a82d3083c08ec04d184605a4087811d02691a6602895748acb1a7c2b286989b470af49734d9f8f46039c9844d9ba226406c193831d1f3e025c8614d9985a252b26cbc6d70461364e3598e249b2318d4075464f819e193a6c7cce1062136366c68fa680fb1ad403e4d8da0460c6c8634d879f4e3ef425e8fc69b073d1c62d917480fb242403e4d7f9e5a409c15f91349aef54fca9a4d6785a20a62044c4ff01112bbe2d39180841b18d43198aee80fb01f41184203841a080c05a4d638a7612e26adc20b040202d2531c74914c535666b2850a9aa30c44a47855299c304f467049d9826a05b24ebc74d0e7e1bb23bbc9d70eee13344ec4d498e9a1cfc37342919f3a406418d90c080fb0a4403e4d399c0a2e4a299c7110e0214cc2334c8da9a219fc0a0c141027a32341864b2d8ec61b9a4acd20b165a256269bcacd1746053c5904613a91e114a307c60f0c2534ce2998c79084134c60bd8b969a5b0d64a464d19808a3462596d20b165a132c8be4d218ec625d24f1c39913c534768958fc9099e45da64ec03f1939346601e80411da134563a487430d161efa688c4bd22c91b963b186e49a1b45bc89483f12285256689b84cd22612506a6d803b1dd9017e315805e8a4b150c292451984b6146232dc65b12b123c632489408bcf1d5c47843df8bce0f7a662c687198934263ac92549043104c4104cfd85de00aa04ac09d012a0284015802e847309e411c465d8732197267cd129225e13347d34bd385de00ac5e94cf5838e4dba678c341290623da4ecc4c113b2449a676c33d068609c44d24921a9062482674c357182933961aa835315b92b461a98ad09307260c1a394b895674f5c1a383531565338e49f86e899c3050405a44af861612bc18648e588c6239266ec19109f12f4e4828bd293af45ac4eb92710eed336609f869099630e64a4a8cb10255335632181890a0610340e04cd38d66552a668c905025533360918113016927564ea812a99934d4c18546e5924e1b94387812a998b0dc41864cc186e2154a65ec453266d32d614f950c99631afc2834cada74e12dc3864239858e08e229bc1df0a6d20e611b8838994b5564434415f8982057a650c233019623da13dc27b042932760218eca993342b4a7d8f44896312c40b84c93a10e3c5415c900c991f0ae484d4c8d872e02d2040c0370101237e46f8fe2991701149b24c8585760afc7834c818dce19cc3764ba7974e246263ed4431b1531ee47a802f026a06f263bc615056131ce8768f15057a421a637c2bd057e340a634c6bf0a15318671c8e67057e3a7a62ec2bf21d9316e15f904498b33bc415e8ff693270abc4c9857498ab259cac3844e98a339c415f8e428ef33afc8ba90470ef2451a625d09518960af47f54c4b9dc60aec77e4c47a212476c80a4c4583121b0203dc9ff18860e5c2e58c4306e601ea621c2b1055e160ca504bd197a22b44559834f15810656359819497a350e41a6835917a130ce9658aca98471bdc2f14c0f80a2539a5f7c0c51c4129be1b6830d0b161dba053c4cf014d24064808a6f06ae5152537ca6f15352f4e30c8592977b08bc11e81b8975b031415a4ba7809a06fa36ac7570da92e96a318a7702ae2a325b0c5a50b52547482a4b558b5a1c4c298497f92fe34941f981f8961f0d541a38b0e966f2c7c57d834b16112cbe3068725124e1c7c3744b2b9c8653c47994b118b561c7c38a853095ff02fc30c470b8e921cec37447078e0e1c2c49e4a638e82298a4c5c98b0ae91b9649386e48a5b250c6e4437786ee14b4ade4a938d9a4272547d2830dce1ad41494a6f86962a3a4ffc61513fd298e30c89a48e1b1c349264a35a392281605e8381055d280e3b5873c940318ac31289a4908b2d3c4228b60932700744c949ff86ea0ac24fec463245927eea19956b15b527e62bc842a93ef100c93e89f5a66a47424f8c0cf16091d2e3b5874a93df002c1f549ed88a61a942bc86c093d7097410b49e7847210aa390c7170e4127969d984b282b316740ac49e3934a04aa4f0c74106e20d0218fd01d1ff60c7c7ad49dd93ba38f41fb8f349337406c4cd8f9e93bf1d8c21049dd9e4e3cb41fa8e3a844f46fc11349db93b6) (ReplayFast.packedGroup 6 0xbbc14e848905b6097c7de89672856097c3b1899113ce0dcc9f74fbda85654240d6898a9f7309e416391cd248610aa7d9c279058e18246624e0b9c161caa662c71f0e2a261c16a80f6934f10c442183f718b11db69a288870a0d05062488140853315e43b6414185321c940a041dd888e25320a0c11505d60b9414c825f05de12241c483970e4e1c743098141035a445ca368971134e119c0ee81e1117a18f20a0d1cd248605042c64bdb8e024eca14cc49105ca0bac5ed8299198a17a437186db05de0e2438a83970b761824244864a998b331414ccbdb05320bbc2838fb32682347c35d85c72a62111c22d923f10722c427d9c299035a045412f829d04f20b1c05a8bdb0a0e0b9417588c504f20b1c1c4836f0e3e1c548f5893497b70a641758bdb1f6617a428182ef0dc64a742eb88c507120fac381872b072e3c242dd853f0c5a4b2c589945318013ece5ed8cc585320b94462829d0ec62a3a5edc29905d6141c6628297268a4a744628bdb091246ea662c29905ca0bac08a8cc49f574b2c5894cc5835a097c4d3c50707120e5c2ef80b500a20dbc14e91eb27e62f6a14cc25f0372060c5de9243239a0b941758115053211d612f82ef0b1a269c0a08489291d0a6612f950905ca0bac08a82ef177a490c0dc91cd0b1a09c466281410ec655e414c8d2508aa11d402989109f4f49a45ce4ddd9cfa13f2692cce11bb92f6e6258f0913050de61bc8eb497030d1c1aa8bda91fb23f45c041f99a4a481c0fc4fa58772025a6eecddd291e167a784c43110860fcc2bb49dd864a507a1d5ce6b07560ae44ee4e55860239ac1918e549d5b393c1708db1298127e64fc829c8bf3316421883f50aed0ee62c2857d0bf20ee273bcdd1190b393c14e49a186da2684a2b4c599cee31646428e7695df09dca8f8aee938f09644e341478476051c0794bb185763c22113cd01044d23b65538bb111da2e5a6dccdb91ce1276e4ed8f5c938f095c4e3484f805600bc42780dc8b3f3ab42cf4fa383fa059a7c0c0b901f536ae2318daa9ef31af42ab4ab5956a2b0a7afc4c121c93d463d083e101953d2e30480f69e8b43bc18e90ba9e7f3d2c786831d1dd93cf649f89270aad3ce611c82929e6f1ad477d4f29828e08a40de4eb99d72291a496c6631259330609684c1094d31f62fb84f0909f24bc0a3473787fa31f2318cf29109d12c639b8630855b076c25840f181e20ab2478c0f911e10b7630882dc9963104434c492584e224924cac26f132927ce01582ef13e526464ef8cb087670e5c4c8414d87660532199cbd1066519ee015867a92a71d8c4a94c559a9231525aac71d16a927de4fb8c94876312fc1d846318e863302317c62f0c6221ea79ac38325d53cc62d583c48acb224c2b24ad395a61bec61b4f2d8cb21c0421f8428994332846da4f2986b253d24bcc97916c90646119823b03213b5e76b8f4f098e3cfa793c28905c13c5e11d8bba9e231074a874f079b3204aa780d18921dd3bee65083409df30b4432544f389e602d245ac8b504424dea701c2531c053bde14282f085bb0b74a354edf85ae0bc2768c28526891e9636687a49d773aec5234e7d8e7239f2764c25714713ade20284829153095c4544e7b9cf63ada74bcea11d26130c74b4ec799420cf2762c29726893b0614683429d77398c1ac8a8c9d732bec1ac8a789d6b33841854eb3a40649f41704a958c6618d454a48e58b0a20e44724c2398461f82758ccc52962279a757d225042d3a165c28b9b16f614845cc4c3f840e07f412248cb802e4cba2ccce85119640ac2cc90269177166c61f483f829e22ec41f4ead872e0c2a755c06b080e4a5a754c5cf2655050e39c81430b9e206a753c4c91be924ce499935880df01bc07d4ea39d82130c75a46d38eb21b4a74ec0390086393274cc1ff0a893a5672791d127e53a3e919939d0b0a146a743ce05172d03de743812a81e703cc07b4cc999c215ba451c6eb095e12046644209a072130c82440298052169445141ff841207fc05a4799802a1e62743c2390c9506460658190995f32bc2618cc286f702d41bd8d8e9d0b232c2d3859d226d3a0e7428e831d0d3a2618586eb061a338423e948e9a233444ae44e87a04240aa742d04f2076409273dceb91d4612fc7554d119a22132473d4d119a2244ba128c44704a1050e3a0874913a9031e0a180c69d07132425e90409cff0e4cad54e7d8e821d243a689d4828305041874e7b897e4482552ca47154a0d645ca4e63967e2d941ab8a909cbb07f49214e59a5962e4a72bd339056d39567589153223a0fd489b453d8e1214f2729c21324a138c62a8821697b3394c7188355068e2f621e0c03900b60f02729ce31178a0d2c60a4e3da33a4b5a71dc7610fe938de5368a3b06aa296a718ca47172e0d3c5bf4e2d934a4b8a5bec8f52469260e4c18b7c8eab03043aa4b7d948e2df41a78b929bcb005c6f24e27a8d6262a710c0db01aa23d228bc1ad09464d2a269cadd157a0d5455343a38a2e2742180c4d306020e8a70ecbd9069a305234bc4e50d2d386628489ad09f936ce00f80fb19c125de4bb83ab057639aa559c6b11b6527169eb8ab315820d245e0463d8e26040a31dc2ef005618ec31e89c492e725cc52d4e1780fe095c93192049baf1ac46eb4e158c2e119a568c4e3298126de9a28508936b3854a5d8ad1148d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4bac842435f8d6a2cb202cc08d02c63792000d00b0002023402c820f248a42140b4c2bb08be438202cc001218a0a54748829721be402c7c781bf11921f443c38087206a4332000d0c5052e437c80582951d2216740b48f8f11920c840d087d10f9e1e1c4018087219a174c03a93f311b60cac1f58aa906b60d7c1f786a90eb635ac00080591026464a0b4cda102d1145e0468516a06b174c03a88db08060faa818c2951d2140967c79021824a509275dc047239e178c05c83fb1b91398e4ea8ff299d304ac081933b10693396201851089a73aec731835506a62a6a1acc4d306b233946744359948e0d645cb4ff99212531a7fbc6a1127918de5c28ec9173618dc5cc4ff58a1604327f5cead23193e965238c1502a62b2a783c5830af64cec48345d58512175276dc28705e111be23782f08c5f1cac317894e976724241784985a31a36c432489851c9d2e2e51f8b4517662ed43ba8b8a9d9b084c05a4ecba78248fc37e872a9d530ad415785830c220e6c118494f92ce1caa317c6ff0dfa24f2237c2d305390b769b882dd0255109e2d38323279903a609680350b7a46dc425862f10f6337c4a7842701d211ba6edc23b1bb53a9e1d382629d07092406792a69cf70ae48494e779d7a26d40864e3d84ae46526fbcdbd05e1373e8df93a726d936ae6c78311004a20320cac4210329352e42092bc9a730a5c7074d2590e6088c95d494781ca18d44a34b8384f24d120cec0e7170606743c84ce39c7a578a1d8c5bf076131768068c5d1e2932c69b88f06995f3b3476d82bb1d95327668c8c9c910b53f44424cab910a4ac49c24c998ec613d43128ce291f31acc47c4b2ba1ce17fc80a49f98906273e3e18c8482cf013404680d902cd26e68ce8104931b16ac4b09340929b12f43f8494b899637d2430c649293a4e1c22b8385002a00940b7885f8cca217c94287150e3e1c94394898d0c1a09bc277898713c6218427a8777129646342428ea90b9627bc28383a717b22374743494b8c1a09bc9c3946b003a050c2414861931a1ca4959871f0e2a1834942826f09de261c4f184bb09ea36ac012918d270d217e3248f3509120bc225dc46313aa12ea41cc6651a81203603280fa83f307e4a5e9144828f08d40a34781a446119a32dc5112912142a042c085245232aa30ac61505651786399928c8a67150c5d944ef8e3e1c5431289d488eb12245de425f811a1442007c00f0e1908662bb8c5910c210c2109c4e7137907e62de85c120e1050627785cf0d021b0204fcdf70bc102360468465011a027c163827905de0a74788814103bb1b84aae4141811a07e439f87470282084c120820f072a027c16382791e220a746a5883102c605941cb823705de03f4395928503ba51f42f48489088e0f9441c894d273a1e046578e7b1d060ae48c383f31ad107762c486610b8e07720fcc08d047a26e2046c14101b212440fc8475196205041778213011a557439284750bd216b417282ef0912119c8f18533004e365a046c25f08ea12440a0809f1cba04548d98dd103f205942ef80b505de027c12f82e505d605040b18cb10426045472e880d011a08642f8816512962cac8cb91490572196c34f8c9910be426c4bfc3231d4d252e0e58cb10cb61a7c223853b12224e7468889ce8cb7385478142199a3e3e949168d1117b2022c74341f988ea027c12f955f0282490c4f5845508b606fc20d81890a0e1b840e18dd1239a205c17582e5091211d420d85070dc21b8c22a853f04be065c17780fd1a4a07e44bf821883f307e410c4475813e048432d814108ea12444a5918b0f420b944fc494b9296196c3d081412316097c172829d08560a642e8954a9297196ca4a82e512962d569f9829c929711d417582e50cb6525424882ef011a13c47d28ebd1306022c69c465b828211d40b2825f022a177a23ac141248615444f54219a4d2252a104c2092045050610c814108c908660928121028206fc7f58cb104be47b43d08219080a39da10ccfeb0922086412f81410382061c0df87db05ca1e841f08415002a2d5210cc48909223fac2eb814107c2097c0df8415002a0bac17281c1030e060c3d08219270e11d210cc1410cb6465c7fa82188cb7050417582e5037e05243d0819705de03f432d861708ce1fe429f8dce96ab16b417582ef0e3a16345aa871306d652b46ec4ff5857e2caa4fcc25f13f256827f5c14104be07040c381830f4206fc1f08415002a0a7417282eb0856160c2c282b3061e16326e7cdcf24d23faa299c53303d53fce2e583ea9fe3151c57d46d5a4ae1b527f6d3c3190111ae196846a9fd72fe458995911801359631a8d649b9f309c5908dcf1849050604f81409acb09347da4b619aca47aa42fc85f22360ae4844908707e63a020a0c1210281070e5b081c29fc7424480b82bb22193f062da95a0977b192c4c349918b16058232dc43110862d84903437d8b560b942f4865b12c1050608a81411322106c5de8fc104be0b941be8397055e3f6e00a88369f93381c15f8d1a86fb06b44b88575018a0df46cc85ba9f830bbc65182e505620acc1cb80c512e12ef64c8841b0282097ca8486db0912097ca848bbd04de0bbc17285f10bd2545411842e985d23cd27dfd0e901063e6a7ded2cb180126460a082e5022a0bbc14e848905b61244a15825f13223ef44ff81029323) (ReplayFast.packedGroup 6 0xdac23a4995a5d61834159801d250a24d24bdc49104bd24d6381871f126a0a7232ec72512f602341af8c690e4a4bac306897b06be0a74a358995024e19724cac08d23d61c7c7d9848d0a1d25ee306841b04de16ac4d292eb0e064a14046897b0b0a11d24bdc5ab04de24344ca89df0b9225ea6fdce7d124e143a682c4910a1133ee30692851c4d318e3b18f3d1a41181e31588fb13a913e6303864a89ef39ec80c43e989f213dc2e783e8882f012c20b80a492bf096c4aa47618eb21d84601484f8576425a2c7d3bf2bc5100651d80cf15f9057690b95430c31046e7e68f6b023639848188fad1a0a3f642d0815d07de106c2018c4d1fae3edc40f85bd00ba1dc42ff94291f420d5c24e415d82ba318c0908edc82bb34147ec8f871a0a3f6420090311f5a046c73082bb1efe17fc0ae8fd70b1e0b346a3903b1f4105766828fd9080240c47d682bb1efe02f46cc88c7109e3eec4af8cfb02ba16ec7db8fa31946211c7b94401909e3eec8188fad023639841fb83f31fae3edc6318edd02bb257c22e8fd30b8e49246828fd920623eb467d82bb1efe02f44638d9902ba15ec943876f1ab60db48f08001080207347e24c639a0a4092427cd051fb211247c3411b883a37ec76e811b19f6318c7db806b27f606dc0d784a3008e3dac6828fd919f60aec9bb8f7f109e356a6fdcdfb1a0b34140928eaa9a0b3414755ce611ed63aac7eb845f1dba111c818895f19f63f3420d8b110c4a1c542dd900b05723dfa805c5ab10be1e1a755c45f1dba3dac8188fad07ee163c7d085ff05720c547bf9035000134160158cfb18c63edc0358eab0c5618940a1898698c740c47d6829b1fae0fc47b58c4d103a209c40f91a30fa61dc47d08d0505363f5c8188fad18c60d2c3a9900aa06b0b343ce5031a072115c7ec495f8cca3f647b58f872062257c69c8fd71cc23dac7d08fad07ee0b9c81a8f7f1a8e17fc81dc31506da000281acf6b0cca0aec7ec503188b240c476e4dfba06a3f624afcdfb00d63edc4af88211fb240e67b584591f0f0afc76e4dfba0723b746fd8f86a0733dac6fd8fad1042409615f8fd89bf70bbc67d90311dba011c81283ef27f63f340db81af09460bbc01582e701ba121c6fd50259ed60a6c7eb864d204940c68189035857e3daa4afcf6b1f5a011414d8fd70c9a0fc44af50318cca3f62812cc8b20170a547b9484f80d60b3c9438d470b060db49f3884e9f473e8402285a9078620748d185ff0ea60afc15d831506563b747bf8a6f00013e3e222918c9f0f11647d64ead926e383a665ce4f1b6255947564c798e86332c63c4f139a2a120a0c7c18f06792a3e3b48a8e9e033c4c780910e9e273c4c87f84c321d13c4e8c484bf21c92b4e98b8ad29df31ce43a0874919d10846a9d8211010d204640893609d230c847d74da1811a00ac71042dd81820b726b5d26914bd2466046802b04d6246269ac2f115530b3414e486198b215dc1f8884290272ccc1768b168f0f0b44aa94237846608dc4c544f389e604aa3adc1371f451c16750831d1d191a762d2869c83bf077c25c46e5aa861b92342d27b02fd03c62c9890901e116ce3938b2c8b3b1dac3f74565927a259a08ec08702391476116823b0379145e012801505521eb225ed1d3064a1594411447191b6393a200c4e30f85029e19280a6876f169c01b94308703100cac4437580d6100405242e98b660d92000d00b1b4200043e8882505d243841ba90c90fe231341f783b71d2215cc1f990df21b2433433484710a2e434c25e90db08ba0e0228bc5c702762de427184b50afa1c14ad3847902b911c600087d1104a402c1ba90c9189a0edc74883f3219a43642b990df07de1fc46d08f8f1f0e132c27190db2b4e1a1423c85bb0a0d0ede1db90cf00021f44412900b06ea432462683ef0fe20ba487087c92372049414d90df07e24364866806b284a40947c384cb09c6436c951845d08d2336c78943b7a0160ba4870844907030afc78942e988ae0ba422f8f1285d3432417490850572402a174c0010fa2209417490df21b20e0422d90da8703402c2d48d4d0ae631342658e9107e2409403590cc85d318341378665201636842d5844708b61fc462690db1e5a12f426583ef21a63e3c91f85850a390006000900b1b420e0486f83b71e260afc87085ab0a2e02348628471210a09bc3068da708ae122417490c908a20df455d4471a0160edc238451780560e0486f900b076e3c4c15f90e10b5619a46d082b9210a1834223871f0e2a0dac28b851d931a218477c4517883643621dbd00b0242116486485a908be438415d9085017a178c7c7846121890e061ba90c920160e041f883f7219a4364748806b204a2324862438186ea4324805838108a2011400090630b7e16741e1881d103e468c3b89221076e3a4486288c906963e3c86c828300aa50921dbc00120c6147486243818002418c80580fd024a3a441fb918686eb402c22c8f13057e115c870416980ba0fccac9400180020b34842900b08e20004166908502d2402a043c1b30a2d000681880011f1e0a5c86f900b218a23243e88787010e204a000c0011e26402c15f82b921c2421469a87991b420004789875b20160ae484282bf21c2183469a8375011a0eda1bac37506e60e041d383a90dee389c0c389e69027433481a90d88eb7402c15f82b921c2)) (q (ReplayFast.packedGroup 6 0x114e0048452889f0024227442b801210aa20ac0090829268600491b287f700241fd436b80120daa17ec00905f904fe004813e84d70024135424580120912118c009046123fe00488fe83d700240f54135801204d2095c009025502d600480b492ff00247664929886e4632294c52908cd23d66c38cb9034248c2474cb2917da30bc5368dcd16d910d6265843490b3299c6138be7164237345b3483987e215da418cd471c291fce7bb831b20f11f9e18a83211f163e0c1f88f848f6f0c541908f8a855b009499d86a5055a11023dac32302351e760048d51004a36ca3beca3b17522bf45c38dcd16811dd63b787808e9b033c593469b94ce309c5f38c250eea2d9a1ebc4590bf10dee1278bae84872cb4aa58505011a00ac12180090c7a552a121c91f0929081610288870e4a0dea102c88724f2081412182951c36519c1bd4243870608160c3888724f21ad40468243060a27844ef8809040a0dee14b835e840b00ac351891f040a1252121c187110e49e4046802b0712154412d837b046a01b412186fd0e26259c37f893c848700243b186b50056108411c82430e563aac320869b07ad0dee00487631b1e0deca3f47478012507407d89d88e7f240c47a841d246919de6288ebe8bc33ed42ed85e08c63033c709461d80121d5463d45c18012096c494401b830e006a235c72b0e023b2a198c00909c6216217bc0091ace1e72031c5c100c6011413385a1075a313464583990bfe207430e82bb236e468c43d886b07b637143a98c1706960bdc0c087e7066111960048cbc886b132408d43978912333a1cac0091c4d0d3e04881b8865f09240fb87b50f6e1ea43cb947703450b1e4869416854b197caa8427ba9a64052117c0910132076203dc07b288a2adc1a78abc80f7387456e40098012115403d822f00120b1c13c87470e7e0a7402593c929ce1caa098d5a10afa2de203dc13108ca1b8403d4131801209ec3a3873f026109ee22a8008847b18c455a8ad6845f00242078464842b1aac36940a7836a0e5a006c091013200ba004c00d0012029c10a8bf11975029e004800d12fe320c21a8009001a349c15f8e288013002423580091a16029c15f8db6814f00244bf8838801309ec21a8009072a023413d80a31062029c6a04009842a2fc400440a7811a065c053803f0c9a065c163936508ca0fc40da82bf19ee379c190842d1c0e138c11740a7807e1934163936508ca0fc411e8d13198e50d40538d2f284e341c1968317054a08be24392a2801308bc3be80090646330a152c4d709c6346c6a786770fe60cba004c2c70b7e20c4152822f0efa085402287d517e21f246618c9b23460cb40044395801a0b1c13c839505390e662cd9388872f5074a124395801a0e641ca8aaf1a9208bc06689d7072e50748104397872e0e643a6839507122abc2d988e892ff003403c9408907310d4636446b842a2fc464f4435824a20e21cdc41d119509ee006940884bf2abc0469302813f016c01c859b0b7e0fdc04f423d87e21194689806b284908be7b5827a80f7106c12f93ce801b3dcc418823d045e0e6c14d93cf1a7203f40068c9118be342c03d8cfb08b6111c6818d231a2e506c30282c700b616944668dd5103a0fbc1f991b908ca344c6df93ff1a3611a41dbc4e32b4d01ee163805b072e0e641cd8d2b18de4ccc15782b107de0fcc00e80251946119468989a10d861b8454e8d071a5e11ac7e4400da79e03f469c829b1ee620c4163839707320e6c4bf800d057e0ae46438db71af20abc158801d004a461c4d083ef07e6367465184651bce0c543708a9d1bea38bc2618e06801b511c41882c70e7e08bc1cd827b1986327c1528cbf18ae326c19183b72a560aec196812f0f920fbc64b944f086a329c8dc85fd001a426403d497f85363dcc9e780fd1a7220c411e822f073633ec22d8c6704f6330c64f897f196d319e16382b918ce35846b8918707de0fcc2328d690b8e4d04370897f1af93dce0668f6b97e208527b0c36b0dd924b62d8892d120a040a7a1ce7d19b93b0e0f68ec28d3b224c34e49af99f226bc2659172810b0fd402e80849e7b016c1fb8dd49ba7094ca894cd1a93a374a141c6170aea31dca4e8cd10255002621a800905051e1e1b2857927cd0b76195829281e34f6c8e8830e804f009c078424184820b72108cbf1042108de11a82368c2318443c3408797e2021a796c26f1ff13bee2cd944a9dbb03e47f5437b8e8e0dea11fc08d047d1cde2d787369bb71854974437580960dd269cc29b1a7133463a48dda993b0ef464e44b18e8e12c2454c60d250d11d61778474840b0bbc0158279058e1d9466841fb809a03741028bf103f5096612c94cd011a22a270ccce71c3120fe0a9883e9b2f16b46cb407d873201f20a6c15702993b5ea418efa8d2f1a5c4fe4dd3872a374a4a9c70112a53b4e2a58f2c86f71a1c1bd4dd98b5a3762755c93f2af139ee64a8d009cc334949ca40c7818e119a634c5472a212696028919e932b106c33043c58be60f124bdced712f6046c2608f4292f712fc2668ed2926b553449a8f6b0982410249ac4bf099a3d8234fc62b0a620dac64c4475824a0b94315860d05664a1423a801d13fe4bac137869f0e3e12442448531053a24d45008cc488eb0b9423a465d81d62ae223ac12525d61c0c30692850cba25ec3b189950db6) (q (ReplayFast.packedGroup 6 0x34e100820b0e261d8c0698465084212844eb895102320a72069c3870d421a8c090802b120a0bc203ac713070a1a8435187630db21b84081863b011e254403a825d01ae034c087811904022f9c14e8cf113ad023e1628275121101d638981030db21b8431d82430e4e1a844a8825d16e201d4475891f28da07f412e8467022a25fc63c40758dc21c4c081863b12a201d4092950080eb1b8438981030c76254412e82170d421c9c4f581d70e9e2d4c36c824316e21d8c48f8075002612445f840758e4e27ac04781d116a600bc14e807509fa34125b8c015176d2dbe168949c96cf2aa49f74217846a1c9c10b4b5f8e3a1c4c0954b57889218625a9c727191111960f5846489c3096c10b8c89046a1382317c7630c5d2d160cb849c960f019c9b54a8f82ca17024c6c6250c52171c4c649afa21e405c18e90be910733e44d784351f8d0fa61738a8e87cf0fa41f344a18e2619943b486a305de00ac35089050256108435889271106112430c80bd23c24ddc25048838ed20bbc015890502561ac4332888308922f4a441c0bd070a220a250c4a11c1d24b6387892c95e316b42298592866310741984ab7880e01ac9fd4aa7817202ec2964a97883a250c288433189c64a8c23d83309463140c0b5495d92c6059407940a7824a029a1fec7711df504c61fe813089270124249479580fe0dec3ca81a285630ac466885750b06162c0c38c4483ab07545f3473d811a0bbca898ab88d8f46c481546318a0a31f2270c369248512b665c9549062a23047c441ff811a00ac009801d030a07fc4814391811a00ac0b281ab0b810da6046802b013202442e040e3811a00ac23d806b0b8103860708a9701c60da42708b5e86d30bb45b980e1152e2d141c38af1029e03a4518824f019e0e0c5ab81c703de1ecc437957c81c74b2c5af80e91462038454b80e316ce069cabe84ac834f01fc127887110e61ea43cb81a705eb088c1bd40e381c64b2c5af876b01c22a5c17a836915e22d140a785f70d8e1cf45b74369a5960e1c5af42f58eba123c5b940e18c6203a417880e101d228c43188b7306d22d4c13a8261070e0e0c5788b4516ae033c95f854305ea14fc5b887011b9e10fc78680dd008e2e9a070c63116e61d741b48b5301c6140c5b786ad072203845af463186d22d4c1768b5f1c0a0d1c5a2439181d255fc5184369840a038a0a6c0a30721038e55380e301d20bc2071cb73029a2a5c0748a312afa21bc3d988710f522dd45a283570c62038a0a6cb7316ea09841b480a32a162dbc354875701c32d1407080e3870e2bc2070c0e9146255f4439879710de1ecc436880510e2216c12b895d019e578c9d082210446038c070838303de137c5ab8d95029912b61768b7286d32dd45538b73095a2dd45b385db01d228c43ac931f10da201412b95132aee17843988383070e2d145ab8af106320da2553c2ed16ea12b65af8e0506aa2d12147c02f095a23ca03bc28f00ed17662ec8ab7068e2a9a365c5510d8917661a9834d16fd03a696580e889c30d4c5a240e985d60b945af403584a605e43548757273e1384583887110da0174455884102f21aa412984e10ac61d5c9cd86cb0d8e2c1c33785d9006a03a490a478599be01743c24ce199ae0afca5f4cd985aa0bc2666c2391e72164c48486189993278c2cf4cc7862a0c8c0004c25995e0af415f8f5695df1f545774ba19f963b5415f8f6294cf40448098515202d17d632382f0849726d45d18bfb16422b346128a67296e053c0e480cf049510062008ba0863f0c7c2fa811b063600022fac31d0be92e8651d8b9317524c5c5d04cc59cbe3b0c7244369838e0da2661cf7705723b3a323c6471e4d13765cb8a3f176a2a9c26e8b7e997b0a5465e4cbf8eaa4dc265ed2e30149181e51f8bb5172e4c5c5d540098012181a65dc0091ec11a7e004869e925b0024496428380120a0a65bc0091df113ce00484f293b300244ec491980122462296c0090a591b9600486e49963002475d4c3f801230fa08ec00902391d56004875493db00244f64ca7801233a264fc0091cc5326e0048ccc85b3002416c4c97801236aa4c2c009130932460048cb089df0024277498d8012263225dc0090975321e0048eb0990700247f94c7b80123d2a1bec00906f931be0048cc486f300241bc42138012084a5dec009177931b60048eb4932700244c941438012050a633c0091d3103de00480f69147002445141ff801207fa62fc0091991315e0048e888d2f002434b463d801218f2628c0091bdd2fc60048e1897db00246cb49fd801227f25f3c0091b1d2ebe0048dd0877f00241df4b8780123762597c009165d2c460048ce08407002410149bd801226f256ec0091aa12b5e0048d5a8c1f002430746138012184a55ac00919b1261e004898693ab00244ea498b8012262a4f7c00918f51c86004872093cf00244f74971801225c24a1c009128527860048b10935b00244d649d78012279a4b1c00912c52586004896080e3002403849238012248a3a2c0090e891e3e004878e80bf002402f49538012254a005c0090015172e00485ca8207002408146eb80121baa364c0090d91182600486088d23002434845df8012177a2ddc0090b7515d600485748adf00242b7446d801211b22aac0090aa9154e00485528a63002429844a38012128a231c00908c5) (ReplayFast.packedGroup 6 0x517c0138f02814319fc03e9337021a051403b842302e209c4393871d0e4a3c1c14e8285066e0a945af400b8142108c0938115091a002c56280b4804f1c94090802680fb051433f81e90cfe1c7403b8145021a035c113872519fe0db403e42278d46051403b822681af48940508423024e123406b86ec821b051439284910219089e33f86a50d6a07a4aa541458e261c9438e8077028a1a8c0b88421044e0c0c0908f0286070514351871d0e2605c421082270e4a01dc03e42278cfe0db403080251e5905c639280770cfe48946e08cff06da01f44918f02828b01dc393871d0e4a19fc138814519fe0c3c6e78383004a1a9478385b5299202340138467254222f411389ec828b01dc33f92250e4a05145af8339066e4e042d6817105ae009c2bd8f0306da517c94383a717cd05c664d829c828b1c94181810d004e051403b867f244a1c9c25b817107760c4401288bd08cd0eee1b68f0286070494181807705de5574175808d0cfe1a942da8e7686070514156c4792981051603b87270e3a1c94389867f04e21afc8e88d0116be05143f085cb1e0e12e432c847f055a0bbc172864a855b01dc8e887250ffa01f60138f0280ef01dc03e867f244a049c08a80b506722d7c2488193011a0bbc46c95af0a1d03de351851080ef1c94086802700fa19fc91287270e3a09c403b8467002a005c0309415055a081407b8b5f0d7e0cdca1f817109160bf66d88396855b1c9433f8077002e00543938027021a119c03e922504e20ab420e8295268a50fc0b8873f0a190ab6392807705ae05ac013810d00a50a3e4b8894300a503de3a4865f19b24b8a03ec67f061e01f40938115162101f633f830f002e1c9403bc10d004e19fc912872708ce01f42bd85ad0d4601dc67f830f1b9e0db41c18025254211042428477152e25dc4c18c4a80ef01f4351810d004e1c9c233867f244a01dc69f848508e653a43e0407780fa16b42bd810d004e1c9c233867f244a1c74156830300ee2d7c34b8339066e05c422080c3016a233c14e40778e4e009c086846700fa0ab4181836d0d4619fc912871304e21d2407b841d091e100ca4980f505fa05c421f8cad051e139c03b42fd9bbe3562156c7270e3a19fc18895c1055903de32f849480fb0434013872708ce1c74389867f04e201f417e86cf27021ad421086e10c1e242448280f7110e24846e4829c85fb0434013872708ce19fc38e871304e20bf203ec727004e0434233867f0e3a1c4c138807d05fb0c3c6e78025117a329a03ec10d004e1c9c201848f08361214233867f0d4a19fc91287270e3a09c427f807d096e05c4156941505e1043633f810d0622005c913871d0cfe043418687130b6a0bf421086a485fb0eec17e867f021a0c4400b830d0b6a1c7416b827112121efc3ce91ad0d4a37c440482628a4f2a2c53e835514f10eee33f810d0622005c2da91aa85fb19fc0868311002e0eea086c10d002e0bf41ddc5b5091e46b21adc29d05ce3ce217ec36d0b6a1c4c13882fd16be20d4221861885fb19fc1c185b504e22eca086c3830b6a19fc138810d176619fc187836d0b6a09c45af844314c5043633f830f0b6a1c9c38e871304e224142108f0713c5009e38e871305ae19fc3a783831bca0c3c0868ef705e23de417e85b5004e013a17ec67f05ae1d3c6f2830f0e3a1c4c1c1810d05e23de477b91e10e4e09c417e9377126e011c9a280270a2e0eec35187492306377c65e841d1fea0d6496587c71b0d0bf63a78383021a0bc433f82d71bca0c3c77b836d05fa07a414e42fd9b6212520f4c5f7266d0436086865f16bd043616b87130e9e47846f282fd04e219fc18784a106560e0c1b680cd0e4e1afc19b86bd10361164224848f2052383c32c8a6307764ddc6588527154e065c08681e9132e3ebc23083210f9e200c965835a83d307a472c8fab02ae361a17ec67f061e0db413885ad05fa0cdc7568a628e9f19fc16b8de506211cfe38e87130842247c69942ad804a1104699857b05591b3e3df843913c50b5e3678449070a1b3c33f8311004a1c9cae0871d00ea09c416b848b9e0e110216bc387070a519c33f87271d5e08b4ae08311004a1b3c45e9223061a2d7c19b82e105e2005c00f827112be01d424588cb270216b414e40fb85ae03ea367c67f070a0c34188818b003e00941c388bb15ae1b3c5af834305aa03ee76f848701f51b3e1c2867f06220094186818b11762b5c51d8017003e1f84a338727070e01d413886bf066e298c2d685b50d9e333c07d46cf81be033407c82e7092a3c4439f8ff529ca0d64965858f24be1b3c3a74a3b859e0aba45dc67f0e4e01d498e474f9f4a361c60a46078cbe04aa1f2c47907c911960468950842f2d0451d89c3175101d6392807483f313d409540d385de00ac482407583f20e145b780d300ea3c0a0fcc0d30e4e1c4c3518b5f0ec61194210838503f2085c1f6d3df08cd085e14e9501124e2d9c30c41f981a601d41c292231e05043e009801d003e2464a0e40d780160fb2069c0750e260e141c386a10d461d8c36180cd041e082c10080d3058a023c13a8b5f08ca108449386b30d62128467f82e501ae011c1228295004e240c0528d43277a11641f78485080e043c30392cb0c6d043e25681f9264a22ec6c640d78ec61c4c35186a101a6023c2328b5f058a09d44938aa916ad)))) (q (q (ReplayFast.packedGroup 6 0x4a8c55b8aa7036e3e0447f80dc8c4f117c7678f5b080f0ae403d8f7680c7101c7c984131f220fbc7cf8f6d1f3a018c7ad44a39f3e103615f8f5a824f049c7cf807b08be330a093c2bb1eee19ec093862700f63e7a093c6691f220fbc1f98f991f26171c9248127115a32fc2dd8ca3250e2fbc05a41279f2201ec7cf866907de0fcc7c98f990cf600e41d3812705e21034168846908e63e5431487f1094635ca314cf910b52207441391b90fa6336c31482768c4f0afc3138ece8cf719a47cc86e108365572313cf5b1f22189c2ff46299d9e3d6c313c4a905763dda254c31f03170db43b780bd14de162c51d8311244a2f9c00b818b124612a2311c03f0072011471a460d8c1a05c46fc460d9cce32a472645318cf61a4453f44a3953a138c00f89fd0dc6141a206c4950702103213ac357181909c60bc9402823f0adc5cd40ef81de14c431280750c5609c40158d21070e17dc3b184f50dd20a5c30d8629138e175c2f482310c5a26dc08f42718a6218ac31280ef00ea09c42518d2084e314c4314861b01de0e1c136827104ea1a3c48b8d91157114c62a880ef00ea1d8c1c3894f24a2175c16b82ef0a6209d43479483157218d439e453181de154403a862e85af00ac31740ef870e14c42a880ef01b6035406c802b11ee183416b925115ae002c19e82d3072e0fa216bc38701b6035406c860d005623dc2a8892119e23b0414b8ef705ae1d949d689068c1b00ac3148a011dee2482077c3870a620e1407786bf0c1a188c500802b092204949c74623870e1544298838501de1afc306874924a2002c31382f10c4609745b84627850a0cf49b4823b19124e343c08bba8c4714c41c380ef070a1afc30682f1055e12442878f028c1b1d0439c82ef0cd20b9c3148487091e26d4287844f0c1a0abc781460d9b9217e667089ca81df14c42a885f901de08ac5b840ef83a6009400a83871872520c1c285510682378c00583110d0e522c178825d01de1d144f545f9870e14c41c285510c46183412e82e5055e189c14a829709121a5c1a086a51d5e12444fb858b136a31bc2fc46a584ba07f408a80b48d2f0e1c29886230c1a189c14b8295051a0974a418551046612440c98c8911ee26d428889e700a23af2313c25d070a15441a18921067e08ec2488c8900922f9c68f829c8c1b14c41c38623070a15441788ef71da2378c3068921067e322496d805100160d642858d108c471d946488629070a3c0caa783410fc2196a306cd3b28b21f84911833f067a1d2478b456f8e221c6c09545698516063a298c387155d13764bc940d27b912ee3b1807511c111d60e382a10ad106760bc824f00fe0672180c92b0c46189c2c2892d1a410bde2eb812506010a3e1308189231e3354501424b845222da05cc049033e04642f191cf01720fea0a1c4b7268a46fa045c053051e05aa03dc07b08ea199479a82f080f7183422b826f05c60b34168845b028618ac25d829d0a620fbc2fb85eb1e6223ec392824b0e3e262417b89e31a2201ec0458b2a8497199430681430c5609bc16684bb053a14c43928405090a17dc223845b05c6115c23a88771c5a24cc1258429004a1e847478d11053a175c18586968497050c12544bb85a222a4171845b028618ac223860d04de0a6c37284bb04971c7c12544bb8c1a18ac769845704de10a401284dd01461c9403c871f0e2a13bc25d89e31a2215bc03d808b11d91376214860d175a18ac23a84dd1b91050e1668f110a622aa431582d1088e183423a826f15be46340358143130d14c6168847504de2634223918d15bd092e38182d102560b3422d82e30cca0db4306845708ea09bc315844713c627544938ed318a2092c2428531053a175c1b58af11a221a5e5ec808b257114c6306826f124e0e14051816b106a2abc3bb831f1d0d092e168862b088e1994769870304de18344ea8c510256249c4f1845b05c60db41c28457115211d42988aa90d2e34445f7824b09bb0fec42f8ade8497092c0b588dd09b91a5e306826f10691a460a88157154519ee0a8815315f9192e8598f4f0572413a308c2612679183e25f87348a3706d4032806718cd059e7c78494823f4e4c55c411182ce047c08881348a1b05c47b28325209d139e273812109120bbc3088f030e761d2439286e92951139e09082eb0b860bbc31685d7011a1224308829709ce0b9427c8c4b136e1cf2273c2eb011a1a3c27394cd05de236436544e78e761d24a548609094712241be44a18e4218ba246c9b925ad066e432867d27e10436250819b021a383a0cdc66508b219a422e84870892123c2db82e70ed20bbc37384f11bae2a9c418880d033619ea1f4c06d1f010436334866b091e0bbc0158295094213c41f489cd002600748f0810d16f910362068e0e89174f24278447f80ca120a220cf63099e412219cc1b10c390c0e1fd82630f1d0bee01b9520854b319415242278082089a152c69713fa1a4428d84e505f50a1e25f84c10235089e19393ea83f7372402393fb239e045c122417186421ed20a2c2870a3104360d681b3094600ac04381fb00da242a06bc5a51c8d02865b78553004a28ec5884077817a4dda013c8f124464632005c14500ee19fc912810d00fa4cdc14c8171001602840138383074e0b8c2428c96804f1c9433f922500ee0514086807d266e0a640b8800b05ae) (ReplayFast.packedGroup 6 0x104234839b0062303c22a8e732b42110c2bd857d1cda10c49438bef074212fc7388e6f12e20eb6a6a897e874300cc01e8e791ce60e84737876308d50e863378005800a000c28a84ab235e10ba1cdc62318d639a40198ee482db05b4092839b090a232a1cdc04102da04dc1d0839b07f611dcabd93df25fd0e86053804087370104092802b02da007c09b9425090a232c1fd847d073207e63b181f88733072c132921682db0494020803102d90c060d58b0682db00ac079816d02de06ac1b4427f80560c044a842698d62552a132c5e917d9077e046816b04ba2762020cc9d007611540208e33193a00ec1b286732786259c2c0857b03be15e475541df993a00ec71982e90081073633e89e48083536c020894082eb04fc10981df016900ee68c8ee500763d720b4c5bd0731045e8fe880508e9040634b89ae81ff178c0159377008e240c0fd40d78256485c5c386e881571ad449040a988120eda02ac01d0026045c08c91cf048900fe62587291896004422b8c9308661c6c05582b92122233440e91b72372035c27b803f0bf6162c305908b1b7e42341348022807f008c46688231126209c3c4881d109646dc26482b90cca05d402a85850afa164437e84470e3e422c13f907902721a24664908d007e145484484a50806135c1f24055a37246dc15c866504d2423401f90890806111c84580ad0a2a0734217907908d2325404b403f909646dc15c8d5f04ca00fc0a483f10b7a361426d805510d602a4234839b1d0205a407f942302021ef21cdc125036a01246aa841d07363724015875b04d5015602a805d20423a02134d23316f2135c84483f10b7a2a7c1ed8e8100aa40820bac66d0cde42349198b7909ae42240538a9f1d01035e4668823112613242d486650046106c4f087150e3e1b0c36d85bb0d2a1824273866d005624f2055c02308663fa40558c4b088e4044302871b202e199400884571926035c80987250e46233440e91b9074211a441188930992169413483ad0972161433686810e3e21ec34a86c31f6626547ef85bf09ed035e01f81752372207406b87298e4a1c8a25cc13b0e4a1c8c25c88cd0a2654e2008cc4b08ae018c625871b0866324c00885a9057242442658d4d104e1f4c392856d0e4500466258725192610cc38d90171fd200440318c4b0e46035c414881d1ff646e4223901127c6144ca748a668e37116c62544339896116c62584570e4a111c78f8f251e2a3bf478c8ee30c0a02dc26487f1103a208c8dc8893086605d42898f1b29d209fc7854711834e4c7a383ca631dad146e0da841d0092146c9ea447f80d611fa21dc4950876120a314c5c70c511b9654990a084db0b8c13684f98b9a13e2136c62b05c61b941c3826d0ece0e0c3948715074e08e479c83bf0c4a164c22388e48e0b114c02f46e5851a13e413686e50c5623ea372c26d0ece280409546e184c2184428e8c8c8d9f009428b831086bf17dc1af46cb819e4de232ed3e51909083655c82e50cba18cc31a80e9041a49cc5ae453182d6018c2988d368d7b144401146a582d61f1c03142838ece0e0c1414697998e1ffa011c697188e116401190e68d2f117c78e86972029008e09090150046126c22e8063220a252c0c588c08d2f0ae403d908e81073efc0418f5e8d2316bc8d5468792521252314c4092491189e3828e668bdb07f410380b48aa7110c2114549808a3a72021c04300823a2a296caaf00c512de2c18d6e8953322491a44a78b760dac9fb440d984a32bc7b482b91ef9049e1938171024d0f9e23d83e6880f04ac1b88552850f0a1c8b684cd1f850ec6215829c844b0bc414b822486631c1c2dd42679bca47243d6422791ce237a058c2670162116477140b188aa1164058806304ce3c7c78d84c1044e4f7c09340b180c6099c2098295278620849e4812706621f3c44984591e3e133413f8f0b29d212dc9a280b086630c9c0208aee84cf104c09282952786208403180cd0076099c9e4812708aa0cc42d38327079e15ec2be82bf2222419c886896922121f540f687870f92129c87a91a3189604a46e28bef250e12e4162852d1bb50cc622a88212036110c13384132792049c06681252786018c80c901711ae404426680ad079e15f419888cb0972144caca88670a910cc620993c9019a4f0c41084e1164249445968b350bda176c4094267a7be0cc414a93c3024e11542218407057e405c80c8fdf2022099c1d84407857e404a198c06327be049c410910108aa110c88690fb02be0c9c80d4127a03a11647928457057e444a031c0630c4e3e7a031c40d1d9e117403140dd87e24d92031c0631d9e3d6c15f84071f3d018e06e845f024e107c14a8062824f11647c8845f1f3e3d6c0908331024e0aec7bb862905390cc624780dd88be11647c88f9b1f3204847ad84a901ba223c4128c4d129a3e5c33d8f9d0ae60fc41988e508cf719a40ee43319f262adc0db833081bb11647c88f9f1eb619ec090802b0b420aec7bb8687053a011c03b81fb01ba388404885c1092a0b3c51a83968d0f211c31485fb0c9a188233dc29b024d12a622c8f911eb601147cd8f9f0236035c41387d305763ddc25484508c5302f41668853055d128e4158cde824f39441de812681bb3d6c14a8f6d05ce3e7467e82ef0c9a189c24384a31d9e011c22c8f9119160fc47c98f9900d6)) (q (ReplayFast.packedGroup 6 0x1140578481230201a4025802b2b362a9c9fd811b005e065c094911302e2504c0ac40af808a110c022917908aa45fc7aa848100d24574057916d024e566c0898122824f046c093815e82474574022804b22f211548bf80af22da14547aa8069024612041b285810a6e05d4249895482eb45e427b811b050e07b459840afa2f201a4022812300960d942bd857d0b0202bc0ba4123836e048c20b40af9eaa0ae494390b8808b45e424081c3227202bc0cb81b5036e046c889817108c210b43e8916d104a011414d918107e245549f384e30b0a4a8c23d89bc808b44e402281c3078502be89c917900d21204092959b023601140e1829b2302444c46487d1104a02bc8aa83f1078502be8bc848118ea4f848b64069853646040349077015e13d408d806b22aa45e4240911302e223243e491b7065a116489c83f1098a35b2196c0af09ea01a483b806b22aa065c22c911302e2046c0e1913908c210b43e4916d23461d4c195832d237e0002057c4f5015e44e48898171088612ba262cc7f0f0512be27a811b1eaa12bc29f801f003a45e48ae815f22da0ae41b290b90af615f49b88bef1ac512be22a917e815f13d408d806920ee01ac8aa85a9222611843e487d1234620943a9832d0002131405784ae898b046c262814322d913d600f8d2922f112be14d9180890310748bc442985aa4fca1f1c08d05de08f42cb887c815302341778ac9163a053c5ce40078042023438a800701de02a4156c509004502a63b182ac80431d8c38a85cb000e00841c280a9055b561c25d83e3252e16ea054c3eb003a10a46d68ccb12a100863b187150b96008401582ad01523262010c7630f160082156c7630e2a172cac3865c81530ab42dd4021805613d401587630e2a172c00386e90dce261c92485090b5612042718d151d4e02d476294b0800f325401085e30ec6146462a873701521b6c2d586292b4e171c6c58663263618245de8593295e23ec162868b283a116c257877707060e141b780e9000d178e2f18dbb2aaa173c4c345e38a4216feac4829c8a43171c330451989e21d8c47095a68a2f2abc01144d98b8a1982265c08d05d62aba246c4d9144911d603c848c889b2ed44e18a3e863f0e9c178402d863e00b4191847487230b8c070427f924e1bb20fec037081a132c42141c1921a16ea0d6c07119d5059603884e0816701c405941639d463a920b0ccc7000a1b4418c88d2806f226401b82bb057e3c120aad36325c505160b0834280e30e1c038851702aa051403a84f082ab023428b807100ea2cb413f8e52828b145c0da81ad028a0a72087d269182903ce239846681871994781407182c6059412d808d005601c403c81b501460244180890b0722146406180df01e60e14a2c810f00464c0c5ec827302aa095c084879710e64b5c2ad8541183d043e04882950146023465e925b0d72325a038c08d005601c40c381c10516043c54741c18a2e0a72087c08d02c6059407a8071231611340b18165011a00ac3b68507051624bc4ae8385129101c628b81c1021e0a7428381ad028a07f49f981ad04b60234015897100e210ac48585790b0616140618ddd28b248fa087c1c10a2e058c0b2825b0f42043c8f6802313062f644e78ebd2b42539c22c8fc10aa215f466b89cb245a0afc6e341c18a2e02340e081ad053a11340a2c08d00560512226c48f05e10706247825b03820f843d0810f2a16145c0b2808d00560bc455486471c4202340158f031222113445f451782c6059412d808d0bae19a42df80a30bee178c8c582970f4224641f0950b070e4f2c011930317b204c46f0862d0c66145c17080c928b23adc9658c09180e2f0c5ef85410a41178e20d85bf83fa0594334816304b6023423280f512e2268408787c3070a16f601384948b2337cc01144f7836a1b22277ccc71079136e38c8704869f06141a744bf8d6232ea16cc2cd05b10f9600a83e48077327401d40c1818228ea17dc04505f512f62da9472846f08a411b4379846a0de2109c23b04250026312800884df09bc7544195832a04aa25cccc71e8912ae26784bc894b1d8c4a744a38c5613ba1bcc22906f1084e115821288ef1ddc07444078b3e0cdc203447586320c947ac402d8236000418b831e800b00b466380051de911ae3f3899688d3033c95e92ab266110ce16882b50dfe04aa217c51104c254220d0c43118960684206440985c60a4a1fdc1bf278613c21f2c025017a1eb216bc07505ad0f6e19283231ed10ede5e68bfb068e2e8a1d6c0e503e337a4abe85d703e221b21d0c0e504aa1d7c8c98885101e175c0f8d1fd03e20a720b6d2d91a5a2ab41aa8ae282c3496c35c8160826304c40b6427384e6538c9c18a4684e72d3c59f834b16c905b65e48b9d06963082098cb8111f900f65458353163d00de7a682b92161001e13180b4800b0c647704003808205b41cd8003090a3f02001c16d007a000c77a80371c95000e01e846902da0e6c003803700063bac337844308aa3ba477784bf0009000e00391a5006e00f4020846902da0e6c0018eed08ae110c0988ef31dd23b9c2fe84a2800f00f4020846902da0e6c01886c31c6a169c1d0840f08ae110c22a8e491c7e568472280070af615f441d8893086209cc9438bef0c1e25c41d68e40874305b4721803d82da0e6c019803d19e600cc0b6803d1cf2) (q (ReplayFast.packedGroup 6 0x16bc24884e701a23b1426585e90d6655d400c823081a3115422c844308ae124409285910b5e034474f90fb1e4600ccad08f2301fa15b22c8c45508b2110c22b8491024a034430586c308ae124404685110b21182e22a84590886115c24881250c1603467e080fd1d3e43ec791910d00c602b401981ed01a21e343e880231d3e3c8c0198fc10722444480d87d500161512305c45508b2110c22b84890922049407e8e9f21f63c8c01980230ada4a74ad091110b2a0214305829c8adb02b4886911300c607b4068878d0fa215b480d460bab1243d2302d179208e0c8c3bc4603a2f60fd48a6427daa4a09f415f8208844f237c11388e28bf700fc1b992228b0301fc2c042ff80e203ba03ec2eb00f904ce09982fe8937046424d45e585a60a4a08ec20f023917262d785c927ed178e2d793f68b8b1c2447944f789ee516a02cc6ef00b2067a2e1c05109ed16f62e285c3130d0fc6829902b07e240ca2d6d00707e23ffa13ac275154916a604682ef185e300437d8ace8acb17444c3455d8c06406a2a2c2bf1336149e19083151f1906ae04881ab036201240da808d052a0bc424a808d005603e430e8db082ef1d8c0bb44939e7200bc025829c891b1dec03e444da0060c64824434d889a2bec53c834d15f1113609b8a7d068e29ea09bc35306922c2201eceb90a4e0d5c01e40d781ae19a4aae84850bae04dc06b8669089a0774248868d02da271c3bf92cb181a55dc52e43a19542282454683a11559113609b80d70cd20bac171839100461134034930113862402226c5ad01ae0a5c175802b27024cec6d342b3896e0aca0f4c7012b4503a63ae86350cae388ca8940d78cd2035c0f4844d01d1035e2f486d70dba04dc1c8848d01ae1e646cc448d8e4a04dc1c8828084cb221401340e9805609940748297053617dc39285ad092a1efc17e867d00fa123422e81a0891b0e4447a8459034111360158b2f1fed0a060cf8f0283d303a42f4829b0bee1c9409084e7170e0682074c5e90dae04dc2d685d7089a0bac172848d00ea5334074891314fa2af4140854703d103a60748cab14ed03a69348547195603a2246cac9091a01d4544448da4d2151c2b2444d805617a42fb86d70b5a1254140c91f046107a654a9450826f04dc046866903d20a04a6141e9826e07a41b5c4b70dfe07aa0f4c669026e02340158ff72ab904de09b82e30cd21d9c0f484850c2504de226807107220dac3d081370ca90dae046844d00e21c74389836b091a00ac9e5838905a20aac578448d8bee16b49c0844d08f701c42c6444d872221da21ec6a1011e08c21c8c41b0cf5020e0418062871f18cc1c7404380863d721c7c7570cad0776011841b0cd20774011428180563fdc13286410929084e177802b0bca07aa03ec38700fa0a04701815f0eba4c7c988839080fb0e0c1c8838705020b1452a876b02d62474150838f0d6a33441f386a10e4e01f45af8f7b18a60cfc14b9543091a08cc10994aa87cf1ad41af86e70dd23b14284438f947e0e7455e8a4d0692124a140c38705020b8c512815f051f270c070428185c603841c1820502be11344e18a55050229320bbc70b0dd2072c0fc925082bf1514171828f15b6057c1c7855d1666159453880cf049203841f380e525de14dc3c88797184e47f44398795087a05dc44d8b8317ad0f9e1478adb187605e42ae8b330aca29c4067824901c239fc0e3838317e5057e1c7855d166605241f38adb19d6057a1f3c55d28650e3e620855d176a0f9c1c7828f8aba0a3c59943e79882274c609438f95b605ac4fd847a851f0a3c0afc56514e209244f980cf07062fcc0e3838f188208145eb82e3090203840af8c3a871f159453883e719c50a3e2b28a71019e0e0c5f9856514e2121461a80e7051e338c620428f838e0e3c2b28a71049220241478bd718760604365455d870e151221ec7630aca29c412b89f30e5e18b42ae891b0a7e30f4380812b03f21ac435786b31d5610f45ed458184ae4814692899e8aeb05ac4fd80628acb0bac2a2d2cb182514de2fb8a02875b01c491a40278cd2175c609802714be02340748abd0c6a374a013c6691826175c12b8027090a1dfc60240278a6e2af433480fd092a304c2eb829b075a2c5c12d8071037e490ca848503175e0e146f4802701c10eb614d866901fa125460981e5075a0384478807b257e1254324853f10d21a1c96a8953058e12dc3ba45378cd22fec609875d0a6e35ec0678b168a6f065c3348c130eba03bc38845199b72390a28acfc1191113de03891a68833106403889a489eb38145ad43ff80d6320a16bc88301d10b1e2d783ff2881001e16b84af00ea00ac1c2800712a20b1c2c5857d0b7a3482163c0750056131416b82c703f1131637f86fd0ac90b5e2a882d6897724d415f897a895f01d433486650aa21292249c16b123a018a240c7630a06190c98d84bb0f16334c33e86a304ca1efcaaa8c49118a06fa23dc35700c50f9e072839082df231420a816f02760f9a216c357004509fe3b5827e882f213c8894077823201da1e1c071037d0cb6224848282eb02342488ce682bf060473f41598d5e1a2a094c02b035e06dc04c80910aea07644be8942824f18cc3ae885c8247566c0da8544808b0114089c6d1057e2ec2057c8cb26d630fc9cb4069a5e2008a022d055008a4f0c057811922f2) (ReplayFast.packedGroup 6 0x2a60df93c30915027e4b389e4810b35dc0b88d7280731104811403780261d6a00cd2cb003100d6287802280330bac00c8125011a0bbc01a8ac90eba12442448ac1158618cc01b8abd010a533453e87c72a26151c3dd85d7007102160468175003203bc2a880d908ce17ec4f54037811a00d408882eb05de2b242448ac30c661244560875d02ea0064092816b0aa20e1496084672446227447785d7134d00d6175808d05de094c01a8b9d0eba00dc57d8b9702d61f1c902886f0f66151c17782eb173a1d7400c8125092212245c98b950c6656442eb81f3007326ac1108cee806f048404680ef02ea00642a8838503be119a01ac0370aa205d401b803500ea0e1408a8121011a03bc12e80a904a60bac00c95790de21c04068939f10e221b43d48805007227ac23b8777038a2e7c5f04039829217b40b981a4806f00d43b1817505d600e429f8e0b0d421a8c01b86b516be023c00583890152094c9cf886f0f6602144f4854718221c340f48c90810b14fc58b800f2ab100e612980a9006e00d435a813500721c9c390862d2a26175c59640398d6a1d8c36182eb02ea0064092808d01fa382c1c8816b0f8e3f3c7d48fd12906396c04f85a10072002c5af8f71010a47ac48f927d1f6104d635a876305d605d409a8e0b01ae552a09ac7270d6a1d8c37440a984a60bac17780a9183a04d458e89e90a8647e209ac08d05de03bc08a81350a7e057c0a9943d02e6080a09ac175006a01d408a808d01de097417780a900320344780815e81a301d43628763156902a601a876302ea1c040548075076902a6177803502be054c01b870113be0bac00c8125011a2c740b585470712078424884890a9652ac600882d15a226a201ac03705d60234177803502da3084904887110b602a460e80d1163a22940af40d185d60bbc12e8d3b03ae045424b80b52746064c60c40a985d60bbc01a8c21241221b48fe82eb05de30843ac80a909120bac1778c0b070a2f8ca8282e516c502a617582ef163a02a43fa4035806e094c175808d273e21c43d4803507de04d406880ef06ae00f4244814f034605e42888e7b1835034601a813504a61d74175808d0bc23e940d44035806e0cac175808d01fa12442448c03136a26cc4d88bf901a2094c2cb939f10da21048fe88710fee305c15d8daf25ee0ca401a8944826b12241f78253006e0bac00c8125011a04d413a8c950c66544c2eb85111d7904d6129939f10da210417585e1181a18cca8983f525ee0b945b2403784a60bac0ba8019011a0bbc09a8abb026e1d749cf88710ff6124424480370c66165ca89861f04321f5c70f93d118062c7c0ca82f7070a036463982e5188508665e585e11781065604680fd07ee3cf4199413798421f5c5e4413585d6023409a802301de0d2409b821902d62f142a5882c826b0bac00c8125011a0bbc09a80ef069204dc55c821902d61f1c5e2875d0a8e1eec0e284912956152c28489c509c626a209ac2eb02ea0234352825d00ea0e14090811518da00fc01680750ec60e145b781350bda1e64a0e8e53032a10cc985421985d6023417780ef069204dc55c95d3178d077e911803e834317a436d8bbc82eb05d409295010c4a18ac0d0876302ea1c944ba417583420bac248808d09ce116c244862506fa1a3c475898702ea035c2eb801905de0b5c441826502bd06861758491011a144401183590e4a1244046851100460064077845b02d6220a068c2e509e9032e40080ca810314bc29440198032014408a81de806f0234177823d181630342f08bf8803311640928e33006e0344248808d0a12135c28886df19ce494c00c801500260e442da845908ae122409280fd0d4202041378703194e023ca564081843231245af40378102115422c8457024a023411581a1081a00dc08984cd25962af2115c2e501a2115422b849113fe0234abc851081a30344011420d857e403a0f6c5e909e1034622a845701a20bac17281ed0bae035c10681cb2af1083622c84570912023417784dd047a21f431a80ed0eba195c44a91fd05920a7c78141ed824a0bac068845908ae1224248808d03da2f4414e95890bf107b6092808108b2115c244849101fa13c47e0829d0d8656247198677045654b40428c5b1e8d03460f6820d01a108ae79982bf2059083624884e708ae115435a94830b5e08c20f6c0d10d6a12442448e7b09220234ad740d185d6124422c845705de03442d785891a3e12dc2e48db51b4e08ac11d83bb17cd0346248808d0912325422c8457024a17e44da408188b2115c2448491024a023407e80d1010207b41b5820d05d653341f18c95228e45d475f8f4919ae00cc3c285970b510f8e04694cd09120f8a1b5c25d03da0204068845508b2115c2448491024a023407e8511208e3d2415c90af053a045417295891316145430241ed8102034422a845908ae12242488125011a083427882eb1f82550c90b80ef0ec6334c4ef844f138a07b41a6420d81a211542218489092202340778509041a3254659865916c1083604682eb299a0bbc10641eda65a331430181ed1b4908c62f4862f06d62582040c2eb0bae034422c845709121244092808d01fa08c4ad380d7052e132c2f1849f0b7245e48a38ebf208e533c83985a7234a0c8c040952f177e199a265c23101ae1154248808d2aea142400c81768463))))) (q (q (q (ReplayFast.packedGroup 6 0xe1c4c181d504b601c40c381bd1c021db20eacc2f159e1af41ab8ba8835b185c2c641a59c0a30020c2c66504a104de06b829c825b270428841198bb22af45e28349172d03761628108818704645539376815b02b409687731b7d02fe01583010349029605280a3008102962478030810306bc1b44045883a008a020c669090e00c402080a50cca0bbc62c8081008901868038f0f057e4372022c6650cd202946c180418186011402081ad014a018401882ef00f20bb404882e7026e037498182731c7a19ac3cb80bf10e600b496b8a4681bb0bbc0158665060206c43aa839517b2042c2bd95a104f9030e05280c3008b06b4052866501ba011433280a5006206d406e840d00c201044ee40dd83aa00c2020c1ad0cd219944b3804108aa55e2020c031035a19a427881b5030a029414a81d7008203720ebc031035a19a427881d5836e06bc24382ef05ce1d54406898a835b029417381ad0c2e19949e492fe835b00c40ea81b50359075605280c2835b19a417680a500c21994339803b035a05d40c7863f0cd61c4c09a41ad814a0a54334818501b906a676c82bf1fa903060d781b706f20db406080b4831f3c0c339886082b709841584137852a00c4971873924b602fc3328295006202943b68f02817f0db48f780a186da0282052c459026e0a54334803105de00ac33280a525c6496c2248a63001616da052c2ed026e0bbc65880470cd20184052937712de2a9c05f84870cd604340ba82ef1bca4784332845d02b61fe438989ad132e2f64aa28d8707b2343415d84c12151056e4418bd8814b0b9c176806100f20334177810d260609cc08280e50f221e5c8a891fd102a4e142c7872f05920e140524137808e0bbc8e480bd090e04da030c061008e0bbc8e7803101220b9c2438f8102b5018603082e7090e00c417781290045061601895ad090e389428192a282b7250c0114137806201c4177802b12060206173812880c31994625403185de02bc01882ef052a0bb43348dc90cca19340fd8061010205d45579345026e143c814803b1e06570c2c193e5132e407c13b82bf0f96451c8ba83fd225904de17782ed05ce00c40408aaf03f60a546e48665258e14440c7815b1e0502961508be480c30bbc14a80310cca232c17681fb0d7a2abc9a2850f1e062e844508321062e018480140818d7a00c608682ef0cd21da436182e705da372404080310c7e0dd4035959d026a029430a8397296636ec95185b909d600ec332902905de19344218c59026e17740fe838b11110206177866905ce0bb44658dc90cca364c1cf949b072e20340408f030c2e262c4dd8466810319a424540318a120bbc33487691196372401586b32b0e061404088f900623244334829501bb199406e8c5881031994aa280810cbe040a0d2c04906710376332864d108615dc06e8226832b00ac4d192df23c106163b48c8082fb006452d410982ea260c3b08185050a26d4046925b05e604246e5817d1b620a7c9658a5b18022c4c4b992bf10164e8429f8bdd25aa2ffa0bec40106aa296c600897302fa2fe2084c983136a377c35c828524b6061c12d81d501be4b2c046810914b505d60ba82e7030b2d6c5b68355168105d60c2898302ea061c17780e5021209540ca8079232a1e5c43988d4832b06143b080e505de05d44c181870212255c1d68b2906aa2bf2084c76104ae158443987970212041c03c83ad12e506161778e3682eb0b9c49c92cb0ec2300c0ba8bfd0d522b041778a5b072603942438d890ac648245fc81c5092e21b431c885d10fe109428f86f129e505d64c18ed105de4b2c6018b5b090e296c9a2827917f236bc3f4887525ad05ce72783eb0b9e4b8a0a9c54717b1051e3cc8746827701c4254413793760ddc05a4135881604ac27483fe824b03bc011412185ce4fca08ac2d518f5044646d927c81fb142c01140d193e22912000c01901a2401c06b800101fa00ac068900708ae3ff42d2845b200a1324312845f1dc22334411889302221b0c801841b13c104462d586950cda16f42c940fd81a2198c80340d985fe138407740d181a2117c2cd845b200a18ac3128ffb1dc21c7c392871500021b3426484ab119a3d64411881f05fe224c3b886950cda19bc800813b01b21bcc2c940d98bae172c11c85ad0f4a3f72068c4571ff902a604f81b30152014404f825b234e49e40d881b304c208a42088269118a01448d38411053a0a4c554858c813f027c67580d100a2027c0d6841481a3027c28280a307c1027e06c9279011a1254221809f0152568494e81b50af2034411a80f90761034694e81b50a063f04a0b8c85090502a67e080510d2213c204fc0a9011a110c24a80d9013e034433980fc81a3140c06881b9030a273a068c0d9011a1254221809f24f200ac8c684830e761d0c088839101a2494a088c455011a110c24a80d9013e120c3a185030056044407e8f13248614ec2aa409f8a061154046802b102e012c1b286732786051c2be809e81b3170c06c811507f64cf4646411581b2023401585030a0a1254221811524a616d433f93df00261efc4fc411588aa115c06c8b11096255e2088c08d0a0a125407e92430a0615e42d783cd13ce505c21d867481fb110c28183652786505c2bc848308fe206a06cc08d08aa147422b823b005606e4339862e81a3004c00a80170925) (ReplayFast.packedGroup 6 0x1a4480863505710b6e31682b98cca06dc17880af070e00ec22d87250c362084441815f0a5203aa115c665043106de14a82e3025b199410c807b05f900ee14a829b05d21994315845b0c4a086422f807b05fa36c43b38387025a02440da81b70a4e00ec1c187250e2a315c2d2822b005a291c2e7803f05720d4c16d8df5000219c41f8435392b210d41a0c6cd0c950ae637289bf057203442ed902685b716641e38df510461a741f8412d85361c94096419b89c60e8c1a9834905ed061632480f9030900ae0cd86d90806106c35182db0d4200ac04785d485b71a8c282816b081e1074201841b07be14ec2478549020612a478886a10db21b7c2a481030472478c16d800b0b1a119c11985150682182a2a4c7012596329229dc66505e10f7e29586c31f623ea472d882f1f9d066e36c86a30d42123c2b7808f05e10226359808907be13fc11995790a76066a295d2cb0f8d031e0f1852b018d02a60df80a908450af67f382bd1dc10bee13080a323d9010e2a482fb0085075e5408a7d262e0b9200cc01903ad061600c8184817f006405f443d803217d2068c01901a1065600c8194828f00640a3402b805610f22e2c02b0b890e8600c83a0892700ac24943a380320e8a246c019091918a600c959c82530064094427f805609fa006c02b0019120601584808c47006496342178032085a0bbc02b02ed131601584c4800f006400340af803202ba0e0c02b0381048e00c8122863f006418f40218032008230ec02b0e0d07e601581f881ff006407f439980560e6230bc01928990cc6015833084cf00641334225803208920b3c01902cd185600c868686070064181460f803232c20fdc01903f5128601584a087d300641f440fb803203ea152c02b0549094600c82508c1700ac666430180320c02302c01919b1180e0158c628bf700645c545f9805618ba2f6c01910b1178e00c869a8bbb006447445c18056170200dc02b0035176600c879c8b9f00643be45cb80562df2117c02b045d00260158008878b00ac1e245c980561a7a2e1c02b1d5516fe0158dfa8b7300ac7a141d9805607622dac02b196d16be00c8ef68b5b00646b5404f8032013a2d4c0190c6d11be00c846e86eb00641ba45a78056327a2d2c02b1a41168600c8eda8b3700646fb44a38056128a2c9c02b193116460158d148b1f00ac48345898056243a2c3c019138d15fe00c8ec8832300ac0c84579805632822b6c02b1345158e0158ec68abb00ac79b453d805639f2297c0191bc914a600c8e028a4f00ac716451f805614f228ac01923c113d601589e289e700ac66e44eb805627ba273c02b1401138e00c89d089c300ac4ba44dd8056258226bc01912dd133600c891c899700ac49f410b8056042a260c02b127912c60158936895f00ac38443df80560f7a255c02b124d12a6015891e893f00ac48842478032091a24ac01929c9124600c8a50891700ac3df448980324c0223fc019277109ae015826a88ef00ac47f444f80324722225c02b11ed0bc600c82f084c7006413144418032284221dc019142910ce00c8a2c882f006451f440b803228da200c01914710ff600c8a4087f70064504402f805600ba1f1c01914ad0f6600c8a58879b006452943bb803228321dac02b0b250ec600c8a18872b00645154393803228ba1c5c01914b90df600c8a4a86f300645344377803228921b5c01914e50da600c8a5e86cb006451e43598032291219cc01914d90cce00c8a328657006450d43298032282a17cc019142d0bde00c8a4885e7006451042ef8032289a175c019143d0b9600c8a0685af006450e42c9803228a2158c019144509de00c8a7484eb006452742738032283a137c01914c1099600c8a6484bb006452142558032284a015c0190055094e20b901c8463266c293855c833b2b2c606819d183508ae0db8019005656e409a8c83135a138c4518d14844f0be40874219803212520f0c0191a69077e007808c83af2814178410d8da2044c2bf406f88ba123c332866908b2003c037844b118e01044bb86690082121c2df406f8cbe11640078765090e0b9c1778b5f0e2604341c280d504160804157806f014a075a037c44f00de13ca0ebc6690cca25da086c71305de1d948f089ad021a010417791e1001e1d9417386691d7a141c35f8f3905390756730920882eb061c05283ac801f003c0ea839d02ea38120eac2ed05ce2d6c1778a5b01ca003c6018257090e2fe496b886d10e647f43cb9505020e2f741c28972801f0bb4257800f03ae2fec5ff9559162607240ea82ef05da296c07284af0b0e2c4a0ebc2ed095e003c0eb8b21164a150493441d785da12bc00794c524d1003e33282e70ed20b0c2a5800b001e0e220eac64d05da0b9c5ad9269011a0b9c2578aed034b151c070408d9f7a057c0ef81e1164e151c0d281d51856023453581d707062fac102874d17522f3c95b92e126ad077e0eb8fbd070e15d20ebc15f03be03bc59381d703be03bc5938acf07062fac5d481c702be151c3428cf50e5a1ec41718805173e2daa0efc1df03c30694046800683bf3ef45d4815f164e055c0af8b270a8e023453582e30e9a2dac0fb80e50f62045c1c18bea83ab1dac2818930834b057c0d28b2703aa075e9398c0083ab06945938c2f02be342443787b307062ea40bf8bea834b07541c381a483ab)) (q (ReplayFast.packedGroup 6 0x1ee00f80690ece0e1c223805f00761894315853d001200dc3328511085e09840c488c50e2a261c456898508f2122c65983b880d3007c00483970c92128a010d5cb2bc5007e0048485006e142439286650012007c07c82f1070608ec116803b006e1c543158625004206e4283939d0b4a0704102935d02b1007e00480690cca19241788383070e00ec01b8021003e005400b81e308ae117c045401f801201a4322801f07d6199432482f1070e0c7c141862d0076186c22b845f00f627840b782790756077c3ae80eb043a095c12687e3076101ee22f8447001201a433286490e4a0bc41c1831f050618ac31280210b4a0a5c2bc8c6d0aaa164200fc665001201a4324872505e20e0c31587490042007c61c830b096a1642034c03b006e1c5438f862b0cca129c64282508043017c03d8297025a116c03d85ab0cca16f4257843f13c201a436d86e31922001c312829701ae175c01d82e30706068401084371aba115c284807d0eda050c24b808d01b20444080812f21ee13246d440d988be115c33280e901b200fc097ccc70d8e0c6400040e98c36194c44b889d10b61ee4074812f0ca22d1c0bf8af2825f2cec0bf8ae681d30a84074408d8cca186c0468653025e225c42d865116d22fa45918dcd06f104be1be8de916a104465c78b3d1bd2102a06ccb0501a231a2034c06900f71c94312862b0b4a141c01b405f890a0022029cb050656270c572401183660e9c103826280131c9402f8665043200240088139006e19941788f110e3e0b5420340118752017c00481390cca086401b8f1105c613e42034009806e199410c841d0806115c223845b00be117c03d861b18461ddc0af80110012141403e85872596165c602400988b6117c06c845708b6111c611877708be014c03d86650012205c921849f016a098418f82db17b10026223807b006e142c0c880370a1613f439c87490d760022078c45f00f600fa02fc22b006e017c078841b02220456a0b896703f1044602f80f100f6116c22f8037083a115c1f78665022216bc08a812f000a00fc12f8abb019e04ec9658b36825f00fc5578bd9259604ec7f841158cca186c0808a471bfa3e9c12f83411e5d044602f866504d903c6332870f0b6200dc2da8719022a136a02fc037083a017a065c6650c36133448a89fa80bf543c01bc72500be085c0788037083e01ec22f8297080a115c1f7872500be008c06585190bfe00048169049025e3f82078c03700d316ac02f866500760a5c07886612902148426c833f043209440c280df04760f8427d803500d212240f8890081e31c940db403781e200dc02f811100be1c940cc803701e21994051802d013a0c7c2428146842f0a4c011419988ae00dc1f7872509e2291c10b827b0bfe0a5402f8198842f00dc078805f0223115c242842302220a7201bc457006e03c402f866500760a742388ebd042d00de078872509e2017c332802d00760bc414e831f07520a1415c80370b9a159215cd1eb006a0a4e277844c806f0a4c01b842a850b1e848ec871513ad03c6078803b0e4a13c402f829d15520b8c14281ed8046042c55741778f4211ea085c7a108f606fa078c0f108ae108c24282e3053a07b493e8429094503c603d84470e4a13c402f845f05c6028c04e82950ac6145a02fc05f01e20c2c1c1805f01e20c3c332810b0d060ae2085c05f01e20c3c2be858b0b0a5344085870b09b9042e085805f01e20c2c1c1851682df00ec330829c8217017c078830f0b0a042c01d829d0b261982085c05f01e2534443b80a318fa01c41f0807b00be46fc07894d10cca116c185838305e20a7430d82e10c5a469c1e58d1117b2057c976802681e3042c0b782890272017c078803b037e009400b91bf05aa0b8c0bb858b0afa13742dc8aaf006905de085816f051218ac31283b482df017c085866502dd03c633280f102df05dc17840f1852a0a5c14482d505c605bc09c8877003e46fc18482e901e2145a174c4572439042e174803b026e042a174c2e918fa035c387954303f10ba609c887700be145c1d38b1105c6121430b4125914205c47b1405f824a017c3158625076a0a34676813d2829017e02f812505c6199418383050ece121456e412580be199417881250146061c1d682da824b1994178812505b70e2418287030c561894273871f0aae0ed202fc10b0076035c33f805e83db19942d7829c80bf017c14e410b821606de0f68592821701ec01d8665036e042c2d789e10539042e1c3810a836f042c1c3866513c2042c01d8665053a18141c2816f8e3e1baa085c03b0cca042c68f8683053a05bc0db82b98c0a261a0dbc2e302ef0e0ca08416f807619940858d1f053a116c34485af05c60c1474a803b0cca115c6888ebd0bd9042e01d8665244a278414e810b08de0e242d78605087a1c0c38f84a30765042e1d383a905c6321c14683370c1218ac1da40cb9e56323c811403b8cca086401d87150e3e189431581850c9201ac2d3403b82ee18ac3128665052a149c18f845b05e20e0c04c809108ca1c7c01d87150b921c94065830126ba2084223856d036e042c0b78d110bf6178c2778996836f05dc33280990196119441b40cb8cca0bc479a81770132024418f803b0a3a092c275845f088e032a0bbc03b08b61c940bb87150e3e18943158665036e0b6c25184f5006a) (q (ReplayFast.packedGroup 6 0x1534983416f82ba121c5ca416395f60f445ce875d080215fc01b8a470bb61584abb887110660fe40b18547172d058e3ae84010afe1584439879710de1ecc46184cf172d05760908c31080104862008759006e291a08cc0090ec649da08aca8315b205fc55e408f801204542524037806e046429f812107de49a40474119803e01f600485f8806f01f408c807900121d8c37484f10cd200dc0e5872b0e160fbc00381bf07c223145598219088a120a03ec009006e1d8c0e5872b023205bc22a853f0dd21abc35a84f111c20b0c01184b307de001c334815d02be351403e415d87de001c12c803700121dec0b195250292025c181820901be331c15f88810331046600487630dd21abc35a803703961cac47083ef000e05ac16184b3055a046422a877a82a30024278412182420fbc0038247003e01fc00485f90a7e156c4398797019e0412090c3ef2596048400380090ec6054458e866909e105460cb957d034e1fbc1a64121811e010c090814f00fe007c00485f90a7e033c197408f82ba0544021801f0cd200243b18abd0a0617e4262863b08aa023c0208e5482bb048400382590086151c0ab818482a3048400382590086007c004876302a2057c2a3855b10de1ecc9be82c31839054600f80090bf2048429f92be82431d8c00f8009000e382c29f825924d22c4c179855b10e221cc3d4885b0f2e0b0c58b8b1b024214ac53e807f05ea068a090c503040a2c6415b8b088087010c003812102a24b2c57d41518ec6007c00480071c1614fc12c855b24d221cc2008797019e477ca9941218086001c00f800905da0e0c2fc853f05c600243b18053049a04842ad840b072a21b4150880525ce0b0c12e4121819e4afca888b8e81a70864221918c811f04d4642408989760a1c7e89169098e45fa03ecb1706d2329495f40438bee1d8c00480430dce1a9c00f84a50a7e0bb403e83870a0a0b8c0de850509fe14a42ad886f10e61ecc3cb808f011229e446183fa811f21cc3cb886f0f660ff44618b0081131414294855b10e2216c004876304e20b0c0a88b028087141427f800900860d7c044852b011e0464698408f8b0e156c965887110de2e6457d8b7b10b61ecc356818109be0adc0f9849717360714a554089803e01d6004853f0bf1010e28284ff00121d8c1c280ef003e0d7c021872b0e023a1c70285a8808714fc2a78d311c0a3a12004c0d703361a8c0d680090e4a37c41c1804304fe0a7417182d927e6154c0ae404380121c9c02187010d421a8c3b181910dd9010e0d680091be21d8c02192530026005400b921705c6124a021c1210336010c0048725205206b439383831be233fc1ce80890d8606fc66982ad277a48bc25688f506c1002631e80d30d461a84245808f0ec61d0c0d68727033601d409086d90486002c14e823923c60c7c1c1949d011206f410c839d0d8614dc9d981cd077e0b740048063036e08c40e0831505763dd20dbc00906ba200c3e781c1036e38cc22c80428383103c91741b78faa547c7ea41ad8242034c0cd872701121a843518763003e06b40db821900161c4c0df826919a61bb4aa184cb032207849de815d0886154c47a84ad1d660e820dbc1ad01a601d4015c02b043106b6254863d0952007c069819b0d461d8c90b812b0956078421c815c824301d40b580d302421d041214121833601d40b58137118a1a843518763001649e479c808f05c62aa4081817681a71a8435180d3091e06b4109819b0ec6485c1cf812124a6004c1ad4121835a1a8435180d30426066c5af839f0d66383c09089c91d7a003a0d6c6a10d46034c31e419b833618f40cd86a10d46122c069841d0431066e0db80d70335060e0c18f28833700dc351954b0956485c03a819b008e355c2278afe83374f7caa586b5035a1c9c01b8cd3011201d40e080a302d6066c1c182e3074e264c0fe419b80462ae40cd834d0a8e4afa0e0c6a32a9612ac01b8727043210e41f641ad8e4e00dc005807505da01bc1738389091e00c41f6822f035906f6266956b13862e920dbc0d72a8506160c2855a82a32aac12e8bb902a20686067875d1169066657c8b011606395c2ad418590de21cc3d98797118505be1148233046a06f423687a081131c9c35187130ec60224095815902061acc35881eb0842061435080750016068408c816f037e33ac04883b719060f3c235416f8232052491988c5033205bc652834707a905be12c81b723f205ba0dbc34717aa38ec58541a18e2602240818022833314e42e280490f41022696586a10d46034c0af875d033214fc0ac848b001201d41b48ca5180a4c6495e87a3084a0f445ed864301121f1c55e858117f506660ac86a10d46034c0af8199257e16b20ccc15900ea0ddc6a28b1683231acc84f84aa830b05649658b9682ff150c6a2416f982215c458b415985da01f20aacad70406119a0a3c18702a903a65af80e8828725ac847412f800e141a096c50105f5021e038808680030004804411180d618a2080c1970a5103ae334822481d3261c25040d98e860e62065cdeb0c4d023603885ca811715fc2f0407b87de192410c40698cd6181a01dc1670432170c21c918c803f1c9400f800900d218ac045848b0cda18b4332805f070e115c01d845b006e0e0c03d86c30a0628c403e80cb1172046c02184272b02276a045c4a3003d) (ReplayFast.packedGroup 6 0xee007803a837b003c0de40a9801e02a2069c00f01a5027e007809e81a3003c06841ab801e06aa0e5c00f0919057e007815e838b003c2ba41c1801e0c7a0b6c00f02d904c600781308377003c4fd4167801e059a0dcc00f08c906de0078604835f003c2ee41ad801e17620d4c00f0b5d069e007846e8347003c2d0419d801e166a0cdc00f1a3d066600786128323003c43e418b801e2ae20c4c00f05e1061600782188303003c21d4179801e0f8a0bac00f171d05be0078abe82c7003c5fb415d801e2d2a09dc00f153104ce0078ae28253003c1ac4121801e0bba08fc00f1841041e0078a8881e3003c5bb40b1801e09da056c00f04e902960078b58811f003c57a406f801e2c32034c00f15c101860078ac880bb003c59c405786c64f62020c44b067900de0b883db20a900ce7e0805680630674132400f801e00c443c8819270900c646a800f891e0bb4018800f04e6161c1738393006601043348e0f04f236bc3f488752412156c132853f011d003e176803105ce0e4c019848f0082003c01b8259075a05d40c482f7054609ba01bc6650cd2123c007804100660b9c176803107260294436805d07a20f4c13785610c861d6413240318066039c2478041001e0b9c176803100c202b403492d701ce19940378037159601fc1bd8431196a1e42056ca911c2e1d6405840618066039c2478041001e0b9c1768061015a2bac0678ce3016300dc5b240ad875a05d40c4884480c3095c01980e7091e010400782ed006219a4332806925ae156c29f8061014a1e4408380cf006e2c7a052d1fd1082305c97b829f07a20f5c4bb406990da21cc420879725ee0fd471e4061875a368409d4033890e0bb4247800f05ce2d741c580e500c22c5423f8041006600dc0778ac3181a01fc0ea40618716033c67180371819017697b88490fd636bc13c8e0e806701bc173866b00e2096c0ba813b1c1e0d3c38b8f388063123c24380330c9a077c01886690082383cac48ef108b239aa019c0330082383a019d589052a00c43349045019a018432681df006219a433282e70cd6197c8178e751cd60ebc02e80330886115481b904b0bfa02c40348239014a02b481e8dbf2372222c31040ad88c613944f240a5a096159c2ca8e2b054a3d9c056903c80c300c4334866520a100c603780f100c219a433280a5090e123c01882e7025245d2052c0a50cd20b9c707848f0cbe1154047811f18ee0abca45801524a5047e3b2870305be08e4a458679267624ea052c2e71c1e01bc332866900c244440528487091e2602030c06f0c9a047c2fe8669057e168c79080611db211843e6888d0c410186326811f0bfa0484334866501e20afc79082ed027e01842d182ff0c420e24445889106c61fb43e9813308a23d0420c8d7e827f0bfca2f41218cd20484191831506420afc33282bb027e420400590b6827f04fc0d48f5326263c3a09fd5b503163e2a090c2bf1e420aec849818b2b6a0a4208fc669023e1994090915a823f047c090ce09089203c208fc669057e01bc79d40f18cd2199462c40b193fe3162052c65f0cd619a4332913520a217fc18a832118b206a44ff90dd027201a419b859e813709641e1858680ab006414d80928033026c04980f1201a343c62e8dff008e126c05e807708ba018c0f280a5041601548748019005e0b3c09f8b1121ca42ec18d8cc0814f0c9c031409b812602c405380228127024c749809b08ae3a7a04dce6701263a4c15f84591c71024e049801f1d3d024e049809b0c3656d4165409b877a018c30d8e931cce3184165811f059a351c1b68e8d0636252c04d411f8c3631847338e93053a07743068df51d263a8474b84cf0992018c74d82110045026e22e8e9a8127399c15f8e38811b0024318408b8802023457d80cf011610040498b9d011a2bec5cb80e70eba151c9bd408d8802024c5ce808b024e1094a2c808b01262e6c0468aa1173a1d74200920510e61e5c4368805049e0e145c285971b464cc2045cb950116121420080371725022e5ca8093173a100452387570116026c5c9811f02422a84557824f00fe3b445cc817902ba4e8c0b187ab115e068c2f384c7172d058e2008797020a033c0778afa82bb100442b81f482432e4c523811f02421cc40468afb01f219240498b9d17261d5c0b1861509062e6c212852482432e4c200808d15f609240498fb51739047e5238093173a100459f8635128e2a840468afb04923ed2045cb95090a022a06fcde1273e1ccc36a40b38bb61d5c059889f11664dcc3a840b38f361ebc1bd82230bdd022e5238b930126022c5ce4093890e2e5405980931542100403f815c8127023457d80930167123c5c94093880200dc52392d710e61e5c2438b95019e4cc2046c1211726023404980a300e2096c6d081ba813712145ca4093811a1544059408d82422e4c2828a470eb215fc2b0887110b602345cb8501173210042478b9d023e01e404d8093035e170406f95cc823f01c412d91cd02762dec2a6811e811b04845c98505148e100406680d501b611d40464121824201e40c0412182de2e7409080710afe10042b095cd10e221cc06f80e510b61e5c59f8105019a0614059824b03fe006c2a6896316f62e6c5cb82b7173106160b78401173a573406f808103030484038825b0afe06e40c48da10ac204ec43683850a7e)))) (q (q (ReplayFast.packedGroup 6 0x1634015871d16be490c29684530d82139455d8083099a20fc08a403588b2013406b803507de49fc02b8189052a0b4c166828908460f440278389090a002c386810b0136117c066819f00d201840458d9f03ae2b0c0bf8ad480d31bd40a182bb046225b42ff8dfe809f082c40d80db009d015e026800b006a116402680d7052a108c2e982e324fe236c90e4035809a117c06b8295006a0b340e683831a8d00d602680d702a20a5422c804d01ae003c02b805907060b8c0df8069051627d414683eb12ee002c01a838300b20e1c29781af024e0d5c5664069875201341c387130a2a3ce202bc04d052a06a400581ec809f035423b404d852a0a5c02781a3034e01341078ad7023e04f4017c0db01aa00ba026c057009a135c0278189059a13dc2c64057809e06241668289035206dc14a82970236015c9218459003e0e242db811f03120dc430c80b728f61a0c28f800f0c061c843bb806917b2381465240b78c3216dc1da4057823e013c0c482cd05120b140d48295052e046c00f84590b6e11742c480bb0596018c7f18253117238346ff88a707ee207406887dd1096404480d8fe91fde02dc0f382a700ae404a05dc1dd02a60d42027c2e3009e0fa423e838700b2047c1d4852f080d013e02c811f074e0ea41c182e3009e02d419a87d918bd013e22e820100b2047c1d38b11070602ec0f182970752013c08d81290e861f8429a412980b2047c1c18c5f051a0cdc09584af08be16da08fc02d001d046e14a800f088e1e9c22482971896110c08c847307023c0a08cc84318b210c42b988270f120e6c2bb811f06ae500207ec0590752312c00780fd0272058207ecc4b001e101c0b040ed80da1792061c41d01850216042815881cf0a6c01c40d192ca094a034c50d1fc501860af80690a8e041c1c392cb00c101a60af80d10116095c00f815f00121d8c0f9926900d201841c38383020e05bc007816b038a06ec9a78319023503460998025001d022e220818101160b943ae80d104aa246c43787b30a8607241269211001d0346380800f003e022c172844101a2046417c408b81da022c07380ed03021d74007825501de00241c28387077609cc1af83a510220ca2073c0e7001d03b6007800701cf0be422080258d86009407380ef01f9039e07680d105ca041c0ab87c705c606f2012c0d10d261b0c0ae802505ca041cabe887110da22ac42080c714f61afc0c98c7123a20f4428887a307ba2a02012c15d0d860e1401291eb01de381407386ab025d039e07787590d261b4c4588875025215042ac402581ce0c3418586b7002e009409e865b09e505760ae838502ba125c34987e1070e06640e781750a2604a20e7c1572afa21c445580c723d62ac20ccc0ef00c205ec2a0812882eb1d641dd8255039e150437c852310c621320aec0ed01a21a4c17281072afa055c43887c71156031c53d83832669055e1aa838c81db034436180ed0a8204a4172810702ae29f401e838c82af041c17289c305c629da094c38701de38141398061158e4b5ca2c8b9110da10946a58ac281db1b0c34980d10eb21564438885509aa125c45580c701da03bc0bd8129025f0e1c558412981de1b0c07380fc81db125c0b58a7b01ce142c5428fc70932152c54340e7a3a2339463840d18a8e0934684886f0f66521c439879702ae034446183ba81a33424439879710de1ecc2a3815729220e0c4618272818f0d2c10a4095873a0622045c09528b1003e068875d001e079404583a9003e0e0c07380ed0252102c0e3843703e634fc0f482c30a9635740ed84bd018e033495a8416825307d400780d1257e151c14740ed81160e0c068875d001e03b4205825d038e1be448d886d100a2e7c09740e781160e0c068800f02ba0b8c07340eda57e151c29940e781ce04a41b240e78eba03b406792bf01ce4cc42a18791171a045c5a440ed881609741ca891b01da045c436415d81160e0c00783a9003e057406680cf06ca102c0f982c30a9607d41ca81992ac2109498e415d81160e0c068800f049a0ea400f815d06ca102c0e381f3148e07d41ca80ed2a0a045c15087e510da1ec43ef88950582201c9048d0903de0e3c69e836682bb034400792bf0a8e0574439879726622eaa0aed57d01a104a65c48dcd16850346007808b05c6057409480e503ca034412692ef0f220e0c08b817483eb0b8c045412f85c60e52007c12f001d07ce00482c2801f022c171800e825f0e1c045d2cb0115023604680068037096c1a781891da2473400d80a3025d07c6022809282d3167406b8df0824f12b4a1f88dc823f0e6c784857718b205a4421405f84ca047c02f8b1f172251646068425024d017e08f826500be4afa0e9c15724d5017e2a38c148073104c20e805f04f613c420e803900f2074a02fc045083a0fbc02f841302e207c436685ff225d07c60b881f280bf01140b8841d00be0fbc20981f103e73474627912a83e3535c0b8930f29fe2bbc2b582950f9e3dbc4ce907483b307641bf418b82da245c0c541eb80ba033c05841d386d6057c24295cf186d074662583210819025622481eb03e607440e980951cba07c20f9c1f300e2096c71841f383d607c6077803e83d70e1491141e188a61b020eec19106a24afc24841d5819a00fa029c2c50311003e007805280f7003c03d41cd801e0782015c00f0055) (q (ReplayFast.packedGroup 6 0xbc36d8c910482031406489710676119a017c00d000616743b586e90d5e025c06c84bf11c200a41d3800105c608dc4f3919709de003a014c00d074e000c3b5809f0d3200ca006c3a700061dac00680290142047a014c029007d0036014800d002204dc22c801f189610340868325001d00a61d38003001a027c3b58001003e004414d804b1fda188c1ba81fb1c2202ac357806700ca0914171898b11a2063c08f400d80060024006401d81e60612006c003074e1dac007802d014200440c28db1001a1a24042400d874e000c006800f005a004400e838317cd0076260823b029646fc187830d0396185c3208330801b0e9c001876b003e505c4b385b7023e13840c2843901421862001c003031200440178003001a00740148041002204dc08f829d033612dc0c482d100870db436782b480830624008829d096e00641678bef12e100a60018189002200bc006801d037e0f8411f80110006003414e819b003a06fc01f818900520f0c3d0801f030a34fc113923f04f900fe008813680630db4017402980220a7416380d2803b0614014801d001a000c0c480111b6236f41b68031068a2abc04940318006062400e8029001a192407c832d003e143c33b402980060004014807f186500a600192cb04c900760018189001a004414e84b7003a171c9fb8aaf29b1007600893451996273c00e8d810ad100360018189007e0b3c168800d00520a6c0008263071238446ba837306da091413580b5001e188c08f8b5f09da01cc018403f800600ae0c48019802200ba006c0290006062400080110132003403d8266801b000c0c48011005e000c0488189059e00340da80be801b006414d8003000200440158727007e0db492d800c807f007c3c0400d83120b3c168822f06da0aa44a1800d03062d7c0a0800f0063441c748899680570064001801f0022047c428836d030a067423395b90a7e1e7c060877b021d006614d800300f2062400883bd0032034cadc8455279206ac00f811f237e02245ec4029800600a4015855102c900ae04c8189030a192407c832d1b42038a014c0030056012c1c281fb1c22062400f802901de312c16782b52446008c2c1924902a900a60088028805707ec708829b000601e4000801127aa01ac61f802b0082007c0078aaf00aa0ef42688545133100ae9ea81fb0006007c015803106da2abc625403180d607ec7088d75000600040088313033a4f642c5868325260ad4018803f032212443e2823c80574f540338003031235d407a806b00220d0c3a482e106da00a60ce818480070b8c001838700520b243ae8383001e0f640e381d306d500a61c380291386000a014c00300272bdc0d292be800703c41c380b101ca07ac02e95e30f22045c1c181628003004c00380130012000414d8013003e259ca0b84f1000606243b1807d026a059a001c00100260a6c27880c30ed60b8c3a584f1282e007c021838300521bac01a4001802600ac02680d70be20004171876b0382015c1c1800f0052000c02c852f005a0c2c10283e68053070414181848007003c00f80351896044c0d687e1064a0c8c001840d1b8656843378eff098600a202bc01f0706003c01b805925363f6c10282af00a34d7401ac161189500060c4804d002617c406b802b0022003c262800100a200d4016405183be187c007801300225684028891700ae0afc002852f1aa5015e00780cb00b640747f280572055016e00780cb00d236a47ef805b093a065c2984069801e0c647328fdd1ffa015e02d8b45138901460c48011006900061c4800f01ae007c01b80512036415418c8001208e0dbc0b585bb118a3f6c07d897080a3007c007803700a2444c663945f02721bbc0864051801e007c191831d2186517c09c86ef189500de01b901b014e444a026c011053900d6a2f802f9b620612015c01300220a7400f80d70bf1004e61480130672095c0ef875d0abe4c445b682e30672095c0ef875d0abe4c44601810902f5004e2a08547185a2ca43808b4d030900460078011005e007c0158c4b081a0c5c192801300160432009c1d1057a08c2008c02f003e00ac7818011074e0ea4017802b0236004c01a804d09ee157420482390e264a0a026c03500220e9c00f802b0236004c007802f0092014462584672536141428182051c9e10242f48118806b00441d3801f0056046c009800f005e00d4026804900a2312c233872701fa0a5c08c8403252d013600f84f71dae47ac30e86b90a0e15ec1e483c508ce1c9c2db4013802601b42ef403580220e9c01a80ed0812004c2ef4035802200bc00f85cd053203f2008c00f005e007c015811b0312068c0d48297052a0b4c1448c4b006a00442ef805108ce269c08c929b1036100c2818982806b0a5c0a8802f003e00ac62582950352068c08d8aaf1ea205dc49291bf0fb62f64028827c805f0b340c4838305b100ae026802b0b9a17445af402b80560e9c0178295006a04747dc804d0706015c29794650a2a10248f580090a15013e15d804f0fe5015e1c3802a805f0b8c015c04d03120b340db8035023600ac0c481851dba46342748b5e8057062414482d30352068c0db804d00560e2456b802f031a1c7400481e116bd00ae1c2802a809f0aec18a83211ee900ae0c482cd009a002c3868459006a047414a8289035206dc22e8485001e) (ReplayFast.packedGroup 6 0xdc01380330706003400083870d8614bc0cd8310804f0134005c00b0172003c013807903e20c5420e8029009213da005c02700f207c4007817106420c5420e800b1f11009e013860f003e003c0fd802b01fe02f400e80310dc2013c118401d803a003a015c02701860e1c0184027805602bc0d88301000e007c0d582e31e061d54013402b8076007c007802b0062000c0e8838302b500de00f800f02e200dc0318327057e3c92015c01f001e384401882e303a2009e1c182ae80131edc1484005809600340678011003e079400480050312009c03c80a3013a0a6c63e803902923a0c08282210f261e5c44087b310e6205429f86c504ce104c02d4027800a0024025800d019e0794013801f1e06003ca2f8f3e804f002400f802b03ca00140c4800900960034067801104ce011c1e58c7d053a06fc22e888302be12145698026808f00441f295b0800b002402580cf03ca011c1c180e7001e0e9c3b3805900920014050935d00421802023c00f00960b8c017814f0026002400f8767019e0044124829d0bd617cc2c7853f12b607da004c0470e4e002406b804b019e004414e807900aa028c08284130f261e5c3d98873102a016e02d9209270a193c02f8c1e80b7012c00f824900c2119c24292d1084a11a456140558096004406b829d008e007c393838300aa488c1f64055801e004406b829d03ca028c171802f029e05ac20640478e26002c393800901ae012c00881e50a5e145414e8079008e12c403b8045032a076402a82e3005e003c0a7835717ea3a0a02ac713008e1454005807703b20e22028c2e30025012e0678003002603946718000805f012c1c1802f003e056c00780a3006a003443b8059007e0142025c0610116270c0094041803e3c0a009c013031100be2fb82050a0a028c5aa80a88043003c008925b030e051c0a2800b0a5e00ba009c05500960104010801280830044361804080970e1c00f808b027629dc0258075257d015e0868c590d9a000202ac19700961b0c00085f7001a0542020c14d0001004e0c480f100820e1c009404b8082003c02580ef09a600840788a9b15ee053c0d281a08097012c04a8b6500aa0e1c57b405595360154007404b80420622021c00f029e0d5c0254021801e01040108357070e010c02ac14f0097008c003806280870d5c04780b315da0096006802280430104010802503720e0c0478ae90022010c579957d10e222ac07086930bce031c5768ae7014600348ec4043811e04b49a28aed04362b9a010c04107060384982930d04420294067802080830ccc070800f0082274c1c94041801e0e0c219930d070e0ec2012c02501c100d670d800723b1005e2088459003e1a6406b811f002e000c00086c3096e515c781401d824a008a00bc017058e1a649e180d3085e062200bc39108aa115c2fc4007802200d400b800700e23f6c00681b5001e00740008031009a1b0c0cd9414803b06d40018001009a1b0c09b82b3003900d6006803b000e003400880710366105427b8087036a003c14e80d7096e4a1c00f8034800f0034003403b8d860002019c41b0063000c0c4402f803e043420683251895007600f811f00b200d200dc2eb13862ba200cc1071386022a006c0111e21000e00682e300021b0c001801f0022006400e8f031b06176c011801b0316496c098401b827e05b4098801b28bd00a60149002803b0064006801f1e060004361819b096e00bc06b800d042e003a00cc0010d86007425b80d7003256d43b7836d023d006600e8031033e0062018c0d70536003400f801107c20b84015c73b0e861174395401d801a000c008804d01fe01ec1f2400d8056003408e801981ae000436184b70336047c01788f10309003600c800f0056035c00086c3096e066c171829b0006007c00882cf17de00bc01680cb000a4a744b8800d25360fcc928801d067e2aec1068d9a805f0b44008804280070b8c00180010d8603740114003830a000436180dd0006381400085d703be05f412b80de80070044001402b80220614001cdb1009a0b3c0018081000f4fa4000400385a20b3c171800f28be263c0918389005a250c1558b5f01ee16fa000c0010312000c0088007011a0e2401585e90be206146d8864905561372015c0070006007c000807d001213143b184810312004414e85b307fe1ac401d4029803e435c15f8f0c801b36a425c8dec800f00040c48003001a001c06b829b005200ac306800e80570044ad9811d0e160f92014c001000e0a6c00680030312007c33b84310db60b44074400780020624001801f0022003c014829d03f6384401582d126e2001c08f810300462e8418b88c12005001e0008003000e517a015c001005500a600880af053900360088079053a00040c480030022035c003838902d600c408f4001801a016400f802f1e0600cc0178029001a01640018001003e1b6c14d8f09030a11e407440338002003402c8029005e00cc00f884300061dac37389a718b256b441c4033803e035c4d3818f02223c0a017c029001a01641d380030ed60004008802f01ae003c050803301b21bb414e80410d660ffa020c01f220e265c80f8315057e435a019c6d91922090400a85de805f00a4006805900061dac00f802f0dce13c42db86af0d62491c233851b009a00be014800d00b2000c3b5801f0536))) (q (ReplayFast.packedGroup 4 0xdf200bc009070e007c0618c4a802b00241c380010006003c158801b04360b5a009c009070e001400580010202010c2f082b08017002400086c30006001400783570696022c1c1803b00420df46b282d6800b002c006800f000a10b400c4005800a002c006800f002e0062002c009002a0014005800d070e004a012c00f00320d5c012401d832e00660148008802b00244e180508027017400a800900ba37c4037400b80120e1c00086c30006039400780050026002c1c1803b004200640378ce30696075200cc9c30005005e1a48022802b1b0c013401381ca00044e187591c2e077a005c08b000a0062004c01f001e00540cb8053003a004c00b80d705360a5c1e181c3037e0f8401885f30bee0024005818719da051401c80ea802b004c01980310bee00540114013805600c2004c3ef03e200241e0802c8007000c009401b858a006a01dc2c502b500e61558012806f0b14157400980124032017c0091ec500b60048fde8057013420e8151009a028c0228015892a0014077803c8017097c0028b0f166d0026007802f0012001c005803f0055002600a802d01ae0022017c00b0bae0132015c01509dd00760068030802b007427b801500560db44c882b48057007402c80070081009e2fb8000803b002c01f8027003900a6171802e804f) (q (ReplayFast.packedGroup 3 0x34002800f01160d2402883870006053c004801f005e0e0c37b80370501000e0048001001a001416b816905910006004800b0002001400f8011001e000c216802301160d2c13080ad0752184492d805901423c0a001c0090002002c3618003000a001c1c381210086022c1308013070600ec0bc80170042205c0568c6d0035004e0048261001e001c1a7800b000a0e1c0ef8001003e00441a580ad268a00d492d92e302e60a6c06187390142063c02b400b8012004c1c3800b0045004e0048387000e00043618003000a002c009808b04c20e0c01d8021002a005c40b8c6d0032006c6b283cc8037087c00740199aca) (ReplayFast.packedGroup 0 0x20094000800d0046000400e80090002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35885 : (runProg 6 (evenMask 217) (s35885,get4 s35885 0) p35885).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6653 := (m.poolC false [40, 43] [30] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [30] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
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
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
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
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h48 h82 h84 h86 h88 h90 h92 h94 h102 h104 h106 h112 h126
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s35885 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3582,(R Z7221 u82 82),(R u1 Z3 1)⟩,⟨(R u94 Z705 94),Z4704,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1848,Z5714,Z1848,Z1848⟩,⟨(R u49 Z2712 49),Z6658,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R Z162 u20 20),Z3773,Z7420,(R Z162 u20 20)⟩,⟨(R Z940 u20 20),Z4913,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2022,Z6016,Z2022,Z2022⟩,⟨(R u113 Z2952 113),(R Z6781 u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z364,Z4042,(R Z7676 u92 92),Z364⟩,⟨Z1261,(R Z5109 u90 90),Z1261,Z1261⟩,⟨Z2277,(R Z6172 u82 82),Z2277,Z2277⟩,⟨(R u127 (R u126 Z3153 126) 127),Z6937,(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4402 u90 90),Z7852,(R u15 Z531 15)⟩,⟨(R u94 Z1529 94),(R Z5518 u90 90),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2529 113),(R Z6402 u92 92),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3351,(R Z7095 u92 92),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3635,(R Z7251 u82 82),(R u65 Z26 65)⟩,⟨(R u15 Z732 15),Z4757,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1864,Z5750,Z1864,Z1864⟩,⟨(R (R Z2774 u38 38) u62 62),Z6692,(R (R Z2774 u38 38) u62 62),(R (R Z2774 u38 38) u62 62)⟩⟩,⟨⟨(R u84 Z186 84),Z3847,Z7452,(R u84 Z186 84)⟩,⟨(R u22 Z1025 22),(R Z4968 u90 90),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2095,(R Z6056 u92 92),Z2095,Z2095⟩,⟨(R u126 Z2992 126),(R Z6828 u92 92),(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4130,(R Z7754 u44 44),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1302,(R Z5150 u106 106),Z1302,Z1302⟩,⟨(R Z2317 u47 47),(R (R Z6216 u44 44) u82 82),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u126 (R u94 Z3219 94) 126),(R Z6979 u92 92),(R u126 (R u94 Z3219 94) 126),(R u126 (R u94 Z3219 94) 126)⟩⟩,⟨⟨Z579,Z4484,Z579,Z579⟩,⟨(R Z1629 u30 30),(R Z5543 u90 90),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2547 49),Z6446,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3418,(R Z7117 u92 92),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3680,(R Z7282 u82 82),(R u1 Z43 1)⟩,⟨(R u79 Z754 79),(R Z4820 u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1923,(R Z5850 u106 106),Z1923,Z1923⟩,⟨(R u127 Z2846 127),Z6725,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3882,(R Z7575 u92 92),(R u65 Z232 65)⟩,⟨(R (R (R u22 Z1097 22) u24 24) u30 30),Z5002,(R (R (R u22 Z1097 22) u24 24) u30 30),(R (R (R u22 Z1097 22) u24 24) u30 30)⟩,⟨Z2143,Z6096,Z2143,Z2143⟩,⟨Z3068,(R Z6877 u44 44),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z449 65),Z4172,Z7784,(R u65 Z449 65)⟩,⟨(R Z1390 u92 92),(R Z5421 u90 90),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u48 Z2349 48),Z6258,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3253 127),Z7024,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z616 u92 92),Z4534,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R Z1734 u38 38),Z5598,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2610 49),Z6536,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3463,Z7160,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3724,(R Z7327 u44 44),(R u1 Z103 1)⟩,⟨(R u79 Z790 79),Z4853,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u102 Z1967 102),(R Z5964 u82 82),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u104 Z2897 104),Z6747,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u15 Z302 15),Z3998,Z7632,(R u15 Z302 15)⟩,⟨Z1181,Z5048,Z1181,Z1181⟩,⟨(R (R Z2214 u44 44) u47 47),Z6136,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨Z3111,(R Z6904 u82 82),Z3111,Z3111⟩⟩,⟨⟨Z485,Z4346,(R Z7834 u44 44),Z485⟩,⟨(R Z1420 u20 20),Z5458,(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R Z6302 u92 92),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7047 u82 82),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4632,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1800,(R Z5656 u106 106),Z1800,Z1800⟩,⟨(R Z2671 u20 20),Z6588,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3528,(R (R Z7183 u44 44) u82 82),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3595,(R Z7225 u82 82),(R u1 Z9 1)⟩,⟨Z710,(R Z4737 u90 90),Z710,Z710⟩,⟨Z1852,Z5727,Z1852,Z1852⟩,⟨(R u113 Z2731 113),Z6668,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z166 u20 20),Z3799,(R Z7425 u92 92),(R Z166 u20 20)⟩,⟨(R u84 Z950 84),Z4918,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z6024,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u113 Z2958 113),Z6790,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4064,(R (R Z7680 u44 44) u92 92),(R (R Z378 u24 24) u40 40)⟩,⟨Z1280,Z5116,Z1280,Z1280⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z6184 u82 82),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u127 Z3164 127),Z6945,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4424,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),(R Z5524 u90 90),(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨(R u113 Z2533 113),Z6416,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3359,(R Z7102 u44 44),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3642,(R Z7255 u82 82),(R u65 Z30 65)⟩,⟨(R u79 Z742 79),Z4766,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1886,(R Z5772 u106 106),Z1886,Z1886⟩,⟨(R u126 (R u102 Z2793 102) 126),Z6702,(R u126 (R u102 Z2793 102) 126),(R u126 (R u102 Z2793 102) 126)⟩⟩,⟨⟨(R u1 Z199 1),Z3858,(R Z7474 u44 44),(R u1 Z199 1)⟩,⟨Z1063,(R Z4973 u90 90),Z1063,Z1063⟩,⟨Z2107,Z6068,Z2107,Z2107⟩,⟨(R u63 Z3024 63),Z6846,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z406,Z4138,(R Z7759 u44 44),Z406⟩,⟨(R Z1314 u30 30),Z5155,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2327,(R Z6224 u82 82),Z2327,Z2327⟩,⟨(R u126 (R u94 Z3223 94) 126),Z6995,(R u126 (R u94 Z3223 94) 126),(R u126 (R u94 Z3223 94) 126)⟩⟩,⟨⟨(R Z591 u44 44),Z4496,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z5548 u90 90),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u49 Z2551 49),(R Z6460 u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3434,Z7133,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3688,(R (R Z7286 u44 44) u82 82),(R u65 Z63 65)⟩,⟨(R u15 Z760 15),Z4827,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5890,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u127 Z2852 127),Z6729,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z3918 u90 90),Z7596,(R u65 Z239 65)⟩,⟨(R Z1153 u24 24),Z5009,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2153,(R Z6104 u82 82),Z2153,Z2153⟩,⟨Z3082,Z6882,Z3082,Z3082⟩⟩,⟨⟨Z459,(R Z4314 u90 90),(R Z7790 u44 44),Z459⟩,⟨Z1397,(R Z5426 u90 90),Z1397,Z1397⟩,⟨(R (R Z2373 u38 38) u62 62),Z6272,(R (R Z2373 u38 38) u62 62),(R (R Z2373 u38 38) u62 62)⟩,⟨(R u127 Z3257 127),(R Z7029 u44 44),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4546,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u102 Z1750 102),Z5605,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2624 113),(R Z6550 u44 44),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3488,(R Z7164 u44 44),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3745,(R Z7357 u44 44),(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4862,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1977,Z5972,Z1977,Z1977⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6754 u82 82),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u15 Z315 15),Z4006,(R Z7648 u92 92),(R u15 Z315 15)⟩,⟨(R u88 Z1216 88),Z5090,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2223,Z6148,Z2223,Z2223⟩,⟨(R Z3120 u92 92),(R Z6909 u82 82),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R Z507 u106 106),Z4362,Z7838,(R Z507 u106 106)⟩,⟨(R Z1470 u30 30),Z5467,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2514 49),Z6314,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3295 127),(R Z7051 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z684,(R Z4651 u106 106),Z684,Z684⟩,⟨Z1814,Z5666,Z1814,Z1814⟩,⟨(R u84 Z2682 84),Z6596,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3542,(R (R Z7190 u82 82) u92 92),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3615,(R (R Z7230 u82 82) u92 92),(R u1 Z18 1)⟩,⟨Z715,(R Z4744 u106 106),Z715,Z715⟩,⟨(R u104 Z1856 104),(R Z5733 u106 106),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2739 113),(R Z6674 u44 44),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3817,(R Z7430 u92 92),(R u84 Z175 84)⟩,⟨Z961,Z4955,Z961,Z961⟩,⟨(R u104 (R u102 Z2069 102) 104),(R Z6034 u82 82),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨Z2979,Z6817,Z2979,Z2979⟩⟩,⟨⟨(R u104 Z383 104),Z4076,(R Z7685 u92 92),(R u104 Z383 104)⟩,⟨(R Z1286 u90 90),(R Z5131 u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R Z2294 u106 106) u112 112),(R Z6196 u82 82),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨(R u126 Z3209 126),Z6969,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u79 Z556 79),Z4440,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5530 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2538 113),(R Z6430 u44 44),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3392,(R Z7108 u92 92),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z35,Z3651,(R Z7263 u82 82),Z35⟩,⟨(R u79 Z746 79),(R Z4806 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1894 u38 38),(R Z5817 u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2811 63),Z6712,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z207 1),Z3863,Z7484,(R u1 Z207 1)⟩,⟨(R Z1071 u86 86),Z4980,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2128,Z6080,Z2128,Z2128⟩,⟨(R u127 Z3049 127),Z6855,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4146,Z7763,(R u1 Z424 1)⟩,⟨Z1364,(R Z5173 u106 106),Z1364,Z1364⟩,⟨Z2339,(R Z6232 u82 82),Z2339,Z2339⟩,⟨(R u63 Z3238 63),Z7000,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z602,Z4513,Z602,Z602⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5566 u90 90) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2572 113),(R Z6478 u92 92),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3451,Z7141,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3704,(R Z7290 u82 82),(R u65 Z70 65)⟩,⟨(R u15 Z764 15),Z4836,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1959 102),(R Z5934 u44 44),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2880 u40 40),(R Z6736 u92 92),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R Z269 u38 38),Z3954,(R Z7618 u44 44),(R Z269 u38 38)⟩,⟨(R u88 Z1159 88),Z5019,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2157 u44 44),Z6112,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z3092 u44 44),Z6891,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z472,Z4322,Z7794,Z472⟩,⟨Z1404,Z5433,Z1404,Z1404⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6280,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨(R u127 Z3261 127),Z7034,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4564 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1765,Z5615,Z1765,Z1765⟩,⟨(R u113 Z2635 113),Z6562,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3495,Z7168,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3760,(R Z7389 u44 44),(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4886 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z2002 u40 40) u47 47),Z5990,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u49 Z2921 49),(R (R Z6759 u44 44) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z340 79),Z4020,(R (R Z7655 u44 44) u92 92),(R u79 Z340 79)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5095 u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2230,Z6156,Z2230,Z2230⟩,⟨Z3124,(R Z6914 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z4374 u90 90),(R Z7844 u44 44),(R (R Z511 u90 90) u106 106)⟩,⟨(R u94 Z1480 94),(R Z5489 u106 106),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2518 49),Z6334,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3320,Z7064,Z3320,Z3320⟩⟩,⟨⟨Z693,(R Z4656 u106 106),Z693,Z693⟩,⟨Z1821,(R Z5688 u106 106),Z1821,Z1821⟩,⟨(R u84 Z2688 84),Z6616,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3559,(R Z7196 u82 82),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,(R (R Z7235 u82 82) u92 92),(R u65 Z22 65)⟩,⟨(R u15 Z726 15),Z4753,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1860,Z5740,Z1860,Z1860⟩,⟨Z2750,(R Z6684 u44 44),Z2750,Z2750⟩⟩,⟨⟨(R u84 Z181 84),Z3829,Z7444,(R u84 Z181 84)⟩,⟨(R u84 Z1006 84),Z4963,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2084,Z6044,Z2084,Z2084⟩,⟨(R Z2988 u62 62),(R (R Z6824 u44 44) u92 92),(R Z2988 u62 62),(R Z2988 u62 62)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4096 u106 106),Z7738,(R u88 Z391 88)⟩,⟨Z1292,Z5142,Z1292,Z1292⟩,⟨Z2303,(R Z6204 u82 82),Z2303,Z2303⟩,⟨(R u126 Z3214 126),(R Z6974 u92 92),(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩,⟨⟨Z567,Z4460,Z567,Z567⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5536 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2543 49),Z6438,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3397,(R (R Z7113 u44 44) u92 92),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3665,(R (R Z7278 u44 44) u82 82),(R u1 Z39 1)⟩,⟨(R u79 Z750 79),(R Z4815 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1900 102),(R Z5838 u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z2826 63),(R Z6719 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3869,Z7488,(R u65 Z221 65)⟩,⟨(R u22 Z1082 22),Z4988,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R Z2134 u106 106),Z6088,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3057 127),Z6873,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4162 u106 106),Z7768,(R u65 Z440 65)⟩,⟨Z1383,Z5190,Z1383,Z1383⟩,⟨Z2344,(R Z6246 u92 92),Z2344,Z2344⟩,⟨(R u127 Z3249 127),(R Z7011 u44 44),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z612 u92 92),Z4524,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5578 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2594,(R Z6488 u92 92),Z2594,Z2594⟩,⟨Z3456,(R Z7147 u44 44),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3718,Z7297,(R u1 Z90 1)⟩,⟨(R u48 (R u15 Z768 15) 48),Z4847,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5956,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6743 u44 44),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u102 Z288 102),Z3980,(R Z7626 u44 44),(R u102 Z288 102)⟩,⟨Z1167,(R Z5037 u106 106),Z1167,Z1167⟩,⟨Z2203,(R Z6124 u92 92),Z2203,Z2203⟩,⟨Z3100,Z6898,Z3100,Z3100⟩⟩,⟨⟨Z480,Z4332,(R Z7810 u44 44),Z480⟩,⟨Z1413,Z5451,Z1413,Z1413⟩,⟨(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),Z6290,(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7040 u82 82),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4584,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1788,(R Z5636 u106 106),Z1788,Z1788⟩,⟨Z2658,Z6572,Z2658,Z2658⟩,⟨Z3505,Z7172,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z141,Z3764,(R Z7411 u92 92),Z141⟩,⟨Z917,(R Z4907 u90 90),Z917,Z917⟩,⟨(R u104 Z2009 104),Z6000,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2940 113),(R Z6763 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4030,(R (R Z7662 u44 44) u92 92),(R u79 Z346 79)⟩,⟨Z1248,(R Z5102 u90 90),Z1248,Z1248⟩,⟨Z2238,Z6164,Z2238,Z2238⟩,⟨(R u63 Z3140 63),Z6930,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4392 u90 90),(R Z7848 u44 44),(R u15 Z519 15)⟩,⟨Z1490,(R Z5509 u90 90),Z1490,Z1490⟩,⟨(R u113 Z2525 113),Z6342,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3326,(R Z7077 u44 44),Z3326,Z3326⟩⟩,⟨⟨(R Z697 u30 30),Z4676,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R (R Z1839 u40 40) u44 44),Z5709,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2694,Z6628,Z2694,Z2694⟩,⟨Z3572,(R Z7201 u82 82),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3585,(R (R Z7222 u44 44) u82 82),(R u1 Z4 1)⟩,⟨(R u94 Z707 94),Z4722,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u104 Z1849 104),Z5715,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u49 Z2717 49),Z6660,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z163,Z3774,Z7421,Z163⟩,⟨(R Z941 u20 20),(R Z4914 u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2029,Z6018,Z2029,Z2029⟩,⟨(R u113 Z2953 113),Z6783,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z375 u40 40),Z4044,(R Z7677 u92 92),(R Z375 u40 40)⟩,⟨Z1273,(R Z5110 u90 90),Z1273,Z1273⟩,⟨Z2278,(R Z6174 u82 82),Z2278,Z2278⟩,⟨(R u127 (R u126 Z3154 126) 127),(R Z6941 u44 44),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4404 u90 90),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u126 (R u94 Z1530 94) 126),(R Z5519 u90 90),(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨(R u113 Z2530 113),(R Z6404 u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3352,Z7097,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3637,(R (R Z7252 u44 44) u82 82),(R u65 Z27 65)⟩,⟨(R u15 Z735 15),Z4758,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1868,Z5763,Z1868,Z1868⟩,⟨(R u126 Z2781 126),Z6696,(R u126 Z2781 126),(R u126 Z2781 126)⟩⟩,⟨⟨(R u84 Z187 84),Z3848,(R Z7456 u44 44),(R u84 Z187 84)⟩,⟨Z1037,(R Z4969 u90 90),Z1037,Z1037⟩,⟨Z2096,Z6062,Z2096,Z2096⟩,⟨(R u126 Z3002 126),Z6842,(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨(R u104 Z397 104),Z4132,Z7755,(R u104 Z397 104)⟩,⟨Z1303,Z5151,Z1303,Z1303⟩,⟨(R Z2318 u47 47),(R Z6218 u82 82),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u126 Z3220 126),(R Z6980 u92 92),(R u126 Z3220 126),(R u126 Z3220 126)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4486 u106 106),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5544 u90 90) u106 106),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2548 49),Z6448,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3420,Z7128,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3683,(R (R Z7283 u44 44) u82 82),(R u1 Z44 1)⟩,⟨(R u79 Z755 79),(R Z4821 u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5855,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u127 Z2847 127),(R Z6726 u44 44),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3885,(R Z7576 u92 92),(R u65 Z233 65)⟩,⟨(R (R (R u22 Z1098 22) u24 24) u30 30),Z5004,(R (R (R u22 Z1098 22) u24 24) u30 30),(R (R (R u22 Z1098 22) u24 24) u30 30)⟩,⟨Z2144,Z6098,Z2144,Z2144⟩,⟨Z3071,Z6879,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z450 65),Z4178,(R Z7787 u44 44),(R u65 Z450 65)⟩,⟨(R Z1392 u92 92),(R Z5423 u90 90),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u48 Z2352 48),Z6260,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3254 127),Z7026,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z617 u92 92),Z4536,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R Z1735 u38 38),Z5600,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2621 113),Z6540,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3464,Z7161,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3733,Z7331,(R u1 Z104 1)⟩,⟨(R Z810 u112 112),Z4854,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R u102 Z1968 102),Z5966,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u88 Z2898 88),(R Z6749 u82 82),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u15 Z305 15),Z4000,(R Z7643 u92 92),(R u15 Z305 15)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5054,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2217,Z6138,Z2217,Z2217⟩,⟨Z3114,(R (R Z6905 u82 82) u92 92),Z3114,Z3114⟩⟩,⟨⟨Z486,Z4348,(R Z7835 u44 44),Z486⟩,⟨Z1447,Z5461,Z1447,Z1447⟩,⟨(R u49 Z2509 49),(R Z6304 u92 92),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R (R Z7048 u44 44) u82 82),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z669,Z4638,Z669,Z669⟩,⟨Z1809,Z5660,Z1809,Z1809⟩,⟨(R Z2673 u20 20),Z6590,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3536,(R Z7186 u82 82),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3596,(R Z7226 u82 82),(R u1 Z10 1)⟩,⟨(R u94 Z711 94),Z4738,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1853,Z5729,Z1853,Z1853⟩,⟨(R u113 Z2732 113),Z6670,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3810,(R Z7426 u92 92),(R Z167 u20 20)⟩,⟨(R u84 Z951 84),Z4919,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u104 Z2062 104),Z6028,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2961,Z6791,Z2961,Z2961⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4068 u90 90),(R (R Z7681 u44 44) u92 92),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1282 u90 90),(R Z5120 u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2291 u106 106) u112 112),(R (R Z6186 u82 82) u92 92),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R u127 Z3165 127),(R Z6959 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4426,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1553,(R (R Z5525 u90 90) u106 106),Z1553,Z1553⟩,⟨(R u113 Z2534 113),Z6418,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3375,Z7104,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3644,(R Z7256 u82 82),(R u65 Z31 65)⟩,⟨(R u79 Z743 79),(R Z4799 u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1887,Z5776,Z1887,Z1887⟩,⟨(R u126 (R u102 Z2796 102) 126),Z6704,(R u126 (R u102 Z2796 102) 126),(R u126 (R u102 Z2796 102) 126)⟩⟩,⟨⟨(R u1 Z200 1),Z3860,Z7475,(R u1 Z200 1)⟩,⟨Z1064,(R Z4974 u90 90),Z1064,Z1064⟩,⟨Z2108,Z6070,Z2108,Z2108⟩,⟨(R u63 Z3025 63),Z6847,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4140,(R Z7760 u44 44),(R u1 Z414 1)⟩,⟨Z1341,(R Z5165 u106 106),Z1341,Z1341⟩,⟨Z2328,(R Z6226 u82 82),Z2328,Z2328⟩,⟨(R u126 Z3224 126),(R Z6996 u44 44),(R u126 Z3224 126),(R u126 Z3224 126)⟩⟩,⟨⟨Z593,Z4502,Z593,Z593⟩,⟨Z1659,(R (R Z5559 u90 90) u106 106),Z1659,Z1659⟩,⟨(R u113 Z2568 113),(R Z6472 u92 92),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3436,Z7134,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3697,(R Z7287 u82 82),(R u65 Z65 65)⟩,⟨(R u15 Z761 15),Z4828,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1955 102),Z5918,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2855,Z6730,Z2855,Z2855⟩⟩,⟨⟨Z244,Z3926,(R Z7600 u44 44),Z244⟩,⟨(R Z1154 u24 24),Z5010,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2154,Z6106,Z2154,Z2154⟩,⟨Z3084,(R Z6884 u82 82),Z3084,Z3084⟩⟩,⟨⟨Z463,(R Z4316 u90 90),Z7791,Z463⟩,⟨Z1398,(R Z5428 u90 90),Z1398,Z1398⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z6274 u44 44),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨(R u127 Z3258 127),(R Z7030 u44 44),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4548,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u102 Z1751 102),Z5606,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2632 113),(R Z6552 u44 44),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3489,(R Z7165 u44 44),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3756,(R Z7365 u44 44),(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4865,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1989,Z5978,Z1989,Z1989⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6755 u82 82),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u15 Z318 15),Z4008,(R Z7649 u92 92),(R u15 Z318 15)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z5091,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2224,(R Z6150 u44 44),Z2224,Z2224⟩,⟨(R Z3121 u92 92),(R Z6911 u82 82),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4364,Z7839,(R (R Z508 u90 90) u106 106)⟩,⟨(R Z1471 u30 30),Z5470,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2515 49),Z6316,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3297 127),(R Z7052 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z686,(R Z4652 u106 106),Z686,Z686⟩,⟨Z1815,Z5669,Z1815,Z1815⟩,⟨(R u84 Z2683 84),Z6600,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3543,(R Z7192 u82 82),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,(R (R Z7232 u82 82) u92 92),(R u65 Z19 65)⟩,⟨(R u94 Z716 94),Z4746,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u104 Z1857 104),(R Z5735 u106 106),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2743 113),(R Z6676 u44 44),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z176,Z3823,(R Z7431 u92 92),Z176⟩,⟨Z969,Z4956,Z969,Z969⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z6036 u82 82),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨Z2981,(R Z6819 u92 92),Z2981,Z2981⟩⟩,⟨⟨(R u104 Z386 104),Z4078,(R Z7687 u92 92),(R u104 Z386 104)⟩,⟨Z1287,Z5138,Z1287,Z1287⟩,⟨Z2295,(R Z6198 u82 82),Z2295,Z2295⟩,⟨(R u126 (R u94 Z3210 94) 126),Z6970,(R u126 (R u94 Z3210 94) 126),(R u126 (R u94 Z3210 94) 126)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4444 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5532 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2540 113),(R Z6432 u44 44),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3393,(R Z7109 u92 92),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3654,(R Z7264 u82 82),(R u1 Z36 1)⟩,⟨(R u79 Z747 79),Z4811,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1896 u38 38),(R Z5818 u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2814 63),Z6713,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z211 1),Z3864,Z7485,(R u1 Z211 1)⟩,⟨(R Z1072 u86 86),Z4981,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2130 u106 106),(R Z6082 u44 44),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3050 127),(R Z6858 u44 44),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4148,Z7765,(R u1 Z426 1)⟩,⟨Z1366,(R Z5175 u106 106),Z1366,Z1366⟩,⟨Z2340,Z6236,Z2340,Z2340⟩,⟨(R u63 Z3241 63),(R Z7004 u44 44),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z604,Z4515,Z604,Z604⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5567 u90 90) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2573 113),(R Z6480 u92 92),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3452,Z7142,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3706,(R Z7291 u82 82),(R Z87 u82 82)⟩,⟨(R u48 (R u15 Z765 15) 48),Z4839,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u102 Z1960 102),Z5938,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6738,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z275,Z3974,Z7622,Z275⟩,⟨(R u88 Z1161 88),(R Z5029 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2158 u44 44),Z6118,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z3094 u44 44),Z6895,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z475,Z4324,Z7795,Z475⟩,⟨Z1406,(R Z5436 u106 106),Z1406,Z1406⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6282,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3262 127),Z7035,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4568,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1770,Z5630,Z1770,Z1770⟩,⟨(R u113 Z2636 113),Z6564,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3496,Z7169,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3761,(R Z7390 u44 44),(R u65 Z129 65)⟩,⟨(R u22 Z881 22),(R Z4887 u106 106),(R u22 Z881 22),(R u22 Z881 22)⟩,⟨(R u104 Z2004 104),Z5992,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2927 49),(R Z6760 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4022 u106 106),(R Z7657 u92 92),(R u79 Z341 79)⟩,⟨Z1235,Z5096,Z1235,Z1235⟩,⟨Z2235,Z6158,Z2235,Z2235⟩,⟨(R u63 Z3136 63),(R Z6915 u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z512,(R Z4376 u90 90),(R Z7845 u44 44),Z512⟩,⟨(R u94 Z1481 94),(R Z5491 u106 106),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2520 49),Z6336,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3321,Z7067,Z3321,Z3321⟩⟩,⟨⟨(R Z694 u30 30),(R Z4662 u106 106),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1822,(R Z5690 u106 106),Z1822,Z1822⟩,⟨(R u84 Z2689 84),Z6620,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3560,(R (R Z7197 u44 44) u82 82),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R (R Z7236 u82 82) u92 92),(R u65 Z23 65)⟩,⟨(R u15 Z727 15),(R Z4754 u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 Z1861 104),Z5741,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2753,(R Z6686 u44 44),Z2753,Z2753⟩⟩,⟨⟨Z182,Z3830,(R Z7448 u44 44),Z182⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4964,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2086,Z6050,Z2086,Z2086⟩,⟨Z2989,(R Z6825 u92 92),Z2989,Z2989⟩⟩,⟨⟨(R u104 Z392 104),Z4098,Z7739,(R u104 Z392 104)⟩,⟨Z1296,Z5143,Z1296,Z1296⟩,⟨Z2304,(R Z6210 u82 82),Z2304,Z2304⟩,⟨(R u126 Z3215 126),(R Z6976 u92 92),(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩,⟨⟨Z568,Z4470,Z568,Z568⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5537 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2544 49),Z6440,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3399,(R Z7114 u92 92),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3666,(R Z7279 u82 82),(R u1 Z40 1)⟩,⟨(R u79 Z751 79),(R Z4816 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1901 102),(R Z5840 u106 106),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2834 127),Z6721,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3875,(R Z7568 u92 92),(R u65 Z225 65)⟩,⟨(R u22 Z1083 22),Z4989,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2135,Z6090,Z2135,Z2135⟩,⟨(R u127 Z3061 127),(R Z6874 u44 44),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4164 u106 106),(R Z7771 u44 44),(R u65 Z441 65)⟩,⟨Z1387,(R Z5418 u90 90),Z1387,Z1387⟩,⟨Z2345,(R Z6248 u92 92),Z2345,Z2345⟩,⟨(R u127 Z3250 127),Z7013,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z613,(R Z4526 u106 106),Z613,Z613⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5579 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2596 49),(R Z6490 u92 92),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3458,Z7151,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3719,Z7298,(R u1 Z91 1)⟩,⟨(R u79 Z785 79),Z4849,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5958,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z2886,Z6744,Z2886,Z2886⟩⟩,⟨⟨(R u102 Z291 102),Z3992,Z7629,(R u102 Z291 102)⟩,⟨Z1168,(R Z5039 u106 106),Z1168,Z1168⟩,⟨Z2204,Z6130,Z2204,Z2204⟩,⟨Z3105,Z6899,Z3105,Z3105⟩⟩,⟨⟨Z481,Z4340,Z7815,Z481⟩,⟨(R Z1415 u20 20),Z5454,(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),Z6292,(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48)⟩,⟨(R u63 Z3271 63),(R (R Z7041 u82 82) u92 92),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4621 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1789,Z5650,Z1789,Z1789⟩,⟨Z2664,Z6580,Z2664,Z2664⟩,⟨Z3506,(R Z7173 u82 82),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z146,Z3765,Z7413,Z146⟩,⟨Z934,Z4908,Z934,Z934⟩,⟨(R u104 Z2010 104),Z6008,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2943 113),Z6764,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z349,Z4032,(R Z7665 u92 92),Z349⟩,⟨Z1256,(R Z5104 u90 90),Z1256,Z1256⟩,⟨Z2240,Z6166,Z2240,Z2240⟩,⟨(R Z3149 u62 62),Z6933,(R Z3149 u62 62),(R Z3149 u62 62)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4396 u90 90) u106 106),Z7849,(R u15 Z524 15)⟩,⟨Z1492,(R Z5510 u90 90),Z1492,Z1492⟩,⟨(R u113 Z2526 113),Z6344,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3327,Z7078,Z3327,Z3327⟩⟩,⟨⟨Z702,Z4684,Z702,Z702⟩,⟨(R u104 Z1845 104),(R Z5710 u106 106),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2700,(R Z6653 u44 44),Z2700,Z2700⟩,⟨Z3575,(R (R Z7215 u82 82) u92 92),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,(R Z7223 u82 82),(R u1 Z5 1)⟩,⟨Z708,Z4724,Z708,Z708⟩,⟨(R u104 Z1850 104),(R Z5725 u106 106),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u49 Z2719 49),Z6664,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3793,Z7422,(R Z164 u20 20)⟩,⟨(R u84 Z948 84),Z4915,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z6020,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u113 Z2955 113),Z6784,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4052,(R (R Z7678 u44 44) u92 92),(R (R Z376 u24 24) u40 40)⟩,⟨Z1274,(R Z5112 u90 90),Z1274,Z1274⟩,⟨Z2288,(R Z6176 u82 82),Z2288,Z2288⟩,⟨(R u127 Z3162 127),Z6942,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4412 u90 90),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5521 u90 90),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R u113 Z2531 113),Z6410,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3353,Z7098,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3639,(R Z7253 u82 82),(R u65 Z28 65)⟩,⟨(R u15 Z736 15),(R Z4761 u106 106),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1871,(R Z5769 u106 106),Z1871,Z1871⟩,⟨(R u126 (R u102 Z2787 102) 126),Z6698,(R u126 (R u102 Z2787 102) 126),(R u126 (R u102 Z2787 102) 126)⟩⟩,⟨⟨Z189,Z3849,Z7458,Z189⟩,⟨Z1038,(R Z4971 u90 90),Z1038,Z1038⟩,⟨Z2104,Z6064,Z2104,Z2104⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6843 u44 44),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4134 u90 90),Z7756,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1304,Z5152,Z1304,Z1304⟩,⟨(R Z2319 u47 47),(R Z6220 u82 82),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u126 (R u94 Z3221 94) 126),(R Z6981 u92 92),(R u126 (R u94 Z3221 94) 126),(R u126 (R u94 Z3221 94) 126)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4488 u106 106),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1631 u24 24),(R Z5545 u90 90),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2549 49),(R Z6454 u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3432,Z7131,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3684,(R (R Z7284 u44 44) u82 82),(R u1 Z45 1)⟩,⟨(R u79 Z757 79),(R Z4823 u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5874,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u127 Z2849 127),Z6727,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3886,(R Z7577 u92 92),(R u65 Z237 65)⟩,⟨Z1129,(R Z5005 u106 106),Z1129,Z1129⟩,⟨Z2145,Z6100,Z2145,Z2145⟩,⟨Z3073,Z6880,Z3073,Z3073⟩⟩,⟨⟨(R u65 Z452 65),Z4180,(R Z7788 u44 44),(R u65 Z452 65)⟩,⟨Z1393,(R (R Z5424 u90 90) u106 106),Z1393,Z1393⟩,⟨Z2355,Z6264,Z2355,Z2355⟩,⟨(R u127 Z3255 127),(R Z7027 u44 44),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z618,Z4542,Z618,Z618⟩,⟨Z1736,(R Z5601 u106 106),Z1736,Z1736⟩,⟨(R u113 Z2622 113),Z6546,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3465,Z7162,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3735,(R (R Z7338 u44 44) u92 92),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4857,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1969 102),Z5968,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6751 u82 82),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u15 Z308 15),Z4002,(R Z7646 u92 92),(R u15 Z308 15)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5088 u90 90),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2218,Z6140,Z2218,Z2218⟩,⟨Z3118,(R Z6907 u82 82),Z3118,Z3118⟩⟩,⟨⟨Z496,Z4352,(R Z7836 u44 44),Z496⟩,⟨Z1464,Z5462,Z1464,Z1464⟩,⟨(R u49 Z2511 49),Z6310,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 (R u126 Z3292 126) 127),(R Z7049 u82 82),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨Z671,Z4640,Z671,Z671⟩,⟨Z1812,Z5661,Z1812,Z1812⟩,⟨Z2678,Z6592,Z2678,Z2678⟩,⟨Z3538,(R Z7187 u82 82),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3613,(R (R Z7228 u82 82) u92 92),(R u1 Z12 1)⟩,⟨(R u94 Z713 94),Z4739,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1854,Z5730,Z1854,Z1854⟩,⟨(R u113 Z2733 113),Z6672,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z172,Z3813,(R Z7428 u92 92),Z172⟩,⟨(R u84 Z952 84),(R Z4952 u90 90),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 Z2063 104),Z6030,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z2965,(R Z6806 u92 92),Z2965,Z2965⟩⟩,⟨⟨Z380,Z4072,(R Z7683 u92 92),Z380⟩,⟨(R Z1283 u90 90),Z5124,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2292 u106 106),(R (R Z6188 u82 82) u92 92),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u127 Z3166 127),(R Z6966 u44 44),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4428,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5527 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2535 113),Z6420,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3378,Z7105,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3645,(R (R Z7260 u44 44) u82 82),(R u65 Z32 65)⟩,⟨(R u79 Z744 79),Z4801,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1892 u38 38),Z5781,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2806,Z6708,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z201 1),Z3861,(R Z7479 u44 44),(R u1 Z201 1)⟩,⟨Z1065,(R Z4976 u90 90),Z1065,Z1065⟩,⟨Z2122,Z6072,Z2122,Z2122⟩,⟨(R u63 Z3037 63),(R Z6851 u44 44),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4142,(R Z7761 u44 44),(R u1 Z415 1)⟩,⟨Z1343,Z5166,Z1343,Z1343⟩,⟨Z2331,(R Z6228 u82 82),Z2331,Z2331⟩,⟨(R u63 Z3232 63),Z6998,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z595,Z4504,Z595,Z595⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5561 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2569 113),(R (R Z6474 u44 44) u92 92),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3437,Z7136,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3701,(R Z7288 u82 82),(R u65 Z66 65)⟩,⟨(R u48 (R u15 Z762 15) 48),(R Z4831 u106 106),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u102 Z1956 102),Z5922,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2859,(R Z6731 u82 82),Z2859,Z2859⟩⟩,⟨⟨Z247,Z3930,Z7604,Z247⟩,⟨(R u88 Z1156 88),(R Z5014 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2155,Z6108,Z2155,Z2155⟩,⟨Z3086,Z6886,Z3086,Z3086⟩⟩,⟨⟨Z465,Z4318,Z7792,Z465⟩,⟨Z1400,(R Z5429 u90 90),Z1400,Z1400⟩,⟨(R u102 Z2383 102),(R Z6276 u44 44),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3259 127),Z7032,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4560,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u102 Z1757 102),(R Z5610 u106 106),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2633 113),Z6556,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3491,(R Z7166 u44 44),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3758,(R Z7383 u44 44),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4866,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1990,(R Z5982 u92 92),Z1990,Z1990⟩,⟨Z2912,(R Z6756 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z320 15),Z4012,(R Z7650 u92 92),(R u15 Z320 15)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5092,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2225,(R Z6152 u44 44),Z2225,Z2225⟩,⟨(R Z3122 u92 92),(R (R Z6912 u44 44) u82 82),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4370 u90 90),Z7842,(R (R Z509 u90 90) u106 106)⟩,⟨(R u94 Z1478 94),Z5471,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2516 49),Z6320,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3317,(R Z7056 u92 92),Z3317,Z3317⟩⟩,⟨⟨Z689,(R Z4653 u106 106),Z689,Z689⟩,⟨Z1817,Z5670,Z1817,Z1817⟩,⟨Z2684,Z6608,Z2684,Z2684⟩,⟨Z3553,(R Z7193 u82 82),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3617,(R (R (R Z7233 u44 44) u82 82) u92 92),(R u65 Z20 65)⟩,⟨(R u94 Z717 94),Z4748,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1858,(R Z5736 u106 106),Z1858,Z1858⟩,⟨(R u113 Z2744 113),(R Z6680 u44 44),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3826,(R Z7432 u92 92),(R u84 Z177 84)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4958,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R (R u104 Z2081 104) u112 112),Z6040,(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R Z2986 u62 62),(R Z6820 u92 92),(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4080,(R Z7736 u44 44),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1290,Z5140,Z1290,Z1290⟩,⟨Z2300,(R Z6200 u82 82),Z2300,Z2300⟩,⟨(R u126 (R u94 Z3212 94) 126),(R Z6972 u92 92),(R u126 (R u94 Z3212 94) 126),(R u126 (R u94 Z3212 94) 126)⟩⟩,⟨⟨Z562,Z4452,Z562,Z562⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5534 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2541,Z6434,Z2541,Z2541⟩,⟨Z3394,(R Z7110 u92 92),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3661,(R (R Z7267 u44 44) u82 82),(R u1 Z37 1)⟩,⟨(R u79 Z748 79),(R Z4813 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1897,(R Z5820 u106 106),Z1897,Z1897⟩,⟨(R u63 Z2815 63),(R Z6714 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z212 1),Z3866,Z7486,(R u1 Z212 1)⟩,⟨(R Z1074 u86 86),Z4983,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2131 u106 106),(R Z6084 u44 44),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3051 127),(R Z6869 u44 44),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4158,Z7766,(R u65 Z434 65)⟩,⟨Z1381,(R Z5176 u106 106),Z1381,Z1381⟩,⟨Z2342,Z6242,Z2342,Z2342⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7006,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z606,Z4516,Z606,Z606⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5569 u90 90) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2575 113),(R Z6484 u92 92),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3454,Z7143,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z88,Z3710,(R Z7292 u82 82),Z88⟩,⟨(R u15 Z766 15),(R Z4842 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5942,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6739,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u102 Z282 102),Z3976,(R Z7624 u44 44),(R u102 Z282 102)⟩,⟨(R u88 Z1162 88),Z5031,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2159 u44 44),Z6120,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3096 u44 44),(R Z6896 u44 44),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z476,Z4326,Z7796,Z476⟩,⟨Z1407,Z5441,Z1407,Z1407⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6284,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3263 127),Z7036,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4572,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1782,(R Z5633 u106 106),Z1782,Z1782⟩,⟨Z2645,Z6566,Z2645,Z2645⟩,⟨Z3498,Z7170,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3762,(R Z7391 u44 44),(R u65 Z130 65)⟩,⟨(R u22 Z882 22),Z4901,(R u22 Z882 22),(R u22 Z882 22)⟩,⟨(R u104 Z2006 104),Z5994,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2929 49),(R Z6761 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4024 u106 106),(R Z7658 u92 92),(R u79 Z343 79)⟩,⟨Z1236,Z5099,Z1236,Z1236⟩,⟨Z2236,Z6160,Z2236,Z2236⟩,⟨(R u63 Z3137 63),(R Z6916 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4378 u90 90),(R Z7846 u44 44),(R u15 Z513 15)⟩,⟨(R u94 Z1482 94),(R Z5492 u106 106),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2521 49),Z6338,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3323,Z7069,Z3323,Z3323⟩⟩,⟨⟨(R Z695 u30 30),(R Z4664 u106 106),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1828,Z5700,Z1828,Z1828⟩,⟨(R u84 Z2691 84),Z6622,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3561,(R Z7198 u82 82),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,(R (R Z7237 u82 82) u92 92),(R u65 Z24 65)⟩,⟨(R u15 Z728 15),Z4755,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 Z1862 104),Z5744,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u22 Z2757 22),(R Z6688 u44 44),(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R u84 Z183 84),Z3831,Z7450,(R u84 Z183 84)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),(R Z4966 u90 90),(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨Z2087,Z6052,Z2087,Z2087⟩,⟨(R Z2990 u62 62),(R Z6826 u92 92),(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R u88 Z393 88),Z4100,Z7740,(R u88 Z393 88)⟩,⟨Z1297,Z5145,Z1297,Z1297⟩,⟨Z2312,(R Z6212 u82 82),Z2312,Z2312⟩,⟨(R u126 (R u94 Z3216 94) 126),(R (R Z6977 u44 44) u92 92),(R u126 (R u94 Z3216 94) 126),(R u126 (R u94 Z3216 94) 126)⟩⟩,⟨⟨Z573,Z4472,Z573,Z573⟩,⟨Z1606,(R Z5539 u90 90),Z1606,Z1606⟩,⟨(R u49 Z2545 49),Z6442,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3412,(R Z7115 u92 92),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3668,(R Z7280 u82 82),(R u1 Z41 1)⟩,⟨(R u79 Z752 79),(R Z4818 u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1905 102),(R Z5844 u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2837 127),Z6722,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3880,(R (R Z7573 u44 44) u92 92),(R u65 Z226 65)⟩,⟨(R u22 Z1086 22),(R Z4995 u106 106),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2141,Z6092,Z2141,Z2141⟩,⟨(R u127 Z3062 127),(R Z6875 u44 44),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4168,(R Z7782 u44 44),(R u65 Z446 65)⟩,⟨(R Z1388 u92 92),(R Z5419 u90 90),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2347,Z6254,Z2347,Z2347⟩,⟨(R u127 Z3251 127),(R Z7022 u44 44),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z614 u92 92),(R Z4528 u106 106),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1712,(R Z5584 u90 90),Z1712,Z1712⟩,⟨(R u49 Z2597 49),(R Z6492 u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3460,(R Z7158 u44 44),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3721,(R Z7302 u44 44),(R u1 Z92 1)⟩,⟨(R u79 Z786 79),Z4851,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5960,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u88 Z2892 88),Z6745,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R Z294 u86 86),(R Z3994 u90 90),Z7630,(R Z294 u86 86)⟩,⟨Z1171,(R Z5040 u106 106),Z1171,Z1171⟩,⟨(R (R Z2210 u44 44) u47 47),Z6132,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3108,Z6900,Z3108,Z3108⟩⟩,⟨⟨Z483,(R Z4341 u106 106),Z7817,Z483⟩,⟨(R Z1416 u20 20),Z5456,(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),Z6298,(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7043 u82 82),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4624 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1796,Z5653,Z1796,Z1796⟩,⟨(R Z2669 u20 20),(R Z6584 u44 44),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3517,(R Z7175 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z152,Z3769,Z7414,Z152⟩,⟨Z935,Z4910,Z935,Z935⟩,⟨(R u104 Z2013 104),(R Z6012 u44 44),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u113 Z2946 113),(R Z6774 u44 44),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z353,Z4038,(R (R Z7673 u44 44) u92 92),Z353⟩,⟨Z1259,(R Z5105 u90 90),Z1259,Z1259⟩,⟨Z2241,Z6168,Z2241,Z2241⟩,⟨(R u127 (R u126 Z3151 126) 127),(R Z6934 u92 92),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4400 u90 90),Z7850,(R u15 Z525 15)⟩,⟨Z1493,(R Z5511 u90 90),Z1493,Z1493⟩,⟨(R u113 Z2527 113),Z6346,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3328,Z7080,Z3328,Z3328⟩⟩,⟨⟨(R u94 Z703 94),Z4700,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1846,Z5711,Z1846,Z1846⟩,⟨(R u49 Z2706 49),(R Z6654 u44 44),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3577,(R Z7217 u82 82),Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3591,(R Z7224 u82 82),(R u1 Z7 1)⟩,⟨(R u94 Z709 94),Z4733,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u104 Z1851 104),Z5726,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2727 113),Z6666,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3794,(R Z7424 u92 92),(R Z165 u20 20)⟩,⟨(R u84 Z949 84),Z4916,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6022,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u113 Z2956 113),(R Z6788 u44 44),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4062,(R (R Z7679 u44 44) u92 92),(R (R Z377 u24 24) u40 40)⟩,⟨Z1277,(R Z5113 u90 90),Z1277,Z1277⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z6182 u82 82),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u127 Z3163 127),Z6943,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4422,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u126 (R u94 Z1542 94) 126),(R Z5522 u90 90),(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨(R u113 Z2532 113),Z6412,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3357,Z7101,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3641,(R Z7254 u82 82),(R u65 Z29 65)⟩,⟨(R (R u15 Z741 15) u47 47),Z4765,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1885,(R Z5771 u106 106),Z1885,Z1885⟩,⟨(R u126 Z2790 126),Z6700,(R u126 Z2790 126),(R u126 Z2790 126)⟩⟩,⟨⟨Z194,Z3854,Z7459,Z194⟩,⟨Z1049,(R (R Z4972 u90 90) u106 106),Z1049,Z1049⟩,⟨Z2105,Z6066,Z2105,Z2105⟩,⟨Z3018,Z6844,Z3018,Z3018⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4136 u90 90),Z7758,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1308,Z5154,Z1308,Z1308⟩,⟨Z2326,(R Z6222 u82 82),Z2326,Z2326⟩,⟨(R u126 (R u94 Z3222 94) 126),Z6992,(R u126 (R u94 Z3222 94) 126),(R u126 (R u94 Z3222 94) 126)⟩⟩,⟨⟨(R Z590 u44 44),Z4492,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R Z5546 u90 90),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u49 Z2550 49),(R Z6456 u92 92),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3433,(R Z7132 u44 44),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3686,(R (R Z7285 u44 44) u82 82),(R u65 Z62 65)⟩,⟨(R u15 Z759 15),(R Z4824 u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5882,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u127 Z2850 127),Z6728,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3902,(R Z7592 u44 44),(R u65 Z238 65)⟩,⟨(R Z1150 u24 24),Z5007,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2146,(R Z6102 u82 82),Z2146,Z2146⟩,⟨Z3080,Z6881,Z3080,Z3080⟩⟩,⟨⟨Z455,Z4184,(R Z7789 u44 44),Z455⟩,⟨Z1395,(R Z5425 u90 90),Z1395,Z1395⟩,⟨(R u48 Z2361 48),Z6270,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u127 Z3256 127),(R Z7028 u44 44),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4544,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1737 u38 38),Z5603,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2623 113),Z6548,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3467,(R Z7163 u44 44),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3742,(R Z7341 u92 92),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4861 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1975 102),Z5970,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u88 Z2903 88),(R (R Z6752 u82 82) u92 92),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u15 Z309 15),Z4004,(R (R Z7647 u44 44) u92 92),(R u15 Z309 15)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5089,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2219,Z6146,Z2219,Z2219⟩,⟨(R Z3119 u92 92),(R Z6908 u82 82),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R Z506 u90 90),Z4360,Z7837,(R Z506 u90 90)⟩,⟨(R Z1468 u30 30),(R Z5466 u106 106),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2513 49),Z6312,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7050 u82 82),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z680,Z4644,Z680,Z680⟩,⟨Z1813,(R Z5665 u106 106),Z1813,Z1813⟩,⟨Z2681,Z6594,Z2681,Z2681⟩,⟨Z3540,(R Z7189 u82 82),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3614,(R (R Z7229 u82 82) u92 92),(R u1 Z15 1)⟩,⟨(R u94 Z714 94),Z4740,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u104 Z1855 104),(R Z5732 u106 106),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u113 Z2738 113),(R Z6673 u44 44),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3816,(R (R Z7429 u44 44) u92 92),(R u84 Z173 84)⟩,⟨Z960,Z4953,Z960,Z960⟩,⟨(R u104 (R u102 Z2068 102) 104),Z6032,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨Z2968,(R Z6813 u44 44),Z2968,Z2968⟩⟩,⟨⟨(R u88 Z382 88),Z4074,(R Z7684 u92 92),(R u88 Z382 88)⟩,⟨(R Z1285 u90 90),Z5125,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2293 u112 112),(R Z6194 u82 82),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u126 Z3208 126),Z6968,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u79 Z555 79),Z4432,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5529 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2537 113),Z6428,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3380,Z7106,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3649,(R Z7262 u82 82),(R u65 Z34 65)⟩,⟨(R u79 Z745 79),Z4802,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1893 u38 38),Z5786,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2808 63),Z6710,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z206 1),Z3862,(R Z7481 u44 44),(R u1 Z206 1)⟩,⟨(R Z1070 u86 86),(R Z4977 u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2125,Z6078,Z2125,Z2125⟩,⟨(R u127 Z3045 127),Z6854,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z421 1),Z4144,(R Z7762 u44 44),(R u1 Z421 1)⟩,⟨Z1344,(R Z5172 u106 106),Z1344,Z1344⟩,⟨Z2338,(R Z6230 u82 82),Z2338,Z2338⟩,⟨(R u63 Z3234 63),Z6999,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z600,Z4506,Z600,Z600⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5564 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2570 113),(R (R Z6476 u44 44) u92 92),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3439,(R Z7140 u44 44),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3703,(R Z7289 u82 82),(R u65 Z68 65)⟩,⟨(R u15 Z763 15),Z4835,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1957 102),Z5930,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2870,Z6735,Z2870,Z2870⟩⟩,⟨⟨(R u22 Z261 22),(R Z3946 u106 106),Z7611,(R u22 Z261 22)⟩,⟨(R u88 Z1158 88),Z5018,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2156,Z6110,Z2156,Z2156⟩,⟨Z3089,(R Z6889 u92 92),Z3089,Z3089⟩⟩,⟨⟨Z471,Z4320,Z7793,Z471⟩,⟨Z1401,Z5432,Z1401,Z1401⟩,⟨(R u126 Z2384 126),Z6278,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u127 Z3260 127),Z7033,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4562 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1762 u106 106),Z5614,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2634 113),Z6560,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3493,Z7167,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3759,(R Z7388 u44 44),(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4884 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z5984 u92 92),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u49 Z2920 49),(R Z6758 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z328 79),Z4018,(R Z7651 u92 92),(R u79 Z328 79)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5094,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2229,Z6154,Z2229,Z2229⟩,⟨(R Z3123 u92 92),(R Z6913 u82 82),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4372 u90 90),(R Z7843 u44 44),(R (R Z510 u90 90) u106 106)⟩,⟨(R u94 Z1479 94),(R Z5488 u106 106),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2517 49),(R Z6330 u44 44),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3318,(R Z7063 u44 44),Z3318,Z3318⟩⟩,⟨⟨(R Z692 u30 30),(R Z4654 u106 106),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1818,(R Z5680 u106 106),Z1818,Z1818⟩,⟨Z2687,(R Z6612 u44 44),Z2687,Z2687⟩,⟨Z3555,(R Z7194 u82 82),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3618,(R (R Z7234 u82 82) u92 92),(R u65 Z21 65)⟩,⟨Z719,Z4749,Z719,Z719⟩,⟨Z1859,Z5738,Z1859,Z1859⟩,⟨(R u113 Z2745 113),(R Z6682 u44 44),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3828,(R Z7433 u92 92),(R u84 Z179 84)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4959 u106 106),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2083,Z6042,Z2083,Z2083⟩,⟨(R Z2987 u62 62),(R Z6823 u92 92),(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨Z390,Z4084,Z7737,Z390⟩,⟨Z1291,(R Z5141 u106 106),Z1291,Z1291⟩,⟨Z2302,(R Z6202 u82 82),Z2302,Z2302⟩,⟨(R u126 (R u94 Z3213 94) 126),(R Z6973 u92 92),(R u126 (R u94 Z3213 94) 126),(R u126 (R u94 Z3213 94) 126)⟩⟩,⟨⟨Z565,Z4458,Z565,Z565⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5535 u90 90) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2542 49),Z6436,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3395,(R Z7112 u92 92),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3663,(R Z7269 u82 82),(R u1 Z38 1)⟩,⟨(R u79 Z749 79),(R Z4814 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1899 102),(R Z5821 u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2820 63),Z6716,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3868,Z7487,(R u1 Z213 1)⟩,⟨Z1075,(R Z4984 u106 106),Z1075,Z1075⟩,⟨(R Z2133 u106 106),Z6086,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3056 127),Z6870,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4160,Z7767,(R u65 Z437 65)⟩,⟨Z1382,Z5178,Z1382,Z1382⟩,⟨Z2343,Z6244,Z2343,Z2343⟩,⟨(R u127 Z3248 127),Z7007,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z609,Z4522,Z609,Z609⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5572 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2593 u82 82),(R Z6486 u92 92),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3455,Z7144,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3716,(R Z7295 u92 92),(R u1 Z89 1)⟩,⟨(R u48 (R u15 Z767 15) 48),Z4846,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5954,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6742,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z284,Z3978,(R Z7625 u44 44),Z284⟩,⟨(R u88 Z1165 88),Z5034,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2189,(R Z6122 u92 92),Z2189,Z2189⟩,⟨Z3099,Z6897,Z3099,Z3099⟩⟩,⟨⟨Z478,Z4328,Z7804,Z478⟩,⟨Z1410,(R Z5447 u106 106),Z1410,Z1410⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6288,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3269 63),(R Z7038 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4580,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1783,(R Z5635 u106 106),Z1783,Z1783⟩,⟨Z2647,Z6568,Z2647,Z2647⟩,⟨Z3500,Z7171,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z139,Z3763,Z7397,Z139⟩,⟨(R Z888 u20 20),Z4906,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u104 Z2007 104),Z5996,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2932 49),(R Z6762 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z344 79),Z4028,(R Z7659 u92 92),(R u79 Z344 79)⟩,⟨Z1239,Z5100,Z1239,Z1239⟩,⟨Z2237,Z6162,Z2237,Z2237⟩,⟨(R u63 Z3138 63),Z6917,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4384 u90 90),(R Z7847 u44 44),(R u15 Z518 15)⟩,⟨(R u94 Z1483 94),Z5506,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2524 49),Z6340,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3324,(R Z7070 u92 92),Z3324,Z3324⟩⟩,⟨⟨(R Z696 u30 30),(R Z4668 u106 106),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1834,Z5705,Z1834,Z1834⟩,⟨(R u84 Z2693 84),Z6624,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3566,(R Z7199 u82 82),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R Z7248 u82 82),(R u65 Z25 65)⟩,⟨(R u15 Z731 15),Z4756,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 Z1863 104),Z5745,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u22 Z2766 22),Z6690,(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R u84 Z184 84),Z3832,Z7451,(R u84 Z184 84)⟩,⟨Z1023,(R Z4967 u90 90),Z1023,Z1023⟩,⟨Z2089,(R Z6054 u92 92),Z2089,Z2089⟩,⟨(R Z2991 u62 62),(R Z6827 u92 92),(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨(R u104 Z394 104),Z4112,(R Z7743 u44 44),(R u104 Z394 104)⟩,⟨Z1298,Z5146,Z1298,Z1298⟩,⟨Z2313,(R (R Z6214 u44 44) u82 82),Z2313,Z2313⟩,⟨(R u126 (R u94 Z3218 94) 126),(R Z6978 u92 92),(R u126 (R u94 Z3218 94) 126),(R u126 (R u94 Z3218 94) 126)⟩⟩,⟨⟨Z577,Z4476,Z577,Z577⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5540 u90 90),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2546 49),Z6444,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3417,(R Z7116 u92 92),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3670,(R Z7281 u82 82),(R u1 Z42 1)⟩,⟨(R u79 Z753 79),(R (R Z4819 u90 90) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1906 102),(R Z5845 u106 106),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2840 127),Z6723,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3881,(R Z7574 u92 92),(R u65 Z227 65)⟩,⟨(R u22 Z1095 22),Z4999,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2142,Z6094,Z2142,Z2142⟩,⟨(R u127 Z3063 127),(R Z6876 u44 44),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4170,Z7783,(R u65 Z447 65)⟩,⟨(R Z1389 u92 92),(R Z5420 u90 90),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2348,Z6256,Z2348,Z2348⟩,⟨(R u127 Z3252 127),Z7023,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z615 u92 92),Z4532,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1733 u38 38),(R Z5591 u106 106),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2598 49),Z6534,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3462,Z7159,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3722,Z7305,(R u1 Z101 1)⟩,⟨(R u79 Z789 79),(R Z4852 u106 106),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5962 u82 82),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6746,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z300,(R Z3996 u90 90),Z7631,Z300⟩,⟨Z1174,Z5042,Z1174,Z1174⟩,⟨(R (R Z2212 u44 44) u47 47),Z6134,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3109,(R Z6901 u82 82),Z3109,Z3109⟩⟩,⟨⟨Z484,(R Z4344 u106 106),(R Z7833 u44 44),Z484⟩,⟨(R Z1418 u20 20),(R Z5457 u106 106),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),(R Z6301 u92 92),(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨(R u63 Z3273 63),(R Z7044 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4628,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1799,Z5655,Z1799,Z1799⟩,⟨(R Z2670 u20 20),Z6586,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3527,(R (R Z7176 u82 82) u92 92),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z159,Z3771,(R Z7418 u44 44),Z159⟩,⟨(R Z939 u20 20),Z4911,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2015,Z6014,Z2015,Z2015⟩,⟨(R u113 Z2947 113),Z6780,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z354,Z4040,(R Z7674 u92 92),Z354⟩,⟨Z1260,(R (R Z5108 u90 90) u106 106),Z1260,Z1260⟩,⟨Z2276,(R Z6170 u82 82),Z2276,Z2276⟩,⟨(R u127 (R u126 Z3152 126) 127),Z6936,(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4401 u90 90),Z7851,(R u15 Z530 15)⟩,⟨Z1499,(R (R Z5514 u90 90) u106 106),Z1499,Z1499⟩,⟨(R u113 Z2528 113),Z6348,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3335,Z7081,Z3335,Z3335⟩⟩,⟨⟨Z704,Z4702,Z704,Z704⟩,⟨Z1847,Z5712,Z1847,Z1847⟩,⟨(R u49 Z2707 49),(R Z6656 u44 44),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3578,(R Z7218 u82 82),Z3578,Z3578⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35885 ok35885)
