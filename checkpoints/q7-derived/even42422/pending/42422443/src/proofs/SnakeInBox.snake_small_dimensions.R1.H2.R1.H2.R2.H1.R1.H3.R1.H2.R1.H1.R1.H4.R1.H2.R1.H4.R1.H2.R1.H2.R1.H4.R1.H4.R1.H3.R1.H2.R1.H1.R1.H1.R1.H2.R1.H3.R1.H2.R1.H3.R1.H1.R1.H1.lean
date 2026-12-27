import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s30299 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506553) (lf 1062970465587101788) (lf 57349)) (node (lf 1035927981531660455) (lf 120952655151112) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1974479) (lf 1098986069003329604) (lf 1974479) (lf 1974479)) (node (lf 7718199347) (lf 7305757411287486660628) (lf 7718199347) (lf 7718199347))) (node (node (lf 1155085) (lf 116559507521576) (lf 1155085) (lf 1155085)) (node (lf 62126769446929) (lf 801722101760671764) (lf 62126769446929) (lf 62126769446929)) (node (lf 1098999269653364932) (lf 909804095508938760) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1130536563082215610) (lf 7453367401470543560740) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 1946329107) (lf 8265096193911231774748) (lf 1946329107) (lf 1946329107)) (node (lf 66524816023593) (lf 1062972118612672548) (lf 66524816023593) (lf 66524816023593)) (node (lf 123160135155868) (lf 909834881834975240) (lf 123160135155868) (lf 123160135155868)) (node (lf 3326217) (lf 990893079265738800) (lf 3326217) (lf 3326217))) (node (node (lf 6936696433977169445004) (lf 8855419035764380090414) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115557171361) (lf 846774592856358962) (lf 106115557171361) (lf 106115557171361)) (node (lf 66528037642281) (lf 8117414146134136815628) (lf 66528037642281) (lf 66528037642281)) (node (lf 3547567) (lf 846777891995222072) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483101701) (lf 92368640737296) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128485) (lf 1004392886252634124) (lf 57727649128485) (lf 57727649128485)) (node (lf 12470512453668972429395) (lf 1098987168514957382) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 991349) (lf 8707773011286746021908) (lf 991349) (lf 991349))) (node (node (lf 3154255887) (lf 2031736) (lf 3154255887) (lf 3154255887)) (node (lf 1089973376620322962) (lf 909808494965243924) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 9076798001593970114710) (lf 882795691481792520) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 909407) (lf 1062939679261524004) (lf 909407) (lf 909407))) (node (node (lf 12282159251) (lf 7822284270745919422504) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550665754) (lf 1004423674323501094) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17248821409) (lf 666609713886167052) (lf 17248821409) (lf 17248821409)) (node (lf 3490077) (lf 990900775847247920) (lf 3490077) (lf 3490077))) (node (node (lf 1319067) (lf 9150593980134220103758) (lf 1319067) (lf 1319067)) (node (lf 1468229559387742214) (lf 1062947375842844722) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 16040943787) (lf 8707854071681992327180) (lf 16040943787) (lf 16040943787)) (node (lf 3457357) (lf 9003074058645175894072) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2617319431) (lf 100065222246416) (lf 2617319431) (lf 2617319431)) (node (lf 1342104577880973322) (lf 1004410478438940684) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 1089990970954113170) (lf 990907373118521426) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16712130775) (lf 6567806592340562624548) (lf 16712130775) (lf 16712130775))) (node (node (lf 9346855575561) (lf 123158187999296) (lf 9346855575561) (lf 9346855575561)) (node (lf 7852204053) (lf 747687704472633380) (lf 7852204053) (lf 7852204053)) (node (lf 121510733439131) (lf 1062942977795899400) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445859000902036996286) (lf 8707745999584586399782) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698127515) (lf 105565330604086) (lf 14698127515) (lf 14698127515)) (node (lf 1548349) (lf 945860936517435434) (lf 1548349) (lf 1548349)) (node (lf 7315726437) (lf 9002749775282748817420) (lf 7315726437) (lf 7315726437)) (node (lf 3162411) (lf 7231952437086679138354) (lf 3162411) (lf 3162411))) (node (node (lf 4362346525) (lf 76972189384712) (lf 4362346525) (lf 4362346525)) (node (lf 129207314768011) (lf 1062972119954849848) (lf 129207314768011) (lf 129207314768011)) (node (lf 7584211051) (lf 6567806583544469602324) (lf 7584211051) (lf 7584211051)) (node (lf 3391835) (lf 1098981670956892220) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1188972292932182020) (lf 8855401004873196158992) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 131403384971431) (lf 1062954524816015372) (lf 131403384971431) (lf 131403384971431)) (node (lf 5704818709) (lf 1099000919389798492) (lf 5704818709) (lf 5704818709)) (node (lf 141303956283577) (lf 7453286336677250744356) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3422724115) (lf 123159932829786) (lf 3422724115) (lf 3422724115)) (node (lf 135802102669479) (lf 891817740586237988) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241869853) (lf 1062947375842476040) (lf 6241869853) (lf 6241869853)) (node (lf 1157561459784024256) (lf 8707709972986590625834) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 86322065875085) (lf 123159127523406) (lf 86322065875085) (lf 86322065875085)) (node (lf 12886450332) (lf 122608834625584) (lf 12886450332) (lf 12886450332)) (node (lf 1099008066820014244) (lf 990868890009862156) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3424567) (lf 8117459203021131530290) (lf 3424567) (lf 3424567))) (node (node (lf 15302197413) (lf 122607492284424) (lf 15302197413) (lf 15302197413)) (node (lf 1495254456089526340) (lf 891820484734795844) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 1974385) (lf 7453286327881157722132) (lf 1974385) (lf 1974385)) (node (lf 3211625) (lf 909835983359918150) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 155659) (lf 3391869) (lf 155659) (lf 155659)) (node (lf 1384489) (lf 129749620350984) (lf 1384489) (lf 1384489)) (node (lf 16174932113) (lf 945864786217418822) (lf 16174932113) (lf 16174932113)) (node (lf 16443662547) (lf 846758100785922068) (lf 16443662547) (lf 16443662547))) (node (node (lf 9887580933094851559428) (lf 131952670539816) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11216124835161333628944) (lf 860288693830090772) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 1098999269653250196) (lf 747678904554258440) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 7315628093) (lf 9002893903664964468772) (lf 7315628093) (lf 7315628093))) (node (node (lf 117108525670547) (lf 95668786282536) (lf 117108525670547) (lf 117108525670547)) (node (lf 136901614297257) (lf 1004396186532397094) (lf 136901614297257) (lf 136901614297257)) (node (lf 794719) (lf 1098986069003108360) (lf 794719) (lf 794719)) (node (lf 3375377) (lf 882808885621522480) (lf 3375377) (lf 3375377))) (node (node (lf 8117414155484147122316) (lf 8855392024062220468288) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9445602264933595545760) (lf 882803389875388466) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13282196222757368004648) (lf 7453367388276404027404) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3293509) (lf 7748515317645549535288) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630618117) (lf 116557896908816) (lf 4630618117) (lf 4630618117)) (node (lf 31339370061833) (lf 1004396184787566604) (lf 31339370061833) (lf 31339370061833)) (node (lf 12470512453668972421138) (lf 990902975072010314) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 136905641320661) (lf 9002956945263654748180) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5301985295) (lf 117659421818926) (lf 5301985295) (lf 5301985295)) (node (lf 7852204083) (lf 1004418175557320724) (lf 7852204083) (lf 7852204083)) (node (lf 8120967253) (lf 1098968476816801800) (lf 8120967253) (lf 8120967253)) (node (lf 2105583) (lf 882796790993518630) (lf 2105583) (lf 2105583))) (node (node (lf 14429905047) (lf 8265096200508301541416) (lf 14429905047) (lf 14429905047)) (node (lf 138001394393267) (lf 1098983323579875366) (lf 138001394393267) (lf 138001394393267)) (node (lf 876647) (lf 7453151215494289850380) (lf 876647) (lf 876647)) (node (lf 3490079) (lf 990902974870536240) (lf 3490079) (lf 3490079))) (node (node (lf 1826977) (lf 9150566961834990714964) (lf 1826977) (lf 1826977)) (node (lf 13893165191) (lf 1004406083345154104) (lf 13893165191) (lf 13893165191)) (node (lf 9224444023324234301610) (lf 738671705970737172) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3490127) (lf 8707746011679214305340) (lf 3490127) (lf 3490127)))) (node (node (node (lf 11208351879) (lf 116557896908816) (lf 11208351879) (lf 11208351879)) (node (lf 129205167055019) (lf 909832137485139980) (lf 129205167055019) (lf 129205167055019)) (node (lf 7852433491) (lf 122609640210514) (lf 7852433491) (lf 7852433491)) (node (lf 16577781975) (lf 801730896981262372) (lf 16577781975) (lf 16577781975))) (node (node (lf 26939175837705) (lf 117661569302606) (lf 26939175837705) (lf 26939175837705)) (node (lf 7852040213) (lf 105014366699556) (lf 7852040213) (lf 7852040213)) (node (lf 138003407790235) (lf 111055640854536) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056833) (lf 990883184466690086) (lf 1056833) (lf 1056833))) (node (node (lf 14698111115) (lf 105565599039546) (lf 14698111115) (lf 14698111115)) (node (lf 4094124061) (lf 1098983323848310826) (lf 4094124061) (lf 4094124061)) (node (lf 7852630117) (lf 8707610877302113878028) (lf 7852630117) (lf 7852630117)) (node (lf 3326251) (lf 846774593460338738) (lf 3326251) (lf 3326251))) (node (node (lf 6510092321) (lf 122605478772744) (lf 6510092321) (lf 6510092321)) (node (lf 128657491845258) (lf 882808887433527356) (lf 128657491845258) (lf 128657491845258)) (node (lf 7449960527) (lf 801722100888240148) (lf 7449960527) (lf 7449960527)) (node (lf 3408225) (lf 909834883848290372) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2885902347) (lf 1277980) (lf 2885902347) (lf 2885902347)) (node (lf 1071961176664260774) (lf 1098955282677751820) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327672045589) (lf 134153237332072) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905708437688) (lf 8707664933691781955620) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 82814444134824463330082835) (lf 136355548954736) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9076653869361651925142) (lf 909817291058266148) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321693) (lf 909828284765110280) (lf 6510321693) (lf 6510321693)) (node (lf 3219847) (lf 9003074050948594499626) (lf 3219847) (lf 3219847))) (node (node (lf 121506572230797) (lf 119861129461846) (lf 121506572230797) (lf 121506572230797)) (node (lf 516143) (lf 120952655151152) (lf 516143) (lf 516143)) (node (lf 7047274535) (lf 6936777489418304241676) (lf 7047274535) (lf 7047274535)) (node (lf 3326265) (lf 8117477217419641045042) (lf 3326265) (lf 3326265))) (node (node (lf 30239724216359) (lf 122608163454984) (lf 30239724216359) (lf 30239724216359)) (node (lf 12322920488879339946054) (lf 1004413780731969604) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 62129722695729) (lf 8707664924895688933396) (lf 62129722695729) (lf 62129722695729)) (node (lf 3375473) (lf 9003002008747719229510) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1204357) (lf 3506557) (lf 1204357) (lf 1204357)) (node (lf 31339370061863) (lf 134153237331976) (lf 31339370061863) (lf 31339370061863)) (node (lf 131956429406352) (lf 990900776048754758) (lf 131956429406352) (lf 131956429406352)) (node (lf 16846315731) (lf 7748515297854340235284) (lf 16846315731) (lf 16846315731))) (node (node (lf 702640716170477700) (lf 1523770) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3959840787) (lf 1004406080929234964) (lf 3959840787) (lf 3959840787)) (node (lf 103367511432038389123694614) (lf 81370839941128) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 14020102023849020457020) (lf 8117477209723059650596) (lf 14020102023849020457020) (lf 14020102023849020457020))) (node (node (lf 116558702747794) (lf 113260972589096) (lf 116558702747794) (lf 116558702747794)) (node (lf 136352328261814) (lf 860288695038050342) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843423) (lf 1062960569982205960) (lf 1843423) (lf 1843423)) (node (lf 3391763) (lf 1062952873400696880) (lf 3391763) (lf 3391763))) (node (node (lf 270351) (lf 8043735292514105196622) (lf 270351) (lf 270351)) (node (lf 1459221260487139332) (lf 909832140035276850) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 7315742795) (lf 9002893890470824935436) (lf 7315742795) (lf 7315742795)) (node (lf 3260743) (lf 891813888269008952) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10000375941) (lf 131951059927056) (lf 10000375941) (lf 10000375941)) (node (lf 101716168335525) (lf 801717705861644300) (lf 101716168335525) (lf 101716168335525)) (node (lf 133605361361107) (lf 122609103339594) (lf 133605361361107) (lf 133605361361107)) (node (lf 136355885498580) (lf 1062930883168501780) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 13892722831) (lf 131953610063926) (lf 13892722831) (lf 13892722831)) (node (lf 3422855189) (lf 105013293416468) (lf 3422855189) (lf 3422855189)) (node (lf 189124053827670) (lf 990883183660941320) (lf 189124053827670) (lf 189124053827670)) (node (lf 2056431) (lf 7305712385186817523750) (lf 2056431) (lf 2056431))) (node (node (lf 3959660571) (lf 8855446054063609479208) (lf 3959660571) (lf 3959660571)) (node (lf 102816351084699) (lf 1004403883382341674) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892581) (lf 738667307924226060) (lf 1892581) (lf 1892581)) (node (lf 3227941) (lf 1062964968028782640) (lf 3227941) (lf 3227941))) (node (node (lf 1826971) (lf 8855446079352376918102) (lf 1826971) (lf 1826971)) (node (lf 1630405) (lf 1004411580903374904) (lf 1630405) (lf 1630405)) (node (lf 925805) (lf 7231862348601457147924) (lf 925805) (lf 925805)) (node (lf 3277139) (lf 909830485801779260) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13356032135) (lf 136349106503696) (lf 13356032135) (lf 13356032135)) (node (lf 128655344099466) (lf 945832893937762316) (lf 128655344099466) (lf 128655344099466)) (node (lf 51132995624981) (lf 1098993765584724050) (lf 51132995624981) (lf 51132995624981)) (node (lf 2039929) (lf 909817289648767012) (lf 2039929) (lf 2039929))) (node (node (lf 10035244966473436872716) (lf 119860995244116) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 31339772796967) (lf 860288694903832612) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029609626) (lf 134148203610120) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8657969217) (lf 1062942977795948586) (lf 8657969217) (lf 8657969217))) (node (node (lf 18143888187405) (lf 113262583201856) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362575901) (lf 105015708942384) (lf 4362575901) (lf 4362575901)) (node (lf 7852564517) (lf 765688909446594572) (lf 7852564517) (lf 7852564517)) (node (lf 3178801) (lf 7453367409167124955186) (lf 3178801) (lf 3178801))) (node (node (lf 12953329809) (lf 122606686879752) (lf 12953329809) (lf 12953329809)) (node (lf 5033730061) (lf 909830485197799484) (lf 5033730061) (lf 5033730061)) (node (lf 16175194319) (lf 990873288056373268) (lf 16175194319) (lf 16175194319)) (node (lf 3514795) (lf 8707809066472044118084) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11476770955) (lf 119857237147676) (lf 11476770955) (lf 11476770955)) (node (lf 26941189333009) (lf 1004392886789505044) (lf 26941189333009) (lf 26941189333009)) (node (lf 121510330785941) (lf 1099008066416705644) (lf 121510330785941) (lf 121510330785941)) (node (lf 1007707) (lf 8707691955289546227748) (lf 1007707) (lf 1007707))) (node (node (lf 14161191059) (lf 105563585773596) (lf 14161191059) (lf 14161191059)) (node (lf 4362543159) (lf 1004418176631062564) (lf 4362543159) (lf 4362543159)) (node (lf 761885) (lf 1062950674377408520) (lf 761885) (lf 761885)) (node (lf 3326211) (lf 945853783786012720) (lf 3326211) (lf 3326211))) (node (node (lf 121506840682645) (lf 131956428636256) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564847) (lf 129755190755376) (lf 1564847) (lf 1564847)) (node (lf 16040911015) (lf 7231952416195958210572) (lf 16040911015) (lf 16040911015)) (node (lf 3522875) (lf 8117513246216660074546) (lf 3522875) (lf 3522875))) (node (node (lf 100617059377319) (lf 108858027065352) (lf 100617059377319) (lf 100617059377319)) (node (lf 16040714443) (lf 1004423676336767044) (lf 16040714443) (lf 16040714443)) (node (lf 16175194349) (lf 7305739396888977145876) (lf 16175194349) (lf 16175194349)) (node (lf 3482023) (lf 990902975675990090) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 80273610948740) (lf 3408255) (lf 80273610948740) (lf 80273610948740)) (node (lf 57728185999399) (lf 666609717040283660) (lf 57728185999399) (lf 57728185999399)) (node (lf 50033483997203) (lf 122608834904134) (lf 50033483997203) (lf 50033483997203)) (node (lf 2007157) (lf 9002893894868871446548) (lf 2007157) (lf 2007157))) (node (node (lf 85771571798148) (lf 1753174) (lf 85771571798148) (lf 85771571798148)) (node (lf 102266796662930) (lf 891817739512496148) (lf 102266796662930) (lf 102266796662930)) (node (lf 1108007568553951430) (lf 90163174998024) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1007735) (lf 945846088681275428) (lf 1007735) (lf 1007735))) (node (node (lf 1237015) (lf 131952670539816) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 1004410480183771174) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 129749620686856) (lf 1843297) (lf 1843297)) (node (lf 3293461) (lf 107759119401008) (lf 3293461) (lf 3293461))) (node (node (lf 778267) (lf 8265105228598277226574) (lf 778267) (lf 778267)) (node (lf 1630279) (lf 1004423675128807474) (lf 1630279) (lf 1630279)) (node (lf 16846266603) (lf 8707773006888699510796) (lf 16846266603) (lf 16846266603)) (node (lf 3260747) (lf 990893080071340088) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13221666949) (lf 7822176171160722800656) (lf 13221666949) (lf 13221666949)) (node (lf 12349415590) (lf 846753702135431180) (lf 12349415590) (lf 12349415590)) (node (lf 1089990970954121427) (lf 1098989372571549770) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 8121147447) (lf 7231871364596804927524) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892706439) (lf 136351925076026) (lf 13892706439) (lf 13892706439)) (node (lf 4094107669) (lf 1062972117538930708) (lf 4094107669) (lf 4094107669)) (node (lf 67626206978075) (lf 828755793682972680) (lf 67626206978075) (lf 67626206978075)) (node (lf 2023647) (lf 7453331373773036159014) (lf 2023647) (lf 2023647))) (node (node (lf 6107389979) (lf 116559910174766) (lf 6107389979) (lf 6107389979)) (node (lf 9224227824150620029098) (lf 882798991828877354) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990887) (lf 7453223273088327909388) (lf 1990887) (lf 1990887)) (node (lf 3211559) (lf 1098999263142838320) (lf 3211559) (lf 3211559))) (node (node (lf 1564815) (lf 14965792776) (lf 1564815) (lf 1564815)) (node (lf 5302214667) (lf 1004418177973239864) (lf 5302214667) (lf 5302214667)) (node (lf 16108069098) (lf 9002749779680795328532) (lf 16108069098) (lf 16108069098)) (node (lf 3178841) (lf 990895279094595644) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1188959098322862084) (lf 8265069165716397735952) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 25841409253391) (lf 105012756545548) (lf 25841409253391) (lf 25841409253391)) (node (lf 6241820741) (lf 122610311299164) (lf 6241820741) (lf 6241820741)) (node (lf 8658034793) (lf 1098968476816900132) (lf 8658034793) (lf 8658034793))) (node (node (lf 87970662170764) (lf 119861129461846) (lf 87970662170764) (lf 87970662170764)) (node (lf 101717107957927) (lf 1004406082002976804) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321755) (lf 909824986230177800) (lf 6510321755) (lf 6510321755)) (node (lf 17249018049) (lf 7231952432688632627242) (lf 17249018049) (lf 17249018049))) (node (node (lf 51131384569869) (lf 123158187999296) (lf 51131384569869) (lf 51131384569869)) (node (lf 12886450362) (lf 107758515421232) (lf 12886450362) (lf 12886450362)) (node (lf 15906676901) (lf 882782497342357516) (lf 15906676901) (lf 15906676901)) (node (lf 3375413) (lf 8707746006181656166450) (lf 3375413) (lf 3375413))) (node (node (lf 1351717) (lf 6375735304) (lf 1351717) (lf 1351717)) (node (lf 7315628101) (lf 1004423675799896124) (lf 7315628101) (lf 7315628101)) (node (lf 16040911055) (lf 6789203541226405904404) (lf 16040911055) (lf 16040911055)) (node (lf 3260771) (lf 9003002007648207601732) (lf 3260771) (lf 3260771)))) (node (node (node (lf 11476885643) (lf 1376296) (lf 11476885643) (lf 11476885643)) (node (lf 62125695688721) (lf 860280997248581652) (lf 62125695688721) (lf 62125695688721)) (node (lf 134705007206597) (lf 76969035268104) (lf 134705007206597) (lf 134705007206597)) (node (lf 16846315707) (lf 8117414159328276348964) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161240211) (lf 7084387479601361141788) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136297) (lf 105014367158308) (lf 66524279136297) (lf 66524279136297)) (node (lf 123709890928797) (lf 990895278289027080) (lf 123709890928797) (lf 123709890928797)) (node (lf 3211529) (lf 882806686598234160) (lf 3211529) (lf 3211529))) (node (node (lf 103914386137229) (lf 8265069182209072152622) (lf 103914386137229) (lf 103914386137229)) (node (lf 96718788228421268288241712) (lf 134155384815664) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1108016365720617126) (lf 8707691942095406694412) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3440961) (lf 9003001997752602951730) (lf 3440961) (lf 3440961))) (node (node (lf 127005875314855) (lf 115461539381256) (lf 127005875314855) (lf 127005875314855)) (node (lf 16040714383) (lf 1062957277017636932) (lf 16040714383) (lf 16040714383)) (node (lf 7852679251) (lf 828743702276407316) (lf 7852679251) (lf 7852679251)) (node (lf 3252619) (lf 9003074068540780544074) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 1098999263142936668) (lf 155653)) (node (lf 1035923583082487942) (lf 122610311200776) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1695889) (lf 1099000917779185732) (lf 1695889) (lf 1695889)) (node (lf 111830139851395719213236274) (lf 7453331363877431509012) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1140957195) (lf 117659019165736) (lf 1140957195) (lf 1140957195)) (node (lf 11215908654132681310224) (lf 860285395295158292) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 990909030104334484) (lf 76972793364488) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7852630109) (lf 8117450188125295378468) (lf 7852630109) (lf 7852630109))) (node (node (lf 1946329093) (lf 8043744272225569259548) (lf 1946329093) (lf 1946329093)) (node (lf 11511308769138242404392) (lf 1098983323445657636) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 121510666338460) (lf 990899676335603720) (lf 121510666338460) (lf 121510666338460)) (node (lf 3178765) (lf 101162049536048) (lf 3178765) (lf 3178765))) (node (node (lf 8117288054694580748428) (lf 7822257256844736544822) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 141300197728441) (lf 1004406082942500914) (lf 141300197728441) (lf 141300197728441)) (node (lf 13282196226605860044900) (lf 846753702739410956) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3178821) (lf 8707709980683172020280) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630585349) (lf 1179664) (lf 4630585349) (lf 4630585349)) (node (lf 31338833158153) (lf 1004393985764278284) (lf 31338833158153) (lf 31338833158153)) (node (lf 12470404365078758055954) (lf 1099000917913403462) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 8121131093) (lf 9002920916466635718676) (lf 8121131093) (lf 8121131093))) (node (node (lf 5301739535) (lf 105564793733166) (lf 5301739535) (lf 5301739535)) (node (lf 4094107699) (lf 1004413777510744084) (lf 4094107699) (lf 4094107699)) (node (lf 6510272597) (lf 990882084149297160) (lf 6510272597) (lf 6510272597)) (node (lf 115457138689183988937637950) (lf 1098968476817358884) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14429642899) (lf 8265006128515753967656) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550600218) (lf 91266445205542) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1153045214564941984) (lf 6789068428839538032652) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3522845) (lf 108858631045168) (lf 3522845) (lf 3522845))) (node (node (lf 1319063) (lf 8265105231896812109908) (lf 1319063) (lf 1319063)) (node (lf 12027736550504854511622) (lf 1062972119552196658) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16846250187) (lf 9003001976861882023948) (lf 16846250187) (lf 16846250187)) (node (lf 3359055) (lf 7453367414664683094076) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4764803079) (lf 102264245534736) (lf 4764803079) (lf 4764803079)) (node (lf 1342130966160039946) (lf 891817738975625228) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 1744981) (lf 1004423677276291154) (lf 1744981) (lf 1744981)) (node (lf 16712130743) (lf 8117333094534983532580) (lf 16712130743) (lf 16712130743))) (node (node (lf 26939175854093) (lf 131954281152576) (lf 26939175854093) (lf 26939175854093)) (node (lf 4093943829) (lf 1004393987374891044) (lf 4093943829) (lf 4093943829)) (node (lf 138003542139083) (lf 101158828245000) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056889) (lf 9002893904764476096550) (lf 1056889) (lf 1056889))) (node (node (lf 12550627475) (lf 116560447045686) (lf 12550627475) (lf 12550627475)) (node (lf 4362575931) (lf 1004423674591936554) (lf 4362575931) (lf 4362575931)) (node (lf 7852597349) (lf 747674507178983436) (lf 7852597349) (lf 7852597349)) (node (lf 3195179) (lf 7305739413381651562546) (lf 3195179) (lf 3195179))) (node (node (lf 6509830173) (lf 122604941836296) (lf 6509830173) (lf 6509830173)) (node (lf 128657491869899) (lf 1098983324787834936) (lf 128657491869899) (lf 128657491869899)) (node (lf 7584211047) (lf 6789167512429386874900) (lf 7584211047) (lf 7584211047)) (node (lf 3490139) (lf 9003074060844199149628) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1138699) (lf 8265123208911926280208) (lf 1138699) (lf 1138699)) (node (lf 131403384971407) (lf 1062926485121916940) (lf 131403384971407) (lf 131403384971407)) (node (lf 7852433429) (lf 129755190755432) (lf 7852433429) (lf 7852433429)) (node (lf 140754200477940) (lf 7748434241857140441124) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 5570207763) (lf 136354072559706) (lf 5570207763) (lf 5570207763)) (node (lf 100617327796375) (lf 891802892548751396) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241869853) (lf 1098976173398310920) (lf 6241869853) (lf 6241869853)) (node (lf 3162371) (lf 882798992432857130) (lf 3162371) (lf 3162371))) (node (node (lf 103914386186389) (lf 123159530176596) (lf 103914386186389) (lf 103914386186389)) (node (lf 532543) (lf 122609103093808) (lf 532543) (lf 532543)) (node (lf 1892455) (lf 76972793659404) (lf 1892455) (lf 1892455)) (node (lf 3473719) (lf 891810589734125618) (lf 3473719) (lf 3473719))) (node (node (lf 125355601207428) (lf 105015708942344) (lf 125355601207428) (lf 125355601207428)) (node (lf 1495254456089526284) (lf 1004411581708681284) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 62129856946281) (lf 7748434233061047418900) (lf 62129856946281) (lf 62129856946281)) (node (lf 3309929) (lf 945864780378947654) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1161938600137375748) (lf 3416479) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 26940786663461) (lf 129755190755336) (lf 26940786663461) (lf 26940786663461)) (node (lf 1974497) (lf 945864779774967878) (lf 1974497) (lf 1974497)) (node (lf 16443662515) (lf 8707709960891962720276) (lf 16443662515) (lf 16443662515))) (node (node (lf 86321394720907) (lf 136350717116456) (lf 86321394720907) (lf 86321394720907)) (node (lf 1466419) (lf 828743701672427540) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 801722100888010760) (lf 1761367) (lf 1761367)) (node (lf 14020102023849557459036) (lf 8117459195324550135844) (lf 14020102023849557459036) (lf 14020102023849557459036))) (node (node (lf 117108525670533) (lf 100066832859176) (lf 117108525670533) (lf 117108525670533)) (node (lf 136902151184553) (lf 122606686961702) (lf 136902151184553) (lf 136902151184553)) (node (lf 778331) (lf 108858631045128) (lf 778331) (lf 778331)) (node (lf 3457297) (lf 909830483788398640) (lf 3457297) (lf 3457297))) (node (node (lf 8117414157133615890572) (lf 8265105220901695832128) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1153027620231151776) (lf 1004410480989077554) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 13282196226605860044840) (lf 8117450174931155845132) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3342661) (lf 8117450199120411656248) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483200005) (lf 117657408552976) (lf 2483200005) (lf 2483200005)) (node (lf 57728186064937) (lf 105012756086796) (lf 57728186064937) (lf 57728186064937)) (node (lf 120410953392339) (lf 1004423676739420234) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641205973) (lf 990873288862040084) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 9731956875) (lf 123156980039726) (lf 9731956875) (lf 9731956875)) (node (lf 4094058533) (lf 990896931314827284) (lf 4094058533) (lf 4094058533)) (node (lf 1549304248956272724) (lf 91262686642184) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 2105567) (lf 91266444820518) (lf 2105567) (lf 2105567))) (node (node (lf 963870385950048390) (lf 8855392010868080934952) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 103916399583387) (lf 1099000915765919782) (lf 103916399583387) (lf 103916399583387)) (node (lf 942183) (lf 666609717644263436) (lf 942183) (lf 942183)) (node (lf 3522847) (lf 111057654333488) (lf 3522847) (lf 3522847))) (node (node (lf 1269911) (lf 8855446078252865290324) (lf 1269911) (lf 1269911)) (node (lf 15503909063) (lf 882806688410271800) (lf 15503909063) (lf 15503909063)) (node (lf 1941613) (lf 6567779561946705330196) (lf 1941613) (lf 1941613)) (node (lf 3539279) (lf 9002893916859104002108) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13355835527) (lf 119856431841296) (lf 13355835527) (lf 13355835527)) (node (lf 102266259726474) (lf 909804096918732812) (lf 102266259726474) (lf 102266259726474)) (node (lf 5704933397) (lf 1062964968028889170) (lf 5704933397) (lf 5704933397)) (node (lf 16577781943) (lf 828752495148138532) (lf 16577781943) (lf 16577781943))) (node (node (lf 26940249612301) (lf 123159127523406) (lf 26940249612301) (lf 26940249612301)) (node (lf 11363716799950966112292) (lf 860285396368900132) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 9224371956933029675210) (lf 120952453464072) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658034801) (lf 8707854085975643488294) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698373275) (lf 116560715481146) (lf 14698373275) (lf 14698373275)) (node (lf 499771) (lf 1099000916034355242) (lf 499771) (lf 499771)) (node (lf 7315693637) (lf 9002758782482003574796) (lf 7315693637) (lf 7315693637)) (node (lf 3359023) (lf 8707709977384637136946) (lf 3359023) (lf 3359023))) (node (node (lf 10805813393) (lf 105014366601224) (lf 10805813393) (lf 10805813393)) (node (lf 1053962173398212746) (lf 1004410481660166204) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 7449731119) (lf 828743699055116308) (lf 7449731119) (lf 7449731119)) (node (lf 3440993) (lf 8707773037675025088580) (lf 3440993) (lf 3440993)))) (node (node (node (lf 5033517067) (lf 102265050841116) (lf 5033517067) (lf 5033517067)) (node (lf 1071961176664260750) (lf 1099000914021089292) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135043605) (lf 134148204068959) (lf 64327135043605) (lf 64327135043605)) (node (lf 140754200477880) (lf 9002812838871671652388) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10134659219) (lf 92369446043676) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 1004413778584485924) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321693) (lf 945857082320945160) (lf 6510321693) (lf 6510321693)) (node (lf 3285391) (lf 846774590507466800) (lf 3285391) (lf 3285391))) (node (node (lf 121508719730843) (lf 131955757547606) (lf 121508719730843) (lf 121508719730843)) (node (lf 1581247) (lf 122610311200816) (lf 1581247) (lf 1581247)) (node (lf 7986798631) (lf 7231925394598193938444) (lf 7986798631) (lf 7986798631)) (node (lf 3359035) (lf 909824988243640370) (lf 3359035) (lf 3359035))) (node (node (lf 10846928735012546469894) (lf 107758515421192) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 12322920488879339945998) (lf 945863680263340100) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 70926084153393) (lf 9002812830075578630164) (lf 70926084153393) (lf 70926084153393)) (node (lf 3408241) (lf 1062958370959196230) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1138823) (lf 3539325) (lf 1138823) (lf 1138823)) (node (lf 26940786663433) (lf 134148203995144) (lf 26940786663433) (lf 26940786663433)) (node (lf 1728595) (lf 1004423676470984774) (lf 1728595) (lf 1728595)) (node (lf 16846315699) (lf 8117450179329202356244) (lf 16846315699) (lf 16846315699))) (node (node (lf 79174300680324) (lf 1572928) (lf 79174300680324) (lf 79174300680324)) (node (lf 7718002739) (lf 882810540257738772) (lf 7718002739) (lf 7718002739)) (node (lf 135804116164807) (lf 1062930883167813640) (lf 135804116164807) (lf 135804116164807)) (node (lf 14020102020550485573692) (lf 909817291662245924) (lf 14020102020550485573692) (lf 14020102020550485573692))) (node (node (lf 116558232961156) (lf 116559507521576) (lf 116558232961156) (lf 116558232961156)) (node (lf 136351858475176) (lf 1004403883113906214) (lf 136351858475176) (lf 136351858475176)) (node (lf 1827035) (lf 120953259130888) (lf 1827035) (lf 1827035)) (node (lf 3178773) (lf 1098981670956531760) (lf 3178773) (lf 3178773))) (node (node (lf 778273) (lf 8265096221399022469198) (lf 778273) (lf 778273)) (node (lf 15369674949) (lf 909824987639660594) (lf 15369674949) (lf 15369674949)) (node (lf 7315742763) (lf 891789699013197836) (lf 7315742763) (lf 7315742763)) (node (lf 3293511) (lf 8117477220718175928376) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074117765) (lf 136349106503696) (lf 11074117765) (lf 11074117765)) (node (lf 101166412513444) (lf 1004400582834143244) (lf 101166412513444) (lf 101166412513444)) (node (lf 120410819158163) (lf 1062960575552520266) (lf 120410819158163) (lf 120410819158163)) (node (lf 1117027414004498644) (lf 1098959680724336660) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 11745222795) (lf 136351656640566) (lf 11745222795) (lf 11745222795)) (node (lf 7852154917) (lf 81370840555540) (lf 7852154917) (lf 7852154917)) (node (lf 189124053827668) (lf 91266444738568) (lf 189124053827668) (lf 189124053827668)) (node (lf 2056415) (lf 8707664934791293583398) (lf 2056415) (lf 2056415))) (node (node (lf 6107144219) (lf 100067235512366) (lf 6107144219) (lf 6107144219)) (node (lf 138001260109995) (lf 860290894329774122) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925349) (lf 6936714439023520940044) (lf 1925349) (lf 1925349)) (node (lf 3309861) (lf 1098993765584617520) (lf 3309861) (lf 3309861))) (node (node (lf 1237135) (lf 9150593984532266614870) (lf 1237135) (lf 1237135)) (node (lf 1622212) (lf 909832140437930040) (lf 1622212) (lf 1622212)) (node (lf 131957302051044) (lf 7305649324896429572116) (lf 131957302051044) (lf 131957302051044)) (node (lf 3293523) (lf 8707773033276978577468) (lf 3293523) (lf 3293523)))) (node (node (node (lf 891803995751956615) (lf 7895990169053459496976) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 1053944579064422538) (lf 1004418175020449804) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 64327135158341) (lf 1099000918718709842) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121131113) (lf 990882084149395492) (lf 8121131113) (lf 8121131113))) (node (node (lf 10035244966473436856328) (lf 123159530176596) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 93696104730989123407855654) (lf 828752497765449764) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956382669815962) (lf 846774590507466760) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8657838145) (lf 7231925411090868355114) (lf 8657838145) (lf 8657838145))) (node (node (lf 33537050976269) (lf 116561118134336) (lf 33537050976269) (lf 33537050976269)) (node (lf 499741) (lf 105015977410608) (lf 499741) (lf 499741)) (node (lf 6778560549) (lf 8707628891700623392780) (lf 6778560549) (lf 6778560549)) (node (lf 3211569) (lf 7748515314347014651954) (lf 3211569) (lf 3211569))) (node (node (lf 15100813457) (lf 105014769303560) (lf 15100813457) (lf 15100813457)) (node (lf 7315628107) (lf 1004413780195098684) (lf 7315628107) (lf 7315628107)) (node (lf 16175194287) (lf 81370840170516) (lf 16175194287) (lf 16175194287)) (node (lf 3539297) (lf 9002956971651933814852) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13624254603) (lf 123155772080156) (lf 13624254603) (lf 13624254603)) (node (lf 62125695688745) (lf 860278798225293332) (lf 62125695688745) (lf 62125695688745)) (node (lf 134704470319301) (lf 666609712007053320) (lf 134704470319301) (lf 134704470319301)) (node (lf 1007675) (lf 9002839860469435924516) (lf 1007675) (lf 1007675))) (node (node (lf 12013723795) (lf 116558702215196) (lf 12013723795) (lf 12013723795)) (node (lf 8120639543) (lf 990896932388569124) (lf 8120639543) (lf 8120639543)) (node (lf 123709890978005) (lf 1098979471933243400) (lf 123709890978005) (lf 123709890978005)) (node (lf 3350935) (lf 990889780730806320) (lf 3350935) (lf 3350935))) (node (node (lf 103914654638221) (lf 136354475212896) (lf 103914654638221) (lf 103914654638221)) (node (lf 1581121) (lf 129757338239024) (lf 1581121) (lf 1581121)) (node (lf 16577781959) (lf 7453313345080875483148) (lf 16577781959) (lf 16577781959)) (node (lf 3350935) (lf 945853785262669874) (lf 3350935) (lf 3350935))) (node (node (lf 96218610196615) (lf 122608834625544) (lf 96218610196615) (lf 96218610196615)) (node (lf 13893197967) (lf 107759119401023) (lf 13893197967) (lf 13893197967)) (node (lf 17248952557) (lf 7453313349478921994260) (lf 17248952557) (lf 17248952557)) (node (lf 3506545) (lf 8707854105766852788298) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1089541) (lf 3473791) (lf 1089541) (lf 1089541)) (node (lf 57727112241161) (lf 1004384090159480844) (lf 57727112241161) (lf 57727112241161)) (node (lf 63227623530515) (lf 1062958370959122502) (lf 63227623530515) (lf 63227623530515)) (node (lf 958579) (lf 891794097059708948) (lf 958579) (lf 958579))) (node (node (lf 1171471) (lf 1785946) (lf 1171471) (lf 1171471)) (node (lf 133053390700723) (lf 891794096455729172) (lf 133053390700723) (lf 133053390700723)) (node (lf 999917328870719638) (lf 801730896981164040) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1007727) (lf 990882084955062308) (lf 1007727) (lf 1007727))) (node (node (lf 3691175955) (lf 136350717116456) (lf 3691175955) (lf 3691175955)) (node (lf 33539064487979) (lf 1004411579695415334) (lf 33539064487979) (lf 33539064487979)) (node (lf 12987084341976450695200) (lf 134148204068872) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3326229) (lf 1062957271447273520) (lf 3326229) (lf 3326229))) (node (node (lf 188431) (lf 9150548944137946316878) (lf 188431) (lf 188431)) (node (lf 1468229559387799623) (lf 105015306682418) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 15906726091) (lf 9002920912068589207564) (lf 15906726091) (lf 15906726091)) (node (lf 3293515) (lf 8707854095871248138296) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13221798021) (lf 8855193839290336739344) (lf 13221798021) (lf 13221798021)) (node (lf 12349415588) (lf 1004406080392364044) (lf 12349415588) (lf 12349415588)) (node (lf 981902380739747986) (lf 1098989367538212938) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 7986667575) (lf 7453232293481722200100) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892968591) (lf 113262583201856) (lf 13892968591) (lf 13892968591)) (node (lf 7852236857) (lf 1098983322371915796) (lf 7852236857) (lf 7852236857)) (node (lf 104576584825608357357895706) (lf 846770192460890120) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2023615) (lf 8117414160427787976742) (lf 2023615) (lf 2023615))) (node (node (lf 10537361555) (lf 123156980039726) (lf 10537361555) (lf 10537361555)) (node (lf 9224227824150620029082) (lf 891817740988891178) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990891) (lf 8117306059743079727116) (lf 1990891) (lf 1990891)) (node (lf 3227943) (lf 129749620686896) (lf 3227943) (lf 3227943))) (node (node (lf 1826959) (lf 122606687084582) (lf 1826959) (lf 1826959)) (node (lf 58829979639883) (lf 990896933730746424) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906717924) (lf 6936723450620822208532) (lf 15906717924) (lf 15906717924)) (node (lf 3211609) (lf 8707854098070271393852) (lf 3211609) (lf 3211609)))) (node (node (node (lf 9740061023700435124228) (lf 7896161305839299887120) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 61026049810471) (lf 76972794044428) (lf 61026049810471) (lf 61026049810471)) (node (lf 7852499029) (lf 1062970465587028060) (lf 7852499029) (lf 7852499029)) (node (lf 8121032761) (lf 6936777502612443775012) (lf 8121032761) (lf 8121032761))) (node (node (lf 1204243) (lf 123159664394326) (lf 1204243) (lf 1204243)) (node (lf 101717107957911) (lf 882810541331480612) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555816989) (lf 945853783786012680) (lf 53332555816989) (lf 53332555816989)) (node (lf 17248952545) (lf 8707691958588081111082) (lf 17248952545) (lf 17248952545))) (node (node (lf 85837127663781805736280084) (lf 131954281152576) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 105565801365660) (lf 122608700391472) (lf 105565801365660) (lf 105565801365660)) (node (lf 16443547845) (lf 891789696731316236) (lf 16443547845) (lf 16443547845)) (node (lf 3424565) (lf 9002893911361545863218) (lf 3424565) (lf 3424565))) (node (node (lf 1315106069458231300) (lf 14965669896) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 6241689613) (lf 105015977771068) (lf 6241689613) (lf 6241689613)) (node (lf 16040911023) (lf 6936777493816350752788) (lf 16040911023) (lf 16040911023)) (node (lf 3309923) (lf 1062957271447568452) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13624369291) (lf 100066832859176) (lf 13624369291) (lf 13624369291)) (node (lf 35737416572945) (lf 1004396185324437524) (lf 35737416572945) (lf 35737416572945)) (node (lf 121510330671253) (lf 828739301008310280) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846250203) (lf 846766896878944292) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161436819) (lf 7896134290838605381660) (lf 14161436819) (lf 14161436819)) (node (lf 4362543145) (lf 90166933577764) (lf 4362543145) (lf 4362543145)) (node (lf 123160135155924) (lf 103361072824328) (lf 123160135155924) (lf 123160135155924)) (node (lf 3227913) (lf 891813885987192880) (lf 3227913) (lf 3227913))) (node (node (lf 121506572181645) (lf 9150512897748741242926) (lf 121506572181645) (lf 121506572181645)) (node (lf 96718788228421268288241696) (lf 860288695843356722) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 66528037642343) (lf 7231970430594467725324) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473729) (lf 1062947375842918450) (lf 3473729) (lf 3473729))) (node (node (lf 100617059360903) (lf 115455096930312) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405532717255) (lf 1062957271447494724) (lf 131405532717255) (lf 131405532717255)) (node (lf 7852679219) (lf 8707691946493453205524) (lf 7852679219) (lf 7852679219)) (node (lf 3375481) (lf 990907373722501202) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 90119) (lf 3219847) (lf 9003074078436385194076) (lf 90119)) (node (lf 1035927981128999046) (lf 12818645000) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 16175079631) (lf 909835982755938374) (lf 16175079631) (lf 16175079631)) (node (lf 16577896691) (lf 7748479269057321205780) (lf 16577896691) (lf 16577896691))) (node (node (lf 1946263563) (lf 119858042454056) (lf 1946263563) (lf 1946263563)) (node (lf 11216124835161333678120) (lf 801722103908155412) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1098999269653364884) (lf 1062926485121237000) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7852630077) (lf 882795693897973796) (lf 7852630077) (lf 7852630077))) (node (node (lf 5704491029) (lf 8265105201110486532124) (lf 5704491029) (lf 5704491029)) (node (lf 106115288719529) (lf 1098968476817285156) (lf 106115288719529) (lf 106115288719529)) (node (lf 123160135106716) (lf 107759119400968) (lf 123160135106716) (lf 123160135106716)) (node (lf 3244301) (lf 1062950674377408560) (lf 3244301) (lf 3244301))) (node (node (lf 8117414157133615939732) (lf 8265069188806141919290) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 869299194305118368) (lf 882803388063408178) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 108807751488355205487820840) (lf 8707709956493916209164) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3195205) (lf 9002857885863061717048) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1409392645) (lf 105562780467216) (lf 1409392645) (lf 1409392645)) (node (lf 57728185999397) (lf 860280996711710732) (lf 57728185999397) (lf 57728185999397)) (node (lf 12470512451469814947858) (lf 945866985240674378) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 7852564565) (lf 8117513229723985657876) (lf 7852564565) (lf 7852564565))) (node (node (lf 5301723147) (lf 113261375242286) (lf 5301723147) (lf 5301723147)) (node (lf 3825623077) (lf 945860935041040404) (lf 3825623077) (lf 3825623077)) (node (lf 8120885333) (lf 90166933094408) (lf 8120885333) (lf 8120885333)) (node (lf 2105595) (lf 9003074047650059616292) (lf 2105595) (lf 2105595))) (node (node (lf 12282159239) (lf 7822347321140702724136) (lf 12282159239) (lf 12282159239)) (node (lf 103916399648939) (lf 122606687420454) (lf 103916399648939) (lf 103916399648939)) (node (lf 843877) (lf 6936642381429482881036) (lf 843877) (lf 843877)) (node (lf 3359007) (lf 1062958370958917680) (lf 3359007) (lf 3359007))) (node (node (lf 1319055) (lf 9150548947436481200212) (lf 1319055) (lf 1319055)) (node (lf 14430101703) (lf 1098983324385181746) (lf 14430101703) (lf 14430101703)) (node (lf 16846250155) (lf 1062926485121990668) (lf 16846250155) (lf 16846250155)) (node (lf 3408207) (lf 8117450201319434911804) (lf 3408207) (lf 3408207)))) (node (node (node (lf 4765048839) (lf 105562780467216) (lf 4765048839) (lf 4765048839)) (node (lf 1342130966965346314) (lf 891789698409218060) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 6241820755) (lf 115461539561554) (lf 6241820755) (lf 6241820755)) (node (lf 16577880279) (lf 765702103586127908) (lf 16577880279) (lf 16577880279))) (node (node (lf 26939175854089) (lf 136352327729216) (lf 26939175854089) (lf 26939175854089)) (node (lf 7852236837) (lf 860280998322323492) (lf 7852236837) (lf 7852236837)) (node (lf 121510733373595) (lf 103358119936008) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056881) (lf 891803992664358950) (lf 1056881) (lf 1056881))) (node (node (lf 14698111123) (lf 123157516910646) (lf 14698111123) (lf 14698111123)) (node (lf 35738222026781) (lf 105014769811498) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047258181) (lf 6936723446222775697420) (lf 7047258181) (lf 7047258181)) (node (lf 3244331) (lf 7453331380370105925682) (lf 3244331) (lf 3244331))) (node (node (lf 4362346513) (lf 105013292728328) (lf 4362346513) (lf 4362346513)) (node (lf 119860593516682) (lf 1099000916973879352) (lf 119860593516682) (lf 119860593516682)) (node (lf 7584211023) (lf 6936741465019331723284) (lf 7584211023) (lf 7584211023)) (node (lf 3318163) (lf 8707755023276515573828) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2885787659) (lf 8855419019271705673744) (lf 2885787659) (lf 2885787659)) (node (lf 131403384938639) (lf 1062972117002059788) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327672045637) (lf 129749620686943) (lf 64327672045637) (lf 64327672045637)) (node (lf 1153058410315284664) (lf 8117369123332002562084) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5570224147) (lf 131956428636256) (lf 5570224147) (lf 5570224147)) (node (lf 135801968418983) (lf 1004411579561197604) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510321749) (lf 882806686598234120) (lf 6510321749) (lf 6510321749)) (node (lf 3187075) (lf 8707746001783609655338) (lf 3187075) (lf 3187075))) (node (node (lf 121506572230805) (lf 131955623329876) (lf 121506572230805) (lf 121506572230805)) (node (lf 516155) (lf 115461539381296) (lf 516155) (lf 516155)) (node (lf 7449944167) (lf 1062926485121531916) (lf 7449944167) (lf 7449944167)) (node (lf 3506487) (lf 9002902918560800620594) (lf 3506487) (lf 3506487))) (node (node (lf 15302172804) (lf 122607894986760) (lf 15302172804) (lf 15302172804)) (node (lf 1495254456089477132) (lf 909834889686761540) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 62129856913457) (lf 8117369114535909539860) (lf 62129856913457) (lf 62129856913457)) (node (lf 3342697) (lf 990900776652734534) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1106053) (lf 3441021) (lf 1106053) (lf 1106053)) (node (lf 22542605918217) (lf 129749620613128) (lf 22542605918217) (lf 22542605918217)) (node (lf 1843345) (lf 1004418178912763974) (lf 1843345) (lf 1843345)) (node (lf 16577880275) (lf 9002857866071852417044) (lf 16577880275) (lf 16577880275))) (node (node (lf 86321394720901) (lf 1425454) (lf 86321394720901) (lf 86321394720901)) (node (lf 3959873587) (lf 1004403881905946644) (lf 3959873587) (lf 3959873587)) (node (lf 5839151175) (lf 828743699054886920) (lf 5839151175) (lf 5839151175)) (node (lf 14020102023849557459004) (lf 891802893152731172) (lf 14020102023849557459004) (lf 14020102023849557459004))) (node (node (lf 85771907383428) (lf 102265856147496) (lf 85771907383428) (lf 85771907383428)) (node (lf 105565532897448) (lf 860285396503117862) (lf 105565532897448) (lf 105565532897448)) (node (lf 778327) (lf 990902974870536200) (lf 778327) (lf 778327)) (node (lf 3490065) (lf 990895278289027120) (lf 3490065) (lf 3490065))) (node (node (lf 270363) (lf 8855401031261475225664) (lf 270363) (lf 270363)) (node (lf 1153027620231119008) (lf 891817741525762098) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13282196226605860028456) (lf 882782499758440460) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3162439) (lf 882806689014251576) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630683653) (lf 119856431841296) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128457) (lf 122604942131212) (lf 57727649128457) (lf 57727649128457)) (node (lf 133605092925651) (lf 111063493050442) (lf 133605092925651) (lf 133605092925651)) (node (lf 1117027414004498644) (lf 8707854076080038838292) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 9731956871) (lf 136351119769646) (lf 9731956871) (lf 9731956871)) (node (lf 4094058517) (lf 990873288258060308) (lf 4094058517) (lf 4094058517)) (node (lf 189122443133012) (lf 846767993437601800) (lf 189122443133012) (lf 189122443133012)) (node (lf 2105535) (lf 1062940778772693030) (lf 2105535) (lf 2105535))) (node (node (lf 1269787) (lf 8043744278822639026216) (lf 1269787) (lf 1269787)) (node (lf 138001394393259) (lf 860285396771553322) (lf 138001394393259) (lf 138001394393259)) (node (lf 942187) (lf 8707529812508821061644) (lf 942187) (lf 942187)) (node (lf 3178789) (lf 1062960569982206000) (lf 3178789) (lf 3178789))) (node (node (lf 1269903) (lf 8265123247394833252438) (lf 1269903) (lf 1269903)) (node (lf 14430036103) (lf 1004410481391730744) (lf 14430036103) (lf 14430036103)) (node (lf 7584194667) (lf 6789140490831622602772) (lf 7584194667) (lf 7584194667)) (node (lf 3162451) (lf 891816087292264508) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11208417415) (lf 123154966773776) (lf 11208417415) (lf 11208417415)) (node (lf 128655344124075) (lf 1004413776973873164) (lf 128655344124075) (lf 128655344124075)) (node (lf 51132995625029) (lf 1062972121699680338) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577650871) (lf 846766893926055972) (lf 16577650871) (lf 16577650871))) (node (node (lf 26940249612297) (lf 136353267253326) (lf 26940249612297) (lf 26940249612297)) (node (lf 11363716799950966112276) (lf 801730900001177636) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 8191345281055680184474) (lf 6979715080) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658034785) (lf 1062940778773151782) (lf 8658034785) (lf 8658034785))) (node (node (lf 8043618171440365453450) (lf 123157785346106) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4094124061) (lf 105015306240048) (lf 4094124061) (lf 4094124061)) (node (lf 7315693605) (lf 6789167508031340363788) (lf 7315693605) (lf 7315693605)) (node (lf 3506479) (lf 9002857882564526833714) (lf 3506479) (lf 3506479))) (node (node (lf 12953329821) (lf 90166329114632) (lf 12953329821) (lf 12953329821)) (node (lf 6241738821) (lf 891817742196850748) (lf 6241738821) (lf 6241738821)) (node (lf 16175194347) (lf 846758097833033748) (lf 16175194347) (lf 16175194347)) (node (lf 3473761) (lf 9002920942854914785348) (lf 3473761) (lf 3473761)))) (node (node (node (lf 9597722763) (lf 113260167282716) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176664227982) (lf 860277698713649172) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510330785989) (lf 1099008064269221996) (lf 121510330785989) (lf 121510330785989)) (node (lf 140754200461496) (lf 6936804524210208047140) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 10403094675) (lf 95667980976156) (lf 10403094675) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 945860936114782244) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761941) (lf 990893079265738760) (lf 761941) (lf 761941)) (node (lf 3293443) (lf 882803388063301680) (lf 3293443) (lf 3293443))) (node (node (lf 88521223348365) (lf 123159932829786) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564859) (lf 12818645040) (lf 1564859) (lf 1564859)) (node (lf 6912794663) (lf 8117369110137863028748) (lf 6912794663) (lf 6912794663)) (node (lf 3391803) (lf 8707773027779420438578) (lf 3391803) (lf 3391803))) (node (node (lf 10847144907794660253702) (lf 122608700391432) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12322920488879339913230) (lf 1004418178778546244) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13577380161132323242088) (lf 6936804515414115024916) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3441009) (lf 1098987168515031110) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (node (lf 57727649128487) (lf 134155384815624) (lf 57727649128487) (lf 57727649128487)) (node (lf 50033618231379) (lf 108864469794886) (lf 50033618231379) (lf 50033618231379)) (node (lf 16309182643) (lf 882786897804951572) (lf 16309182643) (lf 16309182643))) (node (node (lf 85771571798154) (lf 1687630) (lf 85771571798154) (lf 85771571798154)) (node (lf 102816619585683) (lf 882786897200971796) (lf 102816619585683) (lf 102816619585683)) (node (lf 118211661586583) (lf 1098959680723648520) (lf 118211661586583) (lf 118211661586583)) (node (lf 1056879) (lf 8707773020082839044132) (lf 1056879) (lf 1056879))) (node (node (lf 954848892909928580) (lf 119858042454056) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1116998273120780456) (lf 860290894061338662) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1827031) (lf 1062970465587003400) (lf 1827031) (lf 1827031)) (node (lf 3195157) (lf 909834881834975280) (lf 3195157) (lf 3195157))) (node (node (lf 221207) (lf 9150539936938691559502) (lf 221207) (lf 221207)) (node (lf 14295801989) (lf 945860937054306354) (lf 14295801989) (lf 14295801989)) (node (lf 7181262891) (lf 8117477196528920117260) (lf 7181262891) (lf 7181262891)) (node (lf 3342663) (lf 8707773031077955321912) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221601413) (lf 85771570872336) (lf 13221601413) (lf 13221601413)) (node (lf 101166412513444) (lf 1004403881369075724) (lf 101166412513444) (lf 101166412513444)) (node (lf 133605361377491) (lf 1062960569982378058) (lf 133605361377491) (lf 133605361377491)) (node (lf 134706416615636) (lf 9003074038853966594068) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 13892706443) (lf 105565599039546) (lf 13892706443) (lf 13892706443)) (node (lf 7852154901) (lf 122605479460884) (lf 7852154901) (lf 7852154901)) (node (lf 1794139) (lf 1062940778772611080) (lf 1794139) (lf 1794139)) (node (lf 2056383) (lf 8707691956389057855526) (lf 2056383) (lf 2056383))) (node (node (lf 3959644179) (lf 102266258800686) (lf 3959644179) (lf 3959644179)) (node (lf 138001260044443) (lf 1004406082405629994) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990885) (lf 7231862344203410636812) (lf 1990885) (lf 1990885)) (node (lf 3326245) (lf 120953259130928) (lf 3326245) (lf 3326245))) (node (node (lf 1564823) (lf 8855446081551400173658) (lf 1564823) (lf 1564823)) (node (lf 1663051) (lf 1004413779926663224) (lf 1663051) (lf 1663051)) (node (lf 131957302051044) (lf 738671709728833556) (lf 131957302051044) (lf 131957302051044)) (node (lf 3342675) (lf 9002920938456868274236) (lf 3342675) (lf 3342675)))) (node (node (node (lf 22541129293829) (lf 7896071233846752313360) (lf 22541129293829) (lf 22541129293829)) (node (lf 1433647) (lf 990868890211549196) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 120959097700444) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528306077753) (lf 90166933192740) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9731956877) (lf 131955623329876) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730989123407855638) (lf 1004403882979688484) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810525) (lf 882803388063301640) (lf 1810525) (lf 1810525)) (node (lf 17249018097) (lf 7305712387385840779306) (lf 17249018097) (lf 17249018097))) (node (node (lf 51129237020685) (lf 117660629778496) (lf 51129237020685) (lf 51129237020685)) (node (lf 106115557187741) (lf 122608163455024) (lf 106115557187741) (lf 106115557187741)) (node (lf 16443613413) (lf 828739301008605196) (lf 16443613413) (lf 16443613413)) (node (lf 3244337) (lf 8117450195821876772914) (lf 3244337) (lf 3244337))) (node (node (lf 15101075617) (lf 122606955347976) (lf 15101075617) (lf 15101075617)) (node (lf 6241738765) (lf 945859282216828988) (lf 6241738765) (lf 6241738765)) (node (lf 16040943823) (lf 1062930883168043028) (lf 16040943823) (lf 16040943823)) (node (lf 3162467) (lf 990899677141106756) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11476787339) (lf 131951865233436) (lf 11476787339) (lf 11476787339)) (node (lf 35737416622097) (lf 747678908379611156) (lf 35737416622097) (lf 35737416622097)) (node (lf 117112149942421) (lf 738667307118723080) (lf 117112149942421) (lf 117112149942421)) (node (lf 8255135803) (lf 7231970443788607258660) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161207443) (lf 123155772080156) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558569) (lf 990882084351082532) (lf 35737953558569) (lf 35737953558569)) (node (lf 123709890977949) (lf 882808885621522440) (lf 123709890977949) (lf 123709890977949)) (node (lf 3457287) (lf 1062947375842476080) (lf 3457287) (lf 3457287))) (node (node (lf 121506840682637) (lf 136355548954736) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738222010417) (lf 134153237332016) (lf 35738222010417) (lf 35738222010417)) (node (lf 16577781927) (lf 8117396131735627300876) (lf 16577781927) (lf 16577781927)) (node (lf 3375425) (lf 9002956961756329164850) (lf 3375425) (lf 3375425))) (node (node (lf 127005338443943) (lf 111063492804616) (lf 127005338443943) (lf 127005338443943)) (node (lf 16040714439) (lf 107759119622212) (lf 16040714439) (lf 16040714439)) (node (lf 140753663541484) (lf 7748461254658811691028) (lf 140753663541484) (lf 140753663541484)) (node (lf 3539313) (lf 1062960569982451786) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 872488965) (lf 3539327) (lf 872488965) (lf 872488965)) (node (lf 31339370061861) (lf 860277698176778252) (lf 31339370061861) (lf 31339370061861)) (node (lf 63228026216531) (lf 1062972120894373958) (lf 63228026216531) (lf 63228026216531)) (node (lf 7852679253) (lf 9002902902068126203924) (lf 7852679253) (lf 7852679253))) (node (node (lf 1140973579) (lf 1835104) (lf 1140973579) (lf 1140973579)) (node (lf 133053122240658) (lf 1004411578487455764) (lf 133053122240658) (lf 133053122240658)) (node (lf 1108007568553951382) (lf 828752495148040200) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1007711) (lf 8707854084876131860516) (lf 1007711) (lf 1007711))) (node (node (lf 5838659603) (lf 7822203205952626606120) (lf 5838659603) (lf 5838659603)) (node (lf 32439015923739) (lf 1004413778718703654) (lf 32439015923739) (lf 32439015923739)) (node (lf 17248821469) (lf 1099008059235991560) (lf 17248821469) (lf 17248821469)) (node (lf 3391773) (lf 1098986069003108400) (lf 3391773) (lf 3391773))) (node (node (lf 778263) (lf 8265123242996786741326) (lf 778263) (lf 778263)) (node (lf 1468220762757849094) (lf 97863514972210) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 15906726059) (lf 945832894541742092) (lf 15906726059) (lf 15906726059)) (node (lf 3342667) (lf 9003002001051137835064) (lf 3342667) (lf 3342667)))) (node (node (node (lf 882795696851353733) (lf 9150341744470226436112) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 1400875) (lf 882810539720867852) (lf 1400875) (lf 1400875)) (node (lf 1089988771796639890) (lf 1099000918181838922) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16712130803) (lf 8117315080136474017828) (lf 16712130803) (lf 16712130803))) (node (node (lf 7600842263877932630150) (lf 117660629778496) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3825508373) (lf 1099000914557960212) (lf 3825508373) (lf 3825508373)) (node (lf 121510733439179) (lf 990885382684229640) (lf 121510733439179) (lf 121510733439179)) (node (lf 1958111) (lf 8707709970787567370278) (lf 1958111) (lf 1958111))) (node (node (lf 10537361547) (lf 131953073193006) (lf 10537361547) (lf 10537361547)) (node (lf 9224227824150619963546) (lf 1004411579963850794) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 133056612319460) (lf 738667311682322444) (lf 133056612319460) (lf 133056612319460)) (node (lf 3309863) (lf 134148204068912) (lf 3309863) (lf 3309863))) (node (node (lf 8191210140627507527822) (lf 122608834625599) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 50033081278475) (lf 1004423675531460664) (lf 50033081278475) (lf 50033081278475)) (node (lf 16108069092) (lf 8707610881700160389140) (lf 16108069092) (lf 16108069092)) (node (lf 3277145) (lf 9003002003250161090620) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1188972292462395396) (lf 8855391997673941401616) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 91277957943850287122137102) (lf 122604942589964) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6241820693) (lf 1062972122370768988) (lf 6241820693) (lf 6241820693)) (node (lf 113643749955258445950943288) (lf 7231925407792333471780) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1543675923) (lf 131955757547606) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669491) (lf 882795693293994020) (lf 135802102669491) (lf 135802102669491)) (node (lf 6241869909) (lf 990889780730806280) (lf 6241869909) (lf 6241869909)) (node (lf 17248952513) (lf 7231970447087142141994) (lf 17248952513) (lf 17248952513))) (node (node (lf 85837127663781805736280076) (lf 136352327729216) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 105565801365660) (lf 108864469516336) (lf 105565801365660) (lf 105565801365660)) (node (lf 16443547813) (lf 909804095509233676) (lf 16443547813) (lf 16443547813)) (node (lf 3359031) (lf 7453376416366379712562) (lf 3359031) (lf 3359031))) (node (node (lf 125905424130181) (lf 105015306240008) (lf 125905424130181) (lf 125905424130181)) (node (lf 7315431437) (lf 1062972120223285308) (lf 7315431437) (lf 7315431437)) (node (lf 16040714415) (lf 7231925398996240449556) (lf 16040714415) (lf 16040714415)) (node (lf 3342691) (lf 1098986069003403332) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13624500363) (lf 105564391079976) (lf 13624500363) (lf 13624500363)) (node (lf 62126769446953) (lf 105013292957716) (lf 62126769446953) (lf 62126769446953)) (node (lf 134705007206549) (lf 846753699786227720) (lf 134705007206549) (lf 134705007206549)) (node (lf 16846250171) (lf 8707709969688055742500) (lf 16846250171) (lf 16846250171))) (node (node (lf 7748434236364146507923) (lf 8265069172313467502620) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120705081) (lf 122606553202724) (lf 8120705081) (lf 8120705081)) (node (lf 1008927827197329564) (lf 1062952873400696840) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3260681) (lf 909828284765110320) (lf 3260681) (lf 3260681))) (node (node (lf 121508719730837) (lf 8855392014166615818286) (lf 121508719730837) (lf 121508719730837)) (node (lf 96718788228421268288176160) (lf 1004403883919212594) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 66527500754985) (lf 7305757406889440149516) (lf 66527500754985) (lf 66527500754985)) (node (lf 3506497) (lf 1098976173398753330) (lf 3506497) (lf 3506497))) (node (node (lf 127005875364007) (lf 122609640030216) (lf 127005875364007) (lf 127005875364007)) (node (lf 8781650092016033906830) (lf 1062972120760156228) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986896979) (lf 9002839851673342902292) (lf 7986896979) (lf 7986896979)) (node (lf 3424633) (lf 9003002015344788996178) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 155655) (lf 3375485) (lf 1099008059235991656) (lf 155655)) (node (lf 1035927981531652230) (lf 6980100104) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15101190289) (lf 1004413780866187334) (lf 15101190289) (lf 15101190289)) (node (lf 16846332147) (lf 8117414150532183326740) (lf 16846332147) (lf 16846332147))) (node (node (lf 1946296333) (lf 123156577386536) (lf 1946296333) (lf 1946296333)) (node (lf 11216124826914795094032) (lf 1004400583371014164) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1098995421161226388) (lf 738671705165299720) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7852499005) (lf 8707745998485074772004) (lf 7852499005) (lf 7852499005))) (node (node (lf 10182981046450943836164) (lf 8265123215508996046876) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 136902151184567) (lf 1099000915631702052) (lf 136902151184567) (lf 136902151184567)) (node (lf 1826911) (lf 1062957271447273480) (lf 1826911) (lf 1826911)) (node (lf 3293453) (lf 1098979471933243440) (lf 3293453) (lf 3293453))) (node (node (lf 8117414157133615939724) (lf 8265123232001670463546) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1153027620231151800) (lf 882810542271004722) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 13282160193960349040680) (lf 9002857861673805905932) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3260741) (lf 7453367412465659838520) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2483134469) (lf 113259361976336) (lf 2483134469) (lf 2483134469)) (node (lf 57727112224777) (lf 765688908842614796) (lf 57727112224777) (lf 57727112224777)) (node (lf 12470512453668838203410) (lf 1004418179181199434) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 958549) (lf 8707809040083765051412) (lf 958549) (lf 958549))) (node (node (lf 5301723143) (lf 116559910174766) (lf 5301723143) (lf 5301723143)) (node (lf 3825623061) (lf 945837291984273428) (lf 3825623061) (lf 3825623061)) (node (lf 8120967255) (lf 1062939679260966920) (lf 8120967255) (lf 8120967255)) (node (lf 2105591) (lf 846767993437683750) (lf 2105591) (lf 2105591))) (node (node (lf 14429642887) (lf 8043735271623384268840) (lf 14429642887) (lf 14429642887)) (node (lf 103916399648923) (lf 1062972118746890278) (lf 103916399648923) (lf 103916399648923)) (node (lf 942181) (lf 7231790286609372577804) (lf 942181) (lf 942181)) (node (lf 3408159) (lf 1098987168514752560) (lf 3408159) (lf 3408159))) (node (node (lf 1564833) (lf 8265123246295321624660) (lf 1564833) (lf 1564833)) (node (lf 15503843527) (lf 1099000916571226162) (lf 15503843527) (lf 15503843527)) (node (lf 15772246187) (lf 9003074034455920082956) (lf 15772246187) (lf 15772246187)) (node (lf 3457359) (lf 882808888037507132) (lf 3457359) (lf 3457359)))) (node (node (node (lf 79187223900077411688054791) (lf 113259361976336) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 102816082649227) (lf 1004411577950584844) (lf 102816082649227) (lf 102816082649227)) (node (lf 5704933445) (lf 115455701016658) (lf 5704933445) (lf 5704933445)) (node (lf 16577880247) (lf 8707628904894762926116) (lf 16577880247) (lf 16577880247))) (node (node (lf 18143082815497) (lf 116562057658446) (lf 18143082815497) (lf 18143082815497)) (node (lf 7852236821) (lf 1004396186398179364) (lf 7852236821) (lf 7852236821)) (node (lf 138003407855819) (lf 107756703318024) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056865) (lf 8707773021182350671910) (lf 1056865) (lf 1056865))) (node (node (lf 12550627467) (lf 131953610063926) (lf 12550627467) (lf 12550627467)) (node (lf 4362575931) (lf 1062954526829281322) (lf 4362575931) (lf 4362575931)) (node (lf 7047258149) (lf 747674510937079820) (lf 7047258149) (lf 7047258149)) (node (lf 3309867) (lf 8117414167024857743410) (lf 3309867) (lf 3309867))) (node (node (lf 6509830161) (lf 81370235961352) (lf 6509830161) (lf 6509830161)) (node (lf 128656686538890) (lf 882810542942093372) (lf 128656686538890) (lf 128656686538890)) (node (lf 7584210991) (lf 8707628896098669903892) (lf 7584210991) (lf 7584210991)) (node (lf 3375457) (lf 8117477227315245695044) (lf 3375457) (lf 3375457)))) (node (node (node (lf 5033271307) (lf 92369446043676) (lf 5033271307) (lf 5033271307)) (node (lf 855780147877691534) (lf 1098983321835044876) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51132995510293) (lf 129757338239080) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153058410315284664) (lf 801730900605157412) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5570453523) (lf 136354475212896) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651925158) (lf 909832139095752740) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794717) (lf 891813885987192840) (lf 794717) (lf 794717)) (node (lf 3195139) (lf 1062942977796407338) (lf 3195139) (lf 3195139))) (node (node (lf 103914386186381) (lf 136353669906516) (lf 103914386186381) (lf 103914386186381)) (node (lf 516151) (lf 122609640030256) (lf 516151) (lf 516151)) (node (lf 7047274567) (lf 1098955282677366796) (lf 7047274567) (lf 7047274567)) (node (lf 3522871) (lf 7748542335944778924082) (lf 3522871) (lf 3522871))) (node (node (lf 1368103) (lf 105015977410568) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 909834883244310596) (lf 1695823) (lf 1695823)) (node (lf 70926084186217) (lf 801722104512135188) (lf 70926084186217) (lf 70926084186217)) (node (lf 3285391) (lf 8707854103567829532742) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3473789) (lf 1138821) (lf 1138821)) (node (lf 57727112241189) (lf 129757338238984) (lf 57727112241189) (lf 57727112241189)) (node (lf 1974417) (lf 990900782491205702) (lf 1974417) (lf 1974417)) (node (lf 16577880243) (lf 7453367392674450538516) (lf 16577880243) (lf 16577880243))) (node (node (lf 702640716170477700) (lf 1490998) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7717969971) (lf 860290892853379092) (lf 7717969971) (lf 7717969971)) (node (lf 5839151127) (lf 846758097832804360) (lf 5839151127) (lf 5839151127)) (node (lf 14020102023849557327932) (lf 9002902910864219226148) (lf 14020102023849557327932) (lf 14020102023849557327932))) (node (node (lf 954848892909928580) (lf 105564391079976) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1116998273120780456) (lf 1004400584578973734) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 778319) (lf 111057654333448) (lf 778319) (lf 778319)) (node (lf 3522833) (lf 103361072824368) (lf 3522833) (lf 3522833))) (node (node (lf 270359) (lf 8855419045659984740416) (lf 270359) (lf 270359)) (node (lf 1613893) (lf 1004411580500721714) (lf 1613893) (lf 1613893)) (node (lf 1925227) (lf 8707745985290935238668) (lf 1925227) (lf 1925227)) (node (lf 3211591) (lf 8707746009480191049784) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630814725) (lf 123154966773776) (lf 4630814725) (lf 4630814725)) (node (lf 57728185999369) (lf 860285394758287372) (lf 57728185999369) (lf 57728185999369)) (node (lf 118211795902611) (lf 111057654505546) (lf 118211795902611) (lf 118211795902611)) (node (lf 136355885498596) (lf 9003001981259928535060) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 11745239183) (lf 105565330604086) (lf 11745239183) (lf 11745239183)) (node (lf 7852236851) (lf 1004423673115541524) (lf 7852236851) (lf 7852236851)) (node (lf 189124053745748) (lf 882796790993436680) (lf 189124053745748) (lf 189124053745748)) (node (lf 2056439) (lf 7231925408891845099558) (lf 2056439) (lf 2056439))) (node (node (lf 1946378259) (lf 8265123222106065813544) (lf 1946378259) (lf 1946378259)) (node (lf 138001394393243) (lf 860288695306485802) (lf 138001394393243) (lf 138001394393243)) (node (lf 1594336947366314084) (lf 9002677717688710758412) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 3195173) (lf 990907372917112880) (lf 3195173) (lf 3195173))) (node (node (lf 1564827) (lf 9150566962934502342742) (lf 1564827) (lf 1564827)) (node (lf 1035945575865442438) (lf 891817741928415288) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 893035) (lf 6936714443421567451156) (lf 893035) (lf 893035)) (node (lf 3195219) (lf 8117477222917199183932) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13355901063) (lf 131951059927056) (lf 13355901063) (lf 13355901063)) (node (lf 128654538793098) (lf 945860934504169484) (lf 128654538793098) (lf 128654538793098)) (node (lf 64327672045651) (lf 1098993770618060882) (lf 64327672045651) (lf 64327672045651)) (node (lf 9150697582724241866934) (lf 882795691481890852) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10035172900632860393480) (lf 117661971955796) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1499191) (lf 1004400584444756004) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675162) (lf 129749620228104) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8657969249) (lf 9003074048749571244070) (lf 8657969249) (lf 8657969249))) (node (node (lf 1286173) (lf 131953878499386) (lf 1286173) (lf 1286173)) (node (lf 532541) (lf 122607492284464) (lf 532541) (lf 532541)) (node (lf 7852564549) (lf 8117333081340843999244) (lf 7852564549) (lf 7852564549)) (node (lf 3522863) (lf 7305793456577180106802) (lf 3522863) (lf 3522863))) (node (node (lf 15100813469) (lf 122606552645640) (lf 15100813469) (lf 15100813469)) (node (lf 7315480645) (lf 1004411581171810364) (lf 7315480645) (lf 7315480645)) (node (lf 16175194343) (lf 882786895388868628) (lf 16175194343) (lf 16175194343)) (node (lf 3490145) (lf 8117513256112264724548) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10403029131) (lf 117658213859356) (lf 10403029131) (lf 10403029131)) (node (lf 35737416622121) (lf 738671709124853780) (lf 35737416622121) (lf 35737416622121)) (node (lf 134705007206611) (lf 1099008059235991647) (lf 134705007206611) (lf 134705007206611)) (node (lf 2056315) (lf 828752498369429540) (lf 2056315) (lf 2056315))) (node (node (lf 12013707411) (lf 102265050841116) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 945846088077295652) (lf 1515577) (lf 1515577)) (node (lf 6241820701) (lf 101162049536008) (lf 6241820701) (lf 6241820701)) (node (lf 3318163) (lf 891810587452260400) (lf 3318163) (lf 3318163))) (node (node (lf 103914654638229) (lf 131956025983066) (lf 103914654638229) (lf 103914654638229)) (node (lf 1564855) (lf 6980100144) (lf 1564855) (lf 1564855)) (node (lf 16040911047) (lf 8707664920497642422284) (lf 16040911047) (lf 16040911047)) (node (lf 3440955) (lf 9002920932959310135346) (lf 3440955) (lf 3440955))) (node (node (lf 10847144912192706764806) (lf 108864469516296) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 13893198023) (lf 990899676537126980) (lf 13893198023) (lf 13893198023)) (node (lf 13577380161132323242032) (lf 7231952420594004721684) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3457393) (lf 945866979402203210) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1204363) (lf 3383707) (lf 1204363) (lf 1204363)) (node (lf 31338833174537) (lf 860268902083624972) (lf 31338833174537) (lf 31338833174537)) (node (lf 63228026200147) (lf 108858631249990) (lf 63228026200147) (lf 63228026200147)) (node (lf 9224480056519836713138) (lf 8707745989688981749780) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 85771370446980) (lf 1736788) (lf 85771370446980) (lf 85771370446980)) (node (lf 133603213631667) (lf 1004410478975811604) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804116066455) (lf 747687700647411720) (lf 135804116066455) (lf 135804116066455)) (node (lf 1056863) (lf 9002920925262728740900) (lf 1056863) (lf 1056863))) (node (node (lf 116558702747780) (lf 123156577386536) (lf 116558702747780) (lf 116558702747780)) (node (lf 136352328261800) (lf 1004406082137194534) (lf 136352328261800) (lf 136352328261800)) (node (lf 1827023) (lf 1098999263142838280) (lf 1827023) (lf 1827023)) (node (lf 3277077) (lf 990899676335603760) (lf 3277077) (lf 3277077))) (node (node (lf 221199) (lf 8043744299713359953998) (lf 221199) (lf 221199)) (node (lf 125358554259588) (lf 1004418177570586674) (lf 125358554259588) (lf 125358554259588)) (node (lf 16040960235) (lf 909804097522712588) (lf 16040960235) (lf 16040960235)) (node (lf 3162443) (lf 8117513249515194957880) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11074183301) (lf 92368640737296) (lf 11074183301) (lf 11074183301)) (node (lf 11342758052) (lf 860290892316508172) (lf 11342758052) (lf 11342758052)) (node (lf 120410953375891) (lf 1062972121162809418) (lf 120410953375891) (lf 120410953375891)) (node (lf 136355885383892) (lf 747687701318516772) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 11745222791) (lf 117660227125306) (lf 11745222791) (lf 11745222791)) (node (lf 4094107685) (lf 1062930883168428052) (lf 4094107685) (lf 4094107685)) (node (lf 51133398278219) (lf 1098969576328445960) (lf 51133398278219) (lf 51133398278219)) (node (lf 2023663) (lf 7231970444888118886438) (lf 2023663) (lf 2023663))) (node (node (lf 3959644171) (lf 105564793733166) (lf 3959644171) (lf 3959644171)) (node (lf 7010609527555859234970) (lf 882810541734133802) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925351) (lf 7305649320498383061004) (lf 1925351) (lf 1925351)) (node (lf 3162407) (lf 1062970465587003440) (lf 3162407) (lf 3162407))) (node (node (lf 1826967) (lf 9150593986731289870426) (lf 1826967) (lf 1826967)) (node (lf 6107553867) (lf 945860937456959544) (lf 6107553867) (lf 6107553867)) (node (lf 131957302051044) (lf 8707601874500905631764) (lf 131957302051044) (lf 131957302051044)) (node (lf 3424599) (lf 945859282820808764) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9740061023700435124228) (lf 7896134284241535614992) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26941189349415) (lf 1004423672578670604) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327135158293) (lf 120953259155548) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121131065) (lf 1062939679261065252) (lf 8121131065) (lf 8121131065))) (node (node (lf 10805715085) (lf 136353669906516) (lf 10805715085) (lf 10805715085)) (node (lf 93696104730989123407757334) (lf 860290893927120932) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510321755) (lf 891810587452260360) (lf 6510321755) (lf 6510321755)) (node (lf 17249018081) (lf 8707664936990316838954) (lf 17249018081) (lf 17249018081))) (node (node (lf 51131384569877) (lf 119859653066816) (lf 51131384569877) (lf 51131384569877)) (node (lf 105565801365660) (lf 107764957872176) (lf 105565801365660) (lf 105565801365660)) (node (lf 15906676933) (lf 846753699786522636) (lf 15906676933) (lf 15906676933)) (node (lf 3309873) (lf 882803390479368242) (lf 3309873) (lf 3309873))) (node (node (lf 1008911880453062800) (lf 12818186248) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 7315480589) (lf 1004418178241675324) (lf 7315480589) (lf 7315480589)) (node (lf 16040943791) (lf 1098959680723877908) (lf 16040943791) (lf 16040943791)) (node (lf 3195235) (lf 8707854102468317904964) (lf 3195235) (lf 3195235)))) (node (node (node (lf 13624270987) (lf 136349911810076) (lf 13624270987) (lf 13624270987)) (node (lf 62126769446959) (lf 1004393986301149204) (lf 62126769446959) (lf 62126769446959)) (node (lf 134704470319253) (lf 747674506507681800) (lf 134704470319253) (lf 134704470319253)) (node (lf 16846315739) (lf 7453331372673524531236) (lf 16846315739) (lf 16846315739))) (node (node (lf 12013756563) (lf 131951865233436) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023607) (lf 1004423674189283364) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733455517) (lf 909830483788398600) (lf 121510733455517) (lf 121510733455517)) (node (lf 3178761) (lf 1098976173398310960) (lf 3178761) (lf 3178761))) (node (node (lf 121508719763613) (lf 7896071250339426730030) (lf 121508719763613) (lf 121508719763613)) (node (lf 96716463925156082222497824) (lf 134148203995184) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15503777959) (lf 828739304229896204) (lf 15503777959) (lf 15503777959)) (node (lf 3408193) (lf 990889781536456754) (lf 3408193) (lf 3408193))) (node (node (lf 100616656707719) (lf 122609103093768) (lf 100616656707719) (lf 100616656707719)) (node (lf 13893165199) (lf 122608700686404) (lf 13893165199) (lf 13893165199)) (node (lf 1990771) (lf 8117396136133673811988) (lf 1990771) (lf 1990771)) (node (lf 3539315) (lf 1098989367538286666) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 1409359877) (lf 85771570872336) (lf 1409359877) (lf 1409359877)) (node (lf 26940786647049) (lf 738667311078342668) (lf 26940786647049) (lf 26940786647049)) (node (lf 63228026183699) (lf 1098987173548294214) (lf 63228026183699) (lf 63228026183699)) (node (lf 8121131093) (lf 909808495569223700) (lf 8121131093) (lf 8121131093))) (node (node (lf 1140973575) (lf 1966192) (lf 1140973575) (lf 1140973575)) (node (lf 133053390676114) (lf 909832138022010900) (lf 133053390676114) (lf 133053390676114)) (node (lf 1108007568553853078) (lf 846766893925957640) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 974959) (lf 9003001990056021557284) (lf 974959) (lf 974959))) (node (node (lf 5838921751) (lf 7822257249148155150376) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550665770) (lf 1004418176765280294) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101304993) (lf 6051198665889813790732) (lf 15101304993) (lf 15101304993)) (node (lf 3440925) (lf 909835981346619440) (lf 3440925) (lf 3440925))) (node (node (lf 86441664369572614215221262) (lf 8855419053356566134862) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1468229558850871302) (lf 1062954527366152242) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 16040943819) (lf 990868890815528972) (lf 16040943819) (lf 16040943819)) (node (lf 3391821) (lf 1062950674377801784) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1105927) (lf 95667175669776) (lf 1105927) (lf 1105927)) (node (lf 32438747488267) (lf 882782499154460684) (lf 32438747488267) (lf 32438747488267)) (node (lf 1089990970819895442) (lf 990907379560972370) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 16712130791) (lf 747687705076613156) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187857) (lf 119859653066816) (lf 1187857) (lf 1187857)) (node (lf 7852204069) (lf 860278799299035172) (lf 7852204069) (lf 7852204069)) (node (lf 138003542139091) (lf 93465468026888) (lf 138003542139091) (lf 138003542139091)) (node (lf 1958079) (lf 882796793409601574) (lf 1958079) (lf 1958079))) (node (node (lf 12550643867) (lf 136351119769646) (lf 12550643867) (lf 12550643867)) (node (lf 9224227823600260169882) (lf 909820589593149482) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876069) (lf 8707601870102859120652) (lf 1876069) (lf 1876069)) (node (lf 3326247) (lf 1099008059235991600) (lf 3326247) (lf 3326247))) (node (node (lf 2214830097) (lf 105012755791880) (lf 2214830097) (lf 2214830097)) (node (lf 12175328519692063694858) (lf 105015709335608) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1957999) (lf 9002758786880050085908) (lf 1957999) (lf 1957999)) (node (lf 3342681) (lf 1062952873401057340) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1188972292932182022) (lf 8265105194513416765456) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 96218744414351) (lf 1062926485121654796) (lf 96218744414351) (lf 96218744414351)) (node (lf 7852433477) (lf 1098999263142862940) (lf 7852433477) (lf 7852433477)) (node (lf 136905775554745) (lf 7305712384087305895972) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1812111379) (lf 136353804124246) (lf 1812111379) (lf 1812111379)) (node (lf 101717107859607) (lf 1004410480049553444) (lf 101717107859607) (lf 101717107859607)) (node (lf 761947) (lf 97863514603528) (lf 761947) (lf 761947)) (node (lf 17248821441) (lf 8117414162626811232298) (lf 17248821441) (lf 17248821441))) (node (node (lf 85837127663781805736230924) (lf 119860592590926) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685099164) (lf 108858027065392) (lf 12685099164) (lf 12685099164)) (node (lf 15369543845) (lf 945832893065068556) (lf 15369543845) (lf 15369543845)) (node (lf 3408183) (lf 7748524321546269409330) (lf 3408183) (lf 3408183))) (node (node (lf 11275640964) (lf 97862910623752) (lf 11275640964) (lf 11275640964)) (node (lf 7315628045) (lf 1099000917242314812) (lf 7315628045) (lf 7315628045)) (node (lf 8855513644349823500462) (lf 7305712375291212873748) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3178857) (lf 9003074065242245660740) (lf 3178857) (lf 3178857)))) (node (node (node (lf 7453250302387237781643) (lf 113260972589096) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695639569) (lf 122605479002132) (lf 62125695639569) (lf 62125695639569)) (node (lf 134704470204565) (lf 882782497342062600) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846119099) (lf 9002857874867945439268) (lf 16846119099) (lf 16846119099))) (node (node (lf 1220629) (lf 8043735265026314502172) (lf 1220629) (lf 1220629)) (node (lf 8120639529) (lf 1062939679261450276) (lf 8120639529) (lf 8120639529)) (node (lf 1008927827197329564) (lf 1098981670956531720) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3293449) (lf 945857082320945200) (lf 3293449) (lf 3293449))) (node (node (lf 121508719730829) (lf 8855401021365870575662) (lf 121508719730829) (lf 121508719730829)) (node (lf 96718788228421268019740704) (lf 860290894866645042) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 66528037642341) (lf 7453331359479384997900) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522881) (lf 9003074055346641010738) (lf 3522881) (lf 3522881))) (node (node (lf 819750800968704134) (lf 120959097602056) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1843407) (lf 1098986074036666436) (lf 1843407) (lf 1843407)) (node (lf 8255332435) (lf 7231970434992514236436) (lf 8255332435) (lf 8255332435)) (node (lf 3449251) (lf 1062964968028962898) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p30299 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44560168390a22714e43175111807204323b0c7ff0ec1443e02481bca21b174c2fa510b83fe0804006853103c544260e6838aa20f155c1cb510580a20eca881c6c104ca06f2880c0510aee0eba87fc0b70166006287ecdd11e1a054c6b050fb8892118c22f8e10931f115c7e748af83861f4c0ad87238f021c8a3fec4a9094a236a180c5cf0b9a14f217cc7ff0ff90bde17c887d05ee21ea17cc2f9060222ba4c4c989131a10544c74d9b879e0f746cd50b98abe42e287cce1908963f4a87bce2f1fb211547fe50f38c2a43ca87acabd18a611546014f339e3a375c22a8f32a1e703ec21e50f187660fbc1d7433b86da0cea3a4c7730e9143be01d8396916722cc44582f5118943b6078843ea1d7144c28a8438a1d315d42b886c0a1cf03c421e50e58ace010c871c58900ba1fa63f186ff8f8a1bfa3a5c7e90e954386050825c867b0db419e50df8b4e01f412850dd8d861884347426d86e209b286dc36b039a0e1286cc55d03c9435e2a28588a1ab019412050d38bb6175c29e44af891a12ba6d0c065048936561d983f5075d0e3636f838c9b1336246ca8d8b079e36826cacd891b2a0f346c750d18a8a0e42867c23105d2081a6cac3d31b1336646ca83d91b11433601b810ca1971abc352866a9a8f08b41098d46a19332d466782151a313aa6754821b1e31431e1ea83d11fad431603582448f131f143c450c38aba18ba38cc7c50e31430601981dea17f00cc0f250bd8aaa18ba85dc78b0e371dcc38d50b98076078a85bc3d907b6321285ac5370a721a02816c577205942ce36f81d507151fae404880b0fd542c6364837aa15f1424367851aa15b1d0439650ab8a2e14541d750a980d6090a853c03703c5429610f82131c71428e727820d1d51428607d844085ab0d9c16a509f8df21e1284ec04b01760eba84dc2d92059426601981e2a12f01cc1e25095828204f41e250938a2a16f400c813b0379424640b874aa11f1f2438ec80b0e3902662cf85de812b02540078098a11b01cc1e3508b86d61b64183838ca113168c1e186770a79421e1b5838c83d3171c0f4825ca10b01cc1e450838cee10c426750818a120724840851b0efa1f3e3e887cea10307241bf507f80621ba400c507d8cea04e4190507b86da19f42e686c0a0f3144427c8522a0ef185407d829ca0eb02bc0c5c1d101b106260c481a1031541ce2b68045074141c6106906f83b641b602d906b8e5e1be640286f8a0d300c4086506581de416a830c4b50a05416e018866d82f20432334c66d0d4e19a282cc17f012d415611381daa0971b943c150498442076a823c16703794116326812905d1410e29a8325053d40f60bd810e9d3b184c33f829e9acf1934094849c8e2f1f9c38b4117834a068c13686b705d5044608b8011022134de038808e9a3f1ba408648a58b4e01f41e3478f9f0608c475e46e981da03ac0de426b8462077a02ac09b017e028c02a80a1018a40f43748d1f00421e3c00f801b013234dc04980710b7217c42008ac904d6229269bcdb7207e05e40bd8ea51cfa1a1c74e4d1f8f1e411a24bc4970c9d1e3e82a802300363c6c3c6c55903c91cde82d87368dd3008c010801d003e006c37490451a3e34d481f83b11a8234dc2a1878c8dd3412c824801d003e0ec46ad90590f1e1ba43d78d210036157c1cb8443207e11d40018d671abe17e4829503d818a028405180bf013640f48219065208d1e362b3905920c21e32833c37104d5419600d809300e60ec444a888d20c7145c2ee83fca0874154821505f8fbe1622821c023003e373c011801b0132024c0bd80730e7f3c5c1e98f148de71bcc39f47938f8a1e4a81ec0550146008c010801d003e006c8218d1f1a6a40f481f8d40a07b40f48225043818a410a3f4c8170fd11e5e4018796a087007400f801b20be412c2af9043072d417e00d904b0abe0e5c82f801d08f61a0c6b046e58dca1e32830c6e50fbe194c2c4505f803a007c690505d8f1a416e40187de8f431fc43d0474190061d02377c7930b121bbc3f1503d8a82008400e80231a6a00041d88d370ace0e7c329878d10061f7c2c4856720791ec61e98f168ed31bcc3b446eb8dd61ec282cc00120af159c1cf50558abe006c0f247e18dd21f82829c48d08494146374878ea09f0ec46ad504d8abe0792825c023003a3562824c01d1ac5411e01180211c9d4116010801d1a79410e690847f1acd1ce64028738a083157c2ac8fdaa07f156c23f839684cf0dc4133503d876234da3cdc6ef0f3540ee39c88050e8540ce8198d3ca073200c39b50378abe3f223a2c7f90e8940d62b48588a067157c6c640d381a640c63e6870b8fe21c2a2dec123024e00622dcc5bd0a6616e2817c125024200621c5c36b071540b60288204a0570d540e6838a86fb0d8c1be463781de0a72318c6370a6a18c2814d02920560bcc457502b918a40a617e82f11165409e25484a311bd409607790238c160a72810c1a30356061a80fd01f1f160f447c9501f87aa0f6c7c3501d827a05041e4501ba0363e541ee8f86a0370f5c1e88f8ea0330f747d1501785b20c426b4cd691a660acc6c350158d5a1a9409f833aa02739341598eeaa023012402681bca01f00d41cb500d80620452805c44708b23892639cc7518e600740108d1e98e731d4643802718e531d600f8025005631d2804c1c906f5) (ReplayFast.packedGroup 6 0x19cc34851e98d4e127a8f3c59d0b65458605491608a5f1bac29751e58d4e1adc2fa51e3829619fc26751e1815602b400c51df89f2477636b9102826304c43398320a3b7192c17651d98d8e136428d51d78c76047c16b51d583a2471e18591c6a3a709b48a186a9205547461a6894ea39f13ac0ae51cd9cfa33f410f8f10902713c440947d78eda1f5a8e5cf3b1a32087c7504e55844639528e4c553072142a68548692a38f1b648434813869a204a725d1c71c9639bc10f8f029c9708b41138e4aa38f330c67782211939471633990b0a38716f424f507f80e241fa8e0c5b112e146fe019823aa37b11bc26951bba3763e7c32b9006a377194c32d8fa0a37304a425051b78ce242c27e3c53704a103e66c487f71f8e0f747f940f581f203d40de51b58b62227a8d9c42b093146c60068013012d46be1b6813f037946b609f833ca30b047c8c251ab82de1ba28d4c071234f1674127514f810e06fc8a79031a06203423b2c76505a94696215849c83df01040f751898bba46228d1c6df0a4546862d28250a33f157c890519d8386453a8cdc6710d2146663d387cca0fb0a3483e5191823e46428cbc0ef05314656094849ea32709e449f51918a1a0d9431d828d05aa1d9c3ec497b814602844bd50b18d8e42c28c7d0a90a35463613681f303f60c4a8c5d0ff04d9462605d826ca30f182c85e51858c760b528c1c0150219460637a87aaa2ff0c14843917b8d4e1aa48bd47238e460572409c1310ce6204c0ae517d8fc21caa8bcc1f104d2099c35b9178a2f707c4136917983660baa8bbc42b1acd433e05d90ce825f040409751758fc21e128b9c035220d457e1b6915ea1030724840517181de044a8b7c5330a7618ca8b6c55d03c11f063e087c886fb0df40ae87210ef944fe89f83908e970234849432382620c8a0f4c5c703d21d2c2f7413d827604f400c4323869a0c8a3d2c7c10f4945ae6b08d59079a35728b4c7a307d5459e1e88f1aa2cb19143605163876e45862e583eaa2bf19e419d860f8c1e1b028aec1cd22b71b741c55159806e07928abc7e10e5d45568aa83db07aa3c528aacf1707a23ca28a9c67d067945462d8870f8142171c387514f89d61b1c28d514d8d620cf2191c6730645452e2ce824ca2931a448a3c7db0eed45160f38236a287099c13685d704a145060cb9126a27f1cd43c5513d8cea0edc25d513b81520fb20adc67f09a504be097815aa273134c268842b0a0944de1409080a26b00c4048512786fa449c06847738b621b1427881330ce20edc34887730975204e34887238e46204a899c24f067d42c6858851aa26315640f0512f828213423b9c773102144b60a5867f09a144ae0e1851aa2531b441be51278e1a1df2892c0af20cd4206369908106f9448e03980968feb1dfc3fa511f8dc61e0a881c1cf0a4543e628d87cf0fe543862e99066a19f17748334f33a1f63cca863c6eb0f0d42c634890a98fb61f22852c21b1ca90e361b5838ca1470dec840c77d0f9e146a838c7890e2141263a48724a0133c1477c83dd1aa922ce0e69086903b1bb438840d381a6447a387c0d10bde1c3c3fa481b8166099a40cc5d304d1205e3b58320902b03ec30a829e90170dc48814809a19e080a402c5550b65200e01090708fff43ec87c47f9a14a428a0f4c27303d10d8e1b190808fef0f5c86347f1804643423f7c36921c10bde17b88b28fcf0d8c85847d18b2a42a208bc1a7022d1f1631f86628f87151c824437f86c60dfa28dc5090a350b5e1b382d684bb0da412e42d386ce0b4a18fc365063d1e061b1900886f70d8c1bd437986c60de21bbc36306ed12ee28584ba87d7143c1f546f58f021bd23bfc7810efd1dc63c087708ecf1e043b3474f8f021d3a387c7810e1d067e3e8819e8e431f4439047a98fa21ea23b9c7d10f851c363e8870c80171dcc00547358ee61cd2380c7730e011bb63e286ec8e0f1f1438347b38f8a1eca023c7f1008d1f763f887ee8f4f1fc43d3475b8ffe1d6a3dbc7ff0f6d03a640580e88fb7202c40447c190161f023cfc80b0f3d1db6405876c8fab205c3ea46f1902e1bc23d1c8170f451dae40b876a8ebb205c3ae47bd8fce1ef23aac7f90ea91c163fc87048f7720143dd4753900a1d4a394c8030e511b8e40186e28f5b200c3d646a390361a8a3ecc81d0d451f5e40c86a28fab205435146038fee180a297c7d90a5d1cae3eb852e8e531f5429747258fba14ba388c7db0a5d067e394819e8deb1cac0cf46f18e4a067a074c71101d1011e37a804680171bc400546ed8dda002a373c6e700151b8e371800aa24300e423d839686430d94190432386ca0c8a248c50d09210fa628783e887db143c1f6500b88c2402a1c6c1d50719426e2bb909aa23f071c85750c58b2a4312850c615214141e60e79078a0fb0d9483e50838a26420a135c03704d509a61b8826887fb145c1fe44cb8a26132a173c36f05cd0bae1b782ea85db0dbc176433f86da0cfa19cc36d06710cde1b6833689431454250449f8a2a127a24ec51509390ba61b782e8a0570db481544998a2a126224dc51509350e1e1b5838687130dac1c4438586d60e12291c5110a45134e28984d2899f144c26744cd8a261332268c51309a144762ac9098a23715748534d678a2a359a822c36f208940fe01c903ea23340b41d9511781e20452393c727033d)) (q (ReplayFast.packedGroup 6 0x1eb45ca8c45091a038c5d9c3a10a5610925cac56720ae0e841f3848d245e30fc61289b7076e129c4704a998d7648d40da849f06de0dac5588aa5091a237c32d8311151122e6021820908860db4356836f0d76194433186290cd611cc14d823111722ac45528a830ace1234073860107421094521c6eb0f2122e600f804300ba1bf43de84af172a0ac4576485b94e648d435681a70d7630545218a99117211e42918bb30c5219ac42d823115c12ece91a8479181e48dc1b7836b136e196c1888bae917329cc91a8a99182a1aec3568663183e22e48a582b5171922e61b58c1f0ca623141b688b9090a0db41b58347243e2f324d9c083246a1ad435681a7035e1aec81f912108ea198c2678523176626cc60a8c1f181e2eee32989b789ce137c4db49b3834e1ab429181af0d6a133c35d8663246a06d424f8bbb18aa311424689b30d5a1aec331836f06d648c25ddc0430d5a1aec3318209246a06d424f836f06d62eec627848d2462237a5ddc5670a86194c2c487df0dca415c1d083e7091a48bc61283b711c52ece0d386ad0a4606bc35a84cf0d76198c0da849f247d2d76021805d0dee1b942b389cb07421234627408594e602140418475035e1ad489084cf207e1ab41b786bb06e20dac3318b5d03fe0804009853707920bdc18a8bbb07aa2eca5aed03f010611d489086ad0d76198c0d38523035e1ad42679235036a127c5ae923f93de281450889ff13f2194c91dc48d136726cc26b89ae96bb08245ae5239975e12345db4b5d810248d40dc81a701b248e40648b5d16da2d945ba86ef8086159c24685430ca61bbc1d052398d5a1aec331836f06d620cc918c31124610216539808314e648d40428ab11532271400e92391562082411390b914d948e6021856700ba1bdc37283a1091a2a942398abb1397150c32990e4810b1aec5399235036a127c04289cb13dd2d0690585889397281401280810d5a1aec4e5815513fe11e42368a110cc627e43298a9f891a237a4e5ca05034e1ab40d786bb139627e42368473030628443318a9e9397110c0d381af091a038c437810703061c5423c87bb1422194c2574085804a1aec539844306da1ab41b7836b13962d0410492390086017437b86fd0e2e48ec04280db05322b2c118866b20522dea042c025020e0214371523b804a017437e871701c248fc0428106a473020491a81b90d5a069c35d8c1515c208c43358baf01b22d7432d80c91065302637186f696830db41b7837106d607fc10080150a720a84885830d15960a9c5684a9f8ca621da4e5d23506de0dc44e58201040e082401f8015153e151c0128b3b80ba2b9e37c872f03b52a7e1b6836f05620a645cd49cb86de0dac2b189cb182a2a7c1048223061a2efa54fc043004a017437b86e507421234622914b05622e6a4e5c539004a151c113885b139629e639981da9397010c01286ff00b9216e1b6836f05620a6c5c64083a46a06d41b6836f0d760dc48778397001a003c008801b007200d40ff8207041214dc29c856304a62a7c1e383c9080612d424f843d0106285c5278a43091a112c46740838d7606d424f843d06da0dbc1508b3b01062ac44e28a6d14f22a0c552854700860194073923903b5020e1b6836f0542020c0328ae713ba0ac44e54083887a274c5a08ae7091a112c041885a9677305454c8ae1171a30242a380e10c02112c0ed84270f661cca54fc36d06de0a840da86bb24762a7c033924324822b9c60a8b3b15c22e342a3859503b6127c396843d0e521804604524186da0dbc15081b50d76272c4e98a0513ba16542a3849f03b610f4396924113f1490e1b6836f054206d435d8ab114da29e454185470b2a127c0ed843d0e5a2a94920c6010e512b9e021836d06de0a845738acb247f0384371923d8dee0172573c04306da0dbc1508ae70dca1b8c1d080e301c22e46245843d17292b9e39681db0562151c5cd4a9f953e2b9c1588b90a477285c51782b1143948e63768732a46f1ad40d7847308f2133a91ac36f06e248ce2bb8051040d48c6918865b0cae31a2918cbbf0ca62f0a917c36f06e248b61e183c5245714dc0098206a453166c842522780260242912c3ef1149488e2b3839aa44312f4842521f82fe0d7290dc55b24354876304862ca43711e4807514b86da0dbc07d861505412ca62cd85b28e9f1d3c3ec4b1586da0dc49064abf86da0dc48a54a73957e29ca586c36d06d60d62539c36d06d60d645398b1506da0dbc16382ad16522c3490cc60b05352c462ac90be957f2afc1b7836d232e2c341b5835916520abc58a4abf96222afc90bc03721b1485623e817b0221484e00b8112a4230dbc1b58310a41f05ec8064b1183b208dc588520d80e2092a905c651062148262b380430741481e35686bb0cd548162b390d6a4071804900c0e7084947fe23b91fd81e2044a8fdc36d06de0a6c14c85350022078a8fbc60921d947d61b7836b061947c635686bb0cc52c46356836f0d760dac8f88b0d23ea2afc8fb8b2905522c448fcc663061d47d68f88b0d06de0dac15291f4a3ef47c4586836f06d6446c53982a723eb0c3458851f38aba078a8f8c36d06de0a6c14c91970a6a182c0088a7303c62ca41648abe8c770d3c3f3411f868e047c31d828d05e20b543f3875d0ee947be36881c50502449a8f6c6d50be9183e309860ea3d7) (ReplayFast.packedGroup 6 0x28ca926ca1b005a151423083910f0a1f843c587010f0640e432d8a35143642f43058a330562288489882092499496e30590c2a4ab14542899254a4b303bc86652578c1243aa92ac0f10875494e104913124a328841108a2ca49f05f427f524d8ab207841188a2d1386288c2b480411307161c4c1805aa497291c8808a22a49300bc0168a211436491e2ac9158a48b144c28b92438b360f0a902c5110a2613ea8a0c5450a2a145c9028a47220240d4511437d89e2021c0df86c506a20a048a0837c91ff136447f516b8cfe052c19e5155a2aa45aa439c87109b221ca920c6d50cd548fe2a2865b0432162211fc22d047d48e632985848edb1db41904c9b99360acc15a8c869937322c1648c9aa46f1eb43895231884a001c1d0522f94861082915c6530955487e2ce85baa403166c1e351fb8b62160a8dcc5a70791455e27d81410a0941c627d8505207b05042694da19ace0a72636c56700860e7a5bfc5931b412d2616c8204960715a40f74af98ace1622579c7390dcd2bb60308087020d2b6e16c829c95af01ec03e833c959719348dc4a9383da0a1c3aa873a951f00c408a8a6d802e025a517ca2f055629b2541c20b03b529b65868a3694cf12f48764a61805e472243dcb0d10f5293e1e78a60942f039c300842690f70844129887b16fe0ac45474a058aaa18d243dc21104a621ea4dfc59b0b75260e13c81ec90f70b0c1558a828423094c5658b0d042229b41568ad68423094c50e8211161a2b5c5688acb06962b6c56b82af1606260c43d89bf08ee11f45768af301ce2b6c041836f06d60c3418882090ca22be42b490d70fbe1eb426f8426937f0db44a549838062110c223845915da2bcc078903c90f700c41b6836f0c020a3c1498aed08ee03c44c1811508b205ec57942d1897a0f12029c053003108ce379878a84232b2c04182d105de079c1b78ac90466084443d4253940a094c1b6836f06d6465c14d860b06b22c0c53682c715ad094e1b6836f15560a6c29a8253217e299a129c36d06de0a6c29a8aa504a642fc50b425386da0dbc14c829b0a6a14ec1b8801704a617dc5278b49137e42fc51e49bf88d642fc0418a250b2626fc52c87f10ad241c2527caab140a2a4c6368a4f14c20db41b7829b0a6a42fa527d14b01062afc5888a4f144a114c8fd8209137e296451580410fe215a412b8783207207b25a4ca051692153c2a48adb18db28f45888bf8969328141b6836f1692152c90c8a939606299c5888c6c940b0a2c54985530aa2281289fc011002e024a634c0130125313e0088c39802e0242558c45307212a4e5528a9315622aac1648c6896930a2c5024aa586da0dbc8cb4a9386da0dbc8cb8a9322962d245528447005e0e443c587350f8629f25a4ca93005e020c2b4914b06da0dbc1b882c905320a6c06d80170bee14ec305825314ce2d24627845518721f0c5ba4c398e5a1eb439484270b26165425a8c6d245230e2549c28b06da0dbc8cb8a0505922a4a82bc7e90b0d41262b38586988b182421e4c3f88fe044a612c179012d307e84f8390982b00bc89f81da981f008c1c8909f00b52ffe3c98710979b165482490c497871c0402e4bb7801a07925d7c5370b752e961b6836f06e22e1e126922b049529ce37f8a988107020c5c38a72973f242413a890e821f05f40874b958bc2161a5c8c59b21192e362aa862c970f48d41d94b7b8cd618ba59dc5b3165f14ec3174b2d81921b8c381808895c3003400a8112958b19443184a9980860172544c36d06de0dc4505c29b053214e400a8206940b0db41b78bff24322e1a4ffc04313f3008459d49f58f1627be39a81da93a7169c03e8252847f17a42c3408394e648d41b6836f06e2020c298853f0a6614d42af855b0aae08041038209007e004c00a82530542274c1c9823f183e31a45d28b0318da2d242b380210b26076c39686e50e520e84300848b087a313a11fc36d06de0a841b88253047e2e345658b9b165a2e7c2b380210b26076c39686e50e520e842fc8b90847f0db41b782a10bf627d411f865306da0dc4129856710b6162456289ef0fbd27d61598af893df159c372872920ae16542c983e7078e30ca4e9ca11141627bc50289d313ba164c2b389b38ca617ec8be85889173455c2c348b78b261ca242dc02121c908fe5708b8d0566307a042c011072d020e5399235036a0db4356836f0d760dc41b58083093e02140ff820123ea00fc00980150a6e14e42b1866b04a60a8417b8b2f16f62ebc4f1885b176e48e4300823e90b711d42398a89056a2f0a11fc44307421e543c886eb047e2a2423a9201176d08fe1b68371003e038400588b7047e22a2042ca730106021435d9235036a127c22182091366216c45c89c5140a2a64508847308f248dc4fc89c501c612344ff85671556277430084250f5e41441cd83e7245e27d45aec4b711b12aae1b6836f24312a662b385430ca616243ef87ad056a27748a589f9091a038c2fc84249173020c4d982090d6a1ab40d381af008622e454c8b5d1562285c55d85670a86194c2c487df0dca415c1d083e7091a2a948a5846d1506148c55585fb136e1ca4268858f21192d761b7836b16ba0c441b7836b20522efa5aec209003e272c5ae8a6722962e9415890bf16052a6645c820908861ab40d3847308f248dc2918a99003e010c02e86f70dca))) (q (q (ReplayFast.packedGroup 6 0x2902343c541116d09ae9549285135e2ad45ec826b006e1aac0d490d90d120e2c343426b8d7a1acc0dd81b102f242fc860826b04da0d841af85330a6a0c148668637002e44ca5ecca5714ca1a0c90b8a6a8d1331c4630868917bd2ad635581a917b215748438ab524be42fc51a525f836e1ae4317860b24bd2f665ec86ab035229ac6388c610d122f7c0bc908706c12f6635581a9210e1a1e5ec86830d0e29949588bdc97b3295c62e868517b24ac60bc8360a55b0a7419f52a9a50a26bc289851714362ae45579097254f0f4c5515285935e491c5888a1a8b0b45f42c2527b841242e2927c46f24ad48e610481e28b5b16b42c1517582fa140286bd17521ad2a4e12b8a92986f145428b85690ace30725b9c0170219200e02088029563061c08648b99172076a4d7c9af248a020435e86ab0bea4a124d7c0a7135e49ec61b8547004e2ac45b99275240a1ccc3c4844308f60e445f483d717f92dce4d7927b186e2ac45b183d716e52ac691c8ab1249e2d541628b79055649f45a7524f8a22144c9274ab1a472009c053854724ea1ccc3c492a9253630c41e88c27156230f291ccc19004e029c2a3844308fa4ac42f092a7044249d4399872f0f121f841c892932472300a955c0ef021949d601387c2986f26bc93d8c3700524ab493a52a9a53630645f680a70d561ae461886631806194c22488d6a4eb00a400d9275255200a41eb8be8a55311ec95283d715d54a962af90ee90bb1454289885ca4eb4aa45804c37a4f64a949558c3724ea2c02954cbfd08f64aa293ac03703ca157c93a52aba5564ac60409285837614440d4851725094aae4d785e1255649ec05392ad07a22bac2ac80372536309c22992310a86078c32982090b0a4abe8ba8390a55b30649238adea55726bc93d92a525564ab46188c3ca55b0f4460c8c3118054aae580921718e14a9693d89af014e1af435585ab0bea4a94955847d07ae30f2955c3d7253602040dd85150352144c6138b630bd203644fb80c910b94a9635e86ab0b5617d405389af24f64a6c95283d7184e2bac5b180370bd24aa45f4845312c94aa62af8396a54f2d6c1e88b62a54b26bc93d847b07ae0f745f448658ad2010410d81ec90bb2174432841510c141562a39054a547151c0ed52a18a2a145c0218041183b30748808b26a53f05f4288851308fa13fa94ec59d04a14a6e2389254a53315a42b3929795864404572527d8c1611f4502527b935e2a8c93e927b014e1aac35c9281157a48143318653252b11b44cd848d15514a06288851308f213ea93eca9d24fa0ec454b441f8dc6107c394527d87a22a8a93dc3d1152d26be4d7928097ef145428b85690ace29dc8808a9c935f49f493d89af07aa2fda91dc6530cb62f125fbc0a7187a48ec3298bf6a4771aac35c866297ef2fdc61385110a2a144c1d8923b180d48c628a85170ad2159c58e9101180d46068c083ea8a5314b42949230a527145428b85690ace4a3658c910117c526be93d928d014e145428b89ed003a26bc58c9291a2020eca4d7cc030ca6150c2b489aea51f0104871528d87b649f2945c5150a2e2cac8808c22a4fb49ec615928b24fa029c63085430d561ae45fb8c430cc6194c94485150a2e266c2468c1322022c8450189af8082086c871499b8a2a144c28b89af076e266a945c01d1405441e01c9106a513145428b85690ace4a0e5909101182549ee940903f24f64a0c93e52878082280a942c0d908214a0e1ea927ba4f630aa940caaf07aa2a8a93fc22114fd49f61e88bf0a4f70f6c5f452798c1649de077829ea4eb0f445fe527385b24092938c5130a2e425a937c6e50f5a1094211852b076e0e6a932c5110a261402928c60b0c694726022856d073d319e21d90eb002a14e48554c598a6a0212624c47324ad2ebe2988bae98631444289847d09f530662ab912097ef11d492a4afd8076079255ac6ab0d7219aa52ec5130a2e01f42d383ca90e3182c14f40a78a2631642888501029e13ec22180a7248a30c4438847908fa11bc5fb8ab518920f4401680e314ba041c38b87871622472457e48e38a22144c47183b724c9238e288851711c5029e2888c590a2613ec9288c67014e2fdc2368c1918911f5e2898517078a0f0c0078533072d029e3eb83cf1861029605280a70dc521c692886ab0a221ae428b866310e20edc471c8cb094e2332438c5110a26238492886ab0d72198c471486d8a26145c43883b710d931669358c58a4db157485f526b8a22144c44d84d9113949a628a85132141499e1928356983312341d88c18a4cb2384471c4a711c5498e43984e309d623825bdc60b16f549868439028a4bf0ba481450bba176041a83ec4ad0f761e123ebc5130a2e425c9228a5d07ba319a33ac6750fae41f21bcc6d106f1494628a8898a49300740648ae795ce01828a0d24922821944926c555217a14ec2dd5141a49a497c924925114ba45043f187890fe2270a92fc443088e4954529525194ba082488d9250a4932974535845f0ca6492292ec5150a2617dc2fc8a5324a703c422052498a8a494c8a087e30f1249241c8524d94ba151450d802d08c20e443c287e1249a29ac329914104120b248988a20a49b286c52e8461249a1944016854507221e143f092532281493650d802d0a8a11841c887850fc249348a08209217a44c43058a210562) (ReplayFast.packedGroup 6 0xecc23c89b7251127ce0db86b916360bac855801505391be69348b0f0ace15a435586b913ea03fc37c928b0cc6194c16488d7155e121c1d88bf68df327d42b4856724d22ad40718b0f0ac6182c53c82c3155e49b41a0801f01fe06a40d886890302054c433810704621c5458d86f913e529e62b4856724d22ad44fa80e3003e158c28a8517184a440485589f314f22c5c01f80150dee1a24371829f00ca0c945844c258d7a06ec58d8bcf05b20a7414d8015064a419c1034a798ad2159c9348ab501c6007c2b185150a2e440485589f3162e00fc00a86f70dc60a7c1928b0900d649c491849f58ace15a429289af082a14a43d98689155e03bc018802113ea4a2c53c8b0f0f121fc461f929293eb10545578021186e14a458789f50fe24a4c341928908f648124fac52513e92bae28a851715d5303615f82c117752fde58d8bd9846242e24ded28b24ae2ad24ddc5150a2e26f488089ba977710545574b958df21c525c7cbcf22022c5a589c17b09f92c3e2b3856908862c4c9459257161e2ad422392929627159c2b4844908b6118c55a9289253614a2587c4430ace15a492b8ab5089611144d7928924361a22575cb8f22022c3a55ac5150a2e2c7c8808c0c93e742ac01f805c93a3145428b89f322022742558c0310a2a145c88090ab162e004c612492d8a2a145c5d8910116251ece2c1885d082a029c2b48567155e4a2c3d982b3161d1ece05385150a2e44042b382b3171d1a2628a85172495160e4d780a70a2a145c34485690ace492c05386890ad221742b3928b0b0614a40778031125a19b435981b1067a465c16c87b2925b029c2b4856725161674558807104a20c943d9c2c5162d1a2605385830a8e14a4077926910ba26bc35e81bb0a261a245358c53006248a461e892d1656083c086811302f205ec2218c61096e1ecc526c26d23511ece9348c530d6606c45a5833d0b2a0a7c2fb87290e221cb43d981db0006109a496c03101de1acc0d882d9156229348cb468990ba1aac35c892d0cc614a416c86370a6a14ec8cb86b303621a2419e8ab502f216dc563c40f01292ad629489af0d5645045208039232e03bc188902b02191a2629482d9232e03bc4d781a903620c945588689228229040c3911095630b6431b853b156a46a250dd0390ded24b650d8529125a2ac4563492d90ba029c35585110d72144c496866317752b1e07786b3036200c40868179067a0a7c55cc53b0a6a16ea558c52901de26bc0d481b10b3a46a4126824f0d120c940078ab08b0714a442e8415135e029c35e81bb14422c1c55785830b3a46a41368ab580e20944192803101de1aac0d486b905b20e2c00c81f323f12abe28a85172531160e289922915d62b1c2ca854324d22bc42fc87290fbe194c2c185e10b712a8e12b87d090bb14a420a89af0a2621745109229207e30c45758adf079a2bda53fc071049d286e35e81bb04d9217629480a710ba40fc6188bf1005e26246218547088e0e443c587350f862daa496c529135e1a2452b485d814e151c29489af0a26217445b9229143624b45f4802f089a0e443c587350a2648a43e18b629437144c91484d51312286c5f64a6582f24032496c85d096e105405385110a2a144c28b83b3220208dc53d892d079a24bc2538a6494f708841078b0a94cb151c9498b5b13da2c641108021251d2936336833c948f291c15282b71705291e5d482ab16f928a638087949437310c1e68c26931311dc92a48b7a282290242ed03f0a5310544d780a7143629c442e8ab9116e14a24c0c2d9053522de2a388b7152e00bc4c0878b0e6a1f0c53f49818a2648a45148aa2916f144c9148aa30a2a45cc90d8473155e2aa425b83b1153a123446c4529957a14a428989af1436217455c92291546029c20a8a710a8e2fdc4c48a97005e26042998535148e0e443c188b70e51291e221845321d62aa24c0ca71005e2af4294851324522a8c2a3898114530e441e68443240a2aba4c0c51324522a8c2a38bf70f061e1439487e10b2a260453d4989935e286c42e8ab9157a144c9148aa3014e1aac28886b922e6198c1d88653153a26dc94a8aae9303151c5fb859d24fe2e542db48b78b2a29ec038825105660b1445b8a8690bb1054538898910ba2af429480a717ee151c39587e113012696289851700e60f2a4c4c5910b262a8c52e8a7a93032fdc4e4823f14fd21764d78a1b10ba2a5c90d8aaf24e24a9a42ec5130a2e217245bc325152110561358415116e2c4455c48b784d6260445b8a96930310544bec55f217d22de1358517082a144c42ed097079e2a8a294c5150a2617e42fd8aa921422a1a135c26b082a05ec288851309fa09ac20a817b006614a485f80970a62004c855452988f60eca20ac26b135e029c50d868914ca150420a8a47242e29ac92e885d0ca614a42f48a2c90bb485c53580a7082a291c94d8a530d56145435c86630ca6123422489a4882b1a24532929b14a6029c35e81bb0d5614540d485130a2e440451188b7145229ac94f838b145a17d413680d90bd2262442e827512fe25f420a89809453145c28a9101144622dc28885130d0a13fc0be8a3a916f15a42a0847d14d6194c92e88b70fbe47ea45bc5690a821ca434385911452297452640d3838e034a294c5672536294c221848d0b061f7c37287ad0a521ca2344d1411832)) (q (ReplayFast.packedGroup 6 0x90a58fc46107212c762a78390963712f41e4410f806e043a58cc64d23292c2627b8b08962f18e416a4b0f80e201b48334b0b8a3646641f64b0988562ad257ec6cf0b6242a48ce4aeb802e004406b817501212ad60a084ce955f1adc3588617060129e60d581a30305288e35f86b70a2a049c24f89f3809606f20fbc1f705d526ee114822f1ca926a60e580ad03792696232846b1c55266e4cd82b3056238724cdcddf05923d924cac9951efa0b246f3499585660ac471949898c1e0a7a496c517016206f2481c90307b20f3c7d749039f4a0f4c7d148ffa04e239a166c28d0599238e2ea853c86c71b4c1b148d7814617141f648c783aa468a442c07104a10e260e6838890ff112c23184611806495c5f648738386057221dcc59087521be61e8a5d16951ece11891308b930b2415a8ace89c3172462484e10f664a0462147b389c202943d985c9054a123428a81a903624a0481f8529030621bc52b8025010e280c02183a114520162270c0a50f6617242888515035206c428984d510e6123481f818310fe13a427089ac90ff144428a85131206135c482487389aa1ecc2e48c49035206c452989af01fe060c0aa85110a2621ca3d9c5c9014a312490d903f0a52231c4fe801f10fe22149388c27083a1aac35c88e30ca219ac5ec8af10f66151c87248c79892486c43f848d110b144428a851311b2135c46d487fa4e214542898517188630ac24688d9076e2322436d0d707212176305862e8faf23fc48047b395e208845b347938aba08c40f1468980020e4220ec41d0b9302942bec399076510762e48b1d014a1aac35c868914461074590921b0af910763448a230b922c7420e917307a62c9a20ec5c9163a029428a8513083a11cc58f848d16b9107635585110d72144c331841d136d1a262e48b1d035206c404089af01fe1a24590818302aa21b2344c5c9163a029435586b9250215f69028663083a11b42be899a8b9302941528a5d161249c451189af010a17249228b270a82164c34487d708f211b45958b1f01c612342fc86f98a5e1092344d245164e49c451183dd163117269388a23135e03fc5908511035206c428992711446060c0aa88728afb123458f441d8ca62caa042c085083a11842318c02883b112c042844324ae11845f64085810a110c29a90eb0ab648142e440858886029428a8513083a15f48078689010a10ea344c68913fa115c9408a148d1303fc639868908962bc2344c043054a151c1138a9921ca1bdc37284a5074117262e48c6108ae310a2e4c46908a2314a2c1c7930e6515f6221857d24ae11742318c608afb11742258c428a0f007c54c441d888643ba052c0a50a8a29e429f858315fa1f0a052c5830f8602941ddc03b209902962c187c30766145c28a910114f20eec052885c87772c44922868907a22c72052c5170a2a0ecc8808a79014a110c4e887f10f0a1f84152823f161502962c187c3254a0ecc2c187c3082a2744152887f156a1ecc1dd803b01490eee2c187c3082a15f4945855d0f6621fc55a89d1054a0e5c052ca790fe21e0c3c5871b0df2274400f89bb0a22145428385130a2e233c46988c711a2041c20e848f014a1ca409981c3077617248c0457d90fe2ad42c187c3082a115c28b8515220227442be822d161521fe28a851318cd15f6329857d0c32145c28a91010d561ae433182a50b12145c4ca85131352274415287df0fc61ca43c483bb0fe22c743eb8a788f87145428b92968b071f0c945887f13a20a94442885d05660b2415f8aeb0b0624b2442c0210a8e08fc44287e490bb145428b8c1c8f8721fc4e880210f8614a44f9885d08fe29e43f8878b110b1cd482a487f8a2a145c5b09101161521763e189d1044e14a44f9885d03b2145428b887f220240fc1d9487f8d7a1aac2fa8237164e17a449547c393a2089c15e892d13122ad42a381d9054a144428a85130a2e0ac457582c30c161f0c8808b0b046e4924442887f110e220c34484a7083a16243ef87290b1e0eec55747c391ae274401082270a8e2c6c5b08c2505b2492429b829b0d12269418c8325180e2cf43e18ab1a15a43124c4c5150a2642845758ab12516262415885289563145428990a105662baa557c9a5163929e628a8517251927d6077811493e726bc34485290a22145428985170886495455a89f3220227d45f1844d1626304a4fac5290886495455a903f13e927ce294844324aa2ad44f989f588924a2a4f9c5290886495455a89af0d12144428989f3163211345898b2093e7110c4dec55b201d1be607180e10df22ad430a8aea91af145428b8b8e8f67110c231844b13791be628a851301b6038c2208ab48afb145428985f90bf62ad48508aea854b15a42b389d10ace158c58782a50412089c116857d155e1be48558b608df3105407f90b90d56145435c8513001a00540f185350aba1104331848711ad0a962b385690ac61be457582a5163642ac00687b3056a0ac494590d9155d1ece2b185690ace0a9458d86f915d626bc20a85290d122abc1558ab0854b15a42b386f915d60a9449685150a2e44044f98aaf05620acc15585290f664a2c5e78c37253e4a2481f83d9252527ce28b8515220208c485c83b2854b0a941538bba8df32c3c2b385690ac61aac28885150d72144c28b86f9125a19ac606865b11ae4a2c30589f32202) (ReplayFast.packedGroup 6 0x9fc2c088509a3b246c41b86211b4e032468e4eb38aba39f635486b70cc539d629985310bbe242413c883701620362738c22d219139567ef8ecf1b4e347410a80c91a8938ee35486b71aff198c18b422ba36a08aa67bc12903e20baa30dccf70c35352e29985310d7e36f406c892d015e177a67bcebd079e3a4a30dc3dd1a791616382873a86eb0dd4422827d106d0dd613f8281121d08ae1158fbf0c36161435483871f3e0dd435b86a90cca324a30dc55d1d4116161158fbf0b0a186c7504ad7868e24d240dc0af04cd186e8038d1903ba08c429a881b069e186a40dc6a9071644240e8881b1a6e369406483531069206e0d281a11d9a1ac41338ee7067a095c1a589348c370b1c15786211c623dec4ae83090c6d16161158fbf1d4243ac80382c71c610d2676682131a3108ae11585e9113d098e13a893c84571aa413183870d6e08ac73e8e7106ea19ac32d895c84571aa41c385330d6e157c2ae86650456206c62c8ad7047231641a786b112ba0d4c31088f11b0a41548d6422b8d6e1aa42ae8665070e0d242c2861b045646ec48d4c93a376257262cc34f0696252240dcfc31f061954450422b842a08ac75a461b8aba1adc354866506921ac47d1833d218a08ac1168cf08b0b31242c2858104fa25722c2c90f068e24321a4cfc31f061954115891a84c70d242c282628b5f35fc1e78d7a8b0b17a429985850b5e156c826861a8f1f1e3c74083d71a691e3e1ee83cf1a7116be2d785330ac23b0c3428ad71d2e0f5c6a0878f046d16be29986a90b5e156c624861b9cea0f741e78d331d7a39da2d7c6a90d6e31246a545858bd20824299853f0abe1574118904d0b5e161462c8ad70a7e17a42d78585103631622c2cfab1d6e186c31085690b0931662d783cf1d7233dc7da85690c3645f411f48ef98b23ea2131c34904c623bc4a7823698cf01c4049494f8a6a14cc29886b11caa0b6414e80150286081c130833c91df098c11b8e7d0a6a14cc3548c671c8e2604734831b069e0d4c4a4910911dd1e3e358803520aa327a131c5330abe157411881dd0f1e253c6498ad704c638ec6838d1107a2321271dc1dd0abe1574118878f129e324c131853315ae14d471d8fdf1b1e3f2c15782c7003a03240338f591c2e18dc07782cf1606433439e814f0e0e022271dc0410a6a361415782c71c760f446b78d2d0c6e03bc1678b0302261cf422187890fe138ee104853f1b3203243138c0e9b8f100c2ef4dbd834206b406c4d859fbe3fe41e88da684c714d429986b10d7a327c038824f012e024c131813f01ae3612649c535103636f46498dc71c760f447ef82af058e3d6493b8e169c77369c15782c71ade49dc6964c939a3a0abc1638ce124ee324a40dc5330a620fc486f85df10360f1a6e3c5350a66221475e8dbd1c763ba415782c71dae49dc6e34e3b84ae2a8c81d88649b7b3fe415782c71eda49dc710494f8d6214d429986bd1d9e3b044a78ad71d8e0f441e68d491d96327c038824f012e098c09f81751b0b0cec8d782db19ff03cc14e4c9f867a46b40a38096929f0abc1638eb324ee36f23c7c1dd0abe08241778fa90f1e33f4299894f1dc2327c56b8fb307a23614038824f0126095405f8d44993f221486f8c599b0a0f447d9494f84ae43bc6a2873b017e03243a28d850fa2024c0398fb28693316467f85e9123208541168c9f1e96156c29986a90692253c8938e3a86930d241a1902711ed38ee71c83cf15ae38ea7a5c68519513b0e35486b71a9739fc331865312e933fe62c8cff045a329a6a2c0230082219450dca1b00b52b5e35883f115ae0f1a67fcc591e9639f2669c1cb03013166354855d0abe31642f48cd31e96312410a8685224e3b0c1ee90c11a95334e62c85e90abe14cc48c8215045a334c75b83cf07ba3ae475e8d4499a743ac2ae9127187e33fc64782b519a53af61f8908c98b31aa42ae90eb1d7a3d2c10a8c591892449c76782c71b79316675e8f4b045a4324354855d1e9609f42c086b7224e3164331895c9e971aa41a783531e95431688a890d034204fc1c590c4a22b0d1c1a68f4b921e44244754ebda22a24642af8fa90a6215747e190eb1c1600b429f846b07221e0c88a90390a663d2c75e90ef04aa09e42ef8403106d3d2e8758e0b0aba3f0c8938c3f056a3d2a893c5350a661ac47d18e55067a0b6407b829ca22b08b467e504d8d524132888c25504c21f44723504da09a3122877c86519f93e8e29985311f4543ae01b81dea1af072c06c50c591d60d4448750ad84f6256a82ac26114fd41361a7835312b640ac47b4c49929e31241a39027a212256a4c1c0410f061e2c3c290390e021f844c14faf84f2161a7d1c2610406004c1274e558d620ce419d826100f2093a633c261049931661c59109189209fc0e88835069a210a624d1d111ed30fe29a853105b22d2400a82a0987b02dc8c6470f84f21c3a61bc1c5224d28be1298a2e9863087c924423f8a8208fa613c4d9236d30960e191ce983b117c58e48ff8ffa23fa609c02703b530362a29114980f15a491f4bf78152458a09cc13922792f8e0e3913697b31b7484341f7824a07da43fc44310fd2eee01090549607086c5814131869a04c23c0c6d30f0109ae07f826a964b11dc8fb441d883a2c925c7c35916c30d8409f833e96bb392c10e822b19492cf60328b278b26)))) (q (q (q (ReplayFast.packedGroup 6 0x16c427385ed0fda1fcc3b087cf0f52475c28d8955032216f41f646938c421b1438f872105f2204486e86930d3242b28b1c02b03b5205e2d886c50ce6139c85891eb1c5a063440382b1102d450605781cb011602340fd830ca26716c42f641fb8d7e1af481791af037a450c09d81fb00310fb689983eca27b1354463513789d62bf2899c399093d449e76b889ea11f1ac435e86a90d6e3954405415f89d64674847815ea22b231c48b50ad8bd219726bfcd7f1232213c138893c86eb0dd448c90ad109d3a3e0bf83609b673a3c6d982b51cbd3a5603980929d0f20541764d3f9d0e34fc1e88e94a223052c19f50c5806a409a82ac0510405325e64b8215194939560268e549c8f17a46db42678166099a39bc56910ca1cdc2c34ca9993632a2722c8e509522352499c14b02820d7a420c327053d186e70a89a51c650a3e35486b70cd508ae006922680a7227c029822b051e1aa47d0838d04763e0c862428f84763b32115c05304560a3c30d4801963215ee450889d07f3129c44c428f87020dcc299853120aa082411b828f017e352c20185df1d7a095413082830ea21d041fc85e91c8a1f4474943f9a2223a52147d055046e0c2c18283810a6a14cc29f8531114220042ef820712660fe41f8800d00263ae41278093051e17a474983d71a790a3e7508e691c8e3a542bd828f051a2f32400c2ef20aa0c2c1c08305114208dc10483730a6a09542ee826104ca3ae442085e9194a399c72288011a7a032459e82830ea61d0a400cee91b6a225444788230c720ad4400855b1d45210629a8305070208dc1328eb904c2177412a820906e6329c7348e47082243bc69f80c910820a0c14687510e824352877c09502fe231a400c6cb0ac20ecc30c83990cba235c3d48800a18b14cc29885df080635fe6bf827304fe20fa82ac5b1194e3a8411688789dd300c4774504d911a09cc43c503ba07607b272ac2df040935fe41b82791211186e11580530c360a5411b85330a62100c2ef81f107eb14d41b08e5507e9186e14a82ef068214cc35486b7209a3a8430d8e850ab635fa826c5e90bd6329c116840d121e245c0e487810efa1f3c821c4e70a3541061eb83eaa04f01bc0b380969ff3208c13c888c926724cc13c88409fe7224c13b888c9f8709dc49f4f7b8dca0e82773c32b04a1014e029889e9daf208c13f88789aef35dc7c64ecf85fa224a766c87904fa224a4a0c94104fa242a6bbc3dd1aed3ae635f86bd053a0a6c19380f303793ace03183c680a716c40294c9382fa0442133c07104cd19b60bf848887eb072c6a5429591260a0441141f783ee09dc13e890883ef243c139893680a708ac649889f00a63e7c2ae86b7200e14d42998531052a07741fa82a905823dec71880ef24ee478414e9043064e19b40fb91790032177c1f8807e87eb15741fa8da51a3230e6064882287eb1adc354866507ea421c0e6809487eb3b5c80342959f3e077c01b82c11c61014e029855d200e188473e897480a73ae468c81dd046208242ae9007208230e402983811a9602fc76680410a7e3b3a029cc391d72077411885330a621adc7e18dbd1a96068c0d281cb06ae3acc77383110bbe0bb414a83f107ea0c9403f80529f8730e475c8d1904623b34020855d200e410405f82090a7e303c221846b1c6205e40884ecf81aa3b0c718846b181d3b0e35f86bd02f2347a61cceb91a3208c4766804103ba08242ae9007208214d429f8c391b4a0324767830b1d862142767c209200e39f47678ec38c46303a61cd0071d860c147748e3118720ad47bd4c3985360a741aa8c389d87401c73e8ed69d73157480385310d521adc87581df218238c40068da51a32032475c8d4b03a235fa75cc83704260ad47668b491ef5352e6a58dc783660362649cc93113d34763f4805a992708ac68e86b70aba1aa43328c931f42157c29985311d723b0c6e382391b7a1aa47d0855d0d6e19942af85350a661ac42ee80af04c207c406c9029039635e41ab833f053a406c00b83c69d87077c761800f0b02243c17e84031af20f1c80d4eb98d52324c7d085350a6614c486082391d72371a7d0c1d1210d3b0e4ae827d1235324e354855f0aba3b0c649838d0d6e1994450841107e2361432a901b1af13e0e2ee84109927157435b86a90cca324a767c95d05022142761c55d0d6e1aa43328ec319273b1c7d08c9305020bf44284ec3a10e05cc04a4eb983e2395613086b10d7a1aa435b835906c204fc0b98eb91015347611585330a623b3c1c08ec31a3a41d406c83f90bbd347668e830b046215742af85330a6239542ef8f830ca60fc46c24f83a326214272ac55d0abe095472a865311413db627c84109d8708ac68e8ecf06163b0c68e81dd046214cc2988dc70a66206c442807106aa025a7a5c62112cd3b0e73a8ec29dd305e4770cc3902193b3e1158d1d046215742af85330a621adc7678eb31dc2371c773c81b015e036418881a30396499c1764ee19d6a095472a8ed79dae0a047654ed78c422572767c22b1d660d840bf8ec39d8e3b0a765c62110a13b1e31088a09d8715742af85331fbe40141e68ebd1ff13ae667f833e9d6b3ad413c827710893ad649b8281107d39d60bf80949c7725444ab84df076e3fca68ec55d0a6243040ef800d1c760e0468e82031ce239d268eceb30aba430471d90751a3a) (ReplayFast.packedGroup 6 0x7c408b40538b6a266c02988a0897305fc2804053913a326c01385b521a61adc62486a90bba322425c81d1015e0e2c83a83410762014c5ae842d0906121c26a817f0c322bf443444b98a121b2c2df86b716ba10b424e811903562254447882306ce18e40e380a311ae2c2c3d587a709aa1bd435190830972226a64dc3991913009c86986b714122d765ae889698930c1467b4ae782d2025a40bc81703f516d62e9889f0b6a3b3252fc3af009e0bb247fc8ff112d16d6573840d0b6a2b9c3548fa1004e1adc44e90d314be009c18988a107f2359c21690d28b6b16d42068ae697ef225c08288688b6b2b9c43c85d3113e227444b86a91f422e7c183802703c2128c44c80270bb6175c29e85d30d521adc33186090b6a1264816893b0b6243225cfc89711422d76254889c95cf174c8934a5f8c52198a504c42d093127be29e842d1acd08a65ae82291c9524fe4288275127d057e0af884c92d702f40de48f7893e23dc24c47a580ea093a09cc1390f4a2fda067c221041632ca013c0cf081e009a49dc22d0426087c71f43b98abe15747ef40cf9046033c01385d304e3223413a889282bf256413a893a825f0c9412640cf819e208a081c2ef0475033e138802712d6033c205889c819f266c45086a9038e1b34067886922ba40ac1a088910ce6139c8c790dc819f266c45086cd038e174444a80a1041216fc04384e90a362c2c3e387c90f9a1e8c38e870b22c2033c1dc804306a6057c09781030dc61bdc54c499b8d521adc13dc30b0cd509c601385d3111909be138827b108a09bc41f427b906e09c65cf827b04e224da4cac12905d925ae01385d312ab255443c495b843e36d24aac82304e222324a8c4eb233a0d4c854426784ce450a33ac3670ce922be457851a929f0c1c3324817845a087c40b4947932a205e40b893d1d45250602192091452016a0fdc1fb195124f615a82c91ccd009e2dc8026846b0c4411a48f7824610fa476ce85043e3412427cc0900b51b4e36990a2902f26546da480b933636ca1f6c23703e20c4411d42639d6a213c131895a83ef0fb40fb895b04de24f23f9c893111a09dc44f43f59a3a41220c8c6e90255014e0188ec2804f227c02981d9004e064411d82ef046e103405f82090a7e1aa435b87f306e609dc36887ed102e23b444e888d101607241bd877d0f9e198c28d855b0c560fd444b845919e923b60c8805303b208dc11d87f304ee205c1b98310902f07c4446480b8682253c62c47f380a607640c8823b0fe60c2c44947f38322009c2068053113a14fc10480bf0fda14cc29888a1080612a42ef889704aa0e4c14187530e5e076c2d8802f1a0d1fb60108ae68fa703dc0de4731a03635e46b883cf1ae50ea668c8d0f07ae320a18ec2771275050e0a58143087d09060108bbb008641b2013c05303221fb4013889e819704a41754027852a009c2ee83e70412076429a853f0a6208ec11b8305040e003400a83a9053a0ecc1c980cb02261e5463989ee8197156c1c9811303f62654636899a804f14cc29885df04aa0a541b9820903b214fc11d8237060a098401385e9102e1cb439887410eaa23b46a885930fe5009e29985310bbe095413281e706e614d429f86b10d7a1aa42df86b7004e076c39687310e821d5414184112166075475c8241018603240658a09141a1f4c67090d50fa20c7468883c700f623dc405424184c2095435886bd0d5216fc35b8a63190a297c6a98d6f018a03343e88d99078e018c03d824110160c7447bc11923022252476c25504c20a0c59e80c9197d205e0ed8c130042320a3f9cb3d0fa2090c7598d96804f00840138c848fdb0644029871f03b214c411d8237060a1fcc3f682068fe71afc35e86a9001a004c024804d011e44240e690468fdb1aa42ee8095082243bc88447d39982098465a471f852a227a0c8d12703221c7c0e88d4a8f030fe4450477f9fea36941e88fda8e4703dc420471f9d9a227a34cc1c106a21f9a1f6c1f712310d36099872323350646893840d0322227a0fdc1d9193632541588ce2832321e4139819100a6087c1058221224e14c42df81fb069a23b41f6893a869b1aa40e8838b1f4221a429985dd211a14c4358834d0a0a140449984d3211e11c42378c89059232da1a6c533211a0d0410e834d12c21dcc4b6434d89d6344a10ec93309a107ee35481d107160d04815808b02ce05fc0bc81fb126a205c49d41fb83a21aa47d080af211e474a0c8c05310f208740ec8e4b113e06440298879043e082c893827d03ee07ec8a088f1068207dc2ee895103a614c41ae85b10ee6255c0a5908f196907ee893805310f208840c8827d03a6087c105821d03b207ec478827d03ee17744a885330d320d344a48ebd0b6232d46888fa3076e45ac4ab46998b6247320fdc6c503ee177405785330d7e1af42df808b011a07ec84689410b6217b43f6876123ae25542de81bd02d2050471d419180a621e4105821d224e06444ad897104de0724369893d0d320d041bd877d0f9e45048ce88f68d331b4c0e4869911ee0d4427590a28d3309bc49e80af0da6072435e86a90396022c04681fb128e139c28d87cb0fa61d843bf91d70f0225ac62485bd235d06461058221043a09f44ac819111e216fc1f6c6cf233a1f343ee9132832307dc2ee89510d9e02bc2df86b70396022c04681fb1282)) (q (ReplayFast.packedGroup 6 0x42a61b786430d81429603e91b8a02340441034db19b620b241598ddc9adb34ec1598d6ca147192424f508f865a46826d8cdb1056a3972842c60f053541be4528ff3078d41b679b8f2907ae358282ac6110c1a1b02823d05d2091406e90088a51fe702cc83346058c0e18143604fc38aba18d233ed0850cfa169c19e4fa38212042c87f4e878c7e18f429e4e258c9a3a1a3fec6410cc51b4614086d080c302040c0405f8c82127a000c0610002017a3a7c5730d811d3636b85228b9707143fe425d8b9645843a6825c86d3143c1b485cb0e9e09723b6c9530686252a3afce251e2e3ce42358dd0831f168c1e1418d831e06343af42d58ef21dd43b0876b0eda0b527cfc6b10d4a17d2351c6a320893a1e0948b191ace3ae47434f1d8d4a1abc331474d8f521d32766c4e1014d0fd602185e90a8208b41fa4ec981c603847a94ec3a2ae334c282415982aa05646e64b1f803e2c7a64cc17b19310ee62ac83b8941319145044c1d8046307275ec54d1825014e33b8052819719340654eb98aee415275ac59f1d793ace287918083d30da40f44eab897a1dc2734c6570cb63cf271ec495088132ae655845f08c2375a71dc4a3113138de6ea8ef5056a3cfa713c59f07851ffe3ff90fb08c2111c71448d591aa26aa712ce251bae11946e74e2588d2119c78e4cb1815e036264bccb1192e089c1068ec89bd315c410048d591aa237625188dc8f571b3c87c85ee819f033c3d54dc788da4a926dbc88b094e220a3fac7f50da136ce8e58d45999e089c72b47fda2521fd63fa87fc996332c4651820f1a25325e74d821b1c7924ee12b8d44819f24ec0678c969b33153c7514d958a8e401a6c4cf3f08d637526a2c21b1a8932ae78e84631b9d32660188471222d1eae6558ccd0f563262655ccab214a38da655c227041a3aaa112cccd044a3262536c01114d91eae113820f19550fee13087aa81330fec04c48558c2a21526bbd19922c135be71284531c251b46368837e8ffb1b442f7471d8ffa1c744694d5181f6121a6a5c79f0f9131268d285008fb305146244431886214123b8c59f07e20f0a3afc75f162d0d961b2863905e60a343ec87670ee21fde58b876d832a0c8207ccd8901f21fdc1ef83db1f951d7e3b6875e9a6f13d48974cf78e361f924bcc0a3014225e2670c23b05be08da4c6c1fb128e2504405497f8fb61a2a4bbc6bf0d7a2c24887820690c3313c834485581f610fa429c86110aa214a430c86104f209d44c6486192ee0a044bf485590aa09dc4304cc181e21202420c6bf0d7a1adc17681bd10821f4e35f86bd01e61f4a65fce2b1d360ac47bb495d9aee3e7a21ac8e9086a239218eccbf12ba10d418e4cbf92ba0c7425388bd04ee22a265bc56f075d32d61e88e16996716c46134c499892134a654cea5193736dc15a8e6899130acc6f44c4989a210cc2824b5d8ace08fa585c02120dd2c26026878089fb121c27e4afd802e0a7a573c1a31b8d25764ae88e893371e0411b495d9f86231218ec8e5063a23024aacd950ade0eca3c0c6bf0d621af43548780927f167c1e348e380de01b40de48d7801a003c05e48cf81ee0c9c14c47cf80de2b9a3d5c5a1049d1e9e06c80af03ed1e8e03c81bc8f0343a4103477382c2025a38ec4a7119d120e24184890c1218ba378c1ad067d19d60198d36886b129c46e42958386146c3e587c90ec21c7416b819510e5014e27b8434804f0a542078053004e19d44cd82708ceb0a54207805312a9177e3d4877c852b0a5444f45b5a2b208ea013c295004e227a250c5390a76177a013c40b004d0fe60d1849c804f0a5444f840f004d0a5e35886b7052e1e04176402780a6009c138c2711045046649f895c804f228444e8b9f02321aa484381a3052a009c35b889f0602129c44c842d093904665cf81190d5244241a0902b05de1b3428480530d6216fc4aa8891060a19cc44791910c72226433a83b79612226a08ccb9f0d9a142414a8053004e227c411888d10d217440e380a1060222541fc842d02321f1c274851a82330da42df86b70f4644ec1db83990de20464250429580a63fcc14a840d0ee6014c14a86a91f421e9c0e8838b06820bbc35885bf0f9e40ac3d585b5113a223c45088910a121b3c31c86730cea464444d8b0911311f3e02982950d521e9c0e8838b0682227443488a10c4244da3b9c77300a60a543d38b9e8f57014c82647a7a3aa41323c0c1ab067d1dce20682948deb168453f46a3902a359a31dc38f0765188e010906d177516d61828fa087d3176447142959ff2014e2e9889f00a610342da805307d2188c14a46299c4e111c70b462383aa471a1f4c053081a0fa221ac43115690fa614a80530b6a177408b90b3118e22843658895111e143c31c862910d2208c1a08e7507d2225c64986310c4610d2314d0b306821aa42df902b09ea224433a889a886b04140438d2e87d313cc3b9889a876f1ac42df8197025a04cc1f5889b076a10d42694053913a0edc36780530bae176c01386a90d6e14f444981c907d21df433187cf0c52146c272889687d30a3c177863a876f1e0436780530bae176c2ee8027052a02bc29e86b10b7e1adc44a8893114207245ae8a09085a0e6424e81ab0346036475e84d31136135c1db851b23320fa213dc6290a79014e35485b50d6e09ec44e88a100a60fe208bc30522fe) (ReplayFast.packedGroup 6 0x2fe61e483c7091a12d41f38bbda34a108a590c3930fd92bde57b8e6294e72c843d747ed87ae0f7c95287ed0022005c1cb85330ab629cc57b82c916d73dbc58d8f7895ef399458d8e6094e71fb400892a515ee0e5c1d8855b004a2dac2258a7296d703fc5f289468fdb2ef45b587ed15ee4a9407f83b117ca251c5f8c55b0c692f9601287191cbe398c021848d2412038c5e3c79517331c6c3808107010e01625b5cb6b0fda2bdc95283d7087a2c542458b9896d71fb457b83df178e3dc421e848b16d52f1e5b5848d16af0ec47b04b43887a122c5a18b1516ae39925a1cb431cc12ef63f68af7254a00941eb83df089629cc21e848b16d62c545ccce6107623dac5a1cb431eb92dae9528e6507623ddc5abcf61168743249044a73a54a398c1d88f731ebe2eec1138a730e651fb657b92a507ae0f7c29d8535072e003c3f6846308960ec45ab83c916863ddc25e8f7296af3d9c3048f6e968714ec1e383c907ce2d0c30484bd1ef12d0e7318f5f219231b23f6c535072e003c29d85f715ee0f5c1ef87ed166f0ec47bb8f6b1ec62c6c1e383c900863dcc1f384b501c612348d284268fdb2bdc29a8397001e14ec2fb92a507ae0f7c38c8e651cc20f241d884b51cbe1fb458d8e628fdb038c2138a4304691c662a080251776089c39987ed0e321bfc043805d000e041a57bd2a501fe0f5c1ef8af719ba33641d88cdf19ae159c0fd855b0fee003c0088b1719b6038c24686350bee14ec21283c70f5e0f9c590d05107352bde66e8cd915ee1fdc008844b19b62c5e3048b15897a10fa57bc46319c52bce15982c50592376a56bcad705620b0c7a64ad79c1a0aac6f54a5783e209b2526cfbd08d63e921a6c4e3069928f629991f88483089c1204a2f88f218c250ec257167923e61a7834b11f1280e81f819892eb095c4324931897a2c92491c51522c922e65d7910c8543183c15047ab8b621eaa42dc5bb0ab208ea403c4891636121a3fdc1290c9a411417681f1062d1fde23c87e78ab60e5a3e0c1cb03091eee22e845b1bad1ec605191ee8977146c3e084ba8f470f3c3d8476f8dba0e1a3b3c2b51cb11d8e2a28c0e8e5314c429c8634808f0d2c02343898db20e2238ac24b00ea1e8a339c3070c8619aa314ca2f143906460c881bc8c0712740de80f123c1178e0ec8db11eb60ac470c45658a8a36621b2c5b112e90d0e6b3902c81972c6475c80ca86431b54184866a85ab0c042fa42cd95e607b20ccc2d517f2066458a8a3d06da437c1eb8be483332d5c0cc82cd063f0dc41b6893506d60d0c49b42d596ae0db41b8836b059a2afc0cc8ad7126d0186030825285a70fbc1e342cd961a2f1a0ccc08304ae2cda0cbc62908c2112c7e84159838a20ba0abc1591a42055c6ab418d85a60b345f8819915ee105401680a7054a15141c88783031a2c847668c61032e0b045de823105aa30ac52e924516861a1c62e42d583322bdc1e883cf14ae447462e418d859a2fc435e81bb0a26145c0f3818d00c60f1461583d1079e01ac52b8c5d149a2d0a169c19915ee10541668bf10886117c22a82d318c106361668bf103322bdc20a802d031a4a1c37142d3a4ae310a166c19907762bda121c0c907e906660cc80a7059a144428b8411140602fc1218622859b0b342f08199014e0a942c387e50e6a2eec50142cd8a8e029a121c5150a2e01040219282846b1234904419d8aaa487a0c6c0e301c206320ccc0a704422daa0cbc5fb0bf206365cc9269188504de2fc8426826b051407e4131a076090a08dc547044e216a023c2f3051a18e433986c30c421fdc3ac87fb100e0b34165865d0d1e1a34015845d0a82046c3b7813106420c7c0cb8195033204d409b8593162e0d943b187670bc615940c68227041e041c38987150f76139c25687290dc6180c2468046831b00ac45c411b8c4219cc361828d05e61fdc403868d0b561a3c26a86390ff619742a08759059a0b2c01582d5031a1f9c16786510ec20b4c58b820f0ad2067408d83650b7e178c4988923046a230491388e4846b079c0ec88c70469248e49188c710f924c622e84eb020e33dc2c349239262248c913c6dd0be90636179828d03191fde3ae876b0fed488e0a081cf09ea0612902c641093109ee315827aa36f1824239862c829305248db51f98a7618d28fbc1d107090e261838388a3a3052c33f833aa39f312c22a8bfaa39b118c55951b980720e5a8dbc1450031464e22d9192a353117c22d844917de12f45f54b73801e2dca1e0c42b141246cc24d86af0c9206ac2de853d0782134a8a4d14906f5056e0a5815a8cef19dc33d853ca34b290c1ce51a38b622fea8d0c03500e602428cdd12313e144a6891912922fd46662cc859b099544ee89d9142a32b118c4e3519388c62ab28c8c45322861ebc3dd917ea31f143c285806b0b2a0efa8c6c50f0a16143428489ad074a26728c0c6d50ff945fe2868509245544d60bd9134a2fb11c4876517988e2299a8b0d0c70721450e285850d0bf210828a0c50d0a12112c25690fb22771eb43dc5133948643ea894c7bd0f21448e287850d2445443e3de84aca1f7142c28680e3084543e6021839c848b00c40bd912280d31d040348245026a1b8a877c65b0b192a0e2a98a82a1bb007402d50d58e5a2eea864c795215b1cd45dd4be389d60d445f1425d81520972369c1c90da5))) (q (q (ReplayFast.packedGroup 6 0xd1c8f54cd9a2721402619c3dd07a230ca66bc6d70cd5322e25f8680818f36c406345978b2e1664360496b91c625aa60ac55318293186304863498bb434c29e859d20cd310e254888090eb041443a4b2f8a662cba615d08f07061b025fcc25b118703ec6b348b1918622c25f2c073225d2f1e2178bbd8246188a5ccc609087d19ce36c867291870bc44614b85970a37fc22f8e0c970b11842318faa96d736dc4434b5787161a9419e466da4da19b25a1ce1908b6384a59bc46108be38d2590c5730c820eba58bc62306252bde25e850095db12f424347d98fb21402540c47d192509362ce824c94e736d41568e6694cf299c71c82151d09299e110820b1d7d27be1d589ee932b02c405583c68fdb2c3c04b472b84ae0c6c49a424da53a093403a826c8e4f174465b4719815e09b2311c6410939178e13d87fc8687009c2fa425b8c9a265212ccef70562375a063c5e31d1101a625e885480c7096403183dd00d23974776854d00c60f746188cd480d301a403183dd04b63d0411880c684b7018c1ee8eed07ba018c03487e504123d5c2a085e921dd09661ee806300d208243808cd51dda0396064800080d30f74031806919a9031e75783dd00c63d5c3f68eec80d31c641ee806303322e2c1ef8f5507ae3d440348f53097a047407a83b307de0f141e1807b0a7638f40de406987ba018c7ab872b00c60f743938f5b082600747ab8b8507be3d541eb8f51244a0fbc769834300ca164c757821b0082299c91e874100d21b8c59e8ec901ca106c12d82591bba446c23e8e5d124a188c0638eb294cf010410d8569003a1a1c91e472788260f740318f570a820f5c7a885f90e4e3d3c91283ef1da6194c1a18eaf0ad2086c343905e86870d0c880472787ba018c3938f56943b48bc90446f988961be238cc06307ba3bb41ef8f550a3e06941eb8f511eae1fb47578719081e100445290e114520ecc880923319aa41140648309143a3d6c329885094533ae41d94a1da1c248cc6b3846f173d1c6603183dd1dda3d5c3f68eaf0bd215041ef8f550a3e0f5c7a88a29041233540648a1d21de16347a086531c8a08c47ad844308fa397438c8ddc943b1f8c37f80008fdb018c1ee85e90a820f7c7aa83d71ea208542b485870fbe1d043728a1d1da601f491287ed1e9d28a67ab8eed19aa0ecc88c80c9045a48941f791011d7220ec6b38eab22491fb683991c9091a0f9c1688f528f6b11bc58b47538e861d4c143472b9e9e1c9e1218eec8b5b1fa42c44243803a090a261c5a309860f22169d0a5219e0f1209bd10f0f21047603b83f3078903a65148a988183130c0c74063826e018c1eb83df01823da46f08f6b19b2448481f855f1ede3984329811a818304dc03183df05a6379c6f28c8b0a8203046f184b5046a37ac3fb803b219236aa060c1370086007403183df1bca2a14540841308da12f495290a51b56370403285930482435486486e3018e03040349209023a03a439342d3826e0e641eb83df207e00e41698f7919ba3ddc2a484b51ee211d407892a5072e14d45a142d3a07e448423d853f0a6a157c53382d31cce3df41628c931e910b4e09b82d3096a39ac67190c9046912d624685670ca611242fc8a73000e0e8437290510fbe16b439542d39cc6336c08d86531ee904de03183df026e15041d88cd71bbe3d84890903f0abe3d9472f8653044e2eec39787e10b621632031c2d300c604de1d88f6280c70f7c1eb87ed026e0b4c25a80e30826018c22180250762335c3da8f5d17ca01f476a82c121723d0c10482311dde3ac42b480410b1f095c16644b596d611b45ab42d38fda110c01282d308da12d42c78aed15ee336a576c0e314e717e42b38549091a194c21287af0fc247ea2c7cf730df2337a25ac7ed05a611b423c84431eea1be467142d38fda0f7c1698f7908e633745768f7085a70f7c66e83df166e0f7c09b800f004a157c25a41378fda00941ef81370a660b4c2c7846d08e63de41d88f61059229cc732458f8b1e2c845b5c3b11ebd2c862c782d3004a3dcc57bc2431de1163e16987ed07be163c57646f981c6009437c4aed81c6110c01283b10f6a1be6021848d0df214ac5e383a08f6b3d8423c8f648b1f0b4c07181370fda110c01283d70bf20b241d883bb0b1d1be60718025008612342128b990f69163e7308e5f0b4e39040328043091a002c3da842485a71fb41ef813719ba11b423c858f0886336c67180e30a9217e41d88cd719be12342b386f8826f1fb41ef813705a633742368cda85a70f5c09b8b210fda0094576847908da3d9c7ba83c707de3d7c57b803b05a63dca57bc1370fda2bb423683df07ae11e47ba854915ee30c47784aed87be0f5c09b8b210fda3da47b883c708e62dac1f78f6115da2cde1648e6495db0094539c03b096b3ddc169d239139504de3f6844307ae0f7c07181371ed20f241e384b507ce0fbc66e8f61008612345de413781c61fb422183d708f204dc1d88ce319b2337c66b85f9078e159c24683e714e6109209bc7ed08f2038c22183d707be04dc61585f901c6123459b84251486482209bc3b10fda110c23c8c4305a6038c01283d71eba3d941e484b5026e1ed485c871b0e02082457642d387ae2fe41694c438fda11e4221871905923df2169ce6105a6397a5fcc0e307ae010c61582c917f23982615c0431ede) (ReplayFast.packedGroup 6 0x29040648f15105e20ac38084a70fca16225adc2a513062c7a561c0a713b62d6c0208545163e427c78a4aa9a4d64a040c64a9f814e0ad41458a15153e08241188b2b16f22aa485f8a6b15860eec6014ac3819224ec1e8886e955314fc2ac855f1f9e300c2f4873704ae0f3c4374a9f856a0a2c85c90c12262300c53583dd1f9d29de417882b094e20ca25cd26b031a144428984b885470a2c1518a770a512a76006918294ef49ac0c688df82fa199e935926503190d962f4843485470a8c831841515b10a8e548926b031a11f42888513135e2c4c51d4217801a080a042c217014e105416082a31d9a02141dd8c03181a1e2c3808ff314290a8e17786b9036e079c17586ab035219ac9304217a4d6063410b924f06ca0bbc0db85150d72145c46f8a9f0cce29dc15b82a3253e2f5c175848d22022f3a53bd26b031a085c92788df06ca2a7c33382bd0a2a145c53b91011552123454e4a9f8432029a46fc36505f60bbc35585150352421c45e466795e212343e1421786ca237c4e782170f8649ac0c690ef25362bc417f82ef0d56145435c8667153d237e15f822314290d9656190ef24d6063486a8b0706ca1f0c94d8af105de1aac28a86b90cce123432b88dea1ab2b0c877926b031a0d9417786ab0d720afc945866721aa110c23d8c030aa600bc1c8878b0e022a6450a50d58a22145447f4ac386ca3b3253bca77057a2b0a1b2d0d506ca0af42944365a1aa29c487782ef0d7206dc0f382eb054e2b3c0d486ab014e19ac32d9029230e2f641b28b00a1df43bc58382c114e143be15e82bf1579435617786b9036e079c17582a30d56199c17786b9036e079c17582ef0d5606a49304a47806205ec95542a385de49ac0c69025253e291c56782a315b143269368a329fe708bc283c01f00ba141c7f94a97952e00b401189c8952f2a5c00f89ec948712348488a432405418e8318bdf05562e9a85dc2d906252e5602e8b95020d42462469072a0c70acc1628b82a0bf144c28a85c921423f345544c4d8bf217ec82f8af0974714542898ba32142313282fd269159d1b8e03386e294f7079c53d821b139d40ee4d78a52a063490c5e94ff3808202927e7cba3056a31c27e6cc5305922bc22e4c5c9157a29c41598a868b9317245d382b1160d3e267c4873c9f67194c57c4f898dfe3c527bec5570b6d3dd6020804301493dce2ab85ba9ee3103c634c00d18d12ece0218bb29edf139c47a4f6b8a86151c5834c9b97da49a45c54c8999360b246444f6989ce1b4a621c8871886222a7b3ceb91631233646684a711912ece24680e3095a1ee437287ad17653d962af91589ebf482411788109ebb038c22a8424967b2cf4091849a9eb7052c33f916b067601f483b815a9ea70f7c78d4b4197761cb439790390fc22c0c1678b409ea313dc1e44f4f9bae37241598da893e7225c71d889c8d1b013c4f943798d9e44aa17ec6c50c420bf4346914706f13d367d883d31f711c2609e818280fb01f42d3824e8d2b034434a91690e11396e73f82b51cb502e605c8018897746c406c41c38266070c25d4b3d89322c64322829c881301cc01a80930aae166c20485b68ea71d4c59e439f97fe0e7a213c0e3084d1dce03787729e8742340ad4c3f846230fc0f147ab89ce1eaa7a0c03901e211d40894f298c1211cc21e458d804603a4904458b8b1a14942c54f15803e017232cc5eb0cb216323a7c56f0e9d0b4e45282d31c4e3fca3b3c7671c91398e32092409bd706bc6f549518d8a25426abc45b1cc5336e3648cda95070d046ab4a57805e2a0a1c3c6d9070d25de2e98a568acb154c2b2415983920562368c1c50da109ce038908e83d309cc0f4495184f245423f7c6c712a11dee2b889768e173d640318d6a86ff0714384870b21221dec3f7869504ea0dfa387c6cf0e1d3bde818851a9de313ac8404eefa3be0c5a776c4d512893b567de8e7905663d1a6d1c3370342368c19c4ed39da6111c2258dee9da737d42308f8889f3073c27c81829d93397c334864306193ace19d83370b4a29fa758c5f10be61812757c5690a8e083c2c44e6b805a39aa755c7bb1ba13a2601680e31cd742ec1c84e67a0263c4a731c45f08923f3a730c45b08b211147e9415782ae43f26aecd5d1e2a0f74796470f838e1c3a72fc6d50cc5397680f8d748f473cdc3d18f289b37436c8fb80909b0b36146cd8fcd07ae3642481c9031f663ea41e68fba9023417457c469183660ff22f7c0af14ad030e09986710a160d343488811101e067c3ee80c30bdd25fe4bf87c89c27402c709844b1f9d39162228e109c830f447da4e3d8db20e2a71cc48d1c09335e3218cd69bd706c43604de3827e0cda214c50d0a1610a26f0c00b0f3a0efa558cab103b50c8632183209b57412c1c8413989ae04e2579c3551b552b5e5798ad69bbf0b841024ddd839a471a6edc15b0a01368e352838a9adb35b46d14dc18dba44326dbc1ab034606126d8c0bb20c536ae80a9108896f380c70384b71c090e1e18383869b330c1c32182e90346422a69fc5310a720b523c7c78f1a7d355e6ab82c515ad355e6ab8db9055e36aa6abc2ad058e39aa67bc3d11f61131e36084c718c53126624850499c7155462e4cdf87de4802631d055087d2536499832f2169251636d9102915f2534023894489b7070c26d88ae94b3318c1ee8a5899b7)) (q (ReplayFast.packedGroup 6 0x112c00f81070086002c212842311b6232425783bd0bfe1b340e142cb859214a2151c1b1018649ac0c680ff192611ec5c59065135e2902145c1e3010a06c4935818d160e3134578848d08920a8c56f828b0f221bac21280e314e211ec649428b939e078c1458af08547273c0f18af1010a2c1c60e87830dca0a2e11a80a6841f274405386531d5d065e4d78a20810b49ac0c6924f0516065c55480a71d9a02145788adf08aa00b42a283910f161c040d4ca7b0a0e273a042c1b124d6063404280a7054a3b343058aa905164a7c927926d24b63f0c54b8651088606a44f689db0a8a085443641a9835206ec06c80a704362b0c371882b01c615145f640858c32030c04281b10682065c165875b101a49ac0dd85110352144c56790c924da27845a780d9019220b441786710d8e1a3a0cbc1971d9a029c1078547036249ac0c6929f018611e42ad86350c16109c4f041979d9a029c151828b005606c4935818d253e493c06185130a2e065c92188b7059a27b45f68be91eea038c0338c0905d5065e10785470972065c4e18b1f213e0baa0cbc20f0a8e0f745d18a0f032e4a8460780871d1112e64f68a4117fa3af483582ea859b0e3c76680a7041e0a2c43f8c14854712e40d8428b836249ac0c6929f0a5106c615181b1018649ac0c6828b13d2273c4f082c3139211f4077920f135e270a145c0a705463b3410d81b101860b342708acf0516182c07f8a05084e150458044e1859a029c1518ecd04360a942a384e10b1242b43f244e18a22145438e4427814e3dd415285110a2a14a478a871d0b590b3605382a31d9a086c7ba81b124d60634221847d08f214a478a87010f161fc456f82c317950a8e0d882a3160e0b345ef4415888e3052166c2c301862e9c55e926b031a26bc5238a6a85470b3415142eb80420104106805c8547030c5c181b115b20b2454880ef24d606344d782a314750b360d880c324d6063416282c7159e29c407789af14420a8e0bd906883df00a41c841e3a4d60634209924f2536417a0d8c0c324d6063417581b1249e49a45d341b185d6030c935818d03622e9c5cb89e1014e3b340f192811715078e10d82a504d6030c543801f0a8a11543f88983169d06c635981b105460cf417581ef0776105401280a704d6078c6298b4b142a300c87a80e300ca3dd488f87f083df1acc0d882a3067a0bac1dd80a7054a06dc13581e314d62d2c50a8c0321ea00cc58887f1187e31c43c18b2b20721a1c10d81ef0bee0b3c14d41e3836e182c2ae81e285470b34175826b035206c42708181014e105415284270aba3b340f08209054628b44e18a53003e2aa4520854508aa260c3f842a3837606a427080d90412297415189f724d606341e8928113d90a8e76680a7054a105452e8f7509fe0a8c5b144ff882a054c06488348547019c012860b16ce038c373873903de0b3c151442789c208f44378a6b142a054c012806718a6038c7ba8b2d16f10b361358bd71522038c21384e1147629745e9806704d62a441758bdf13d2007c061808503b20b2c3ac875d0c161af40dd86ab0a2a06a40538ecd054a3dd410d82cd0dda095439e81ef059e461414e8017234e17d45aa838b01b2214a213c2eb17be157430581b70d6606c419e81e390e20a6c00881e30612430a175c415058e109c51d84e105d62cd2270c033036e1af40dd81e5218214cc118826d14fd0bae289851504d60bac8508415058e109c51d8bd701c617e40538543054a138439289e9003e3dd4005806b24e22f4a213c5130a2a09ac17590a1082a0b1c5eb80e30bf2029c2a182a5004a109c59a806509c21c443768f7513d1138628985170b2616548188bdc884f1054163842707762f2a213c415058e29741e88bd285d7030c5c182c7150d06de04281b7178a0bac5d482c5058e109a175c0850a26030c5be8517014e0bac2708ad5217e28d427f8b310b922f049218bb507760f445d645c9810a06dc5e28543054a144c28a80c316fa42845dc85f90d0e1f7c1ee8bad2172082491d858889ff1aac0d48325210e0d62270c085036e2f14289926b031a144416491751519123e00b825085d714cc935818d05d615642af866702fe0214289851707861cc2175c085036e2f14935818d15aa0b2446f8a8c836f02140618b7d036e1ae428985170c163b340f382eb053a005c24785330ab615541e58bad17820f3c5da448f8d561ae45bd42a3853a004486c40c381860abc15682ab05160a8a213c41515a90a8e55e826b160d0a2e935818d0a22144c20a8529135e11f45898a2081870a8c06180a7010a49ac0c682b5178a493c5dc82b115aa13841458bb10896290a145c08524da28d4012855d09c20214935818d249e2ee435585150d72145c335844b0c5e28bc29c8bad075e15141c889e5007e1e2c10d8bc281870a8c15880e101fe0a2c935818d0a22144c05380c30b92493c7668af10896273c53d801f00823c5437e87010e2e1e2c08387f1029e2b7c23c84fe81870a8c54f855d03c206a40dd926d01b20a8c07f8ecd24d6063492780a7054a0384288820915522a5c56186e313da26e44fe89c310fe151430083910f061e143d687e11eba109c2c486590b0e123c25385e90bca3a24417815101851b8e2898517008220ac2a2854114822ff478a92430dee1b8c5f4482b80820a94288851516b6) (q (ReplayFast.packedGroup 6 0x25b0c5450a823c6a5adc10916ab478486b4b4f8926121a5a5c64d06212cf603c8ee6967707345ec4b35892608922d4c5a90a792cce217849a886310c42804b31a05e0c4a596c179148d2cae24387ff112d2c4e3238e2e960f01cc1fe49b9895e12d424348c391864112491c2a3124513f64dc84fc96033a1c3314321a4821aec190474b81161d2a578c36f06212b96079841c95bf19fc8884ad98aaa145c31a4ad78aaa2cea56ac4b9012d2b3e25790bc95870eec1d949d58b9a27524ddc01313752af688282068373069c0dc80d89553003c29981e48d471a8c8804a9f8516043454e8a9e8b931b642e44a9f802e02f254bc66703fd2a460e58182951b0a942514a878b2e03e253dcd67075d29ae5d281a514d529c606b80d5037929ae3d285370945176e2ed822494bb012410244ff870213fa46fc08d11bd0a56275829494a705ac07c428f861a0a3a4c1c1df03c200344c14a4794da41a2521c1c7238929061528204947741dc59e4a35939e4012519c467089928be226846b21ed248e33c853c8c93248c324853c945b14ec12841b7836e225a510c3b3142b10048804a0fa24a1aa47d049fd895e430a4fbcd791ae60f4c6ba49ed8066319a4f4c5bd11fd279607a843c93c332d471049db9a4e34b41e78d288c9703d40bf84848c8f1184231845d1fb1176e32586470a79052633b814909a1175e2ed85d713ab09ec73e45a38b4608924e8c65f0cc208924e7c46b08d23f5a4e4c24d04d1270e2ce853c9377005c09540bb817610424dcc32b037921d643a8896935f279c4d4cb3312762f6a4c4c0711d66092a4c1c531040915d62ba8dde92d747b4814494fa4660eca471c1e7010606f481784a291bf081409e88d9a05e06f2464c1ad034a0612429c5d3161e214a45bc17502d206f2436c0d710d9029e2308b1f1cd61e2c00380a690ff1464255486f880216e2436c031059a1dcc3334853881e20b241acf85059237b238acc1d0ca61c543c2482f87fa1042416c035012520ae01a8c669053103c2dc481f858239fa190c6d521960c84406c2a5040d1f0e25c80928f67490433485551d0d1d9e2aa85ba8ebb03bc00c425984b21d9a3adc55b08e63182082c829020a207a3acc07b03791d3e079812a84b30b2412c473d8e7a37d42368df68e7b11ec23a8f968e4b16f424d471d8f7a12aa20ec41d05391c6e33b84d08e2f0b0c1628dd68e2b1f842c546e99aee4672090c12101f91b9e5b083388dc7072c1de46c195ae396c6d746bd894e2362123c247028e453483346b98aae31722d6c1d90b5a087c1108d1a8d670c9440a46ab88b212b2346c3ef2201199e0268049037903ee07d861515b51966021822f1e2918ee2a190348c1f0cc40de4605a3b604842204603845a15a44c1444f88fa483a226c603089a38a42328e10889b11342278e188c0735bc71744ff86d60b8416f84ff00f206f22e4c643129d16b672c8f3d044e33422cbc3c7078a168c26742cd81ae0b322c7c1bd027a0a2a005c00b0d1914a6005874e8a2f002c758451580164212289c00b12d514460058596898f002c26345078016318a27fc00b18550646005819089fb002c38a44e18016180a150c00b0541136e00589888973002c47144b580164152257c00b0c09128e005901088af002c8544427801626a220ec00b0c1d102600591aa877b002c8d742cd801641fa07ac00b01e90b2e005915e854b002c87442a3801641ea145c00b1a3d09ae00586e8844b002c36041bd801606f2107c2ef137608a411241e39a1a34041ed8c80838701cc2049200836f230425188bc8363220444184a3110d06a600581611a3d065e1a886d2831b150c25a41338e5e1f8482440c38266136a053c7011e290296035858e810b29fc29990be801706dc00580c3010a1aac35c80a70cc6107405282310f66430418982d9032d030e2898515018606345a790a1001609ac294808516f2118c0d88487112d0636005818d077606a20ddc5e9152506a6005826b04260104294808501861aac28885150d72070c053866311fe3c54243870108261e2c3f88c9a831b06c40e181b10352002c1358085018649ac0c685110a2a144c4f090a109f906c61dd800a8353079c0dd86bd04da002c1dd81b124d606340bf89c30352275452e89f707a227b20d4c00b04d6021406182571272121c20981a88387002c13580850186145428981c3174e428487a41c3801609ac29480c308ae11ac64d41a98a2a144c4f090a113f9065e005826b0a52021406189e11f9e28cc1218b4e801702140058197035200fc0e18b07139e1f0c538801f014e0a947b5821b0ca6438a0d4c197001602140d481c3832e002c0f180850d56144428a86b90cc614a447f82c9090e0ec461141a9960e2b944e787c314e242ac2b180a71ed6086c32985ad0351065e0d880c301fe070c5679065032d070e00581b124d60634649847b088602140e18a1513da083c2a8802f255d070e00580850d56144428a86b9014e198c11380a5228a2daa005c1e3010a06c4061800b172e417c7e690652075002e145800b03860214935818d0d56144428a86b9014e198c11a88ff142a27b4164847b1391070e1cc863a80170a2c0d8926b031a1b943c1800b19260a8c2218a6080171e443de86eb0f2a1c6c246828b010a49ac28885150a2e0b2c55e8a1501c6) (ReplayFast.packedGroup 6 0x5d40b48667091d16960b687c2891f05d40b48512866742dc68383df18fd0a862d28333091e0a827bac67709a53dae426808711e93d9e4f38b53019228da03ac00b037a01d400c44fd8f4a13f2681c0c91a053d768e884fa960f01b458342f3911e0bcc450473784ae1cda7a9c3cf19d12fb65f68c7a97bf03245ef4d79834a3e8c0c14cd799ae35d66ba83db07ba3e6a6bacd7907b235d2478c8f1010e2112783d1ad22d6063a307c74f0c1d2dc67a98f0707b22dc27aac10902c2002c00c4f539f1e3e6c1e68f949e9f08e417a4f49890e12547664f079f160f4c7c34eeb8972024266bcf8f1f160f7c6b842ff95be140217ac2ff0d9e0bd485c820f10f1053600a814c85eb0bfc2068f07071a0dd41ff83b31dd61b5c66b866b05ea2c84006801301264022775c38d06ea308c77c90091dd63c12796c42b09263882783c40b05fd3c0e2d889189dd70f641e780951e023bf427a90969dcf0f347964ecf81e60a72367c40b0b71030e36780c29d9b121c244849318913ace11285290c9d3abe75783b2829b004c0a686669d63008c02c4e45804600b4646471d8f0e194c38e4149829243b2403c26b20190bfe72282ff173e21e410790b903be43048b681e121d6003c2998559100e1cc2757c403075d391672288789cdb1a6c3fa4e458cd245b410740cb819607fc75c8201024e428a17fc87905fe228207bc0f7067920d641a8e6c9c2703cc14f4d91a3c641dc8e84b13a016384c22e8e448c8f2c4c3234d6b9ad60acc6c84e839d062a0e7ec82b31ea90c9e16d832703791b0654186c091e7254c1a888f29d57318c73d48bd917a129c4624c4d835631320bbc17702d606f2693c40f1a4e07da744c677099d3a0653e8b75056a2d3273fc17302ce06f2734c531222534fe14f84a109b5249e69f8da881e703cc4934e5d9b9a3c4c15a8eea8af3173c2bc498f84d6044a2c7c40d0af5114616f858e889b263c226846908a1383e36b86309ae7190c3314d27804e1c624edc14113b5278680f8e5d1a4e0f346b949db89ee2a4246ec9db13c20f5c1ee8e0e91ab237446a4e5b84423052725cc9b1c43167c1e14e118a760f0a58acb1b0a762c525c1c0f701e62e0c14d4de7965e0f1a6efc815090135761618d5c9ab3377c6ac8f531e2d377e6ef83d907b635926efcf371ac30f746b04d5d85623baa64dcc9b1ab92f367268c151e1109fe22c84611ba10416082827f10e926962cd8f7c8c37186c4d28bcc87971ed425e846f002e28f41e54aed95da12222d1c635094212ba2cfc59f0b4535de29983c69a97352c3af4d6f886e188a688c93f1a213546013912503ed352e25e8f329a7f0b1c72c4d3988ae29025bdcb7b1c9934d60778d508b4316942d089d09a5b115c1864d2986de190c2884c538cc2314a12cc2591e9d349e80f8d70934b186c4d284672005176e1b785da9937326c8b38d649a3f474457985009a2342241124c9b879e326a686c93f078e0f1433d89d0996b24fc261822499370f5c6ac48e5a19e437c6d842f590f20bd444948dd91ba2392642d0a523a2274a3ddc7bb1d56118c79c4c819cd23c0c3298f06979b3f742348fd48bf717ec5e64c718d6e0bb2631cc6305860aac6f34c639e920ac47044c6198c2318c74183d51a69318e1e683d11a75318669c8e8107b63a42629c65f0a2209ea626c1a303010b3606a82cc95cb1154744466d82f219b224bc573092d27562e789d4836b06d45724a6b84be29aa1bfc27506fd2ee63098bb8848f02cc1234c3f897a11b429983c9002e14d421f4afd864a14d42998afd04a10a960f382a48b970a042e5473784361cda480c4e709e2240217dc2fb110130ae16182c51bf902f605e81bc98470bec43c4b438af628245cf4b1388b22c4a323c64716852c4e22f8b129813121c24484f7088128ce16282af1cc90ba681782e8917f134c268846d0a0922ee1f08d4b0a3511462288a331fa522d600982028e37134c236871a914722fc45a88c1114604e445d4c0389e213b44804b71879e3e4a493c0f70379247e5b883dd1455247648f8927124a247409c892897fb182c7e14147802e051c95646658daa1992549c0410ad22a4a5f6cce507ba33c25f4c3d71f251b0e1a786c297bf095c3a946c987aa078a361c6c92291197636186210cb9185e33b861697bb48cc11b4bd78b7a12722d4c3010b5128be5178c81079e3212517c3dd07a234424c7d0f7145e263c2264bd386d60c3a5e7c21f1d3525fe363897f0a352f2e76788a0978b2ebc10046498c9208925e1c6d51a7d096607f82588fa71f4c14c4347912622741a38f689783011c4484bb986520a6a5dac07b07892ec63338202811b022c0468018975b0ca426d4ba99752224a371c3610dc60d6217ac2f5111d0d1e1a3889097530d444344ba7806a1f3a5d1c1e704020a9604182a494a7096c75c8aca854714dc29d864f0545234e84a8a52875b3d9c12d414987560eb40a448d19cf233e41138fb886d302a41b444d991a213644694b8b8aaa2c345c54b97853a2e3a5c5cb7913a11306244848702d61304280420f841e392a17dc2fb05fe2312599c12316650cfe19f835e97070db40de47f98ff2331a5bec26b01ea121a10bc1e103be14c410b45af8b5e0f5c80c484189d20d8a14bc29710812dee6e682c91e252de62cc85ba96cf19040954b63a0ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15648ac85bb090e16640f144418b2e1332090cab90882155431a8121088247d4260cbaf18a511062dc913102421b546b9901f10f10a7e8708a5d04d1049635b825b05da049439340a99286259c023894a81430284054884684db340c79c41e38a22124c7594121862e048485e8b2f0a2e2b5a0adcab902fa222c1af850102b6166c45283c3240219fc0a341218b7209b4367831307060e04898836b080217c41d98baf02423ba414f84412056058c00583af025238940de8fa303c511065d7829f1dd244c454e8b7302220ebc66f844322ee35a4220429f82fa222c54e8a7a82430ecc2f8840104da1b3c1898383070244c455c8baf098204844078095227e40ac14f8816901f17c4200913103c7310c5d783b3019e426c88282032036078a090cbaf15720e0c1c0913106d639d428291572056002c0908e25075d13061b584c100160ebc3268f4922ee1444112902b0d0109b62dc836b0be617c456783b322b6068c8ae840121660c4c1368111153a2dcc66f8443226202545d783af0c9a31246c5880f088109b68ae8095226200f418983b30be22ebc4c089c904da426c36049c9a16644c475c8e72930344c41d9915d21663d245108d4e8c2f3d242448617090d205e40b887886b731e410d8d4283c7078c6608ca282430d7c4e4816b02fa39543338981007a05dc102857521fe0894308812085ff0bfc1ad427584ea1b22651cca31a2e0acc66e49998a12143428789989a131adc8334bcf979e344a66acc6122aa305468480c919a939de01881129c830a941034dd19eda40d25e9c577076526be51082368c07151430145db830226ba220cd8b1042455472084408a2f181c2aa85f30be2145c2ed8bd29b1713c47b74d698a0235a26b7c4e709be218a6b4c1e3101f455463082211f151e863d0880e9813381c6048fbc990f35a41ea8e768c2f140425f8eb2886314042188616985708841168c868ccb3a1c3324bb3991e38241138dae8cd73a1c335407f80fe126a46fc54711bd15962b28dfe827b04f407e4a9384262a4a0d4c1af0351180e0118602975b112c5d94ba5843230aa5a0c8a51e0d1f5e35287d68c2316643084123824635ba535c1ad14d5237e10d8b4090db072c46f471b974a21b233bc6770e352a4e2f48a9291a7059c46941a9834206a217ec34f05f91f5e3588bac89bb1f5c27284dc9a07374415a8ef280ff06ac0d9807e8883340c6c5429b8216042400c40f7853a03dc14d4185830a04ec0a084409093021c4244f459fe647444724f3385420892739c0cf1885397618b82f49c930abc7244e0d9e661db472e4c2b8caa18ea41ad0ff103f434c83342bb906a383415d881f1b5d0aee15d82b91b7120d641a8c2b1ce60b1c6d64e0d857a0adc15f8e0c966b3e743298f98911711c459a488381e60a62252c88b094a220a73bcf451f6a0acc73b4e799c0e39e41648fbc9bb7376c1ad5035961e419c464809093df40b46d889eea0632ee44678a8c9f9f194c2a18af89ef70ec458c482f876220ba234c4691f9d3d5616e832904492fe61b6829884db462c5fc826c9ad70e0c370486b869621aa33ccda3067a19e414e4d09982a35aa66acd0905663352456c04316164374455c5251ef61bda454c16d1ea91b2645588a91159078e66081e30d920f3463f4cc1a2aa087c63047d399821222108c199182a084228ac0cf05b2205a132ca0b0a2a09943e9501fa232033a80cc36b060a128c11b4817902e0962808ceb9019d3eae29c83ae9e8f08b41108ca29cb736f42514bdd860a2f726a7c0cf16d532f665e80c91a9d379669d8d9f1cb6362a6c3cde5055e38ba604c2b51e8d2df65be8c0893370c144cd48a9894e22a267bcd870ca6360c67b8fa6966b12d459a426da13a09b2650c22d044232826c3cd871f55180e30187f0a017122424080f121994016221811117093ff636b8b009e273c24789845f17993fce86790a51b61181629c90a10c092d566de8b5519a53f6611b83092465393e7278f19044e331a7ebc2d914150ab61568d5d1c913f4e83480ed90c203ac0768a70817b199c16f80bc9f9f11946ff44679c1a119c7d54f6783e208da119c233160537a692c90cd01d60bb25a9c2070612080a4d7cde9010606645a98f67135d3f360d681a50301253e11b8309129d3e9611b830909453b7e11b83169d77140474e4b558212042c5aa4cf9a30e41dc243493b9e1a3aec67c8fa51dbe24ec7dc4fc38bae3e4e87f90669d3b394c79a8227199537a61b5836d11f30d4c47c49ef9d7207fc6f4804907f9228e81689ef220102e61b188a2816b02d405c4d7b9a6630546bd4e41982a31826c3ce411b0d3a5e12d8ed51acd322e00792128c2318446454b35a2fa12fc59a8e9c80ff01fc2de4d419d2e350219ccf930671184e8cb86370c2646b27cdc29b0d813e5e00a8b489d3b12d487348d191a2398673c8c151f49355e7308d56956b3a7455a4f9388b2116c7d546498d4e192242acd6711fd050e8b588550285355e6ab8fd9088e3ff219ccfbd08be3e920a1c339066e18440a14a4d949a381a7c5cfd51b3e0f447f84f878282133226ec4dd120d192635786b70c913b5642a916b102928ce5198ed48acb34941e88e0289430a6c250851483df15940f74e9787a23a5a519ca331d3e0aac7bc4b8397060a727c2c3d107ba3fd27bec1e70106) (ReplayFast.packedGroup 6 0x167c4ca460d950e124c2b9860d0c9d266e0138c9a9313103c44f48f59a3a1622477c231218109466c283ad058e23720adcd8511ba11ac0ad407980f2168412848ed84b6476c1d748d7a0220eca445c0410b5d2136517884c87e3222c727407b87e201ea1e4c3fd00f701ec1e48dea91a3103c6a848159e1a3c241e68f0a8c43139431047d7889a02a23e9ca7f131214ec5c147a799123dfc75282b11c691d8e02880188c4313bc47a44c980f60f1a1e4c4c90791173651a8e2c866301e41988a2d1c2506ee31085cd0376303c3b1854b1f7d06ee6568cfb197633f42b481ba8b9b17347d4470b998a3a9c02086208bf717ec70b46219e1233143b18f0e8c0b0cc4441434986923cea2fdc2c71fbd17367d38cf51d6e2a4c76e45af9d62008c60f44fd8a3a35aa262cc6314e63aaa243c4c5176910b67c283d71f910eb62d788ee86670ccc6c68da507b2367a199c3331fb60f6c800433387be0f747ea42ff8a6a14cc27e8b9685db3d1c5e742998a8e150c2a08ea4827304e40ee42979d1a3fb41598f628273328c09c8567048239947218e9f0bf63a420eece9b20060acc7bb41399ec23a2c1598fe8825f0dac6de9075152d049620787a681df3b3c3d280f680eb04e4090848700ea34d4077836102fa05bc476831105b62a940b181bd20b60ecc005829b00ee03e2077c48700ea34d409c812111da04941c086dd154a1f5c95580ef062642ec16e82db044a17342e885d311ae04bc14b835e824b05f41aa8dde80eb121c09c8125081610040ee87d309020484476831105320d84085816302de47947cf836f0766181424a8075171d0a66090812511da0c5c7cf84870272102c20081dd090210ac14c912f114a2e3a14cd00b135d0776238817d05fe22946ed412582720e0436e836b0242121c2008125244e443477480271ab211c40be8aaf153e07742b04125824223b418986dd0766489c1d682df024904e609c8299090203ec3858621046e04847cf8299090204e440a840120162d048d689ed01f104e609088ed0e160a6424381211f3e04e4430803102c2024c19d807318b2240a09cc1210e161884243840105320c447cf91e505da158410484810816110c2bd842d08561fec16a899b202a04e462c88d11af63c4c064833293372dcc1e280f885db12048058231006e096c176860520422f94817470b85321f4c24084870242266c476870b0c2a1b7488482d524b215824cdc6dd22ba489c8868a9d219a266a385c12106261b748ad81a3075b1c2c88683ac85330a6424384710816048447689b98622134e6b3857a8533121c23881210dba0dac200840b22ba456c7cf91e50a022dcc0d08cb509a503be07786dd060a489c1c0910d0532233c2e78355219a4062478cf371ac23c5a359c35311d518867648316890f121c24488f1081626e4280862118d20484476840106220c5c1b791e5139204a4247881700663d9a310c489081626e4280812111da121c478840106220c5c8f289c9025218842e987fb03e225dc13486b31f991886188836f0a0228ec0bb811d193604643108d8494770bbc51d8b41068d28ee64d811919ee23741638d849393100430249b9824223b4243840b085615ea478c8f109121b7404a8e75221123c609086dd06d61004478834323ca392a4c0ce25062523c636e8aed0686326a385d1e514420bb20adc2b50e1505660ac815b118118161d990a11442181452f48eda3ca397a30bc9b90c2d1fe653387f8915f3b940328d8e91173284476484d9a0e34041eb8c7e885f005c2178bd690872c6451d4817812a05d43e1480f8d9e15ea3fec2ab1b91184611886108eaf07c48c44727a25a43b2340c02704c60dc41124611a02e09622f1c8af12e5048609085b88b4b0d647cd459789ce22720adc1c710490486090815b0b4a10045d78ab90b2e28148c045dba27e39da2d2c3b313aa1b542008baf0b2e1ff42f1855518a62e2c2ce8371035e069c7ec9247217e176a2cbc3b3135e0ebc2ac8bb68a2f37346ae8e4c827b006409e808e883b2fe420e4139908620fc423884b027221320adc6cf173e048420085f10be60ecc0ad85170b2e08dc4d79235169608922cbcab9217a2ebc2ac92470b760794243800d075e124c57885108a2f110c55c90bd02420ecc20085f30d9e2ebc10486b50b3214f42ac8237135e145c240848901f63cb4215849503de33546308d6f182a2a0a28bc12107662ebc55c85990a7a156411b8051135e1ad43578443217a1004367815b0bc208240608311202e359c0948f6708e2312424780c703f6251c60a87151a810fe67b58f6911e107be04a80310b49056e09086dd03de1b3c2f883b302b60fe40888c8b221205e466f8c9322a90fe655c90bd03c732ac44b415b87661b742008ab9217a0c141b585e10412078c4d78bdd2036145c0ad8481092610ac28882250d0240ac6c58f351e72332c38a8f1682b71b741b583f902b61abc2cb451786d6185c24484872056124c308822483df102c5cf81210766009c20586dd08022ae485e830506e60dac2f0820903c62f744d7825520360a143ab87890a2e18dc0f786af092612040ad8597871645740d08cd883df110c013836b1572144411283f9090210ac340902b012a362c6f281ef1d050fe61b5815b08e20fe41c54517888633e406381fb0fe2251a0f1cab9217a)) (q (ReplayFast.packedGroup 6 0x2dcc20681230376103c20186e1175234441d6418b9e82134a091c1bb00a236f4573818b00a2048c01b81e50a6608c40dd8ae716e649640c7824f20ea1c646388310831f014409192591eca0d7c56f840d0a02402a091c1bb15ce36f402881230317109c13690d682730c44535818a824708dc0dd8ae71b7a02fc1b0835f03a20c141c1907517ba048c18c81bd125a2a34535867f031e10342808d8b02720772136c0ab0535098611282e1101906ee13080510062082420780bf01aa035c7e981a9037a09ac045902f022602341888443007e199c1c591d3046e16e435287d31eca327c1a581ba84c32cb402841b59e86140204cc56f013104ae027812a830b038c09840ef88da0e5a028c82900a1031e72d8236812f0b6c19881bc80a303bc11b809700a20ec40c286c080a3025c0778237081a01440e88bdd1962471c1c182730762031c0c2c0fb1655031e12c80270af62e7c5a78224812f014418281d101de08dc05f80971b7a31cc83a80d914d6031c7eb8b5702470e0c81840c78246096204bc3b300a2074404b838b0d4a035418280ef046e00d436088830532327a04bc051060a07440778237041202fc1c18261012e40c4063409781aa103c05f8035204e025c53886670ef60e5c0da81850256122c0fd894704b2263444f802104d909861d980ef046e07cc06a8051060a07448e38035204e29c4206826110861d3a130c2610e9602340c288fe84c300d481382730fda098419f40c783f609640638023024509b600f8e46830b192c53640978a62158486284a280a310340c280ef04ee09b41848f1d1cfa035c06a82370806025c02883b122021d2c5d48f490a0a0d9473c4097846e0ecc01a8097063a449414c86c0863b0c743e9813f170d0c7664f8a0b0d81025e1d9803515aa1fb48d880970356081c038833d0a721692136c27701de09b214cc6051106210c333860e84e71ac4139912484ef061406b80d501de08dc201827700a215dc1d7874b06c109de0c280d701aa03bc11b83b3006a409c538866719c20c4478e8e7d04ee2c3c3f69093003205fc07a848513e509de6708fa50a6e14e453f8cff171d04e614c8138830b10340778185046e09b46de8cd315ce100c73e8ba904ee4494452831d07620eb218ecf1d00be0ecc4f988bf0d82140407d848484ef09b45d48309046e0bbc3608fd71eb6498c13b426d846e405c360418581de08dc0c2901704da02bc86b8357064a39f4892426d830a03bc11b82d91772405c6de826d03a61b5c546426d81de08dc0c2901701f63f6457382ef04da0d0424284d504ed09b624d89f2830b2b9c0c28251815e1b8a0c2c18501de3f64639825104b106160778185046d094605f8122830b18444c489470bd21e9a091c1fb128e202c12083f5195103be0918b1101dd04ee0c2848481df09440918033046204ec18e81d1060a42cc1c586a50d521c641dd81e50a6614d453f80ef1b4609b41a5c34b112109b606a826d15aa025c0d5807313763364481431d8276110c1288123006608c410480bf01aa035c1dd81e50a6614d418e8a7f110a01c438c86b1004e1c2c5d4813f077a0cec8178cfe863b14d422180bf10360a743858ba904db022c133c489116e16f45be413b84a2048c118826703a2471c18281d107161aa438c86a5216600cc95281e50a6614d453f80ef1b460c7413687c10276050421f87d684db368c859826d0ebe02a2136c8970c4209b4604431da2ae1414538808b13d109b6207861b089a173476a85e910ea361a133c251024600cc118820901aa4a9413681e50a6614d41338407211a13e43e09223027604fc21f844d0eda0c7227ccba912050c7605f831d0e15099e01981e50a6a14cc27c87c1203a04ec0a0813f087e099c14e844d0eda205227cc0bf012e2ea4038893b06cb2e14480426d82460944118840d00661f3c53881e50a6a4a9406b80d50a0a13ec04585bd205e27945c191d104ce0a74706425184a2048c4be84890246035c12890bf0a6a25f4019823104da471c4638b9e84db035c06a83610dc60d6404585bd205e27941888b83089a478c18e826d23ba136218ec40f12a5094609190bf0a6a00cc0bf8e8f06be074418280d51706025c0388adf081a1402091c8290245056e20783b11b16127c7dc83651f75048e1dd812302b6094214ec40f0fe509461288aed08060a7216ec35310d50a761e28aa90785054e0a98d8e82b7103c2dc812302b6276c86b811d053a37741dd8ec71b090a76091815b1b7a2a4426a84f906820bbc13bc8930da622720adc3bb02b504c6021884e808b095c0228130836f206c207831c82b7048c1b081d1238e0c141c181d101b202b4573840d0766185c76689548247103c2dc860d024637742068b9e824710346de860d19a608c49528a91039632c41ac8ae7125a109c86b81b70612048c19288a502b6225a091cdbd152213ec1d98ae715be048c83b829d0c463eaa0dbc3b306b22b9c207831109fa23b416e8f55135e266a091cdbd1522435c20783b309f6048c1d78537132a06dc46a8c9b11ba361413b8463114d18363068a2f03a2471c51ad0b3173d28be30692a50462082420780bf175240143858953804e254c4b2871904ee24e2306c60d145b47541b0460d905210349528dbd08060ecc1b081d1060a0e0c06c80ab0a0a18344e4c0f9135f) (ReplayFast.packedGroup 6 0x13445b45b39e7a3c9c72c813319a1148e53e845516c912060d681a503050d2e0c48868866f00c404942e7a2020b9a17fc019001616f451182fe86630f64773431593da0254018809300e6082c0f79217162205ec8ac85350776176c2408315118e477c83c86a51a6e494c094831120522dc218ac17b0776485c2ed84810062024c039820b03de2c440bc91590a6a0c5478e912f24a612541d94315877615ec09483370696240a16ecc4f022902e619880b8842305ec523420b8422082c1b7836b23e20c5417a421185ba484410842dd841647c2108c08303ce08e2105d21705ba08448fa8bbf15a2020c4f18b510416280a16ec21123ea481c16e421184121ab40d386bb0062020490a82110a46322c8fe8bd713e50846221847f0421169620785b28adf0f9c846456d908643ca27ec0351d2913e623c8bf0866f04fc309833689c3013c18b44d3809e08ea0a9c1531c2d07060e0889281e703cc1718759003106ee35786a7054a06ea260c4b900e20b6c30944bb885613cc8f142239a16088c7c844a598d2123c04a44a38c921262250c01f091a2502226c21f1615082e2b48a570e5e1f8439690390aa6082c4328faf1005110609081b0885f12f43ff4427891a010c58588ab00b504ce2a3822702662eea204c5470266458a203c54707fb089c4ff43ad897a42921b2cd2704dd0d5e5bd8717124d0a361a483130b72009c36e835706ca0a3429b859d053d0a361468b0086cb16e41a48313004e1b741b584af098228121abc34922622f1406743498b721b741b59131081e033c17085111ee6048219ec3ef07650cc626b86bd136d0c764428b3d03050bfe24f849b0d4e1abc268850685ef16e4146c55903620a2e20785570241096e29a85311f2e2b6a0d8c23b05e901d6207807483533e8c5cf410d804e47b4131410b88ae2d9a084c17b100d03e6194835e818f09cc09740c38fea1df438687a920820342058c59b1009026e04d81d1021a03645739075015602b43ae80c301e202c45298b16818707448f080d88163042c28c80b1018e06c2058c10903a2043406c80b101e236f405580f901fe042c22083410a32103c061410d965a042604d81d106d604241358113018e0a2a084c10b0a32026c0e880ab015a02bc8f0875d01e20e2c36c81090625042e07c91148213294c5b540f98136103417b80f9060e042a07cc09b01f205f40868c93153a11ec540838306262f1c3e28eae81f3074407c809b05ee359c18390b316d503e671e8312818f026c0e8836b0352042418991e10db20364028838a813700c401b81d1018e026c183812f019e031c43c409b813620a4063836b006236f40e88ae7125a41d420680370062044418980d9007203e423888d70217359c5b540f9807200c4007800d01f204741e391770a6e3aba063c82901360dac0188dbd03a22b9c4968039001e4754063811108ee11f4543409b881e042c0f485b9013507a61b591d50c62031a04dc037006200e404d80cf1b7a074406c907506d62ec429b8995109a326c10f878e813707a4018810b0072026c0e880d906d60044006828d070605f412d857513910a368598c4284b7103c189836b1b7a0744573892d20ea0e0c1aa8d3f04b612920f4c031006e103c01c809b06d636f40e88ae7125a41d400786d9060e0e2c81584a1025e05f40f4890b121a03e42768627051a34347bc41e9992e11643fc409b8062042c20790d7013641d417f8307128624e448989650d8a16c40f442ffa0ea0c4c51a838302fa0d548818e2511fd06a6084810b03a20dac8f080d90352022c46c42f788e247f216ec36b06de0bda061c919122a23ac0618916853330cc5278a48808b15b4022427786aa3642136c40f1041092e6b3849d1a1248ca0eec0f50f6906ee1708200836f34c463c82271ac5063e1fe8f451909062e3338574830f362478d4165815a12ea0adc0350fd9048e738834880a305e47e9404f80a2031c091804f036e056c0b281cb15ce063c4968427076600dc0f28b2109c2062a0adc123009e072c0ad8186836f056c0278123018e01447a08f1d081a06dc23d912120e2322c2018d76836f072c0c3cdbd030d056e0ad812300a2058c0e5804f1962031c18491d51e3a06dc01b81e515ce14c417f842701e22ef475741b78246031c0ad81cb009e063e658894e82b7048c02881cb009e32c406391d500723c740ad839722e2044c2998b8f0f4a10220adc03916b504e602d87e915f1013e09181cb00a200c406a81a9011609ac5388019009e199c11b8f650765048e063805102222a742068123080604e41d98b2102b600dc86681e5085e062e2988eae82b70144063840d02463f4c08881390806056c2388ae7046e188c948415b80a2031c206812323aa04445d48139088608246c58e60827304447b2803908f64aac6c58a32824728b4063c829081a2e7c0dd8051024610340c581d1071603646de8b550d4a02ac05880c7006e3d940f290cd0a6603c44ca87d9150d031e091818b03a20e2c35381bb16aa2b9c6de840d01b241d41828051018e08dc29b85390272265431b833705ba0eb4733847b02b5062e2068123088606ec0288209017e0c440c582311eca36f45aa8b7324b237a412d86af0d6e0cec38c8ba9049606dc385418b8622103409181bb00a22d5411b818b0ac20c440fc82e100a2))) (q (q (ReplayFast.packedGroup 6 0x3b12031c3df1fca1cb43d682c51f5a05f44fa806320c2285a083c3b11a1503b61d88fec81bf0b241d883bb1d1903161d88e1a80a301441dd8d3c80b330fc2368397001e004458a405785ba0f3c1eb802b1b1a015c028c54d03b20ec46418d930086180c4fc402b85ba0f3c02b8059018a00ac008801b006238540cc854d05920b0c15882bd1fba3e9c7ab8f8d0c1621c48118723064a0b6c7718a7101d900ae16e83cf018a066402c80570a9a01447ee80df1c2a00ac16182b1057a3e9c7ab8f8d01ba182c77180ed01ae03547098327170503b6305817f03b2313c4388adb06321fe455840df82f603b4227405185ba0f3c062805700a20b2470a405185ba0f3c062805703320b140288fa681bb01c482c40c580b2486c02b854d018a346c1d88fed008616b44fc40c5818a0ec402c80dd1922016402b80dd01be05fc1628e0881bf016402b854d01ba386c0218095017e11346e940dd806a045202cc2dd07a6015c1e78fd507ae367c62a8059207e400c02882c51e99033601a8475072e14c472a81ee80b30b741e783d31faa0f5c6cf80351c5601641cb855b018a400a02cc05705ba0f4c715802b07ae367c1e78fd503b2110c066900308e60ec47fd8d131fca038c246804324de32fc15e86f70e26182c7cc8f1500b2041c64b80bf029e313c56d40cd85ba0f4c71580c58592015e16e83d7079e0f4c02b8fd51b3e25f474d405785ba0f5c1e7822b1d0a363402b82111c29015e16e83cf07ae36342168fa70d82015c15c8f8c80af341417789ed1dc601ac0198bf517e6007c342879323e63afc10480411e322a8c12b87470e861bfc376873900ae037406f80e103da07ac06280cd033e15ac3b246859f4e0b1c7ee442d8d8239d2115c2dd07ae0f3c216822b12fa3292115c2dd079e0f5c21680350456045623d820b02f603b408a422b85ba08ac1dd8db4884b282424c8d670e4a126c59986a70d5e01bc03881a3106a2a32115c22b0abe10941d88e8c8ac72ef46d04425879e0f5c216921b0456157c2128e9908da3a8c1cc856d127910967518463003e038c2fc8947058239bc246926f084a1bdc3d78a9920a20824848825b1c7d08ae00f83cf07ae10b401a921b072e03bc1d8844312fa3a647518e8d091a038c2fc804324de10944a382c705821bdc3d78e7b1cde2a6402c905102fe082405f9091074208ac71f8563169110b669e9033254a371c89083b10886320c6ce8d2b1b26007c071848d24de1bdc93d8a9885bb0b746cb83df1fe216ac21686d708f640fc6498ff70d0a3ec236bc2dd1b2e0f7c7f885ab085a387c36d86d71a1d1b6e16e8d971d2615347498d0f18623caa36bcdc707623fbc37c8fe089af147428242dd89ae025416e8fc907b23fc41088e1f0a96053c0bf8fb10dae0b1c7fb46d795ca3fbc2378461112d135e7958d0f05ba3f241ec8ff10422387c05f854b163e1e2c38080010412087c8608e9285bb135c70f83bb1d260b7423f8ff7185a01441628fb089af135c1dd8e9289af0b7436b86db1fe2053c221802b05923fdc23983b11fde343c7f080e309ad1b6e90d817f1fee0b1c7d844d7975a123408384d7246e108a36bc6d71d260e3c81b90be8daf343c2a683b11fc2010c36b809485bb00d495283971d260ec429f855b1a1e3fdc16e8ff70d063fc216ecfe100861b5c1648e1f02f60b7236bc0bf089a3caa360c40f2369062e35d818a83df082c0f742a18d4a0a82166c20b05991af6633861b881e186a35bc2050a7214c440f81fe88a30dbc22840bd86de02f2307c36d0c1d19fe5ee823a8c9700c445446499fb208ea0e5c1cb0e95188e06a871a84cb2a2413242ad86820ab2150c6b1054118868598d1e8c1b21a404388368c07320c0db821f1a791106027830c887f155c4df442f8c5619a2121c2431c32110471a842f07ba34ba217cc95088238d46eb8e330bd218841218e190a9610bc55d843f045a18341e783d91b72388c71786230722180c3c28dbf0fc208c4824892b1c3a0cf457682d31d71188e22180f50ffd10fe6eb84411c6a090c70c8abb043e0f7460a8d2f079e110c3ff86471c4603d691084bd0a76047421f8aeb01e918861218e190046325230dc2f723cd090e1218c948c2708bc32d90e48487090c6eb460d9c6610bc6fe86690cb623a2121ce33045a090c6978035088238d42a085e90c1a02fc1d88e1d209204cc3ef8db90dca08d47148dc71c5e0f4c74a8e228c1b38cc2208e350bd2150411683b11c3a159c5b14441885e16e2121ce330486388c1ea8e2f0c26032400e822d048225046dc848d1b8e38a2121ce33048638d421789a48487090c309442f992a110471a8dd7085e34bc71982431c3a0f74306461780861132217c6171c46110471a842f079e3862217c4411c6a38cc2a08c951bae08b430b8e23085e36e42f083b11c3a41243ef86e5046a38a41e98dc71c5d185e2178db90066103c74a442f885e386464a85e11c6604cc309c3b11c3910be6eb84411c6a325410f83cf1c463ad41c78c1507b238bc22184410bea1b6c21784fa8883184c6dc84411929184e3098b111a5d184e64a840f1872375a308c545045a411c63644419c6607642f081331c3a0ec420784408c1b0ec470c46058cd22282283c59b097a2c6c3b88017087e141c29a85f31651176e36d83428b9b079c041822b0092) (ReplayFast.packedGroup 6 0x6140b490c11ac505a60c281690412033c85c8ea922620f7479d418582d20824067821b030a43046a1418582d2082406790b91d52086c1ee91311d5905a610480cf199a42e4663816900660d6c0c283dd199d06160678209226105a610481df019d03be9198d672201011670480ef1b5e323c0108bb325461ccc37f80ef1b5e323c0108bb3008a37fc1d88a991c0103be02283bb1bfd011664781851b5e0114705854b01de373470483dd0bd234941ec83cf13da381c7018dc502d21cdc6dd85cd046206620b4cf4f00c2011407781851b5e37347058e0907ba34941ec8e07079e380c0198eb500e6366c6f6809102d205d44f685e90b9a06640d381af03f240bc47183f3091d06be6e680451c16382407783d91c0e0f7469285cd079e380c2f49233040e380429b856f0c21069e0f8896b1161066684c85310a6607ac10141859b9a087c03080451c16105460a83dd07b20f3c70284431a4a381c07a8e0281df01143608e0a80d700842134045830a01140a98199030a01140a9926d036101160308dcd0aae00d41d881c322e6323c35e8e091c02380c1168dc500d616540228dbb01de069c2398e05096e1094246896923323dca0d3cc8f0486194c08d8daf11de1812077c567006a486c07782431c0a150c2fc8bff0469066658882ba830b3494647801d1b9a03240c28e030aca0f541d88e071c023824120822d1b5e25046e38e38830b166c21f8c8f1b9a38241168d25019237fc0a983db1bda381c3b38243030a19546d785590b6e19942078850830b01846ff8c150aca110c22985071c09054e414812082a30bdc2db4115909221a2086c02b1d41041e03080351dd504062a685471e7503962e98f828107073418640618106079c0308107046e47d2030c3bb020204345a88061145603941058a7d058249b45ba4061822a04040308b75242e04040868b5100c22dd45558b4d054e29f2030c199005204040868b5100c2151404182a9174a2d343f1914b154a1e242918390822b06640148061010604040868b5104322b24951872f0fc2301a086c101010601842b4836b13ae043408a88df159104560808199034e06bc08a8a2b123e021c9238b0d030221a2086c10113ae04340308083043606640f3836f06d603ec328830f046e0454090891e822b0404040820b24da094c740410d80c2020c10d819906de0dac05f920b01f5040635f86ad00c20404040820b10f6043458885f504a6020c10a81990d6a0dbc35d836b0d0249b405f83110ca203ec4ee89c5056a2842086c08303ce0dc41b5823906c904061b8836d0202274c0cc8abf0531040608081078106079c7a74101833206e40808a2507ba04845a341018106095c18f8199161a28dc4f380c9022901865868bdb06da1afc04181e70202093458681a7035e0dc41b58b6d168a095c49b893506360d145cd8869154a0182080c08306da0dc40808081241a094c5b68b450e562e6a080ca59033103ee02080230a8a15a447a40e58c52082c43d40a58caa08bc57c408f804e489a044c60b09f101f600f8b94804b01f40128fa921d645b42fd407d9fb608241188ec11a0e01042b4807d011209547c481ec8113023c77280a51a0e01f400f80ff04623b040208209004a3ea40428d8f02a6016c37d87050112019c7e5833d1149023e683807d1fb608c476080411e36082404740a580fa3f6c1188ec10ad2341c0208f1b041202fc0648d8f01ca021405240e59d8209540f6873b0e8a03944f68ee481cb095411e87d104d23ad47e540a59dca023e7c4897480fb385c78d8d07004a3ea40cc9159242e14d41dc804f062a363c06482af1eb218dc1848eca804b023c78d8027004a053c0cc807d06c20e0c18589fc80fb341c03e8d8f011e3c6c0648199009e208a047c08f21d6078470b81850771023e683807d1b1e00744578fdb011e3b041188f1b045a0324052910b1d720b647e28f590262038470b90a70a7e0ee43298106814b3f6c0478ec11e3608b4118807d1b1e0324772802506820bbc12a80a501f6385c0aa81510202039478d41018dee1bec3a087550fa20a1c14185eb06f60f843cf877681f708c403e81991fb6429c88d83b91cfa194c41e907509c102967ed8f1b045a4494410408f80fa363c78d8fdb0436010400e8ee50192286c4ba407d804a053c0cc8fdb218249b401982090462013c0478f1b1d82341c18a867500e601042b48e171dca3f2c00f8101014900960cc8fdb004a08241188f1b1d82341c03e8d8f24da013c774802710d23f7c70b866d02fe194c13689cf12ce09a4185810c80fb0104064801d01f6437437b86fb20721c14432808904aa019c03e8fca84db42fc0c2cafd056a3d6207dc01d0192020477288af12ea16140444025804a43ac70b4025804a3d640f082b5077100968608d8f03c22bf477288af1e3600947ed8d07045a03240448703207225d476080fb21363f440c28fc484cf0324044422b81923cea111c26d107507be10d863a83d7433c846419f87de423209cc17500e612f491080f5023a14ec13341159352020a083c043027103b62c8839e81bf0b7c54b40c58df23eda031c05107be018c1d88fe50fee342c01d8e8d0a9a30c4791406380a20ec402b83df01da037c0628107007215247f2912108f6157c61f8e8d1fc611240318c1304120834111829704b6)) (q (ReplayFast.packedGroup 6 0x844052844308ea033415989fa814b029406b80d503da084401a8397151e0424201840d0a66022c0b08999078e0bfa066c45b014a084409c850f0a1245fc3dc86e50f5a450c06684750969116e05280bf04220fd409c8c6516de15241d88c170c2e2bec952844308ea12da052c0a5058f04e416384138826112425b42c787620842159c1390422281c2249129076227c2052c211014a1b941d882b32336281a159c211014a1b940668475006a0e5c29a90e71ef60ec418a8139095e305c078912305662b8a07fcc9918210336108850d13f6311c90483b11815029618a8139014a2bbc1628ee917a902963ef8211006a04e423a80f1072e0ec429a90e71ef6116c1598211006a11d41cb853f07620c5407f8139058e2b8c32980a503de2be45698ac10412033222dca0713e244a422d8c9914010ace1628a650c6e0acc5c0443b87ea2ab41ec8ab6858f2acc18a8afa8423084421d89eb07ea0b1a21dc21107ea04e421d8bfb0d062fba21dc4650272117c011813908760f6462b446580460fd409c8c5b08ca10ec63244b5881a100c4c942c794020f6450642c197ce16441df421580e601c425a4211842a136c160821115290b0609c84db058e2f2426d821502720b241608add175639d402790c08a232adc283c3cf1541136e10a821109b613e6011802d138d136e09c845f08762c743c387bd09b511ae54d91291565085625c8139147e085450c802d08d613e210ac4b9042a287c25c8139005e117c27cc43b14b5085625c821514a212e409c919114b5085625c8471021e085427c8a4a842b12e451c84710a16142425e83ad00d245e43b88a27028628c410a831b0a3a261a27cc4b907ea0f3c531410f81e2043a270c50f0a122664215899289bb0f5c1ee8be6896f143c28684dd0f22138425b8c1689c314342848653224612ac89d8c0a89bb143428486eb0f7a450c2558653188d131e1168b58897312e41fa8139098e2fec1d88c1b18ca283489185430ca61b943ef8af90412089c85c8afe898f12e409c850f0a1a131c2698bf5182e281c021839d0f221bac3de83d7185e136c26e84430892116c8dc8c47187e315a26ed143188e01641ef8c5689b7143428491cd0959134e1d88bf4898f12e409c84c70762134c231844908b62a545f58bef09b60f5c5f344db87de46a4708917889a7131c1d881390972194c287850b0a1a142425587b90f5a0f5c8a18be717d60fbc1ef8bef097a257a263c1390972194c2868509098e2f8426984ab0f721eb41eb9143180a302c02c83df1821134e09c844908b6302c608805907ae3012263c6530a92143428491230ace1e4437287bd0fbe12ac1eb858908c6112422d8209076642e4263822713f63d044e344c795d22bd402c8aee897304e401484b907ea0f7463244c1880625820a8c59b047e054225cc45f087512de1ce8043140d12d659c918f17cd10ee286850908751016287850b0a12257c202896c8947412c891443b8e3a2c721fac23f0b7104e609c823f8a1e1424205840112c104e609c85b918dd04e6509823f0762300409c83dd14d104e611f843b18760ec460083f502722c1221dc23f079e0ec4600423f9842284c287850d00860e7437287df18d6159c11f8b7687eb0fd453484a308750fd61fa8b76895f143c28690f887eb128c60083cf1876284c2a6821f07ea30841f7909707b2317c25e841518a1129610f81da8947284c010854d18d6089c251872d03b5128e635850f0dca31b41d88c2088770f7460043f5805e143c286821f0086076c2c1839c82732ddc1ec8c5f0066152c0398139012202fc06b83f518420fbc0cf84870a6e0a1c00585bd075d0fd601183f518d504e61c7814f02f6090c09c8ae518a110e621d8438891f19c436144538a722e5a153c2a71601113e80783b288830eec11d442d8396435a213c6c510251096135828287e70b645dc43b9848619546e940f5924a24ac49087b11071018603080f4873f018422040df80c2037a09cc06102710dee030842485ff018417f437180c2263a079c06101e50dbe03084c086db0184269410980c204221b5c06109490d9603084a2809f0184027409780c2025a0eec06103b90986030826080f3018403c435b80c2205a1a5c06117610d160308f32864f018432542a180c20a8218fc0611e590536030814c82ef01840bb41cb80c2072a187c0610b410b760308e7e85b701842cf42b980c2388215ac0611a190abe0308d388553018462942a780c22b6214cc061159d0a5e030886c850f0184538428380c22902140c06113a109b60308a9684d70184333400b80c2002a12bc0610a51094e0308512849b0184288424180c2131a0c8c0610321089603084da8433018425c421580c212d2109c061095d082e030892c83f3018440441ed80c209aa0f5c061044906f603081bc83c33c3478483d91e21077e26e84e309de13ac4d340c3838a0a042e280a301861b420e1c6af124506e617b85ba832f13ac0cb41af80c2168a0abc1570695069e4ad8c90833317cc2dc416980c21f0a091c0cf02d206140cc820922620f74091419982d2033c1048199045a084c85c8ebe833305a406782090332085485c8cae8333033c10490b91a0906160c28169019e08240cc8215218231da0ccc185019e08248608c82830b05a406782092182351a0b4c0cf0412) (q (ReplayFast.packedGroup 6 0xa4066801b07a20acc55084f708c2264a014c0cd00360294287850900520a4417583d107ba0acc61a927d0aaa2e4c282817d1eba2f4418c8985243e0c6c59f42eb80520bac05243198052100413342eb88fa0ace066801b07a20f6c61442918052102c133c0cd00360f441ee85b9186906767079103022100a601480ed82a2087a014c19d014a24c405280cd00360f74076801b019a00a46258ba118ca039c22390c721a10676066801b014a1434284902524f208440ce893124fa45c4007826707de0ffc56589a307ba111c6254267878e14cc928419d814a409493c821122e2003c0ce856d19be087e066801b07ba0f6c62d419d8a16143428491e3033a0fbc1ff821e84230294287850b0a1a142423e847723c6359c108421f959626b20cec50f0a1614346b389968313021c4314171803a099a066c19d05d610042dc8bfb003606740668189043e0acc175840102e2142c284829109ee16c44da429185660bac2008509052216c44d54291803606740668a9503120acc1758171074a142c284829111c105c60ce8170847f08fc20842eb8a120acc28788ca8567006c066819d0312087c287850b07fe102c3678bfb056616c44cf421f952a087c1ff840d10d2143c0438846843f143c2858509043e267447e815517de1414215914117d5087e20185091ed5062600d850d0a12062410f89051332100c043885e843f143c286840d07fe23ec043885683130674287850b0a1a062410f83ff09ea265a10fc50d0a12266420085b9234626c20c4c19d019a2fbc10f818908160ffc0e785b911a6060a159c4f50282073c0c14291814a112c5f58609097a13745fd8555171a0fa4348805e833b0334148819d09aa0acc1488a790a1e142c28681cf030605041d883ff220647a44cb42b38762135453c80a50ab6087c24d805f236d087e26a81890682006c350850b0a1a14244d6899902820f7c2008403030626c442f81cd0b96262a0cec0cd052202942ad821f08f21fdc1d8800f056606741da836505d60ffc27a83c485d7033405286190d3a1a5c17583410d1e1e8418c436586ca48148b743198a1a14244cc83e1080216c44d842eb8a1a1424626849b11b50676052850f0a161434175862d22de181c1b29071207a0672175c50f0a16143490282eb033a13ea175c0a502821ca47ba42b38eb6029210fc01b043e0eec57a421f8a1a28045b480c9043e22b41d88c10852302941d88291088611cc15989c713e227ec899802e85670acc08482c7a282302a159c0a50ab6142c286850915362acc55384af143a1e442fb87bd09561944317429187624a9414889c715362acc2038a6e8523006c14892a5076202942ad850d0a120acc5718bad095e2bbc3c887bd0962194490e42b387620acc3ca84af182e151c6188b5e856702943f38011001a0ec42848701215a305c0848bad008611746238f1505d6315c5cc8f29097e082459184d71ef60a0a149c45d02110a4695283b1140e27344f891230f2a1cd493a89d8842326b40cec3ff132d03a61e08396819b03a4066417197de006c1ef8bfb02a20f545f340e9803603a41d889eb09a62eec56e8113a42e0292074c0a507621cb43cb80e917ce0fbc3d68741244a2ce40b8819d16fe044a0cec0a5063249e45c48293052210a41e58bea82e30ec4396879701d22f9c5f7815107be2fea09bd03f17c1044e5fd80ed847e02c2066c0cd076503a6052918f07ae2ce40ce8bfa819b40fc052402fa24612bc503401b814a033450c801b207e28fa00dc01b019a286405280ed14c2485c50f401b805e295400d8a5101da0294285850d0a121e0c3c387ad0f7a108425585f70ca20f6485e8a62805f03b40748a45019a2864052850f0a16142423e802f143e00dc088811302e207b41fb899309ea2642017c0cd1432029423e80ed0a1a14242a9802f026d006e05280cd143211dc076850d0a1247fc00d8037143e154c09bc3910f0e1ef456284aa81db033450c80ed014903a60668a19014a03a4076c44308b2111c52a8a510c1245e452583cf01d903a607486e50f061e4437580cd14320294285850d14c2287c01b91ff14a21084211852700060e42074d12314b5039e30080e70851033607487870f7a04dc52a80cd147e143428486aa81d3033451f802d01d2110c1084137819a28fc01680e9088604dc0524211a1a2296a09bc46f14b629442a2916121f503360748443019903a609b8a3f254a0ec44e08c7514b6287c522822701d2448a09bc461026e270209cc4a3181904de0668a3f014a1434284914114a212b430487bd0f0e2c7c2a580ed940a298a066c3b11382042452240a5827212e410880a5019a286407692a50592287a076c4b9014a084409c8443076229148948a5a819b029425c80cd058e2942066c21108ea12e405280ed143e03344e040eda54a0842066c4b9014a296c11384b9014a084452d813907ea298c2a483b10ca6291457c905d095d029610883f50272143c01a80a5019a110c1cb83b10a7e464c8ca91cd0826118c55b8aa7153601842b380431542187407640cd814a084409c80cd254a0ec42358137140e44a44f8413782120b2457140cd8422033423682b3026d0bfe1d88a9a856708441d8813922520fd46088683183504de10883b1182e281c084c50d0a1204dc25740cd842204e41d884b6814b) (ReplayFast.packedGroup 6 0x17d47cf910d0c923ae40c28189051e359c0948e2517320dac8964189881e45748158e75043a2e64589891c82a30b6c0cf414186b2070c5c74139975204de8d68c58824f405c76f411d99863bfc6e58bad1df5044e152820282171f9c0088c4482130c6c4a540ff917a2302076cef51cae0ac46ea400380061f52073c517055a1ff46d440cd84ae0eca05ac75d05d102961358236811b09ac1024083a2620d0a037c361175201bc234846680df0d845d48a4c8097021c434402f922e25c413e895880530c2c5cf401b803600bc0149173175e0aa417a4029881e048400d802f223a17c42aa840f18d216ec2cc8028805f2c4400d85f104761d9c2cc828080531b5411d82af1e9d006e00d840f024219a200dc40f227e31a404a85f10daa00d42ab88530cd22de43318d7304c22c4411b8083021605a2004c3090839000e0018029003602949368afa800700240018461021100a6004800308c200b4286850920fa4342001c0090006006c052802917c200d43f38473058d00a61d8800900360294287850b09a627ac00f80290a6615542ae8bfb15ba089c5dd872d0e661e5c37f805d033e00141604029876200244f5914117d6134c00d80a50a1a1424017802917ce0fbc84b84bd17de117425687bf0e6a2eec9368adc805f0294004914117d6182428685090f321ef425684b1088600ba014c02907ea2fea014c029014a00248a08beb0c12143c285850d0a1216441e983bf17de00142378f150dfa1ef4258802f8ca218ca014c01b0412089c84c8adc8013000c004802905fe2a52014c029003605b402540298012006c04080a50a16064c017807300de01c45b9817b011600a4266903f042a2f9c59c879d0e921014425896f12a21f42017c02f0097291c00d402f805e006c01880a50a1e14240bd832723fe0dc41d88beb17de0fdc222819d132500be0018137014900a6052860908ee439c001801b0432125409b4009803602940048029006211dc017804b011a006c01880a508ee03c45708018811b006c05284770c12439c00180730432125464c8c11079a3012025c1cf222d00be00d80a508ee03c4025802f02da4032025c01b014a03c45928031000601b405a801909c2012c22c80fe805f006c05284770c12439c0178031011a01bc0b08090811b006c05284770c12439c0018509037a125464c8c1108b2258a017c0f10062445c0b0816d011a478409381bc8053002405280290d9e2adc21d84d508de00ba014c50f0a1200a455b886f119500a60018a9b231a0024014899909c210ac22c802f879e03b2014c00315360fbc2834009801213e40178aa680130334014801b00620294287850b0a1a311c223921514c21dcc3c187970f5a108c21080e70012036c2968b9d20b641a41df9279156a19f461741098a1a142483e8a60805f14342848447005e12b2066c02902262bea017c50b0a1a1ee43de87ad0f0e108429383908053006c052850b0a1a00a44fd84470226273453087830f5a108c07380db019a277a014c545014a008c01483910f061eb4017921700360294285850d15de108c07380db159a033673b92790422408a017c54500460e44856878a8053006c05284470281000e052850d000600a401789fb188e04242c68aa70412089c88d8aee805f042408e81dd014a18240178a05019a00a2084c02908c2042409c8a06805f00a427c802f0dca1e0c0c4854502a20e420eec02909f200bc3728783014a110c23783910a8a06265598a070526315a08ec0a5023a006a0a0c459242a3102014c02913d600a400d8bf52246000c5f5814119322a543ca87010086131c78a4141805202940018beb00362fbc4f58293152a047601891fe81db006c55080611559033600d806119321442058c021041a076a014c0a50ab6000c00d900f088611cc08489fa8007000c00d80a50162110c222844b005240fc90a8bee816302c43d79051005d02c6001850f0a16143487d80e70846108400380db0a5617dc1d187950f221bcc3de80a50a1a142425580b1019a2a14559865b138e2a2c8118adb059e2c0c53a40cd814a11fc5c49025042249e2058c01b1cee00a600d80a5137a2a52001c50f0a16143422380b10846108400180288163143c28687af0dd641443c3839b073a14943444029800e149c6d5839c803702940a080ed0162147c08e80cd0036102c2dc802907ba312a014c0b1081616e401480cd003645041ee8ab6823b12f408e81dc81db03b40a0415188c211645564141803603341e883dd186a1b3c058c50b0a12050405889070a1e267400d8403031102c60a0801b043e006c11f8087019a0f74058814100520e3c286850905220544133885e8523143c28484c0847f006c066850902820f7428788fd0a1a24140588029071e08fc133c2670b720e9425e8ab71836473c09c8c64847f0504284850f080223f2058c141003602c410fc40f08020546287850911fa021c42c40b1814a0acc058821e8283054410f886f028105460a0886f02a2142428588e082a30504200826709ee050420084d50a120fbc25e91c1005203341c780a50c321a8434e86970a122adc60d91cf027226ac2f687eb0d15050601480cd071e006c287850b0a12267414883dd028212f427b899302a2473c55b41418a1e1424285899d028200a4548823e8523142c284850f133a))))) (q (q (q (ReplayFast.packedGroup 6 0x3e4904848b101e0f4c6fd40f9876237c46468df90dca1f7c7e7822d1b9503a66fb806f1be603a401a855b0fce11cc2658f87099a19ec0d081ab07a6041c2d28dfa81d332346fc803507a637ec8b986bd1b86372c2ca822d01d21e5439a8bbb162236b2074c3b11be2159c6468235241237d424584732142090c6ec8543136501be6fc83b100e637c40379229078a37ec1f38c8d18da1b9407c406f80e600d40498c8d076237c46fc8035081e100c2068dcb172242341168dfb0a6615042f480e9086a1944334875b00de37d207cc7df16ba372a06bc02f1b9502de1e78df2812f152c1c88443012e37bc1ee83cf07b2348c6f98df700c23b4a04bd2a51b5a15346468083876237c41fe8df880df204411a402f805e01bc07c887880df01bc2f0912705ea00bc0e880d700de009c17780b701064494057871920ea0c4c61e90c100e2025c166808105be07f414b81bd10d204b443c80fd12e6160426240fd914213ac1a9869310e502de0378027005e02dc82640d7805e009c1c690b30106035c05bc0b70e31035e76b806e816f449405784ff0625020e826806f90f2227c01780f900de0c4c17a406f805e1b7404180270bea0d24107402f85ea0c5c05b806f081e04940e9802f1a4e07dc468825f21ae21a417a82ef0167065c449406f816e0bd4693840f03ee234412f80b3004e2c3c037888521be14dc299853b061e395406b840d220a3abc2ba829718920d7447c890281af0a1c06b803507622e9c311815b201e409c02f813a80df02dc17a802701fa0a04693840f03ee234412f80d700de056c1de82df073d01be05b80d705ea009c07e8281081e07dc46882491a4e23bc587825f016615847fe83b3080644142bb81cf11460a5c44b850500dd03f605b82f51a4e234419a828705be0c32063c6d50bea0a7c2ce827b160102de1ba8e5d0daa09bc01385f515722ebc17b89c30a7a34a414f40b38c36234203ccac3047500f6091820905ea08244c1810501f21b641c0807906aa02cc05b81ad029a00f412c40b784121b64082838100f20d544c180f9084a3c7401e8a81016d02ce5dc88cf084900f610486d9020a0e0403c81a706aa260c07c80b3084a09ac358832d018e08148338729016e0ca401e40b79d3a1d346c5403d836611bc23c80fd21fe025401e40b38cbe0d541c080f90db20cbc0a581eb0bae140c74e874d03bd01e608283810412260c07c86d904ca0d7c0c78259034e082408283810db209948168079035a06cc05b80af14ba02cc21290b50e5213dc0c18191003210cc09e4191806a0eca03cc65f205a06440068013002a013413591c302ee01e43a68fc313e5064614182050d6e14dc85a872909ee0c720c7c2090db204141c0835f205a058c212826b031609b410290b5031e1ca48d98fa30321063e104810507021b641af81631e3a10920a6ca9d16e60a0c84786b6820b03e436c8209071644240d281050246260c0a68a9d16e608147e386b6829b0d5c90c80e6825f0b1472441058db20e2c0d082090246041410081ff0a6e004c00a824f0cf10416104812313061b641c581a1221242cc07c8247020a081400a867907f610748e88d8b1d750416104812313061b641c581a5221242cc07c8571054a419c1508d8b0c423a7207cc6d904120414091812f004e03e44f7902d1306083c0a6838b034206940e88d7f219e23942d382cb037614f412d818e8377048c104902d004e18fc1a2818e829b40b40138381029a2394100826d037614dc0d683c8829b27bc0a690cf034f0804136894d174505362d38b3d065a109207cc0270db20c1c6cc838708ae22cc07c412f8802041636c810503a20e2c0f683070412048c09781e10092013416e91b0820b048c10486d903ba078c0f68307040610440ea88c7216635fc81683b3041a395452e8205037a05dc0068015153a009c7c981a706560414279814c841b14c429b8ffd08f21ca2101c20917864434100812283db08a40f1c2092172048c8b685c92231069e61581a683c30a0c13981fe83bb08240ee913104510776104828c839f00c40f68762833f0714449419da08a0ebc2b982e683270bbc59d8bcb05de2cec920864311260bc444741898e7e3c6a0c2c61b2249054635b8122827f139c497412982a2006c8f68e7d13aa0ecc2ad844e824f09fc22e8dce81972b1c1d88185081610040a880cb081e31a40908127196e28849138ede824f103c63482ef03120c5c1f68311024e08dc0948f7d03260d1c09f901502e6094a0c9cf9f068617d437a86e7171e31640f041898dba3704815867f1301032e1d8840f030a048463480cb080205444f6803324da23bc0f2809300ea14c403683af03120c4404781e2831304a416e8e96830b032c20083b102a2103c7a79101030a003c0368071158e43840779233092a41141ad82dd0362496c2448ed4830b103c04991bf05e9032e200840f006206147a780932202103c18a806d00e2438411d80ca830b102c1d88151030a05e40c48193191611dc8ae89b8832700c42078092831300c420780751916024a0c2c40f10c10546207815100623b8420086d502a200c400d816d02c2002c0c481b3030a0dc20c4c40f221a094a0a8c151030b006c36a89d50be905460a8840f227d05467b883b100361b542078081158e10042058b2102a2397c394926d075e) (ReplayFast.packedGroup 6 0x33c00c8315029a01c40528ce103e208641ff80bc814b05ec03891dd01d60c42038c0eb019e05340b6816104d6006418a803100e20a6c1b88179014a0c4405d8649040e14c422740a582da05840a6826b00e200c414d80cf061202920bcc16d02c20534135807100620a6c0758129032901c607580cf029a05b40b0826b00320c5410c810519c201c4094831080e301c420890cf074a1e040c040eb819e053400c817902f605b4463915d060a0e2c35480eb161e48cc0c04195814a0c420a6c019062a08dc06740eb80320cda052d1fd10a90066067816102da00c4045813f050e03ac0528018819f058401880cf029a0a1c8178b31032a074e01e830c832b026c186414d819e0cda095c8c71ddd033e017808b062a05b410c807100e601b400b817902f6074c8ee81290822322c221814d032a2c1c4178de3074e0e9472a812b071231640678bcc83a705b4036801300620c4c228812310f1073e32c87e9209104de1a08136839721144a484e7148507261dd8124825f04bc80941a983521c7a0e1c1a904e1070635281c281f7086c07d40df8356037a085c4730215008601084a4821f11c408741bb8ab646da0d4c0af053902e628c80b8834f14e421841978a2a083a0cac16d06dd0646125849a80f70b6c03d418f885e19aa074c41d05ca03a20c2cda500a20cca0c1c6c720850606583841082df16c421341639ff2227a0aecb371c2e118c7ef415b8bf21124829414d9cfa17542ec827a8297174c2e785d1116a24fa090c4430fce1eea059c01b064100a6450889d05de00a405988690052009c017831103e209a4057800312ee06940d6814b024206041ac83250ff615ea0a5c02f035225da090c9ed046d00a601480af005e0c1441181c70d9a000c2f0825504120dcc14287510e82023c2d586dd1572048417b81b9175e487c1c783b10d72214c12684e7117606cc32787d1093612a444b846d197900a600186dd005e023c18280af1572048417b81b9175e487c1d886b90bc62de415188430de1000e017814b060a0c2c17780291d8e000c4504047801e2c3c3844003911e227c057889d1046071c253863906ce1b140238891113205343e587c705f219742f485e50fde000c434866f0ce20eda0a6c51b23b2467426a889b04ee21a2014c02f0052052e057871e823f329c60a8d06815f052c08f88a10c72103c44f86c5005e009c38c81f303ce449405785ef029a02040ad82f3008e22440ae886906a6103414a889c82bb07440e5860f15e5056e08f814d0102052c4508639004e449411e802f0e3207cc0f380af0bde40a40ad81cb0b1d056e44988691752070434c87790efa1dd43b087210ed6475c16b832311320654448815d184a13bc271889d112e12ec44d414d815e009c01785ef20ea036486b90291126074c43481971139047e01791d51126103444e81c90296056c44c814d023e22420a6c02f004e1c640fa814d224a092413d804f0cd1056e44e802f23aa224c0a580270e3207cc057842d10d20bc40cb414d805e47542068651004e1c640f99125015e061444b89f30916224c360889d09ca103c44f81c9215e1f243ed8cdb11221f343ee86c5085a21a45d48505032e44dc65990b11a2a3eec312889b0cde1a6c19591390bda48947af8fe68297009c01785ef111d04fe860926d009d04f63138f4a827700bc787413585a648b2096c2330fe1049606583b28227058c0b781bc814707140518695186d00ae0158e308223044c0914107811640bc16e4105843233844dd40fd89be04fa07bc057200103a60f583290449035e27384ed1251031e880849301dd01e6463831080371b542e9910d003601e407485370a6614ec2ce8d2918ba0a7c0d291c706c204445d48bf7008901e62e986d5221a035c03c867301ee0a2c18580c681ef01e406b86d5221a174c3348bd904260694671407981ae174c36a910d01ee19a492082130c56338c3218641213a01e406340f781ae006c2e986d5221a103c14582a90cc635cc78e8b010c7a031c2cd859d06c2317440c80f7035a08c4434840b024219dc07cc4f10a0228ca06bc6d51171006e00d86d5221a1ecc1458b0101f22ebc13d401b81f2477c2e986d5221a006c2d5840f0a6e14cc29d859d1a52317414f81a501ae3e8c8e384d509ee3f340ac8193068203f43698c2712ad03f64b6848f12b103e636a910d0036174c20780e90a6e14cc29d859d1a52317414f81a5238e03e40909107072e3f34008841d028103e636a910d01d228f433440e98daa1ecc14582a681af06b46bc409786a23bc2041c5e900ad01be1dd81b080b7372c02d806f1bde135464680831b5a4a946fc84790e7a0ec411682430dde37c2041cc8d00de020c6f7406f812e348c0378dfb07a237cc05bc59b0371025e07c806f162237ea037c0d707ba348c11d806f00e602da037c0b707ba348c01982091c8a32346fc80970f0a1f846e582390bd22d742c58df10ca20fbc3468763212e16f438a8437026a496c121405b9b9603e4074806f1a4632341d892a51bf200740648df1045a010c4a0805b091a1c046fa87e508e63f3c12140e980de348c0748df681f308ec06b40e987b637ba041c0830a8e37e2037cdf700de37bc074806f1bde37dc2dc840117220f346f940e987b237ea037c06f1be637e46fb83b1191a37c407482430cd2)) (q (ReplayFast.packedGroup 6 0x4942f98fcd03d64384063407b801a0bdc03d8e630d9e14041d8848280f70eac006842b05ee487c2dd859b1eea06ac0d681911e9d01c60068440802300340088071142a08e2038c00d05e9004600682f50be60044126800d10b500460068e630be617c4357864d0c8a124c24b81b90b3a08ec11c8191034a421c0088b8e80df0d0462c81c10675017e2a880d6809f01ec264404d8032291a005c00b081e06a4005840d112622742cb834f210100964bf869b0f55002e414805f081e074405e804d00160094360806f009e07a45978443023e04fc06c8995109901be414800b0d8202f46788d190cb62282012c02f1e06333a005c1d1004a01bc06a805f00163e848fb8f4f03621a949368033204e06f41358071141e03740bc4071a17e14c40198207010a041c171833e8017009402f83b3011601c406a840300be0ecc005838304e6033405781d100de03ec04d8896801707440b3800b0105026e0e8806f017a20a402f840d02ca0d7c1d78f49165e05b423781b48117017c1d98403004a04fc0e8806f01aa013405e882907161aa403880af187a04bc04186b314da013c182902301cd020e04591d3085a4402038c1d1004a01bc07d813f009a02f4414805f081e19fc189802f1d723c0c1678f1b1e7604b4756406f965a291c00c8384804b013405e81d100be036483a80ab015a00941d9806f013601c490b867e80df3e847a781b10d4e48cc01b80b4804b017c1d981d1081a02fc02680010e021e2c37d875520ea03646de8ae7017a0dcc414805f081e01bc0898141193603c4041802f113e2e7c450867f088615fc0758024828302ac0e8820b1bcd044e03781d101b202ac5738dbd041620a402f8b2b009e00bc64d82d11ab101be0e8840d01b202b45738dbd041641d405e882900be3e848fb8f4f03621a9c360806f0aee44040fc835524b63d240ae889681f7110c02680bd1052017c20781e90c6200bc781818681d7008c1c8406f8d4648ca026c0eb024603ec10480bd06260b7c201882900be1034207802f218236cc1f883cf00de0f64026817a80df01bc02b40fb8246082410790c120ea085a075c1230412017c83a8a28817b47540e8908b00be0ecc816812323aa1944414805f081e02fc0178f031e76333c75680fb1e35017e05e805f06da157c01d81e506d902f685c80bd0d82017c1d88829081a044c052831301d502f6414805f0d8219a485c814105de0294206887d005e02f41b18886828319a4052809b005e04f672b8f3f05923752089cb19014a2daa07ccb2f1cd20f0c2648e8880df39441138cc880bf01bc2ad83b1081a0eec07c802f046e044c8078ae700bd044e207802f0ab60ec4206839508e6044c2bd830b0351017e02f8b9e81f301bc81f855b0806103409e900f15ce03e4761815681f3103c31880f920ea094209ec3bb207e0ec441480bf08e61b040528ccf1e76375479884a11e4904be3608f108227126c1bd8ae681f319840d740a5814a472a078c0570efd03a607881490879034611d891a80bf017c4f940b99db235341ee8eda816f335c05b89e080231e34008819901d23d3a046c8cd134101fe0ac8a770d9203fc05c897906fe0342030c46f00c101362088487050d012636384e71ded00562ef8376801b00340a8921e801b2ae409e85b9081e02340c481530aae2de4180800d18d217cc1308236801b03e455c8baf02d616e40a985570602103c5bc85bb087e062409e808d0bc20bbc2d585f3049a08dc170923304c2003400a804d00922b6c205807f025e0c2c8ae902b1046044c0bb880b0bc6251c0fd813309ce032469d412f881e0504373815f18b2072c64386d280ff08dc17085e10b6601fc1858141025d01fe327807f1e8209620c4c3bb02a504f60a98189077602341f685b9011a102c0c483bb0aae174c07c85e1060a1b7414c921f175e2ae42dd83b120ce214c12680290366193c2d9849b1e821204236813c8313006c2dc416ba17a0aa450240f98b7202340b5840b0dba0c1418581530776103c04a855707622ae47b9921f175e4934126864f108603e41af8adf1b161404411804b1ad903e6046816b02a60ec455c85b9175e0c2c18286dd1ee6093432788430b324934205843f0776456c0d08869117e03e20b5c153077616e420780950bc20bbc1d886cf17520d841fc8d331afa31f40998d8282a3155c0a9408d8d9e16e4046802f0be644c42f081530762054405e8f351ca6332c0998f2082a3048c0a881d3062505461708188811b17c40468c1902a502362f9808d062e0c3469481b8811b2ebc017913110f2048c0b585010a0a02341ab82a9249902360918baf22620e040a88933032e02320b5c5f3221207340b5818b031309340dc417b85da3a720bcc4890c8e225a0b6c14d211a35620b1c00302c5049e13f81271e2d05862ae909882a32e2c926414d8f460cc40c4408381060a22075d1bb0cd2246a06bc54d1b2901460288da4819f139c60140c38b62259205ec4ed029a02f406780d701d61354490883923ba0bec205892b01860ffc492414d819e44f406b40cf89aa053446380ce829b033c07580bd029a21f40a891df123622242d8882106ea071473682fc82a3477c611414d9dda02f2075c40d019f139c48b40bd89e2219a05dc20902a102966a2822d0442329a038c04f01360c5a00cc16d02c2) (ReplayFast.packedGroup 6 0x841d98011023204341618051005a046400c802a80c30e3c01b84010816011401387311aea229411c83b300f6288401c8abd026a419c25e807e80b70ec475c83ef0d1a359c461864d03e200e4205852101320c7c120403987de00cc3468d67220a0674461864d006e02ac09280b300720c7c12080271ab100e61f780ab03e21b7411d925b016e064c6c58095020623c2019c3ef0d1a359c882819d118607c401b806901061ed425e831f212e147405586dd1e92064c0e19008800b01840198ce5000a327401c8ceb1b8e33b402d83d319d1016e0198ce501a2046463d403981a231ec0028c9d0066339406c8cb90b260ec46738cef0a8200e402d80e301aa49b467940d18102034206ac5f90ace14bc0ad40d1806633940028c9d00760ec46738cef0256371c3fb8ceb031a33ca01cc03319ca001464e855f020e4484095400583b2083c677854d0066339401c8cb901aa31ec01a80d1207e1f9c02d83b108e6458c6738ceb08121cb42b3848d0bce17a43a086e50d0e0e84839839b0bfe17f40028369164d034667781d919e619a432980d081ab049c67740398072049c06a8c7a824f00e40198ce5025a1fdc093412d806633941d88ce71d7a1cbc3f0854d1f6633ca01cc12d0066339401c805b0762102467340338066018601b8cf0806704ec0308033048a3d4a030c38f025d00ce1c7812f071e018401983cf010a33a2030c12f19ca016c030813b87b233b2030cc9d00c20b24679406199ca0f3c674806119d63274672820f082904be2d58bec825b17a4661412b98f6049e1ef8cec81ef015c02880f707aa3fd2090c0d5193d013e16d804e823f194c0f7408f8022023a07ec01105a903d600885da81d3004491340dfa2f6033206ec0110be90336008910c818700447cf40bb8a6a069a04acb350cb6195c80140918bba1e0203cc0111b8101ce13d8bfc80db1784055400d801a01b403c85db00f204a4065807310020c4203cc073035201b2039c06d005a05fc006808f118e04b2036c06d005a0064023817f091200340a68073067a0ad4597816c80db011c016817f0032049c44b404792fa00b40b98167012208dc135817f003200d4090800d01ba0354074806d19c2011c80789bd0a6204f410390e10185011e048802d02e600d40748ce102fe011c8ef8078808f02440168173006a03a467080dd046e0ec4016817301d20354066816704d605fc00c800d012a047c91380471f3e114c103409581ca2c22048c02d02ce05fc00c800d012a037c07a80bb0762046406e8f03023e04f479b86b1012203f205dc02d02ce05cc091826b024600d406e80d501d201b416f80ba81eb00b40bf812a81bf0254016817f003200d409083410102003406f88c707fe03d406180a481bf0ec4016817f003200d4090900f0a6202540b38173015604646d8834b0246220204ac02d02fe00342058f9f23ca032c20080df201e26f42998535211a44bc47b809508723c8479b8f351e72063479740df8726032c00691e51f3e04a4016840b006a05cc06b80dd023203a403690e101be15e45a185a880ff06cc24e400b801601fa096c00b02c5047e00581808233002c27e40f5801603d208ac00b0229044e005860c81cb002c07241118016088a083c00b0629028600580a08207002c08c40fb80163daa074c00b02d1039e0058a7681bb002c41640d9801627b206bc00b105503560058c66819b002c89f40938016024a063c00b03ad03160058830817f002c41140bd801620fa05ac00b104d02be0058832815b002c41240ab8016104204dc9f707be2fa204ac4ed09b102468de84d0811700448f6408580163a52041c61522f101ee5e98f4e80c700447cf8110808b00448f2402d80160252010c0211f0200347df802d00f633ec016808100423e040068fbf008a40fc7e0854907be018c7dc804308f64a9473d8f0f01921132022c0211f0200347df80570106011467d802d07623eb402c80c4810700b40108f81001a02447df402d8016360c04184fd005a360a041c0211f02003402b8fbe8043020c0428fa707ba00846c14085810633ec1d88fad010a011415e8e7b254a015c0458d830df20f7c7db846d1f71022e042803b05de002c4f691a11d6a3c3c86d819304c6433c6e84085810a00dc7df800b062a360c045809187be3ee2045c00b062a360c1ee919f1f4d0216081813a80f70f747d3402d9f4e0086005808307b23ee402b8073226a0114040802d1f8200847c082bd010a39ea016c07b059239ea010c00b1e1e020c1ec8fb900ae01cc89a8045005a130c75a854b00c20a047db845507221e2c39a808b012233ec01980211cf5022e3188b2f1ea1021600580331d29020e01b8fbe80f7360c03d8b111f7d01ee00580331d2a015a038c55b10b900de2dc8011801a0bd403883b30802004400691011e9d00461d2800d1cc61b3c008840f157201ec5c68083012a1414067803705762ae4207800d220e1dbc04588f311f202146ab88a50285022e19c81151b01021647988f90e4e355a01bc6cf019e14142078095157200442ac92a50b76166c04286471aae00dc0744085881e003408a8d810ede23ca041c07b15720e940458559254a487c5bc8301010a020a045c00d036101ee03d8085801a0bdc2da82f480f72ae41d282f7243e2de4180807b0762020e00680111e9e))) (q (q (ReplayFast.packedGroup 6 0x3bd2005cf3b0012194c08f82351d5a3c9434683ef091621fc055400788be111c79f89311e6100060008dd51e361184011800b072215f43c58f250e023cec003805d0412048c117902d1e0a0b6471b8ef502c203846b280871cd5001e78d8461000e39ac0a78087005a3592000c0091baa3c6c2308023018a002c1c885af11161e2c3c380071d5a1c043de8e6b00023cec1048581045e446425980af0ce62104056400b96c23cea004c00b0186002435486dd001d0026061804503d603342e88009002642e4017800d002221e409180a5036e079c1eb807a80270044004802f0026003464d40138802002417a80090032030c0098009114a00bc17783b50bc2003c2df85d30296048c09b811112122444487819f014200541f540138012229401783b50bc2006c18b830d0daa190c16d83c7002601dc8708063022224440898017121d006e004801981d2052c091800910f1003e00483170daa003a00bc34f0145003e6968316801b04a4004800b062e00b4005800d22b9002e17a80098012002c094840b173d002e004800b020e013411d400b8012003c01a80450196005c016800b08da05d424c81050125002e00480170476003401680cb001601146db849f001204a404780f507da0082005c0090056002401680190012003c20080cb03920024022800d1b6e127c4a288c922ba00d40618237010a079c8978009001a0bbc01a81290102030c06b812121c2002a00cc00f0012003490d8357002f0724004400f824a0026004800f0036102c0148016801f002400d807901be40a40028017001e002412a8209002217843988401114a02e400c8f8f1ae203243a9401980c2005e00b800f001200442008019114a206411890090012100400c88a5103207c400d80688033003c00e4017801201e400d83ec801f11041dd800900363d9c03c83108013002400885e1004e003c00b8ccf07623c941dd81331cad005e00b800f004e002400c8567209e00242b383b107ae3c7a00cc0090a82005c0078027041217842c383b10fbe1f8c37286ff003208242a085870fca1cd475e83bb07ae394200ccc791ab608d40218d5f1e2a3d046904017802e0eec0074017801e0ec42008237002e102c061801901ba0a9449f8013040e2d4c4004019801e0ec420082370816011436a8b9f0af63dec8d98134801f009c0198401002e102c00883b3001e08dc01d80ee801f005c01380330802102c008800f127e0f1c074808b165e01d46ac831100322152007c017004e00cc20088a508160114008800f0026079429885330aba43c41e18e5f0072359c01dc0191ab100e60078033002e009c06181e50a6a15740a380751916352c0544033804e00760088c9a802f100400b8027081601140089241003a320401c8193006500e67828d5507ae3bf2019c0af11ce21dc4bd914e803b08ec00e83b3254a00ec00b80270816030c00884730fee41b42659263032600ca00ec017004e00441d88c9a802f014400b840b003a013c36a8401076a08ec11c80270012004401c855f07623dec0298f051aaa0f7c07f8f0106c6448457b811c80a7079c364865b04ba023201cc0510472102c01c40518476007402b804f0daa005c2008239004e102c0619233026a0ecc028847900b101462af805100a606ec02ccc81118a21dc04b88e680a703e4242405188ea133c0a290cc803b013c36a8401047608e40138051026a064c0088f051aaa007495283df09ee3c02028c0170476009c205801103263c146aa83dd1df2157c1d88f7b07be3c0407f8dc722420d8c08e404f881608e411d80170186100406e893f00263904027803980720eca027c40101ba24fc03b8013001e011402782b90abe4a9407e805321061fdc05d80c701e5005e200823b0472011406183730dba22cc84380e9054a0b6c0d1893f0026005c72081f9219a0b3c02d80510776009c0048209002217845b0801d00b2162c3f28769060501661dc865519a2073c7934057804e102c00892a50a0a033c478405180e6496a019c4d5013627dc1ea8f94804303fc13a80e6803b00448044019880212f41e5807509f50026004803301960062004c011001236940c2805100ae363464180111b4a1004452854b018200740a78209014e34ac0be802122ba04e2004c40100220024452805700cd002600e80330412178402f83dd00120ec46828ee300ca3af402c8e8480cb01941d88d05029e1ccc38381711e31002602f83df0012344c05f80c91e6901661188f1917be3afa004c05f00ae0ecc20080c10816007484a803300b201ac27b8393078a0f0c71380170a6e14ec03f830b06121b540048b9700de008203fc40b0af6011424c406b880201ac3fb800f056a45bc1e34067875203c407b83bb08160ec47f580671c6240fc23d806b973e46044f94067802201fc37c875b1ffd017e0088d19045602fa00ec0950412004402b83a91fea03c46d283bb0762019c025801d1d423fac09880db00862c2c456806b00be122c7948ffe812b102c20088a5012a01e407290e120de06b41b0915311f2008204ac40110d20ed42058095010e03ec05e86e9016902566b18027804e03a40e1407f80223a84164900680671104019407b912a0974446403380560044078833312ba3d3c1d99105016600cc919806980f240a2015c1c90475006604081c9001a) (ReplayFast.packedGroup 4 0x40e439a8be302de1f444328bbb112622446a98d490f1e1b643398249205a08c40c7401180220efc6f087970f361e0c388841b0721004620f87830722106420b881c801b075436f800d210d0026004889e801f00240d440038012000a006c673061600f443c400b8b620002003c00901550006667800700020eec003c00b000e40fc79f8e571e76194c1d8811b1e49002e0058007199d002e1dd800b1baa333c00f8e571e76040405282c9058603b479f8f110c1601c42ad86350eb619442218f310ac643940718f25001a01f401f80411d5a0b641f9910101220a02006ce571baa0b2479f82c31e2203b40448f37001605540238d648017333c003800b07623c92005cf3b1baa333c782801f0c2608bc54c89cb16c21bdc79f86e5241208d4245810b1e61001e78d80011cae154c0038dd5163e1e2c39a8e570aa6008c6d981da800f002c79f8007001a48540a6400d80620212003c00b1e7e3c6c0008e570aa6326c6ac800714c21e2c39a8a811e220aac05882b71dea3ab49398f0480173c6c0008e57183a117c3c187870f0a1b943de87e1057e3c140268d65193635641628f1102fa00340058f30801b11c408a40019e3600040838c9b1ab2001c90b8f3f183a1e0c3c387850dca1ef43f0800b1e620eb4087847101063b4478881430212)) (q (ReplayFast.packedGroup 3 0x18c46d340018006227401b85b1000202fc13c800f005e42cc6ee888d022e0d544508bc1111d000e05f8519000e0044009800b0192003c001802f1bba045c1798004801700dc0054013817e071c44685c704f21eaa008c007017e071c27385b1030625443e587c9111a1edc3b0879f07ca0f8c1da801307ce36c41cc83a51132005402480250f56066c04e809f0a9e1a7c2e185c10922034c02a8010802b003c01791890eae37740f3888f05e6475a009c51900d9001e2d88519017e00b40258007006e071c3878869111a13a41bc87c90f3e0f941f1838f076a36c41d280f1109a15142bd89f31c7603ac3c1878b0e82) (q (ReplayFast.packedGroup 1 0x14000c001017e0df443440058006224c44e88c7000a1b2c05f8001009613cc859886911360d040df834c800b225c01b8651017e0004025802d0c3e) (ReplayFast.packedGroup 0 0x900060014000889d1126003445040058b62)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30299 : (runProg 6 (evenMask 217) (s30299,get4 s30299 0) p30299).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 53] [30] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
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
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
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
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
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
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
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
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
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
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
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
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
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
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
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
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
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
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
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
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h22 h38 h44 h68 h76 h86 h88 h90 h100 h102 h104 h108 h116 h126
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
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
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4057 u12 12) u22 22) u76 76) u86 86)
  have u81 := (R (R (R (R Z4058 u12 12) u22 22) u76 76) u86 86)
  have u33 := (R (R (R (R Z4059 u12 12) u22 22) u76 76) u86 86)
  have u97 := (R (R (R (R Z4060 u12 12) u22 22) u76 76) u86 86)
  have u26 := (R (R (R (R (R Z4938 u12 12) u22 22) u76 76) u86 86) u90 90)
  have u62 := (R (R (R (R (R Z4951 u12 12) u22 22) u76 76) u86 86) u126 126)
  have good : Claims4 f s30299 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3863,(R Z7849 u116 116),(R u1 Z3 1)⟩,⟨(R Z965 u81 81),(R Z6015 u68 68),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6567,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u49 Z2932 49),Z7119,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z247,(R (R Z4930 u12 12) u76 76),Z247,Z247⟩,⟨Z1202,Z6117,Z1202,Z1202⟩,⟨(R Z2183 u108 108),(R Z6723 u68 68),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3175 u126 126),Z7249,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u26 Z465 26),Z5174,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1412,Z6228,Z1412,Z1412⟩,⟨(R (R Z2398 u102 102) u126 126),(R Z6840 u68 68),(R (R Z2398 u102 102) u126 126),(R (R Z2398 u102 102) u126 126)⟩,⟨Z3359,(R Z7508 u88 88),Z3359,Z3359⟩⟩,⟨⟨Z718,Z5500,Z718,Z718⟩,⟨Z1644,Z6407,Z1644,Z1644⟩,⟨Z2665,Z6988,Z2665,Z2665⟩,⟨Z3620,(R Z7640 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4734 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z983,Z6036,Z983,Z983⟩,⟨(R Z2104 u33 33),Z6599,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u62 (R u26 Z2978 26) 62),Z7150,(R u62 (R u26 Z2978 26) 62),(R u62 (R u26 Z2978 26) 62)⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R (R Z4950 u12 12) u22 22) u76 76) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1287 u81 81),Z6139,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2241,(R Z6754 u68 68),Z2241,Z2241⟩,⟨(R u63 Z3244 63),(R Z7290 u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z550 79),Z5261,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1470,Z6280,Z1470,Z1470⟩,⟨(R u104 Z2500 104),(R Z6887 u88 88),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3456,(R Z7535 u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z742 79),Z5833,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1789 u33 33) u36 36),Z6443,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u113 Z2739 113),Z7032,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3675,Z7687,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4786 u22 22) u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1044 u17 17) u22 22),Z6064,(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨(R Z2135 u97 97),Z6659,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u127 Z3050 127),Z7189,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z354,(R (R Z5008 u12 12) u76 76),Z354,Z354⟩,⟨(R u26 Z1304 26),Z6171,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2328,(R Z6791 u68 68),Z2328,Z2328⟩,⟨(R u127 Z3263 127),Z7360,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5341 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1500,Z6326,Z1500,Z1500⟩,⟨(R u49 Z2542 49),Z6916,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3517,Z7568,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z761 15),(R Z5955 u68 68),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1917,Z6488,Z1917,Z1917⟩,⟨(R u63 Z2808 63),Z7069,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3735,(R Z7731 u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z4891,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1168,Z6094,Z1168,Z1168⟩,⟨(R u44 Z2151 44),Z6700,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3110,Z7219,Z3110,Z3110⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z5047 u12 12) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1376,Z6198,Z1376,Z1376⟩,⟨(R u38 Z2357 38),(R Z6816 u68 68),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R Z3316 u126 126),Z7442,(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩,⟨⟨Z702,(R (R Z5393 u22 22) u86 86),Z702,Z702⟩,⟨(R (R (R Z1552 u86 86) u90 90) u126 126),(R Z6368 u88 88),(R (R (R Z1552 u86 86) u90 90) u126 126),(R (R (R Z1552 u86 86) u90 90) u126 126)⟩,⟨(R Z2593 u116 116),(R Z6955 u88 88),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3575,Z7601,Z3575,Z3575⟩⟩,⟨⟨(R (R (R Z912 u81 81) u86 86) u90 90),(R Z5980 u68 68),(R (R (R Z912 u81 81) u86 86) u90 90),(R (R (R Z912 u81 81) u86 86) u90 90)⟩,⟨(R (R u38 Z1945 38) u40 40),Z6535,(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨Z2859,Z7099,Z2859,Z2859⟩,⟨Z3794,(R Z7773 u116 116),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3874,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z970,(R Z6021 u68 68),Z970,Z970⟩,⟨(R u104 Z2066 104),Z6578,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u113 Z2946 113),(R Z7125 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4934 u12 12) u76 76),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1208 u22 22),Z6122,(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨(R Z2188 u108 108),(R Z6732 u68 68),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u62 Z3197 62),Z7256,(R u62 Z3197 62),(R u62 Z3197 62)⟩⟩,⟨⟨Z492,(R (R Z5193 u22 22) u86 86),Z492,Z492⟩,⟨Z1429,Z6236,Z1429,Z1429⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6847 u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3392,(R Z7512 u88 88),Z3392,Z3392⟩⟩,⟨⟨Z722,Z5735,Z722,Z722⟩,⟨Z1655,Z6411,Z1655,Z1655⟩,⟨(R Z2671 u36 36),Z6993,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3639,Z7646,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4744 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z987,Z6044,Z987,Z987⟩,⟨(R Z2109 u33 33),Z6615,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨Z2994,Z7162,Z2994,Z2994⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4960 u12 12) u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1292 26),Z6148,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u44 Z2254 44),(R Z6763 u68 68),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3250 127),(R Z7310 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z557 79),Z5294,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1480,Z6290,Z1480,Z1480⟩,⟨(R u49 Z2514 49),Z6893,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3465,(R Z7542 u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z746 79),Z5845,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1798 100),Z6452,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2750,(R Z7039 u88 88),Z2750,Z2750⟩,⟨Z3686,Z7695,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4792 u22 22) u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1064,Z6070,Z1064,Z1064⟩,⟨(R u44 Z2139 44),(R Z6664 u116 116),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z3061 127),(R Z7202 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z365,(R (R Z5030 u12 12) u76 76),Z365,Z365⟩,⟨(R u26 Z1308 26),(R Z6178 u88 88),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2341,(R (R Z6798 u68 68) u88 88),Z2341,Z2341⟩,⟨(R u63 (R u62 Z3268 62) 63),(R Z7392 u116 116),(R u63 (R u62 Z3268 62) 63),(R u63 (R u62 Z3268 62) 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5352 u22 22) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u26 Z1506 26),Z6346,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2546 49),Z6930,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3525,(R Z7585 u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z768 15),(R Z5960 u68 68),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z1922 u97 97) u102 102),Z6495,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u63 Z2820 63),(R Z7082 u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3759,(R Z7745 u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R (R (R Z4905 u12 12) u22 22) u76 76) u86 86),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1177 u88 88),Z6099,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2155,(R Z6706 u116 116),Z2155,Z2155⟩,⟨(R (R Z3121 u108 108) u116 116),Z7225,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z429,(R (R Z5054 u12 12) u76 76),Z429,Z429⟩,⟨Z1390,Z6203,Z1390,Z1390⟩,⟨(R u38 Z2363 38),(R Z6821 u68 68),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3320,Z7488,Z3320,Z3320⟩⟩,⟨⟨Z706,(R (R Z5403 u22 22) u86 86),Z706,Z706⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6387 u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2598 49),Z6960,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3587,Z7608,Z3587,Z3587⟩⟩,⟨⟨Z922,(R Z5988 u68 68),Z922,Z922⟩,⟨(R Z1998 u40 40),Z6540,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2872,Z7105,Z2872,Z2872⟩,⟨Z3826,Z7793,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3878,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z975,(R Z6026 u68 68),Z975,Z975⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6587,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u113 Z2955 113),Z7131,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z295 u102 102),(R (R (R (R Z4940 u12 12) u22 22) u76 76) u86 86),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u26 Z1241 26),Z6128,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2215,(R (R Z6745 u68 68) u116 116),Z2215,Z2215⟩,⟨(R u62 Z3201 62),Z7268,(R u62 Z3201 62),(R u62 Z3201 62)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z5200 u22 22) u86 86),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6246,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6861 u68 68),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3403,(R Z7520 u88 88),Z3403,Z3403⟩⟩,⟨⟨(R u15 Z728 15),Z5818,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1736 u33 33) u36 36),Z6418,(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,⟨(R u49 Z2706 49),Z7000,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3647,(R Z7657 u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4748 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z998,Z6051,Z998,Z998⟩,⟨Z2115,(R Z6620 u116 116),Z2115,Z2115⟩,⟨(R (R Z3014 u90 90) u126 126),(R Z7170 u116 116),(R (R Z3014 u90 90) u126 126),(R (R Z3014 u90 90) u126 126)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4988 u12 12) u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1296 26),(R Z6158 u116 116),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u44 (R (R Z2267 u12 12) u36 36) 44),(R Z6775 u68 68),(R u44 (R (R Z2267 u12 12) u36 36) 44),(R u44 (R (R Z2267 u12 12) u36 36) 44)⟩,⟨(R u127 Z3254 127),Z7323,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z621 15),Z5307,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1490,Z6304,Z1490,Z1490⟩,⟨(R u113 Z2525 113),(R Z6903 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3491,(R Z7555 u88 88),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z750 79),Z5857,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6460,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u62 (R u38 Z2767 38) 62),Z7043,(R u62 (R u38 Z2767 38) 62),(R u62 (R u38 Z2767 38) 62)⟩,⟨Z3703,(R Z7709 u116 116),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4797 u22 22) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1074 u81 81) u86 86),Z6079,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2143,Z6671,Z2143,Z2143⟩,⟨Z3071,(R Z7207 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R Z377 u40 40),(R (R Z5037 u12 12) u76 76),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1343,Z6186,Z1343,Z1343⟩,⟨Z2345,(R (R Z6805 u68 68) u88 88),Z2345,Z2345⟩,⟨(R u63 Z3273 63),(R Z7409 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z682,(R (R Z5365 u22 22) u86 86),Z682,Z682⟩,⟨(R u62 Z1516 62),(R Z6354 u88 88),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u49 Z2550 49),(R Z6943 u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3545,Z7589,Z3545,Z3545⟩⟩,⟨⟨(R u79 Z792 79),(R Z5968 u68 68),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u38 Z1931 38),Z6503,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z2840 127),(R Z7091 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3763,Z7757,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4916 u12 12) u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1188,Z6104,Z1188,Z1188⟩,⟨Z2169,Z6712,Z2169,Z2169⟩,⟨(R u63 (R u62 Z3127 62) 63),Z7236,(R u63 (R u62 Z3127 62) 63),(R u63 (R u62 Z3127 62) 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5077 u22 22) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1395 26),Z6212,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u62 (R u38 Z2368 38) 62),(R Z6827 u68 68),(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3327,(R Z7495 u88 88),Z3327,Z3327⟩⟩,⟨⟨Z710,(R (R Z5412 u22 22) u86 86),Z710,Z710⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6394 u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2633 113),Z6972,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3596,Z7619,Z3596,Z3596⟩⟩,⟨⟨Z948,(R Z5995 u68 68),Z948,Z948⟩,⟨(R u104 Z2006 104),Z6556,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u104 Z2888 104),Z7109,(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3830,(R Z7812 u116 116),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3882,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z979,Z6031,Z979,Z979⟩,⟨Z2090,(R Z6592 u116 116),Z2090,Z2090⟩,⟨Z2965,Z7136,Z2965,Z2965⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R (R (R Z4946 u12 12) u22 22) u76 76) u86 86),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6134,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R Z2236 u108 108),(R (R Z6750 u68 68) u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3237 63),(R Z7280 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z512,(R (R Z5205 u22 22) u86 86),Z512,Z512⟩,⟨Z1447,Z6256,Z1447,Z1447⟩,⟨Z2454,(R (R Z6881 u68 68) u116 116),Z2454,Z2454⟩,⟨Z3418,(R (R Z7528 u88 88) u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z734 15),Z5824,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1765,Z6436,Z1765,Z1765⟩,⟨(R u113 Z2731 113),Z7014,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3666,(R Z7682 u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4777,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),Z6059,(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨(R Z2130 u97 97),Z6626,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u63 Z3025 63),Z7178,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z5000 u12 12) u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1300 26),Z6164,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2305,(R Z6781 u68 68),Z2305,Z2305⟩,⟨(R u127 Z3258 127),Z7345,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5320 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1495,Z6311,Z1495,Z1495⟩,⟨(R u113 Z2531 113),Z6909,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3500,(R Z7563 u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z754 79),(R Z5874 u68 68),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1875 38),Z6472,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R (R (R Z2803 u86 86) u102 102) u126 126),Z7052,(R (R (R Z2803 u86 86) u102 102) u126 126),(R (R (R Z2803 u86 86) u102 102) u126 126)⟩,⟨Z3725,(R Z7727 u116 116),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4879,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1141,(R Z6090 u116 116),Z1141,Z1141⟩,⟨(R u44 Z2147 44),(R Z6692 u116 116),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u44 Z3088 44),(R Z7214 u88 88),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R (R Z5042 u12 12) u76 76),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1369,Z6192,Z1369,Z1369⟩,⟨(R u62 Z2351 62),(R Z6810 u68 68),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u127 Z3297 127),Z7424,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z691,(R (R Z5369 u22 22) u86 86),Z691,Z691⟩,⟨(R (R (R Z1548 u86 86) u90 90) u126 126),(R Z6363 u88 88),(R (R (R Z1548 u86 86) u90 90) u126 126),(R (R (R Z1548 u86 86) u90 90) u126 126)⟩,⟨(R u113 Z2574 113),(R Z6949 u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3563,Z7595,Z3563,Z3563⟩⟩,⟨⟨Z864,(R (R Z5975 u68 68) u88 88),Z864,Z864⟩,⟨(R u38 Z1941 38),Z6520,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u127 Z2849 127),Z7095,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3771,Z7765,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R (R (R Z4921 u12 12) u22 22) u76 76) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1192,Z6110,Z1192,Z1192⟩,⟨Z2179,(R (R Z6717 u68 68) u88 88),Z2179,Z2179⟩,⟨(R u127 Z3163 127),Z7244,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z450 65),Z5127,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1403,(R Z6222 u116 116),Z1403,Z1403⟩,⟨Z2387,(R Z6835 u68 68),Z2387,Z2387⟩,⟨Z3352,(R Z7502 u88 88),Z3352,Z3352⟩⟩,⟨⟨Z714,Z5484,Z714,Z714⟩,⟨Z1628,(R Z6400 u88 88),Z1628,Z1628⟩,⟨(R Z2645 u116 116),Z6980,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3616,Z7629,Z3616,Z3616⟩⟩,⟨⟨Z952,(R Z6006 u68 68),Z952,Z952⟩,⟨(R u104 Z2013 104),Z6562,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u49 Z2920 49),(R Z7115 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3854,Z7817,Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,(R Z7850 u116 116),(R u1 Z5 1)⟩,⟨(R Z966 u81 81),(R Z6016 u68 68),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u104 (R u100 Z2063 100) 104),Z6568,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨Z2935,Z7120,Z2935,Z2935⟩⟩,⟨⟨(R u38 Z251 38),(R (R Z4931 u12 12) u76 76),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R Z1203 u22 22),Z6118,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R Z2184 u108 108),(R (R Z6728 u68 68) u116 116),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u62 Z3194 62),Z7253,(R u62 Z3194 62),(R u62 Z3194 62)⟩⟩,⟨⟨(R u26 Z476 26),Z5178,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R Z1419 u12 12),Z6230,(R Z1419 u12 12),(R Z1419 u12 12)⟩,⟨(R (R Z2399 u102 102) u126 126),(R Z6844 u68 68),(R (R Z2399 u102 102) u126 126),(R (R Z2399 u102 102) u126 126)⟩,⟨Z3372,(R (R Z7509 u88 88) u116 116),Z3372,Z3372⟩⟩,⟨⟨Z719,Z5591,Z719,Z719⟩,⟨Z1645,Z6408,Z1645,Z1645⟩,⟨(R Z2668 u36 36),(R Z6989 u116 116),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3632,Z7641,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R (R Z4735 u12 12) u22 22) u76 76) u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z984,Z6040,Z984,Z984⟩,⟨(R Z2105 u33 33),Z6600,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u26 Z2981 26),Z7151,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4955 u12 12) u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1289 26),Z6140,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u44 Z2243 44),(R Z6760 u68 68),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u63 Z3247 63),(R Z7291 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z551 79),Z5264,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1471,(R Z6283 u116 116),Z1471,Z1471⟩,⟨(R Z2503 u108 108),Z6889,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3458,(R (R Z7536 u88 88) u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z743 79),Z5839,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1791 u33 33),Z6444,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u113 Z2743 113),Z7033,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3680,Z7689,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4787 u22 22) u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1046 u17 17) u22 22),Z6066,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2136,Z6660,Z2136,Z2136⟩,⟨(R u127 Z3051 127),Z7198,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z356,(R (R Z5009 u12 12) u76 76),Z356,Z356⟩,⟨(R u26 Z1305 26),Z6172,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2329,(R (R Z6794 u68 68) u88 88),Z2329,Z2329⟩,⟨(R u63 (R u62 Z3265 62) 63),Z7361,(R u63 (R u62 Z3265 62) 63),(R u63 (R u62 Z3265 62) 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5345 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u26 Z1501 26),Z6336,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2543 49),(R Z6918 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3519,Z7569,Z3519,Z3519⟩⟩,⟨⟨(R u15 Z762 15),(R Z5956 u68 68),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1918 u97 97) u102 102),Z6490,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u63 Z2811 63),Z7070,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3739,Z7732,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z194,Z4894,Z194,Z194⟩,⟨Z1171,Z6095,Z1171,Z1171⟩,⟨(R u44 Z2152 44),(R Z6702 u116 116),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R (R Z3118 u108 108) u116 116),Z7221,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z5049 u12 12) u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1381,Z6199,Z1381,Z1381⟩,⟨(R u62 Z2358 62),(R Z6817 u68 68),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3317,(R Z7450 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z703,(R (R Z5399 u22 22) u86 86),Z703,Z703⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6372 u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2594,(R (R Z6956 u88 88) u116 116),Z2594,Z2594⟩,⟨Z3577,(R Z7602 u116 116),Z3577,Z3577⟩⟩,⟨⟨(R (R Z914 u81 81) u90 90),(R Z5982 u68 68),(R (R Z914 u81 81) u90 90),(R (R Z914 u81 81) u90 90)⟩,⟨(R (R u38 Z1948 38) u40 40),Z6536,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨Z2860,Z7101,Z2860,Z2860⟩,⟨Z3799,(R Z7784 u116 116),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3875,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z971,(R Z6022 u68 68),Z971,Z971⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6579,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u113 Z2947 113),Z7126,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z275,(R (R Z4935 u12 12) u76 76),Z275,Z275⟩,⟨Z1235,Z6123,Z1235,Z1235⟩,⟨Z2189,(R Z6735 u68 68),Z2189,Z2189⟩,⟨(R u62 Z3198 62),Z7261,(R u62 Z3198 62),(R u62 Z3198 62)⟩⟩,⟨⟨Z503,(R (R Z5195 u22 22) u86 86),Z503,Z503⟩,⟨Z1438,(R Z6240 u88 88),Z1438,Z1438⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6853 u68 68) u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3395,(R Z7514 u88 88),Z3395,Z3395⟩⟩,⟨⟨Z723,Z5739,Z723,Z723⟩,⟨(R Z1656 u88 88),Z6412,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2672 u36 36),Z6997,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3641,Z7648,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4745 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z988,(R Z6046 u88 88),Z988,Z988⟩,⟨Z2110,Z6616,Z2110,Z2110⟩,⟨Z3005,(R Z7167 u116 116),Z3005,Z3005⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4962 u12 12) u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1293 26),Z6154,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u44 (R Z2263 u36 36) 44),(R (R Z6765 u68 68) u88 88),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u127 Z3251 127),(R (R Z7317 u88 88) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z562 u76 76),Z5295,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1481,Z6292,Z1481,Z1481⟩,⟨(R u49 Z2515 49),(R Z6898 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3467,(R (R Z7543 u88 88) u116 116),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z747 79),Z5847,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1799 100),Z6455,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2753,Z7040,Z2753,Z2753⟩,⟨Z3688,Z7696,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4794 u22 22) u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1070 u81 81) u86 86),Z6071,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u44 Z2140 44),Z6667,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3062 127),(R Z7203 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z367,(R (R Z5032 u12 12) u76 76),Z367,Z367⟩,⟨(R u26 Z1310 26),Z6182,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2342,(R (R Z6802 u68 68) u88 88),Z2342,Z2342⟩,⟨(R u63 Z3269 63),Z7393,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5356 u22 22) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u62 (R u26 Z1507 26) 62),Z6348,(R u62 (R u26 Z1507 26) 62),(R u62 (R u26 Z1507 26) 62)⟩,⟨(R u49 Z2547 49),Z6931,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3536,Z7586,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z786 79),(R Z5962 u68 68),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1923 u97 97),Z6496,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u63 Z2826 63),(R Z7083 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3760,Z7746,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4909 u12 12) u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1179 u88 88),Z6100,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2156,(R Z6707 u116 116),Z2156,Z2156⟩,⟨(R (R Z3122 u108 108) u116 116),Z7226,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5057 u22 22) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1392,Z6204,Z1392,Z1392⟩,⟨(R u62 Z2364 62),(R Z6823 u68 68),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3324,(R Z7490 u88 88),Z3324,Z3324⟩⟩,⟨⟨Z707,(R (R Z5405 u22 22) u86 86),Z707,Z707⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6388 u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2609 49),Z6961,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3589,(R Z7609 u116 116),Z3589,Z3589⟩⟩,⟨⟨(R Z938 u17 17),(R Z5991 u68 68),(R Z938 u17 17),(R Z938 u17 17)⟩,⟨(R Z2001 u40 40),Z6547,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2877,Z7106,Z2877,Z2877⟩,⟨Z3827,(R Z7794 u116 116),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3879,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z976,(R Z6027 u68 68),Z976,Z976⟩,⟨Z2083,Z6588,Z2083,Z2083⟩,⟨(R u113 Z2956 113),Z7133,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R (R (R Z4941 u12 12) u22 22) u76 76) u86 86),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u26 Z1242 26),Z6130,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2229,(R Z6746 u68 68),Z2229,Z2229⟩,⟨(R u62 Z3203 62),(R Z7269 u116 116),(R u62 Z3203 62),(R u62 Z3203 62)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5201 u22 22) u86 86),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R (R Z1444 u76 76) u90 90),Z6248,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6878 u68 68) u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3412,(R Z7521 u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z730 15),Z5819,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u100 Z1752 100),Z6419,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2707 49),(R Z7006 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3649,Z7663,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4749 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1017 u68 68) u88 88),Z6052,(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z2116,Z6622,Z2116,Z2116⟩,⟨(R Z3015 u90 90),(R Z7171 u116 116),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4989 u12 12) u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1297 26),(R Z6159 u116 116),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u44 (R (R Z2268 u12 12) u36 36) 44),(R (R Z6776 u68 68) u116 116),(R u44 (R (R Z2268 u12 12) u36 36) 44),(R u44 (R (R Z2268 u12 12) u36 36) 44)⟩,⟨(R u127 Z3255 127),Z7330,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5314 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1491,Z6306,Z1491,Z1491⟩,⟨(R u113 Z2526 113),Z6906,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3495,(R Z7556 u88 88),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z751 79),Z5858,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R u100 (R Z1868 u68 68) 100) u108 108) u116 116),Z6462,(R (R (R u100 (R Z1868 u68 68) 100) u108 108) u116 116),(R (R (R u100 (R Z1868 u68 68) 100) u108 108) u116 116)⟩,⟨(R (R Z2800 u102 102) u126 126),Z7044,(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩,⟨Z3704,Z7710,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4807,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R Z1075 u81 81),Z6080,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2144,Z6672,Z2144,Z2144⟩,⟨(R u44 Z3085 44),(R Z7211 u88 88),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R Z379 u40 40),(R (R Z5038 u12 12) u76 76),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1363,Z6187,Z1363,Z1363⟩,⟨Z2347,(R Z6807 u68 68),Z2347,Z2347⟩,⟨(R u63 Z3274 63),Z7413,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z688,(R (R Z5366 u22 22) u86 86),Z688,Z688⟩,⟨(R u62 (R u26 Z1519 26) 62),(R Z6358 u88 88),(R u62 (R u26 Z1519 26) 62),(R u62 (R u26 Z1519 26) 62)⟩,⟨(R u49 Z2551 49),Z6944,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3546,Z7591,Z3546,Z3546⟩⟩,⟨⟨(R u79 Z793 79),(R Z5970 u68 68),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1932 38),Z6504,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u127 Z2841 127),(R (R Z7092 u88 88) u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3764,Z7758,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4917 u12 12) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1189,Z6106,Z1189,Z1189⟩,⟨Z2170,(R Z6713 u68 68),Z2170,Z2170⟩,⟨(R u63 (R u62 Z3128 62) 63),Z7237,(R u63 (R u62 Z3128 62) 63),(R u63 (R u62 Z3128 62) 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5081 u22 22) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1398 26),Z6218,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2375,(R Z6828 u68 68),Z2375,Z2375⟩,⟨Z3328,(R Z7497 u88 88),Z3328,Z3328⟩⟩,⟨⟨Z711,(R (R Z5413 u22 22) u86 86),Z711,Z711⟩,⟨Z1606,(R Z6396 u88 88),Z1606,Z1606⟩,⟨(R u113 Z2634 113),Z6974,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3613,(R Z7620 u116 116),Z3613,Z3613⟩⟩,⟨⟨Z949,(R Z5996 u68 68),Z949,Z949⟩,⟨(R u104 Z2007 104),(R Z6557 u116 116),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u104 Z2899 104),Z7110,(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3831,Z7813,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3884,Z35,Z35⟩,⟨Z980,Z6032,Z980,Z980⟩,⟨Z2093,Z6595,Z2093,Z2093⟩,⟨(R u62 (R u26 Z2972 26) 62),(R Z7142 u116 116),(R u62 (R u26 Z2972 26) 62),(R u62 (R u26 Z2972 26) 62)⟩⟩,⟨⟨Z300,(R (R (R (R Z4947 u12 12) u22 22) u76 76) u86 86),Z300,Z300⟩,⟨(R (R Z1283 u81 81) u90 90),Z6135,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R Z2237 u108 108),(R Z6751 u68 68),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3238 63),(R Z7287 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z5206 u22 22) u86 86),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1452,Z6260,Z1452,Z1452⟩,⟨(R Z2478 u40 40),(R (R Z6882 u68 68) u116 116),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3420,(R Z7529 u88 88),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z735 15),Z5826,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1786 u33 33) u36 36),(R Z6438 u116 116),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u113 Z2732 113),Z7015,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3668,Z7683,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4781,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1022 u68 68) u88 88) u116 116),Z6060,(R (R (R Z1022 u68 68) u88 88) u116 116),(R (R (R Z1022 u68 68) u88 88) u116 116)⟩,⟨(R Z2131 u97 97),Z6627,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u63 Z3037 63),Z7180,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z5004 u12 12) u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1301 26),Z6166,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2319,(R Z6782 u68 68),Z2319,Z2319⟩,⟨(R u127 Z3259 127),Z7349,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5323 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1496,Z6314,Z1496,Z1496⟩,⟨(R u113 Z2534 113),Z6913,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3501,(R (R Z7564 u88 88) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z755 79),Z5890,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1885,Z6478,Z1885,Z1885⟩,⟨(R (R (R Z2804 u86 86) u102 102) u126 126),Z7057,(R (R (R Z2804 u86 86) u102 102) u126 126),(R (R (R Z2804 u86 86) u102 102) u126 126)⟩,⟨Z3726,Z7728,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4883,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1142,(R Z6091 u116 116),Z1142,Z1142⟩,⟨(R u44 Z2148 44),Z6695,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u44 Z3091 44),Z7216,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z406,(R (R Z5043 u12 12) u76 76),Z406,Z406⟩,⟨Z1370,Z6194,Z1370,Z1370⟩,⟨Z2352,(R Z6812 u68 68),Z2352,Z2352⟩,⟨(R u127 Z3298 127),Z7432,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z694,(R (R Z5370 u22 22) u86 86),Z694,Z694⟩,⟨(R (R Z1549 u90 90) u126 126),(R Z6364 u88 88),(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,⟨(R u113 Z2575 113),(R Z6950 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3566,Z7596,Z3566,Z3566⟩⟩,⟨⟨(R (R Z887 u17 17) u22 22),(R (R Z5976 u68 68) u88 88),(R (R Z887 u17 17) u22 22),(R (R Z887 u17 17) u22 22)⟩,⟨(R u38 Z1942 38),(R Z6522 u116 116),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z2850 127),Z7096,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3773,(R Z7766 u116 116),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4924 u12 12) u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1199,Z6112,Z1199,Z1199⟩,⟨Z2180,(R Z6719 u68 68),Z2180,Z2180⟩,⟨(R u127 Z3164 127),(R Z7245 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z452 65),Z5166,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1405 26),(R Z6223 u116 116),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R (R Z2395 u102 102) u126 126),(R (R Z6836 u68 68) u116 116),(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨Z3353,(R Z7503 u88 88),Z3353,Z3353⟩⟩,⟨⟨Z715,Z5486,Z715,Z715⟩,⟨Z1629,Z6402,Z1629,Z1629⟩,⟨Z2652,Z6982,Z2652,Z2652⟩,⟨Z3617,(R Z7630 u116 116),Z3617,Z3617⟩⟩,⟨⟨Z960,(R Z6007 u68 68),Z960,Z960⟩,⟨Z2015,Z6563,Z2015,Z2015⟩,⟨(R u49 Z2921 49),Z7116,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3858,(R Z7837 u116 116),Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3868,Z7851,(R u1 Z8 1)⟩,⟨(R Z967 u81 81),(R (R Z6018 u68 68) u116 116),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u104 Z2064 104),Z6571,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u113 Z2940 113),Z7122,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u38 Z256 38),(R (R Z4932 u12 12) u76 76),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R Z1204 u22 22),Z6119,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R Z2185 u108 108),(R Z6729 u68 68),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u62 Z3195 62),(R Z7254 u116 116),(R u62 Z3195 62),(R u62 Z3195 62)⟩⟩,⟨⟨(R u26 Z478 26),Z5179,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1425,Z6231,Z1425,Z1425⟩,⟨(R (R Z2400 u102 102) u126 126),(R (R Z6845 u68 68) u116 116),(R (R Z2400 u102 102) u126 126),(R (R Z2400 u102 102) u126 126)⟩,⟨Z3375,(R Z7510 u88 88),Z3375,Z3375⟩⟩,⟨⟨Z720,Z5683,Z720,Z720⟩,⟨(R Z1653 u88 88),Z6409,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2669,Z6990,Z2669,Z2669⟩,⟨Z3633,Z7642,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4740 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z985,Z6042,Z985,Z985⟩,⟨(R Z2107 u33 33),Z6606,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u62 Z2982 62),Z7159,(R u62 Z2982 62),(R u62 Z2982 62)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4958 u12 12) u76 76),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u26 Z1290 26),Z6146,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u44 Z2245 44),(R (R Z6761 u68 68) u116 116),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3248 127),Z7292,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z555 79),Z5285,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1478,(R Z6284 u116 116),Z1478,Z1478⟩,⟨(R u49 Z2509 49),Z6890,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3460,(R Z7537 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z744 79),Z5841,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1796 100),Z6446,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2744 113),(R Z7034 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3682,Z7693,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4788 u22 22) u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1048 u17 17) u22 22),Z6067,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R u44 Z2137 44),(R Z6662 u116 116),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3056 127),(R Z7199 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z359,(R (R Z5010 u12 12) u76 76),Z359,Z359⟩,⟨(R u26 Z1306 26),Z6174,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2330,(R (R Z6795 u68 68) u88 88),Z2330,Z2330⟩,⟨(R u63 (R u62 Z3266 62) 63),(R Z7367 u116 116),(R u63 (R u62 Z3266 62) 63),(R u63 (R u62 Z3266 62) 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5348 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1503,(R Z6338 u116 116),Z1503,Z1503⟩,⟨(R u49 Z2544 49),Z6921,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3521,Z7580,Z3521,Z3521⟩⟩,⟨⟨(R u15 Z766 15),(R Z5958 u68 68),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1919 u97 97) u102 102),Z6492,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u63 Z2814 63),Z7071,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3756,Z7739,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4895,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1174,Z6096,Z1174,Z1174⟩,⟨Z2153,(R Z6703 u116 116),Z2153,Z2153⟩,⟨(R Z3119 u116 116),Z7223,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z5051 u12 12) u76 76),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1382,Z6200,Z1382,Z1382⟩,⟨(R u62 Z2360 62),(R Z6819 u68 68),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3318,Z7451,Z3318,Z3318⟩⟩,⟨⟨Z704,(R (R Z5400 u22 22) u86 86),Z704,Z704⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6378 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2595 49),(R Z6957 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3578,Z7604,Z3578,Z3578⟩⟩,⟨⟨(R (R (R Z915 u81 81) u86 86) u90 90),(R Z5984 u68 68),(R (R (R Z915 u81 81) u86 86) u90 90),(R (R (R Z915 u81 81) u86 86) u90 90)⟩,⟨(R (R u38 Z1950 38) u40 40),Z6538,(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨Z2866,Z7103,Z2866,Z2866⟩,⟨Z3800,(R Z7791 u116 116),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3876,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z973,(R Z6023 u68 68),Z973,Z973⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6580,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u113 Z2952 113),Z7127,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z284,(R (R (R (R Z4937 u12 12) u22 22) u76 76) u86 86),Z284,Z284⟩,⟨(R u26 Z1236 26),Z6124,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u44 Z2191 44),(R Z6736 u68 68),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u62 Z3199 62),(R Z7262 u116 116),(R u62 Z3199 62),(R u62 Z3199 62)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5196 u22 22) u86 86),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R (R Z1441 u76 76) u90 90),Z6242,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6859 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3397,(R Z7518 u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z726 15),Z5740,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1657 u88 88),Z6414,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2673 u36 36),(R Z6998 u116 116),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3642,(R Z7649 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4746 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z989,(R Z6048 u88 88),Z989,Z989⟩,⟨Z2112,(R Z6618 u116 116),Z2112,Z2112⟩,⟨(R Z3012 u126 126),Z7168,(R Z3012 u126 126),(R Z3012 u126 126)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4964 u12 12) u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1294 26),Z6155,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u44 (R (R Z2264 u12 12) u36 36) 44),(R Z6768 u68 68),(R u44 (R (R Z2264 u12 12) u36 36) 44),(R u44 (R (R Z2264 u12 12) u36 36) 44)⟩,⟨(R u127 Z3252 127),(R Z7318 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z618,Z5298,Z618,Z618⟩,⟨Z1482,Z6298,Z1482,Z1482⟩,⟨(R u49 Z2518 49),Z6899,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3488,(R Z7544 u88 88),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z748 79),Z5853,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1800 100),Z6456,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u62 Z2755 62),Z7041,(R u62 Z2755 62),(R u62 Z2755 62)⟩,⟨Z3697,(R Z7702 u116 116),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4795 u22 22) u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1071 u81 81) u86 86),Z6072,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2141,Z6668,Z2141,Z2141⟩,⟨(R u127 Z3063 127),(R Z7204 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z370,(R (R Z5034 u12 12) u76 76),Z370,Z370⟩,⟨(R u26 Z1311 26),Z6183,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2343,(R (R (R Z6803 u68 68) u88 88) u116 116),Z2343,Z2343⟩,⟨(R u63 Z3270 63),(R Z7395 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z669,(R (R Z5359 u22 22) u86 86),Z669,Z669⟩,⟨(R u62 Z1510 62),(R Z6350 u88 88),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u49 Z2548 49),Z6934,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3542,Z7587,Z3542,Z3542⟩⟩,⟨⟨(R u79 Z787 79),(R Z5963 u68 68),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u38 Z1929 38),Z6498,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 Z2834 127),(R Z7084 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3761,Z7747,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4913 u12 12) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1180 u88 88),Z6102,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2167,Z6710,Z2167,Z2167⟩,⟨(R (R Z3123 u108 108) u116 116),Z7227,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z5073 u22 22) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1393,Z6210,Z1393,Z1393⟩,⟨(R u62 (R u38 Z2365 38) 62),(R Z6825 u68 68),(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3325,(R Z7491 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z708,(R (R Z5408 u22 22) u86 86),Z708,Z708⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6390 u88 88) u116 116),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2610 49),Z6967,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3591,Z7610,Z3591,Z3591⟩⟩,⟨⟨(R Z940 u17 17),(R Z5992 u68 68),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R Z2002 u40 40),Z6548,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2880 u40 40),Z7107,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3828,(R Z7795 u116 116),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z977,(R Z6028 u68 68),Z977,Z977⟩,⟨Z2084,(R Z6590 u116 116),Z2084,Z2084⟩,⟨(R u113 Z2958 113),(R Z7134 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R (R (R Z4944 u12 12) u22 22) u76 76) u86 86),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1273,Z6131,Z1273,Z1273⟩,⟨Z2230,(R Z6747 u68 68),Z2230,Z2230⟩,⟨(R u63 Z3234 63),Z7270,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z5203 u22 22) u86 86),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R Z1445 u76 76),Z6250,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6879 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3413,(R Z7523 u88 88),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z731 15),Z5821,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 Z1753 100),Z6426,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2719 49),Z7012,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3651,Z7665,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4752 u22 22) u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1018 u88 88) u116 116),Z6056,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2121,Z6623,Z2121,Z2121⟩,⟨(R (R Z3016 u90 90) u126 126),Z7172,(R (R Z3016 u90 90) u126 126),(R (R Z3016 u90 90) u126 126)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4991 u12 12) u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1298 26),(R Z6160 u116 116),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2295,(R Z6777 u68 68),Z2295,Z2295⟩,⟨(R u127 Z3256 127),Z7341,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z5315 u22 22) u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1493,Z6308,Z1493,Z1493⟩,⟨(R u113 Z2527 113),Z6907,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3496,(R (R Z7561 u88 88) u116 116),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z752 79),Z5863,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1871,Z6464,Z1871,Z1871⟩,⟨(R (R Z2801 u86 86) u126 126),(R Z7050 u116 116),(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩,⟨Z3706,Z7711,Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z153,Z4853,Z153,Z153⟩,⟨Z1129,Z6087,Z1129,Z1129⟩,⟨Z2145,(R Z6690 u116 116),Z2145,Z2145⟩,⟨Z3086,(R (R Z7212 u88 88) u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z5039 u12 12) u76 76),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1364,Z6188,Z1364,Z1364⟩,⟨Z2348,(R Z6808 u68 68),Z2348,Z2348⟩,⟨(R u127 Z3295 127),Z7414,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z689,(R (R Z5367 u22 22) u86 86),Z689,Z689⟩,⟨Z1529,(R Z6360 u88 88),Z1529,Z1529⟩,⟨(R u113 Z2572 113),(R Z6947 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3547,Z7593,Z3547,Z3547⟩⟩,⟨⟨(R u79 Z794 79),(R Z5972 u68 68),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u38 Z1933 38),Z6511,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z2846 127),(R Z7093 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3765,(R Z7763 u116 116),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4918 u12 12) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1190,Z6107,Z1190,Z1190⟩,⟨Z2171,(R Z6714 u68 68),Z2171,Z2171⟩,⟨(R u63 Z3140 63),Z7238,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5084 u22 22) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1399,Z6219,Z1399,Z1399⟩,⟨Z2378,(R Z6829 u68 68),Z2378,Z2378⟩,⟨Z3345,(R Z7499 u88 88),Z3345,Z3345⟩⟩,⟨⟨Z712,(R (R Z5415 u22 22) u86 86),Z712,Z712⟩,⟨Z1617,(R Z6398 u88 88),Z1617,Z1617⟩,⟨(R u113 Z2635 113),Z6978,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3614,Z7622,Z3614,Z3614⟩⟩,⟨⟨Z950,(R Z5998 u68 68),Z950,Z950⟩,⟨(R u104 Z2009 104),(R Z6559 u116 116),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R (R Z2907 u88 88) u116 116),Z7112,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,⟨Z3832,(R Z7815 u116 116),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3886,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z981,Z6034,Z981,Z981⟩,⟨Z2095,Z6596,Z2095,Z2095⟩,⟨(R u26 Z2975 26),Z7144,(R u26 Z2975 26),(R u26 Z2975 26)⟩⟩,⟨⟨(R u15 Z302 15),(R (R (R (R Z4948 u12 12) u22 22) u76 76) u86 86),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R Z1285 u81 81) u90 90),Z6136,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R Z2238 u108 108),(R Z6752 u68 68),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3239 63),Z7288,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z525 15),Z5215,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1464,Z6264,Z1464,Z1464⟩,⟨(R u104 Z2494 104),(R Z6883 u68 68),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3452,(R Z7530 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z737 15),Z5828,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1787 u33 33) u36 36),(R Z6439 u116 116),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u113 Z2733 113),(R Z7024 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3670,Z7684,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4782,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1023,Z6062,Z1023,Z1023⟩,⟨(R Z2133 u97 97),Z6628,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u127 Z3045 127),Z7184,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z349,(R (R Z5006 u12 12) u76 76),Z349,Z349⟩,⟨(R u26 Z1302 26),Z6168,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2326,(R Z6789 u68 68),Z2326,Z2326⟩,⟨(R u127 Z3260 127),Z7351,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5324 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1497,Z6316,Z1497,Z1497⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),(R Z6914 u116 116),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,⟨Z3505,(R (R Z7565 u88 88) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z757 79),Z5918,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1886,Z6480,Z1886,Z1886⟩,⟨(R (R (R Z2805 u86 86) u102 102) u126 126),Z7066,(R (R (R Z2805 u86 86) u102 102) u126 126),(R (R (R Z2805 u86 86) u102 102) u126 126)⟩,⟨Z3729,Z7729,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4886,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1154,(R Z6092 u116 116),Z1154,Z1154⟩,⟨(R u44 Z2149 44),Z6696,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3093,Z7217,Z3093,Z3093⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z5044 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1371,Z6195,Z1371,Z1371⟩,⟨(R u62 Z2354 62),(R Z6814 u68 68),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u127 Z3299 127),Z7434,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z695,(R (R Z5371 u22 22) u86 86),Z695,Z695⟩,⟨(R (R Z1550 u86 86) u126 126),(R Z6366 u88 88),(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨(R u113 Z2576 113),(R Z6951 u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3572,Z7597,Z3572,Z3572⟩⟩,⟨⟨Z906,(R Z5978 u68 68),Z906,Z906⟩,⟨(R u38 Z1943 38),Z6528,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 Z2852 127),Z7097,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3774,(R Z7767 u116 116),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4926 u12 12) u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1200,(R Z6114 u88 88),Z1200,Z1200⟩,⟨Z2181,(R Z6720 u68 68),Z2181,Z2181⟩,⟨(R u127 Z3165 127),Z7246,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z455,Z5168,Z455,Z455⟩,⟨(R u26 Z1407 26),(R Z6224 u116 116),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R Z2396 u102 102),(R Z6837 u68 68),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3355,(R Z7504 u88 88),Z3355,Z3355⟩⟩,⟨⟨Z716,Z5491,Z716,Z716⟩,⟨Z1630,Z6404,Z1630,Z1630⟩,⟨Z2656,Z6983,Z2656,Z2656⟩,⟨Z3618,(R Z7631 u116 116),Z3618,Z3618⟩⟩,⟨⟨Z961,(R Z6008 u68 68),Z961,Z961⟩,⟨Z2029,Z6564,Z2029,Z2029⟩,⟨(R u49 Z2926 49),Z7117,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3860,Z7839,Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3873,(R Z7852 u116 116),(R u1 Z9 1)⟩,⟨(R Z969 u81 81),(R (R Z6019 u68 68) u116 116),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u104 Z2065 104),Z6572,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u113 Z2943 113),Z7124,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z4933 u12 12) u76 76),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R Z1205 u22 22),Z6120,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R Z2186 u108 108),(R Z6731 u68 68),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u62 Z3196 62),Z7255,(R u62 Z3196 62),(R u62 Z3196 62)⟩⟩,⟨⟨(R Z481 u12 12),Z5183,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1427,Z6232,Z1427,Z1427⟩,⟨Z2401,(R Z6846 u68 68),Z2401,Z2401⟩,⟨Z3378,(R Z7511 u88 88),Z3378,Z3378⟩⟩,⟨⟨Z721,Z5698,Z721,Z721⟩,⟨(R Z1654 u88 88),Z6410,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2670 u36 36),Z6991,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3637,Z7644,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4743 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z986,Z6043,Z986,Z986⟩,⟨(R Z2108 u33 33),Z6608,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u62 (R u26 Z2984 26) 62),Z7161,(R u62 (R u26 Z2984 26) 62),(R u62 (R u26 Z2984 26) 62)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4959 u12 12) u76 76),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u26 Z1291 26),Z6147,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u44 Z2248 44),(R Z6762 u68 68),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3249 127),(R Z7309 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z556 79),Z5293,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1479,Z6288,Z1479,Z1479⟩,⟨(R u49 Z2511 49),Z6891,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3462,(R Z7538 u88 88),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z745 79),Z5843,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1797 100),Z6448,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2745 113),Z7036,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3684,(R Z7694 u116 116),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z113,(R (R Z4791 u22 22) u86 86),Z113,Z113⟩,⟨Z1063,Z6068,Z1063,Z1063⟩,⟨(R u44 Z2138 44),(R Z6663 u116 116),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3057 127),Z7200,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z364,(R (R Z5029 u12 12) u76 76),Z364,Z364⟩,⟨(R u26 Z1307 26),Z6176,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2338,(R (R Z6796 u68 68) u88 88),Z2338,Z2338⟩,⟨(R u63 (R u62 Z3267 62) 63),Z7375,(R u63 (R u62 Z3267 62) 63),(R u63 (R u62 Z3267 62) 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5349 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u62 Z1504 62),Z6342,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u49 Z2545 49),(R Z6929 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3524,Z7584,Z3524,Z3524⟩⟩,⟨⟨(R u15 Z767 15),(R Z5959 u68 68),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1920 u97 97) u102 102),Z6494,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u63 Z2815 63),Z7080,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3758,Z7744,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4904 u12 12) u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1176 u88 88),Z6098,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2154,(R Z6704 u116 116),Z2154,Z2154⟩,⟨(R Z3120 u108 108),(R Z7224 u116 116),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z5052 u12 12) u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1389,Z6202,Z1389,Z1389⟩,⟨(R u62 (R u38 Z2362 38) 62),(R Z6820 u68 68),(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3319,(R Z7486 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z705,(R (R Z5401 u22 22) u86 86),Z705,Z705⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6380 u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2597 49),(R Z6958 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3579,Z7606,Z3579,Z3579⟩⟩,⟨⟨Z917,(R Z5986 u68 68),Z917,Z917⟩,⟨Z1977,Z6539,Z1977,Z1977⟩,⟨Z2870,(R Z7104 u116 116),Z2870,Z2870⟩,⟨Z3823,Z7792,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3877,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z974,(R Z6024 u68 68),Z974,Z974⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6586,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u113 Z2953 113),Z7129,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z294 u86 86),(R (R (R (R Z4939 u12 12) u22 22) u76 76) u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u26 Z1239 26),Z6126,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R u44 Z2193 44),(R Z6737 u68 68),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u62 Z3200 62),Z7264,(R u62 Z3200 62),(R u62 Z3200 62)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z5197 u22 22) u86 86),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R Z1442 u90 90),Z6244,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6860 u68 68) u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3399,(R (R Z7519 u88 88) u116 116),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z727 15),Z5744,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1712,Z6416,Z1712,Z1712⟩,⟨Z2700,Z6999,Z2700,Z2700⟩,⟨Z3644,Z7650,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4747 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z990,Z6050,Z990,Z990⟩,⟨Z2113,(R Z6619 u116 116),Z2113,Z2113⟩,⟨(R (R Z3013 u90 90) u126 126),Z7169,(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4980 u12 12) u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1295 26),Z6156,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u44 (R (R Z2266 u12 12) u36 36) 44),(R Z6769 u68 68),(R u44 (R (R Z2266 u12 12) u36 36) 44),(R u44 (R (R Z2266 u12 12) u36 36) 44)⟩,⟨(R u127 Z3253 127),Z7322,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z619 15),Z5303,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1483,Z6302,Z1483,Z1483⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),Z6900,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,⟨Z3489,(R Z7553 u88 88),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z749 79),Z5855,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1817 u97 97),Z6458,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u62 (R u38 Z2761 38) 62),Z7042,(R u62 (R u38 Z2761 38) 62),(R u62 (R u38 Z2761 38) 62)⟩,⟨Z3699,Z7708,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4796 u22 22) u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1072 u81 81) u86 86),Z6078,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2142,Z6670,Z2142,Z2142⟩,⟨Z3068,(R Z7205 u88 88),Z3068,Z3068⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z5036 u12 12) u76 76),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1341,Z6184,Z1341,Z1341⟩,⟨Z2344,(R (R Z6804 u68 68) u88 88),Z2344,Z2344⟩,⟨(R u63 Z3272 63),Z7397,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z671,(R (R Z5360 u22 22) u86 86),Z671,Z671⟩,⟨(R u62 (R u26 Z1513 26) 62),(R Z6352 u88 88),(R u62 (R u26 Z1513 26) 62),(R u62 (R u26 Z1513 26) 62)⟩,⟨(R u49 Z2549 49),Z6942,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3543,Z7588,Z3543,Z3543⟩⟩,⟨⟨(R u79 Z788 79),(R Z5964 u68 68),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z1930 38),Z6500,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 Z2837 127),(R Z7085 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3762,Z7755,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4915 u12 12) u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1187,Z6103,Z1187,Z1187⟩,⟨Z2168,Z6711,Z2168,Z2168⟩,⟨Z3124,(R Z7235 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5076 u22 22) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1394,Z6211,Z1394,Z1394⟩,⟨(R u62 Z2367 62),(R (R Z6826 u68 68) u116 116),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3326,(R Z7492 u88 88),Z3326,Z3326⟩⟩,⟨⟨Z709,(R (R Z5409 u22 22) u86 86),Z709,Z709⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6391 u88 88) u116 116),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2632 113),Z6969,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3593,Z7611,Z3593,Z3593⟩⟩,⟨⟨(R Z941 u17 17),(R Z5994 u68 68),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u104 Z2004 104),Z6555,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z2883 u40 40),Z7108,(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3829,(R Z7805 u116 116),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3881,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z978,Z6030,Z978,Z978⟩,⟨Z2089,(R Z6591 u116 116),Z2089,Z2089⟩,⟨Z2961,Z7135,Z2961,Z2961⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R (R (R Z4945 u12 12) u22 22) u76 76) u86 86),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1274,Z6132,Z1274,Z1274⟩,⟨Z2235,(R Z6748 u68 68),Z2235,Z2235⟩,⟨(R u63 Z3235 63),Z7271,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z5204 u22 22) u86 86),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R (R Z1446 u76 76) u90 90),Z6252,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6880 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3417,(R Z7527 u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z732 15),Z5823,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1763 u97 97) u102 102),Z6428,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u113 Z2727 113),(R Z7013 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3661,Z7674,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4768 u22 22) u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1019 u68 68) u88 88) u116 116),Z6058,(R (R (R Z1019 u68 68) u88 88) u116 116),(R (R (R Z1019 u68 68) u88 88) u116 116)⟩,⟨Z2122,Z6624,Z2122,Z2122⟩,⟨(R (R Z3017 u90 90) u126 126),(R Z7174 u88 88),(R (R Z3017 u90 90) u126 126),(R (R Z3017 u90 90) u126 126)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4996 u12 12) u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1299 26),Z6163,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2300,(R Z6778 u68 68),Z2300,Z2300⟩,⟨(R u127 Z3257 127),Z7343,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z5316 u22 22) u86 86),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1494,Z6310,Z1494,Z1494⟩,⟨(R u113 Z2530 113),Z6908,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3498,(R Z7562 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z753 79),Z5864,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1873 38),Z6470,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R (R Z2802 u86 86) u102 102),Z7051,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3719,(R Z7720 u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4877,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1130,Z6088,Z1130,Z1130⟩,⟨Z2146,(R Z6691 u116 116),Z2146,Z2146⟩,⟨(R u44 Z3087 44),(R Z7213 u88 88),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z5040 u12 12) u76 76),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1366,Z6190,Z1366,Z1366⟩,⟨(R u38 Z2350 38),(R Z6809 u68 68),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3296 127),Z7421,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z690,(R (R Z5368 u22 22) u86 86),Z690,Z690⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z6362 u88 88),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2573 113),(R Z6948 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3550,(R Z7594 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z5974 u68 68) u88 88),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u38 Z1934 38),Z6512,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z2847 127),(R Z7094 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3767,Z7764,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4919 u12 12) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1191,Z6108,Z1191,Z1191⟩,⟨Z2172,(R Z6715 u68 68),Z2172,Z2172⟩,⟨(R u127 Z3162 127),Z7240,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5085 u22 22) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1401,Z6220,Z1401,Z1401⟩,⟨Z2381,(R Z6831 u68 68),Z2381,Z2381⟩,⟨Z3351,(R Z7500 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z713,Z5458,Z713,Z713⟩,⟨Z1627,(R Z6399 u88 88),Z1627,Z1627⟩,⟨(R u113 Z2636 113),(R Z6979 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3615,(R Z7627 u116 116),Z3615,Z3615⟩⟩,⟨⟨Z951,(R Z6000 u68 68),Z951,Z951⟩,⟨(R u104 Z2010 104),(R Z6560 u116 116),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2912,Z7114,Z2912,Z2912⟩,⟨Z3841,(R Z7816 u116 116),Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4733 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z982,Z6035,Z982,Z982⟩,⟨Z2102,Z6598,Z2102,Z2102⟩,⟨(R u62 Z2977 62),(R Z7149 u116 116),(R u62 Z2977 62),(R u62 Z2977 62)⟩⟩,⟨⟨(R u15 Z305 15),(R (R (R (R Z4949 u12 12) u22 22) u76 76) u86 86),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R Z1286 u81 81) u90 90),Z6138,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R Z2240 u108 108),(R Z6753 u68 68),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3241 63),Z7289,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z531 15),Z5251,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1469,Z6272,Z1469,Z1469⟩,⟨(R u104 Z2495 104),Z6884,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3454,(R Z7531 u88 88),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z741 15),Z5829,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1788 u33 33) u36 36),Z6442,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u113 Z2738 113),(R Z7031 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3672,(R Z7685 u116 116),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4784 u22 22) u86 86),Z88,Z88⟩,⟨Z1037,Z6063,Z1037,Z1037⟩,⟨(R Z2134 u97 97),Z6658,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u127 Z3049 127),(R Z7185 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z353,(R (R Z5007 u12 12) u76 76),Z353,Z353⟩,⟨(R u26 Z1303 26),Z6170,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2327,(R (R Z6790 u68 68) u116 116),Z2327,Z2327⟩,⟨(R u127 Z3261 127),(R Z7359 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5325 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1499,Z6319,Z1499,Z1499⟩,⟨Z2541,Z6915,Z2541,Z2541⟩,⟨Z3506,(R Z7566 u88 88),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z760 15),(R Z5954 u68 68),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1897 u33 33),(R Z6482 u116 116),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2806,Z7067,Z2806,Z2806⟩,⟨Z3732,(R Z7730 u116 116),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z4890,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1167,Z6093,Z1167,Z1167⟩,⟨(R u44 Z2150 44),Z6699,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3101,Z7218,Z3101,Z3101⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z5045 u12 12) u76 76),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1375,Z6196,Z1375,Z1375⟩,⟨(R u62 (R u38 Z2356 38) 62),(R (R Z6815 u68 68) u116 116),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨(R u127 Z3300 127),Z7440,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z697,(R (R Z5392 u22 22) u86 86),Z697,Z697⟩,⟨(R (R (R Z1551 u86 86) u90 90) u126 126),(R Z6367 u88 88),(R (R (R Z1551 u86 86) u90 90) u126 126),(R (R (R Z1551 u86 86) u90 90) u126 126)⟩,⟨(R u113 Z2577 113),(R Z6953 u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3574,Z7599,Z3574,Z3574⟩⟩,⟨⟨(R (R (R Z911 u81 81) u86 86) u90 90),(R Z5979 u68 68),(R (R (R Z911 u81 81) u86 86) u90 90),(R (R (R Z911 u81 81) u86 86) u90 90)⟩,⟨(R u38 Z1944 38),Z6532,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2855,Z7098,Z2855,Z2855⟩,⟨Z3793,Z7768,Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z244,(R (R Z4929 u12 12) u76 76),Z244,Z244⟩,⟨Z1201,(R Z6116 u88 88),Z1201,Z1201⟩,⟨Z2182,(R Z6721 u68 68),Z2182,Z2182⟩,⟨(R u127 Z3166 127),Z7247,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z459,Z5173,Z459,Z459⟩,⟨(R u26 Z1409 26),Z6227,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R Z2397 u126 126),(R Z6838 u68 68),(R Z2397 u126 126),(R Z2397 u126 126)⟩,⟨Z3357,(R Z7506 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z717,Z5496,Z717,Z717⟩,⟨Z1631,Z6406,Z1631,Z1631⟩,⟨Z2658,Z6984,Z2658,Z2658⟩,⟨Z3619,Z7632,Z3619,Z3619⟩⟩,⟨⟨(R Z964 u81 81),(R Z6014 u68 68),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z6566,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u49 Z2929 49),Z7118,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3861,(R Z7840 u116 116),Z3861,Z3861⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30299 ok30299)
