import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s26585 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16107462768) (lf 57349) (lf 57349)) (node (lf 96218610196615) (lf 14228602938) (lf 96218610196615) (lf 96218610196615)) (node (lf 9076798002144061571222) (lf 1062930883167813644) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16980599029)) (node (node (lf 756683911430455428) (lf 774711497837576216) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 133603213631667) (lf 122604673957896) (lf 133603213631667) (lf 133603213631667)) (node (lf 1990887) (lf 1044932977064558628) (lf 1990887) (lf 1990887)) (lf 3440913)) (node (node (lf 14161240211) (lf 954876381169827868) (lf 14161240211) (lf 14161240211)) (node (lf 516155) (lf 1062972118746890278) (lf 516155) (lf 516155)) (node (lf 15772246187) (lf 118760812511306) (lf 15772246187) (lf 15772246187)) (lf 3227973)) (node (node (lf 10478164982626875817996) (lf 8855364991469339918380) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 100949364644900102929465358) (lf 1062972120894373958) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16846315699) (lf 3449251))) (node (node (node (lf 1204363) (lf 702640710196887568) (lf 1204363) (lf 1204363)) (node (lf 11342766217) (lf 1135023667215827008) (lf 11342766217) (lf 11342766217)) (node (lf 51133398212635) (lf 15838576652) (lf 51133398212635) (lf 51133398212635)) (lf 2105535)) (node (node (lf 24740957921293) (lf 12885426200) (lf 24740957921293) (lf 24740957921293)) (node (lf 30239992635415) (lf 14965932044) (lf 30239992635415) (lf 30239992635415)) (node (lf 6778560549) (lf 97867675353126) (lf 6778560549) (lf 6778560549)) (lf 3522845)) (node (node (lf 85771907383428) (lf 9297933724652820332584) (lf 85771907383428) (lf 85771907383428)) (node (lf 581699) (lf 12819251250) (lf 581699) (lf 581699)) (node (lf 16980517101) (lf 15570108508) (lf 16980517101) (lf 16980517101)) (lf 3457359)) (node (node (lf 1269911) (lf 7084387489496965791790) (lf 1269911) (lf 1269911)) (node (lf 1513271052884099088) (lf 1004421478253002834) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 7986667575) (lf 10939924496))) (node (node (node (lf 10000343173) (lf 7600833256674315042832) (lf 10000343173) (lf 10000343173)) (node (lf 8633859947400709554314) (lf 123159932829786) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 68725987057693) (lf 9932767252) (lf 68725987057693) (lf 68725987057693)) (lf 8657838145)) (node (node (lf 13892722831) (lf 1135026961187029016) (lf 13892722831) (lf 13892722831)) (node (lf 12886393000) (lf 122605479264276) (lf 12886393000) (lf 12886393000)) (node (lf 16577798375) (lf 11409162282) (lf 16577798375) (lf 16577798375)) (lf 3309863)) (node (node (lf 14429905047) (lf 14228455464) (lf 14429905047) (lf 14429905047)) (node (lf 1630279) (lf 1826908) (lf 1630279) (lf 1630279)) (node (lf 16040943791) (lf 1098997064119550032) (lf 16040943791) (lf 16040943791)) (lf 3375457)) (node (node (lf 6509830169) (lf 927843783054671924) (lf 6509830169) (lf 6509830169)) (node (lf 8043744303020015894674) (lf 666607514057605128) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16443580633) (lf 92362466721827))) (node (node (node (lf 13355901063) (lf 117657408552976) (lf 13355901063) (lf 13355901063)) (node (lf 131403384971431) (lf 1080987070099226720) (lf 131403384971431) (lf 131403384971431)) (node (lf 106390194929471083827036192) (lf 11408850980) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3260675)) (node (node (lf 9731948680) (lf 927827290380206108) (lf 9731948680) (lf 9731948680)) (node (lf 12953542813) (lf 122609640030244) (lf 12953542813) (lf 12953542813)) (node (lf 16175145189) (lf 134152364916786) (lf 16175145189) (lf 16175145189)) (lf 3522871)) (node (node (lf 10537361555) (lf 116559775694892) (lf 10537361555) (lf 10537361555)) (node (lf 14698537163) (lf 891820491177246788) (lf 14698537163) (lf 14698537163)) (lf 140753663541480) (lf 3260781)) (node (node (lf 1400995) (lf 119860995244084) (lf 1400995) (lf 1400995)) (node (lf 1098997070630109332) (lf 9127460872) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 16980598971) (lf 548916)))) (node (node (node (node (lf 155655) (lf 1080977171206242382) (lf 155655) (lf 155655)) (node (lf 127005875364007) (lf 1008922877246570554) (lf 127005875364007) (lf 127005875364007)) (node (lf 53332287348761) (lf 5369004044) (lf 53332287348761) (lf 53332287348761)) (lf 17249050861)) (node (node (lf 1138699) (lf 864785690750451736) (lf 1138699) (lf 1138699)) (node (lf 1089973376620322978) (lf 1062954524547579912) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1990851) (lf 1098986069003108388) (lf 1990851) (lf 1990851)) (lf 3178773)) (node (node (lf 15944596496403) (lf 1008922875233304604) (lf 15944596496403) (lf 15944596496403)) (node (lf 1564859) (lf 1004400584847409194) (lf 1564859) (lf 1564859)) (node (lf 68727060930605) (lf 14496235600) (lf 68727060930605) (lf 68727060930605)) (lf 3162439)) (node (node (lf 87971467575444) (lf 1135023665873649708) (lf 87971467575444) (lf 87971467575444)) (node (lf 131405532717199) (lf 122609103142986) (lf 131405532717199) (lf 131405532717199)) (lf 68727329415221) (lf 3416479))) (node (node (node (lf 7158066364012550996100) (lf 8264843985735028801552) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127554691580040) (lf 123159127523406) (lf 127554691580040) (lf 127554691580040)) (node (lf 104576584825608357357961242) (lf 1062968266563715084) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2056383)) (node (node (lf 9887652997285959254020) (lf 14362001432) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12282388647) (lf 122605478903828) (lf 12282388647) (lf 12282388647)) (node (lf 16443613413) (lf 115459861659686) (lf 16443613413) (lf 16443613413)) (lf 3473695)) (node (node (lf 116558702747780) (lf 837761893560385576) (lf 116558702747780) (lf 116558702747780)) (node (lf 1630403) (lf 13289119814) (lf 1630403) (lf 1630403)) (node (lf 15906676909) (lf 134155988795496) (lf 15906676909) (lf 15906676909)) (lf 3244369)) (node (node (lf 1237135) (lf 8043645202929371578414) (lf 1237135) (lf 1237135)) (node (lf 12470512451469747699730) (lf 122610042765400) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 2023607) (lf 981874338628845584))) (node (node (node (lf 1105927) (lf 8855211853688846254096) (lf 1105927) (lf 1105927)) (node (lf 24741897609229) (lf 138553498501216) (lf 24741897609229) (lf 24741897609229)) (node (lf 778327) (lf 127553281785876) (lf 778327) (lf 778327)) (lf 17249050817)) (node (node (lf 13892706439) (lf 756690502795198492) (lf 13892706439) (lf 13892706439)) (node (lf 11585104751532957909018) (lf 1062972117538930708) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16040911015) (lf 129753781469226) (lf 16040911015) (lf 16040911015)) (lf 3309867)) (node (node (lf 10330320810210796666888) (lf 131952670539816) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 127008023109831) (lf 15839518828) (lf 127008023109831) (lf 127008023109831)) (lf 8855513644349823500462) (lf 3490145)) (node (node (lf 10805813393) (lf 12885426228) (lf 10805813393) (lf 10805813393)) (node (lf 119311307530437) (lf 765686706262540296) (lf 119311307530437) (lf 119311307530437)) (lf 2105561) (lf 837761900606865448))) (node (node (node (lf 22541129293831) (lf 138548129792016) (lf 22541129293831) (lf 22541129293831)) (node (lf 1071961176664260774) (lf 122609640030271) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1153045214564909216) (lf 11945787428) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3326211)) (node (node (lf 1204243) (lf 954863187030097948) (lf 1204243) (lf 1204243)) (node (lf 16980074653) (lf 134155384815652) (lf 16980074653) (lf 16980074653)) (node (lf 1925227) (lf 118760409858116) (lf 1925227) (lf 1925227)) (lf 3506491)) (node (node (lf 12550627475) (lf 954865387127128108) (lf 12550627475) (lf 12550627475)) (node (lf 14698504331) (lf 945863686705791044) (lf 14698504331) (lf 14698504331)) (lf 7852679219) (lf 3375473)) (node (node (lf 88253503491431971867082756) (lf 1008926169741606964) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1761367) (lf 127552476479496) (lf 1761367) (lf 1761367)) (lf 16846250171) (lf 1080963977066709046)))) (node (node (node (node (lf 1106053) (lf 1080983768276009050) (lf 1106053) (lf 1106053)) (node (lf 8486285992611741450374) (lf 117660629778496) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564384981) (lf 891806189405683724) (lf 14564384981) (lf 14564384981)) (lf 1056887)) (node (node (lf 11476787339) (lf 864786790262095896) (lf 11476787339) (lf 11476787339)) (node (lf 29140480991253) (lf 105014769303564) (lf 29140480991253) (lf 29140480991253)) (node (lf 7852597349) (lf 6174670884) (lf 7852597349) (lf 7852597349)) (lf 3293461)) (node (node (lf 29138736029701) (lf 774711498374479912) (lf 29138736029701) (lf 29138736029701)) (node (lf 175926223028256) (lf 1004411579963850794) (lf 175926223028256) (lf 175926223028256)) (node (lf 13429788193594314358828) (lf 16375513168) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3342663)) (node (node (lf 221199) (lf 864786790262145070) (lf 221199) (lf 221199)) (node (lf 1071978770998018190) (lf 1062972121162809418) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 1675407238955302964) (lf 3506559))) (node (node (node (lf 2483101701) (lf 7600815242275805528080) (lf 2483101701) (lf 2483101701)) (node (lf 90068884532266470469812234) (lf 14631469146) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1126021967331868874) (lf 1044916484390027284) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 1958111)) (node (node (lf 3154255887) (lf 16912449560) (lf 3154255887) (lf 3154255887)) (node (lf 16577388711) (lf 12819005460) (lf 16577388711) (lf 16577388711)) (node (lf 1892455) (lf 129753513033766) (lf 1892455) (lf 1892455)) (lf 3195173)) (node (node (lf 3691192343) (lf 1008898681950601256) (lf 3691192343) (lf 3691192343)) (node (lf 178127595151426) (lf 655423) (lf 178127595151426) (lf 178127595151426)) (node (lf 7584211023) (lf 1098976173398556722) (lf 7584211023) (lf 7584211023)) (lf 3293523)) (node (node (lf 8191210140627507527822) (lf 123156980039726) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 118211795902611) (lf 1099008066416705644) (lf 118211795902611) (lf 118211795902611)) (lf 16577781943) (lf 105564055535640))) (node (node (node (lf 4765048839) (lf 1134986279256490000) (lf 4765048839) (lf 4765048839)) (node (lf 1351139264859291684) (lf 1008922878588747854) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 1827031) (lf 8560090972305744085012) (lf 1827031) (lf 1827031)) (lf 17248952545)) (node (node (lf 44531361898509) (lf 94568469331996) (lf 44531361898509) (lf 44531361898509)) (node (lf 16845856947) (lf 1564708) (lf 16845856947) (lf 16845856947)) (node (lf 9076870068535266164902) (lf 8707836073776157229098) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408175)) (node (node (lf 10330573015638421438472) (lf 963886879764824104) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 963883583311200390) (lf 1004410480989077554) (lf 963883583311200390) (lf 963883583311200390)) (lf 13577380161132323242064) (lf 3195235)) (node (node (lf 15100813457) (lf 13825065012) (lf 15100813457) (lf 15100813457)) (node (lf 117112149942421) (lf 1062924286098178056) (lf 117112149942421) (lf 117112149942421)) (lf 8389615731) (lf 11544059948))) (node (node (node (lf 9739988966106397196292) (lf 1135023663994601488) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1466419) (lf 122604673597448) (lf 1466419) (lf 1466419)) (node (lf 942183) (lf 655396) (lf 942183) (lf 942183)) (lf 3293449)) (node (node (lf 5570453523) (lf 8265006121918684200988) (lf 5570453523) (lf 5570453523)) (node (lf 16979959965) (lf 1004400584578973734) (lf 16979959965) (lf 16979959965)) (node (lf 16040960235) (lf 134153572876356) (lf 16040960235) (lf 16040960235)) (lf 3408193)) (node (node (lf 14698373275) (lf 14228488236) (lf 14698373275) (lf 14698373275)) (node (lf 15839346884) (lf 122608700588100) (lf 15839346884) (lf 15839346884)) (lf 111830139851395719213236274) (lf 3539313)) (node (node (lf 88255274414894044026257412) (lf 954865387798216758) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 48934106488855) (lf 7969795155348894924808) (lf 48934106488855) (lf 48934106488855)) (lf 68727732084829) (lf 12886237248)))) (node (node (node (node (lf 1138823) (lf 864770297587499024) (lf 1138823) (lf 1138823)) (node (lf 22542605918217) (lf 138551351017536) (lf 22542605918217) (lf 22542605918217)) (node (lf 1794139) (lf 655372) (lf 1794139) (lf 1794139)) (lf 2105595)) (node (node (lf 13624500363) (lf 426008) (lf 13624500363) (lf 13624500363)) (node (lf 1387172460461703204) (lf 107764957872140) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 7315693637) (lf 1062968266563715108) (lf 7315693637) (lf 7315693637)) (lf 3424537)) (node (node (lf 10182836931262867980292) (lf 7600833269868454576168) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1441222253865320480) (lf 1004421475568648234) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 15906726061) (lf 134154512400466) (lf 15906726061) (lf 15906726061)) (lf 3260747)) (node (node (lf 1319063) (lf 981880382318608430) (lf 1319063) (lf 1319063)) (node (lf 62127843434513) (lf 122610042732624) (lf 62127843434513) (lf 62127843434513)) (lf 16980549845) (lf 89619861766160))) (node (node (node (lf 4630618117) (lf 774698304234946576) (lf 4630618117) (lf 4630618117)) (node (lf 102815948431499) (lf 119861129461846) (lf 102815948431499) (lf 102815948431499)) (node (lf 9224371956382669815962) (lf 97866467393556) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 8658067553)) (node (node (lf 5301985295) (lf 131955623329816) (lf 5301985295) (lf 5301985295)) (node (lf 12953510057) (lf 1004410478975811604) (lf 12953510057) (lf 12953510057)) (node (lf 7047274535) (lf 97867943788586) (lf 7047274535) (lf 7047274535)) (lf 3326245)) (node (node (lf 12282159251) (lf 102265856147496) (lf 12282159251) (lf 12282159251)) (node (lf 1459221259480481796) (lf 14966997074) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175194343) (lf 1098986069003206724) (lf 16175194343) (lf 16175194343)) (lf 3359067)) (node (node (lf 4362346525) (lf 927841584031383604) (lf 4362346525) (lf 4362346525)) (node (lf 133605361377491) (lf 9126903816) (lf 133605361377491) (lf 133605361377491)) (lf 2023657) (lf 131952334995480))) (node (node (node (lf 13355786375) (lf 105562780467216) (lf 13355786375) (lf 13355786375)) (node (lf 11142112669538808283150) (lf 1135024768069632086) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 70925010313305) (lf 9003056024455457079316) (lf 70925010313305) (lf 70925010313305)) (lf 3187075)) (node (node (lf 10035389081661512728584) (lf 95667980976156) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 102816351084699) (lf 122608700391460) (lf 102816351084699) (lf 102816351084699)) (node (lf 1621357445551800360) (lf 118759201898546) (lf 1621357445551800360) (lf 1621357445551800360)) (lf 3424565)) (node (node (lf 6107144219) (lf 783720896652492844) (lf 6107144219) (lf 6107144219)) (node (lf 1663051) (lf 1004421476105519154) (lf 1663051) (lf 1663051)) (lf 1153054011731837160) (lf 3309929)) (node (node (lf 319523) (lf 15033172020) (lf 319523) (lf 319523)) (node (lf 134704738771093) (lf 8707628889501600137224) (lf 134704738771093) (lf 134704738771093)) (lf 8255135803) (lf 864786790463569966))) (node (node (node (lf 92918464454791) (lf 116558701756440) (lf 92918464454791) (lf 92918464454791)) (node (lf 63225878470707) (lf 14966390792) (lf 63225878470707) (lf 63225878470707)) (node (lf 1925349) (lf 15570108452) (lf 1925349) (lf 1925349)) (lf 3244301)) (node (node (lf 14161191059) (lf 119857237147676) (lf 14161191059) (lf 14161191059)) (node (lf 1135012671697289372) (lf 1004418176765280294) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 16040943819) (lf 13288308806) (lf 16040943819) (lf 16040943819)) (lf 3522881)) (node (node (lf 51129505521685) (lf 131952938975276) (lf 51129505521685) (lf 51129505521685)) (node (lf 1695823) (lf 1004413780866187334) (lf 1695823) (lf 1695823)) (lf 16443662515) (lf 3277173)) (node (node (lf 56628540153895) (lf 123157516910646) (lf 56628540153895) (lf 56628540153895)) (node (lf 119311441748167) (lf 765693303332175884) (lf 119311441748167) (lf 119311441748167)) (lf 14020102025499227553884) (lf 1736867))))) (node (node (node (node (node (lf 90117) (lf 16912769148) (lf 90117) (lf 90117)) (node (lf 127005338443943) (lf 131953878499386) (lf 127005338443943) (lf 127005338443943)) (node (lf 9076798002144061472918) (lf 294924) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16980599021)) (node (node (lf 92368171745412) (lf 92362466721816) (lf 92368171745412) (lf 92368171745412)) (node (lf 133602945163411) (lf 1004418174752014344) (lf 133602945163411) (lf 133602945163411)) (node (lf 1892547) (lf 1062947375842476068) (lf 1892547) (lf 1892547)) (lf 3457297)) (node (node (lf 14161436819) (lf 8043708243428550230044) (lf 14161436819) (lf 14161436819)) (node (lf 516151) (lf 1099000915765919782) (lf 516151) (lf 516151)) (node (lf 1941613) (lf 13556744266) (lf 1941613) (lf 1941613)) (lf 3260741)) (node (node (lf 10478164982626875768844) (lf 963886880033259564) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 100949364644900102929432590) (lf 1098987173548294214) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16309182643) (lf 3187075))) (node (node (node (lf 1335435) (lf 7084252365015470014480) (lf 1335435) (lf 1335435)) (node (lf 15637749927) (lf 14228766798) (lf 15637749927) (lf 15637749927)) (node (lf 67626072694811) (lf 16375513100) (lf 67626072694811) (lf 67626072694811)) (lf 2056439)) (node (node (lf 9887580933094851559428) (lf 1008911876090232856) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 65424633258023) (lf 122609640030220) (lf 65424633258023) (lf 65424633258023)) (node (lf 15906709733) (lf 107763280150566) (lf 15906709733) (lf 15906709733)) (lf 3359007)) (node (node (lf 116558702747794) (lf 783718697629237288) (lf 116558702747794) (lf 116558702747794)) (node (lf 614467) (lf 14966734898) (lf 614467) (lf 614467)) (node (lf 139104396091565) (lf 15838576732) (lf 139104396091565) (lf 139104396091565)) (lf 3490127)) (node (node (lf 1269903) (lf 102266258800686) (lf 1269903) (lf 1269903)) (node (lf 1728595) (lf 122609640112210) (lf 1728595) (lf 1728595)) (lf 2023667) (lf 927831143100301328))) (node (node (node (lf 13221568645) (lf 954857688666570768) (lf 13221568645) (lf 13221568645)) (node (lf 8633913990596238000266) (lf 131956025983066) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1826911) (lf 115458653700116) (lf 1826911) (lf 1826911)) (lf 2105597)) (node (node (lf 11745222795) (lf 1135030259721961496) (lf 11745222795) (lf 11745222795)) (node (lf 1531963) (lf 1004418175557320724) (lf 1531963) (lf 1531963)) (node (lf 15638257863) (lf 118758665027626) (lf 15638257863) (lf 15638257863)) (lf 3326247)) (node (node (lf 963870385950048390) (lf 117659019165736) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 47834057990151) (lf 15570821224) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040911055) (lf 9003074085033454960744) (lf 16040911055) (lf 16040911055)) (lf 3408225)) (node (node (lf 4362346513) (lf 116560715268148) (lf 4362346513) (lf 4362346513)) (node (lf 8929188018558074372242) (lf 81372987424776) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 2007273) (lf 92369915904040))) (node (node (node (lf 13356032135) (lf 119856431841296) (lf 13356032135) (lf 13356032135)) (node (lf 131403384971407) (lf 1135030265627770976) (lf 131403384971407) (lf 131403384971407)) (node (lf 140752589668568) (lf 891806189405683748) (lf 140752589668568) (lf 140752589668568)) (lf 3285391)) (node (node (lf 10738606222) (lf 116558701953052) (lf 10738606222) (lf 10738606222)) (node (lf 16980123835) (lf 122610042732580) (lf 16980123835) (lf 16980123835)) (node (lf 15638241449) (lf 108864805060676) (lf 15638241449) (lf 15638241449)) (lf 3359035)) (node (node (lf 10537361547) (lf 1008900880973856812) (lf 10537361547) (lf 10537361547)) (node (lf 15772278987) (lf 1004411581708681284) (lf 15772278987) (lf 15772278987)) (lf 140753663525096) (lf 3309933)) (node (node (lf 1466531) (lf 123159530176564) (lf 1466531) (lf 1466531)) (node (lf 9002984002601856041108) (lf 115457848393736) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16846315739) (lf 14227628084)))) (node (node (node (node (lf 155659) (lf 1135020366734786638) (lf 155659) (lf 155659)) (node (lf 127005338427527) (lf 1135023666813173818) (lf 127005338427527) (lf 127005338427527)) (node (lf 189121973370904) (lf 118753161674764) (lf 189121973370904) (lf 189121973370904)) (lf 16980549869)) (node (node (lf 2885787659) (lf 11543085080) (lf 2885787659) (lf 2885787659)) (node (lf 1089971177395601554) (lf 1062972116733624328) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1990819) (lf 1062958370958917668) (lf 1990819) (lf 1990819)) (lf 3195157)) (node (node (lf 29139004465171) (lf 1080980469271363612) (lf 29139004465171) (lf 29139004465171)) (node (lf 1564855) (lf 882810541734133802) (lf 1564855) (lf 1564855)) (node (lf 13429734148749317144620) (lf 753744) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3211591)) (node (node (lf 270359) (lf 8855401020266358947884) (lf 270359) (lf 270359)) (node (lf 1071978770998051014) (lf 1004418179181199434) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 1675407238955417700) (lf 3359103))) (node (node (node (lf 1089541) (lf 6346436645261274316816) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 131955220676686) (lf 1400875) (lf 1400875)) (node (lf 104576584825608357357895706) (lf 9932406804) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2023663)) (node (node (lf 9887652997286160605188) (lf 14630469656) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 12282388631) (lf 1004393986301149204) (lf 12282388631) (lf 12282388631)) (node (lf 15906676933) (lf 118758396592166) (lf 15906676933) (lf 15906676933)) (lf 3490079)) (node (node (lf 1237015) (lf 864783491727261736) (lf 1237015) (lf 1237015)) (node (lf 1663171) (lf 14966898758) (lf 1663171) (lf 1663171)) (node (lf 16980484269) (lf 134156257230956) (lf 16980484269) (lf 16980484269)) (lf 3162451)) (node (node (lf 1564823) (lf 14228504622) (lf 1564823) (lf 1564823)) (node (lf 12470512453668770955282) (lf 1062972122102333528) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 16577880279) (lf 1008895936393117712))) (node (node (node (lf 1543577607) (lf 95667175669776) (lf 1543577607) (lf 1543577607)) (node (lf 59926403964965) (lf 138554572243056) (lf 59926403964965) (lf 59926403964965)) (node (lf 778319) (lf 129752305074196) (lf 778319) (lf 778319)) (lf 2105585)) (node (node (lf 13892968591) (lf 92369446043676) (lf 13892968591) (lf 13892968591)) (node (lf 11585104751532957843482) (lf 1099000914557960212) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16577781959) (lf 134151828045866) (lf 16577781959) (lf 16577781959)) (lf 3326251)) (node (node (lf 10330573015638421454868) (lf 138549740404776) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 118211393151111) (lf 16376127604) (lf 118211393151111) (lf 118211393151111)) (lf 1974385) (lf 3514795)) (node (node (lf 12953329821) (lf 116561117970484) (lf 12953329821) (lf 12953329821)) (node (lf 134704738771155) (lf 9127100424) (lf 134704738771155) (lf 134704738771155)) (lf 1908953) (lf 11275624488))) (node (node (node (lf 13745036271621) (lf 954876380364521488) (lf 13745036271621) (lf 13745036271621)) (node (lf 1071961176664260750) (lf 122610042732607) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 843877) (lf 13153894436) (lf 843877) (lf 843877)) (lf 3350935)) (node (node (lf 3422724115) (lf 954865386053386268) (lf 3422724115) (lf 3422724115)) (node (lf 12953428125) (lf 1004396186532397094) (lf 12953428125) (lf 12953428125)) (node (lf 7315742795) (lf 13154091076) (lf 7315742795) (lf 7315742795)) (lf 3522875)) (node (node (lf 14698111123) (lf 105564659515436) (lf 14698111123) (lf 14698111123)) (node (lf 8634058124478159274122) (lf 1004418178778546244) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 7986896979) (lf 3457393)) (node (node (lf 88255274414894044227608610) (lf 1135026961187029044) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 48934106587207) (lf 129751499767816) (lf 48934106587207) (lf 48934106587207)) (lf 16846119099) (lf 927843788759089210)))) (node (node (node (node (lf 1138821) (lf 1080987066810892384) (lf 1138821) (lf 1138821)) (node (lf 8486322021408760414342) (lf 119859653066816) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15101272279) (lf 972870983906312204) (lf 15101272279) (lf 15101272279)) (lf 1007735)) (node (node (lf 13624270987) (lf 11677319192) (lf 13624270987) (lf 13624270987)) (node (lf 64324987412517) (lf 122606955347980) (lf 64324987412517) (lf 64324987412517)) (node (lf 7047258181) (lf 127550328799268) (lf 7047258181) (lf 7047258181)) (lf 3326229)) (node (node (lf 10182728842672787832836) (lf 6862963506918730334248) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 175930450911294) (lf 1004413778987139114) (lf 175930450911294) (lf 175930450911294)) (node (lf 139104396091627) (lf 14093615186) (lf 139104396091627) (lf 139104396091627)) (lf 3162443)) (node (node (lf 188431) (lf 11677368366) (lf 188431) (lf 188431)) (node (lf 8781650092016033906830) (lf 1099000918181838922) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16980549875) (lf 734172510832263184))) (node (node (node (lf 4630585349) (lf 954855489643282448) (lf 4630585349) (lf 4630585349)) (node (lf 102816082665643) (lf 15034122336) (lf 102816082665643) (lf 102816082665643)) (node (lf 999919527894007962) (lf 1062930883167944724) (lf 999919527894007962) (lf 999919527894007962)) (lf 1958079)) (node (node (lf 5301739535) (lf 116562057609240) (lf 5301739535) (lf 5301739535)) (node (lf 100617327796375) (lf 14966489108) (lf 100617327796375) (lf 100617327796375)) (node (lf 7449944167) (lf 134151559610406) (lf 7449944167) (lf 7449944167)) (lf 3227941)) (node (node (lf 5838675991) (lf 1080956277062271016) (lf 5838675991) (lf 5838675991)) (node (lf 178125514752004) (lf 1564752) (lf 178125514752004) (lf 178125514752004)) (node (lf 7584210991) (lf 9003056040948131495986) (lf 7584210991) (lf 7584210991)) (lf 3359063)) (node (node (lf 1318945) (lf 138550143057966) (lf 1318945) (lf 1318945)) (node (lf 133605361361107) (lf 666607512983797768) (lf 133605361361107) (lf 133605361361107)) (lf 16577650871) (lf 286744))) (node (node (node (lf 9597689991) (lf 100065222246416) (lf 9597689991) (lf 9597689991)) (node (lf 15906218155) (lf 1135023668155351118) (lf 15906218155) (lf 15906218155)) (node (lf 1827023) (lf 8707664924895688933396) (lf 1827023) (lf 1827023)) (lf 17248952513)) (node (node (lf 44531361882121) (lf 954857689471877148) (lf 44531361882121) (lf 44531361882121)) (node (lf 12550758555) (lf 1826852) (lf 12550758555) (lf 12550758555)) (node (lf 1908841) (lf 107764085456946) (lf 1908841) (lf 1908841)) (lf 3440943)) (node (node (lf 1269787) (lf 981901278274338856) (lf 1269787) (lf 1269787)) (node (lf 1035941177349128326) (lf 1004411580500721714) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 13577380161132323209296) (lf 3309923)) (node (node (lf 15101075617) (lf 1736756) (lf 15101075617) (lf 15101075617)) (node (lf 134704470319253) (lf 91268592222216) (lf 134704470319253) (lf 134704470319253)) (lf 8389615707) (lf 13087637548))) (node (node (node (lf 9740061023700435124228) (lf 85765396856856) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 32439284441139) (lf 1004393985495842824) (lf 32439284441139) (lf 32439284441139)) (node (lf 942187) (lf 14093533220) (lf 942187) (lf 942187)) (lf 3326217)) (node (node (lf 10134659219) (lf 113260167282716) (lf 10134659219) (lf 10134659219)) (node (lf 105565599924380) (lf 1004410480183771174) (lf 105565599924380) (lf 105565599924380)) (node (lf 16846266603) (lf 13288210502) (lf 16846266603) (lf 16846266603)) (lf 3440961)) (node (node (lf 8043618171440365453450) (lf 117659287601196) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1933514) (lf 1062972120760156228) (lf 1933514) (lf 1933514)) (lf 16577896691) (lf 3539315)) (node (node (lf 1368103) (lf 954868686333149238) (lf 1368103) (lf 1368103)) (node (lf 47834326425623) (lf 9002893888271801679880) (lf 47834326425623) (lf 47834326425623)) (lf 70926889558109) (lf 1008911880586788928)))) (node (node (node (node (lf 1204359) (lf 9663873040) (lf 1204359) (lf 1204359)) (node (lf 57727112241189) (lf 963886881375436864) (lf 57727112241189) (lf 57727112241189)) (node (lf 51133398278219) (lf 14496235532) (lf 51133398278219) (lf 51133398278219)) (lf 2105591)) (node (node (lf 909820593553129611) (lf 123151745187864) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 1387172460461703188) (lf 122608700391436) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 7315693605) (lf 1099005860212703268) (lf 7315693605) (lf 7315693605)) (lf 3490073)) (node (node (lf 10182836931263069331460) (lf 954857690277183528) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1581217) (lf 122606955757610) (lf 1581217) (lf 1581217)) (node (lf 139104396091621) (lf 127557845188696) (lf 139104396091621) (lf 139104396091621)) (lf 3293515)) (node (node (lf 1319055) (lf 1008901980485484590) (lf 1319055) (lf 1319055)) (node (lf 62128917192721) (lf 12818546768) (lf 62128917192721) (lf 62128917192721)) (lf 16443547861) (lf 819744752043212816))) (node (node (node (lf 2483200005) (lf 6862963493724590800912) (lf 2483200005) (lf 2483200005)) (node (lf 102816082649227) (lf 123159664394326) (lf 102816082649227) (lf 102816082649227)) (node (lf 68725987057755) (lf 107762072190996) (lf 68725987057755) (lf 68725987057755)) (lf 8658067521)) (node (node (lf 9731956875) (lf 138552693194776) (lf 9731956875) (lf 9731956875)) (node (lf 1581239) (lf 1004411578487455764) (lf 1581239) (lf 1581239)) (node (lf 7449927719) (lf 107763548586026) (lf 7449927719) (lf 7449927719)) (lf 3162407)) (node (node (lf 14429642899) (lf 954865386858692648) (lf 14429642899) (lf 14429642899)) (node (lf 15369674949) (lf 14497079384) (lf 15369674949) (lf 15369674949)) (node (lf 16175194319) (lf 8707908145663846449220) (lf 16175194319) (lf 16175194319)) (lf 3391835)) (node (node (lf 6509830173) (lf 116560446799924) (lf 6509830173) (lf 6509830173)) (node (lf 120410953375891) (lf 882780298318807048) (lf 120410953375891) (lf 120410953375891)) (lf 2023641) (lf 10940022812))) (node (node (node (lf 11208351879) (lf 8265006115321614434320) (lf 11208351879) (lf 11208351879)) (node (lf 11142328850567594852366) (lf 1008926177526284378) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 106389051217826615441096736) (lf 11140382756) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3195139)) (node (node (lf 10035389081661512712200) (lf 819740897712701468) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 138001260109979) (lf 122608834625572) (lf 138001260109979) (lf 138001260109979)) (node (lf 1621357445551783976) (lf 11946131506) (lf 1621357445551783976) (lf 1621357445551783976)) (lf 3359031)) (node (node (lf 3959644179) (lf 95669054717996) (lf 3959644179) (lf 3959644179)) (node (lf 50033081278475) (lf 122607492628530) (lf 50033081278475) (lf 50033081278475)) (lf 1153054011731837160) (lf 3178861)) (node (node (lf 352291) (lf 16107044916) (lf 352291) (lf 352291)) (node (lf 134704470204565) (lf 97865662087176) (lf 134704470204565) (lf 134704470204565)) (lf 16980599027) (lf 11678277678))) (node (node (node (lf 92918464454789) (lf 981870486713761816) (lf 92918464454789) (lf 92918464454789)) (node (lf 63225878437907) (lf 1004400582565707784) (lf 63225878437907) (lf 63225878437907)) (node (lf 1990885) (lf 15838576676) (lf 1990885) (lf 1990885)) (lf 3260685)) (node (node (lf 12013723795) (lf 123155772080156) (lf 12013723795) (lf 12013723795)) (node (lf 138550948757660) (lf 1004421475300212774) (lf 138550948757660) (lf 138550948757660)) (node (lf 16040943787) (lf 129755660517446) (lf 16040943787) (lf 16040943787)) (lf 3547567)) (node (node (lf 51129237020685) (lf 138550008840236) (lf 51129237020685) (lf 51129237020685)) (node (lf 44535523139655) (lf 108864469598278) (lf 44535523139655) (lf 44535523139655)) (lf 16577880275) (lf 3309941)) (node (node (lf 88859811084653856798556166) (lf 138550679928886) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 119311441748119) (lf 9932275724) (lf 119311441748119) (lf 119311441748119)) (lf 14020088513050675347548) (lf 1736771))))) (node (node (node (node (node (lf 155653) (lf 981897979403911246) (lf 155653) (lf 155653)) (node (lf 100616656707719) (lf 138550948364346) (lf 100616656707719) (lf 100616656707719)) (node (lf 9076798001593970114710) (lf 107756703219724) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141304224719085)) (node (node (lf 92368641532038) (lf 11274616856) (lf 92368641532038) (lf 92368641532038)) (node (lf 133603213598867) (lf 1004421473286946824) (lf 133603213598867) (lf 133603213598867)) (node (lf 1892515) (lf 107757508788260) (lf 1892515) (lf 1892515)) (lf 3490065)) (node (node (lf 7748434236364146507923) (lf 963886878959517724) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516143) (lf 12819185706) (lf 516143) (lf 516143)) (node (lf 68727060930667) (lf 129755928952906) (lf 68727060930667) (lf 68727060930667)) (lf 3293509)) (node (node (lf 10537361557) (lf 981901278542774316) (lf 10537361557) (lf 10537361557)) (node (lf 100949364644899552838074382) (lf 1099000917913403462) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 9224480056519836713138) (lf 3219847))) (node (node (node (lf 1335443) (lf 85771570872336) (lf 1335443) (lf 1335443)) (node (lf 128104447402121) (lf 117661569302606) (lf 128104447402121) (lf 128104447402121)) (node (lf 104576584825608357357961290) (lf 1062958370958917644) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 2056431)) (node (node (lf 9887652990688889487364) (lf 13825064984) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11437512784544503578646) (lf 122610042732556) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16443580645) (lf 108862791794726) (lf 16443580645) (lf 16443580645)) (lf 3408159)) (node (node (lf 116558232961156) (lf 95668786282536) (lf 116558232961156) (lf 116558232961156)) (node (lf 680003) (lf 13154902084) (lf 680003) (lf 680003)) (node (lf 16175177901) (lf 16375513180) (lf 16175177901) (lf 16175177901)) (lf 3178833)) (node (node (lf 1564827) (lf 105564793733166) (lf 1564827) (lf 1564827)) (node (lf 63228026216531) (lf 1062972121699680338) (lf 63228026216531) (lf 63228026216531)) (lf 2023655) (lf 116559172468752))) (node (node (node (lf 13221666949) (lf 8043555114444149587984) (lf 13221666949) (lf 13221666949)) (node (lf 8633913991695749628042) (lf 138553095848026) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 794719) (lf 118757188632596) (lf 794719) (lf 794719)) (lf 17249050865)) (node (node (lf 13892706443) (lf 6346436651858344083484) (lf 13892706443) (lf 13892706443)) (node (lf 32439015923739) (lf 1004421474092253204) (lf 32439015923739) (lf 32439015923739)) (node (lf 15638257831) (lf 11409260586) (lf 15638257831) (lf 15638257831)) (lf 3162411)) (node (node (lf 48929945346069) (lf 119858042454056) (lf 48929945346069) (lf 48929945346069)) (node (lf 12027736546106338197510) (lf 15571083368) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16040911023) (lf 3440993)) (node (node (lf 6509830161) (lf 981886979388424244) (lf 6509830161) (lf 6509830161)) (node (lf 8929206032956583854226) (lf 7231790284410349322248) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 2007257) (lf 92363473453096))) (node (node (node (lf 1122313) (lf 123154966773776) (lf 1122313) (lf 1122313)) (node (lf 131403384938639) (lf 1135039061720793200) (lf 131403384938639) (lf 131403384938639)) (node (lf 123709958062240) (lf 93463857414180) (lf 123709958062240) (lf 123709958062240)) (lf 3293443)) (node (node (lf 87970662170760) (lf 981870486713958428) (lf 87970662170760) (lf 87970662170760)) (node (lf 12550774941) (lf 14966030372) (lf 12550774941) (lf 12550774941)) (node (lf 16175145129) (lf 111063828348996) (lf 16175145129) (lf 16175145129)) (lf 3391803)) (node (node (lf 12550643867) (lf 1080958476085526572) (lf 12550643867) (lf 12550643867)) (node (lf 13893197963) (lf 909834889686761540) (lf 13893197963) (lf 13893197963)) (lf 1990771) (lf 3342701)) (node (node (lf 29140078370853) (lf 131955623329844) (lf 29140078370853) (lf 29140078370853)) (node (lf 1098995421161226388) (lf 118756383326216) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16846315707) (lf 927841589735833654)))) (node (node (node (node (lf 286739) (lf 1080981569252753494) (lf 286739) (lf 286739)) (node (lf 6715398561535624495238) (lf 113262583201856) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 189122443157528) (lf 11140382732) (lf 189122443157528) (lf 189122443157528)) (lf 1153060609606975724)) (node (node (lf 5033271307) (lf 116559775629336) (lf 5033271307) (lf 5033271307)) (node (lf 1089973376418857106) (lf 14965571596) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8929278100447367282850) (lf 115454224498724) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227925)) (node (node (lf 15944596496389) (lf 1135023664799907868) (lf 15944596496389) (lf 15944596496389)) (node (lf 1564847) (lf 1004410480452206634) (lf 1564847) (lf 1564847)) (node (lf 13429788193594314407980) (lf 15570108496) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3260743)) (node (node (lf 270351) (lf 8855419034664868462636) (lf 270351) (lf 270351)) (node (lf 999912930287337614) (lf 1004421477716131914) (lf 999912930287337614) (lf 999912930287337614)) (lf 1675403390463279156) (lf 3383707))) (node (node (node (lf 872488965) (lf 756683905725431824) (lf 872488965) (lf 872488965)) (node (lf 32438747504683) (lf 138552290541646) (lf 32438747504683) (lf 32438747504683)) (node (lf 138003407855819) (lf 882786895388770324) (lf 138003407855819) (lf 138003407855819)) (lf 2023647)) (node (node (lf 1171471) (lf 15033171992) (lf 1171471) (lf 1171471)) (node (lf 16577388723) (lf 1004396185324437524) (lf 16577388723) (lf 16577388723)) (node (lf 16443547845) (lf 11140825126) (lf 16443547845) (lf 16443547845)) (lf 3522847)) (node (node (lf 1677910035) (lf 11274715176) (lf 1677910035) (lf 1677910035)) (node (lf 1728707) (lf 13557555274) (lf 1728707) (lf 1728707)) (node (lf 9298240007368016167084) (lf 882803388868755506) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3227987)) (node (node (lf 1564815) (lf 117659421818926) (lf 1564815) (lf 1564815)) (node (lf 120410953392339) (lf 1099000919121363032) (lf 120410953392339) (lf 120410953392339)) (lf 16577880247) (lf 1080953530431176720))) (node (node (node (lf 2617319431) (lf 9664102416) (lf 2617319431) (lf 2617319431)) (node (lf 59926403964941) (lf 963886882314960974) (lf 59926403964941) (lf 59926403964941)) (node (lf 1843423) (lf 134150351650836) (lf 1843423) (lf 1843423)) (lf 2105569)) (node (node (lf 7600842263877932630150) (lf 7600815248872875294748) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12550824107) (lf 122606686879780) (lf 12550824107) (lf 12550824107)) (node (lf 16577781927) (lf 8707755008982864412714) (lf 16577781927) (lf 16577781927)) (lf 3391789)) (node (node (lf 10330573011789929414664) (lf 8265069178910537269288) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 127007486173319) (lf 16376389748) (lf 127007486173319) (lf 127007486173319)) (lf 62129722695761) (lf 3539297)) (node (node (lf 15100813469) (lf 1008911876090232884) (lf 15100813469) (lf 15100813469)) (node (lf 119311307530389) (lf 882780298319003656) (lf 119311307530389) (lf 119311307530389)) (lf 1153056760913527000) (lf 1008898686447255592))) (node (node (node (lf 22541666230281) (lf 981901276663726096) (lf 22541666230281) (lf 22541666230281)) (node (lf 1071961176664227982) (lf 105012487356424) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 876645) (lf 13288128548) (lf 876645) (lf 876645)) (lf 3178761)) (node (node (lf 5570207763) (lf 105563585773596) (lf 5570207763) (lf 5570207763)) (node (lf 16980123821) (lf 12819152934) (lf 16980123821) (lf 16980123821)) (node (lf 7315742763) (lf 127556503011396) (lf 7315742763) (lf 7315742763)) (lf 3350935)) (node (node (lf 12550627467) (lf 954868685662060588) (lf 12550627467) (lf 12550627467)) (node (lf 15906463941) (lf 1004421477313478724) (lf 15906463941) (lf 15906463941)) (lf 8255332435) (lf 3482023)) (node (node (lf 88255274378863047984037892) (lf 1080987063388209204) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 65426915254355) (lf 134149546344456) (lf 65426915254355) (lf 65426915254355)) (lf 9298289549712696230074) (lf 1008908582051905594)))) (node (node (node (node (lf 1204357) (lf 1135030259721961539) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 123158187999296) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15101272277) (lf 11945787404) (lf 15101272277) (lf 15101272277)) (lf 1007727)) (node (node (lf 11476885643) (lf 100059182432280) (lf 11476885643) (lf 11476885643)) (node (lf 64324987412501) (lf 1564684) (lf 64324987412501) (lf 64324987412501)) (node (lf 7047258149) (lf 129749620490276) (lf 7047258149) (lf 7047258149)) (lf 3375385)) (node (node (lf 10182836931263069331474) (lf 7084324435803647606824) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1441222253865320480) (lf 105014769614890) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16175177963) (lf 127557442535506) (lf 16175177963) (lf 16175177963)) (lf 3195211)) (node (node (lf 86441664369572614215221262) (lf 116559909912622) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 62128917192783) (lf 115461539381328) (lf 62128917192783) (lf 62128917192783)) (lf 16443662549) (lf 756694357259911184))) (node (node (node (lf 1409392645) (lf 8264898028930557345808) (lf 1409392645) (lf 1409392645)) (node (lf 96218878664843) (lf 16107864176) (lf 96218878664843) (lf 96218878664843)) (node (lf 1126021967331868826) (lf 91269397528596) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 9445859000902036996286)) (node (node (lf 5301723147) (lf 119860995244056) (lf 5301723147) (lf 5301723147)) (node (lf 135801968418983) (lf 1004400583371014164) (lf 135801968418983) (lf 135801968418983)) (node (lf 7986815079) (lf 7305793449980110340134) (lf 7986815079) (lf 7986815079)) (lf 3260709)) (node (node (lf 3691175955) (lf 1134999473396023336) (lf 3691175955) (lf 3691175955)) (node (lf 1459221259480481796) (lf 1826896) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449731119) (lf 972885277557784644) (lf 7449731119) (lf 7449731119)) (lf 3211609)) (node (node (lf 2214830105) (lf 837769590141796404) (lf 2214830105) (lf 2214830105)) (node (lf 120410819158163) (lf 74769206706184) (lf 120410819158163) (lf 120410819158163)) (lf 16577896681) (lf 1335320))) (node (node (node (lf 10134560903) (lf 954863186224791568) (lf 10134560903) (lf 10134560903)) (node (lf 15839109290) (lf 981902380738756694) (lf 15839109290) (lf 15839109290)) (node (lf 1843297) (lf 972858889278717972) (lf 1843297) (lf 1843297)) (lf 17248821441)) (node (node (lf 10035389073414974177288) (lf 783712100559470620) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 16845856939) (lf 122607492284452) (lf 16845856939) (lf 16845856939)) (node (lf 13282160193960349040680) (lf 11946033202) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3506479)) (node (node (lf 1946378259) (lf 1008922876038610984) (lf 1946378259) (lf 1946378259)) (node (lf 1035945575395639430) (lf 1004413779524010034) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 132507192107241) (lf 3178857)) (node (node (lf 1008911880453062800) (lf 14362001460) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 134704738771141) (lf 747672310303211528) (lf 134704738771141) (lf 134704738771141)) (lf 8389615675) (lf 116559775817772))) (node (node (node (lf 9740061028098481635332) (lf 864776894657298456) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 63225878454323) (lf 860280996443275272) (lf 63225878454323) (lf 63225878454323)) (node (lf 106994141370981130044981282) (lf 14496235556) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178765)) (node (node (lf 10403094675) (lf 14228357148) (lf 10403094675) (lf 10403094675)) (node (lf 138551351525548) (lf 1004413778718703654) (lf 138551351525548) (lf 138551351525548)) (node (lf 15906726091) (lf 115462009143366) (lf 15906726091) (lf 15906726091)) (lf 3473729)) (node (node (lf 1286173) (lf 119858310889516) (lf 1286173) (lf 1286173)) (node (lf 15839346884) (lf 1098986074036666436) (lf 15839346884) (lf 15839346884)) (lf 16846332147) (lf 3178869)) (node (node (lf 30239724216359) (lf 14228570166) (lf 30239724216359) (lf 30239724216359)) (node (lf 103366625961301253300994070) (lf 1044909887320621064) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 68727329366109) (lf 13825761358)))) (node (node (node (node (lf 1335431) (lf 116557896417296) (lf 1335431) (lf 1335431)) (node (lf 57727112241161) (lf 981901279884951616) (lf 57727112241161) (lf 57727112241161)) (node (lf 51133398278171) (lf 753676) (lf 51133398278171) (lf 51133398278171)) (lf 2105583)) (node (node (lf 15944059559947) (lf 138546787024920) (lf 15944059559947) (lf 15944059559947)) (node (lf 1387172460461588500) (lf 122608834625548) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 7852564549) (lf 1099008059235991588) (lf 7852564549) (lf 7852564549)) (lf 3391773)) (node (node (lf 117108525670547) (lf 8043555127638289121320) (lf 117108525670547) (lf 117108525670547)) (node (lf 2105537) (lf 1062972119015325738) (lf 2105537) (lf 2105537)) (node (lf 16175177957) (lf 129756868477016) (lf 16175177957) (lf 16175177957)) (lf 3342667)) (node (node (lf 1564833) (lf 1135002771930906670) (lf 1564833) (lf 1564833)) (node (lf 1513271053890756686) (lf 129757338239056) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 1135041812513980628) (lf 837759150552727568))) (node (node (node (lf 4630683653) (lf 7084324422609508073488) (lf 4630683653) (lf 4630683653)) (node (lf 6862972516324592599178) (lf 131955757547606) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 53332555816989) (lf 108861583835156) (lf 53332555816989) (lf 53332555816989)) (lf 8657969249)) (node (node (lf 9731956871) (lf 1135024762163740696) (lf 9731956871) (lf 9731956871)) (node (lf 1499305) (lf 1004413777510744084) (lf 1499305) (lf 1499305)) (node (lf 6912794663) (lf 108863060230186) (lf 6912794663) (lf 6912794663)) (lf 3211559)) (node (node (lf 12282159239) (lf 105564391079976) (lf 12282159239) (lf 12282159239)) (node (lf 14295801989) (lf 14967046232) (lf 14295801989) (lf 14295801989)) (node (lf 16175194287) (lf 9003056050843736145988) (lf 16175194287) (lf 16175194287)) (lf 3490139)) (node (node (lf 2214797329) (lf 1135007169977434164) (lf 2214797329) (lf 2214797329)) (node (lf 133605092909203) (lf 891787497707765768) (lf 133605092909203) (lf 133605092909203)) (lf 17248985321) (lf 927831143905607708))) (node (node (node (lf 13355835527) (lf 113259361976336) (lf 13355835527) (lf 13355835527)) (node (lf 11142328850567594819598) (lf 1080983771564343386) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 106390194929471084095537184) (lf 891803990382395428) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3219847)) (node (node (lf 87970662170760) (lf 837755296490618908) (lf 87970662170760) (lf 87970662170760)) (node (lf 9224227823600260169882) (lf 122609103093796) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16175145191) (lf 127555295051826) (lf 16175145191) (lf 16175145191)) (lf 3424567)) (node (node (lf 3959644171) (lf 819749693805723692) (lf 3959644171) (lf 3959644171)) (node (lf 12175328513094792527882) (lf 1062972119552196658) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 132507124990184) (lf 3195245)) (node (node (lf 417827) (lf 16912449588) (lf 417827) (lf 417827)) (node (lf 1098997070630109380) (lf 107761266884616) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 16980599019) (lf 426019))) (node (node (node (lf 756683911430455428) (lf 1008892084880637976) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 92487031301390908245950482) (lf 882810539452432392) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1876131) (lf 16375513124) (lf 1876131) (lf 1876131)) (lf 3293453)) (node (node (lf 14161207443) (lf 131951865233436) (lf 14161207443) (lf 14161207443)) (node (lf 138551351410844) (lf 122606687322150) (lf 138551351410844) (lf 138551351410844)) (node (lf 16846250187) (lf 134153707094086) (lf 16846250187) (lf 16846250187)) (lf 3178821)) (node (node (lf 10477894764999764770828) (lf 954876382243569708) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 44535523139599) (lf 1004418178912763974) (lf 44535523139599) (lf 44535523139599)) (lf 16577880243) (lf 3342709)) (node (node (lf 88859811120682653817520134) (lf 1008922876978135094) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 9076798002144061571270) (lf 891794094777597964) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 14020102025498824900700) (lf 14631067738))))) (node (node (node (node (node (lf 90119) (lf 1008919577168183374) (lf 90119) (lf 90119)) (node (lf 127004935774343) (lf 954876383183093818) (lf 127004935774343) (lf 127004935774343)) (node (lf 1777753) (lf 108856349065228) (lf 1777753) (lf 1777753)) (lf 17249050869)) (node (node (lf 92368641532036) (lf 116559507161112) (lf 92368641532036) (lf 92368641532036)) (node (lf 837769598262853778) (lf 122604674056200) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1990891) (lf 1062957271447273508) (lf 1990891) (lf 1990891)) (lf 3522833)) (node (node (lf 1220629) (lf 981901277469032476) (lf 1220629) (lf 1220629)) (node (lf 1581247) (lf 14966669354) (lf 1581247) (lf 1581247)) (node (lf 68727060930661) (lf 14093533264) (lf 68727060930661) (lf 68727060930661)) (lf 3342661)) (node (node (lf 10805813397) (lf 1008922876307046444) (lf 10805813397) (lf 10805813397)) (node (lf 131405532717255) (lf 111063492853834) (lf 131405532717255) (lf 131405532717255)) (lf 2007157) (lf 3391869))) (node (node (node (lf 1597587) (lf 954848892573417488) (lf 1597587) (lf 1597587)) (node (lf 15637749897) (lf 119860592590926) (lf 15637749897) (lf 15637749897)) (node (lf 104575551798932480008470554) (lf 129749620490252) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 2056415)) (node (node (lf 9887652997286160605194) (lf 1736728) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11437512784544503480342) (lf 129757338238988) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15638241477) (lf 11140726822) (lf 15638241477) (lf 15638241477)) (lf 3440927)) (node (node (lf 954848892909928580) (lf 819747494782468136) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1614019) (lf 14966882372) (lf 1614019) (lf 1614019)) (node (lf 16980484325) (lf 129757942218856) (lf 16980484325) (lf 16980484325)) (lf 3211601)) (node (node (lf 1826971) (lf 954868685796278318) (lf 1826971) (lf 1826971)) (node (lf 12470512453668972421186) (lf 1099000918718709842) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 2023639) (lf 963859940119330832))) (node (node (node (lf 107762072748165) (lf 8264916043329066860560) (lf 107762072748165) (lf 107762072748165)) (node (lf 1417261) (lf 131956428636256) (lf 1417261) (lf 1417261)) (node (lf 778331) (lf 9932865556) (lf 778331) (lf 778331)) (lf 17249050849)) (node (node (lf 11745222791) (lf 6420223628153316507676) (lf 11745222791) (lf 11745222791)) (node (lf 67623924949035) (lf 122605479362580) (lf 67623924949035) (lf 67623924949035)) (node (lf 16040911047) (lf 127554758180906) (lf 16040911047) (lf 16040911047)) (lf 3260715)) (node (node (lf 48929945329673) (lf 123156577386536) (lf 48929945329673) (lf 48929945329673)) (node (lf 12027736550504384708614) (lf 15839256684) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16040714415) (lf 3473761)) (node (node (lf 6510092321) (lf 1135009369000722484) (lf 6510092321) (lf 6510092321)) (node (lf 8929206034056095482002) (lf 7305577260705321746440) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 2105577) (lf 819747502097350696))) (node (node (node (lf 13745036271623) (lf 131951059927056) (lf 13745036271623) (lf 13745036271623)) (node (lf 855780147877691534) (lf 9298167937122211463254) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 140752589668512) (lf 972870983906312228) (lf 140752589668512) (lf 140752589668512)) (lf 3318163)) (node (node (lf 10738606216) (lf 1008892084880834588) (lf 10738606216) (lf 10738606216)) (node (lf 16980074669) (lf 129757338239012) (lf 16980074669) (lf 16980074669)) (node (lf 1080992019110461608) (lf 13153992772) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3440955)) (node (node (lf 14698127515) (lf 100067101294636) (lf 14698127515) (lf 14698127515)) (node (lf 15772377291) (lf 1004413780731969604) (lf 15772377291) (lf 15772377291)) (lf 7852679251) (lf 3285391)) (node (node (lf 55528894308389) (lf 981902372551442484) (lf 55528894308389) (lf 55528894308389)) (node (lf 1098997070629994644) (lf 9127559176) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 16846250203) (lf 1008906383028650038)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135024762163740739) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707362447522) (lf 14228652096) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 123709622509781) (lf 11408850956) (lf 123709622509781) (lf 123709622509781)) (lf 1056891)) (node (node (lf 5033517067) (lf 95661001654296) (lf 5033517067) (lf 5033517067)) (node (lf 8929061901273685835922) (lf 122606686879756) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7315726437) (lf 118753162035236) (lf 7315726437) (lf 7315726437)) (lf 3277077)) (node (node (lf 29139004497941) (lf 6420241649148895789096) (lf 29139004497941) (lf 29139004497941)) (node (lf 1581121) (lf 891817740988891178) (lf 1581121) (lf 1581121)) (node (lf 13429788191944845590572) (lf 15838576720) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3293511)) (node (node (lf 221207) (lf 8855446056262632734764) (lf 221207) (lf 221207)) (node (lf 1071978770998050958) (lf 122609103241290) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 13724936101522781798452) (lf 3473791))) (node (node (node (lf 1409359877) (lf 92368640737296) (lf 1409359877) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 14363033686) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410684874907) (lf 81369229459476) (lf 120410684874907) (lf 120410684874907)) (lf 2023615)) (node (node (lf 1140973575) (lf 16107044888) (lf 1140973575) (lf 1140973575)) (node (lf 12282290327) (lf 9932627988) (lf 12282290327) (lf 12282290327)) (node (lf 1099008067021611204) (lf 127554489745446) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3178789)) (node (node (lf 1677910023) (lf 981877083783725096) (lf 1677910023) (lf 1677910023)) (node (lf 1613893) (lf 14966931530) (lf 1613893) (lf 1613893)) (node (lf 1957999) (lf 972875381953134642) (lf 1957999) (lf 1957999)) (lf 3277139)) (node (node (lf 1826959) (lf 119858445107246) (lf 1826959) (lf 1826959)) (node (lf 133605092925651) (lf 1099005865245966440) (lf 133605092925651) (lf 133605092925651)) (lf 16577781975) (lf 1134996725959720976))) (node (node (node (lf 4764803079) (lf 116557896646672) (lf 4764803079) (lf 4764803079)) (node (lf 59926403915789) (lf 981901280824475726) (lf 59926403915789) (lf 59926403915789)) (node (lf 1827035) (lf 801722102901522452) (lf 1827035) (lf 1827035)) (lf 2105537)) (node (node (lf 1187857) (lf 954855490448588828) (lf 1187857) (lf 1187857)) (node (lf 12550824091) (lf 122606955348004) (lf 12550824091) (lf 12550824091)) (node (lf 15503777959) (lf 1062942977796210730) (lf 15503777959) (lf 15503777959)) (lf 3359023)) (node (node (lf 10330573015638421454856) (lf 8855364989270316662824) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1035945575865442498) (lf 882810542271004722) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 13577380161132323242088) (lf 3162467)) (node (node (lf 12953329809) (lf 1080969471201902644) (lf 12953329809) (lf 12953329809)) (node (lf 134704470319301) (lf 74772159692808) (lf 134704470319301) (lf 134704470319301)) (lf 2056315) (lf 94568939159596))) (node (node (node (lf 79790579942186610048679940) (lf 1008922874427998224) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8781505959233624260750) (lf 1004384089891045384) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 876647) (lf 13556596772) (lf 876647) (lf 876647)) (lf 3211529)) (node (node (lf 5570256915) (lf 954868684588318748) (lf 5570256915) (lf 5570256915)) (node (lf 16980123805) (lf 14966636582) (lf 16980123805) (lf 16980123805)) (node (lf 7181262891) (lf 129755526299716) (lf 7181262891) (lf 7181262891)) (lf 3375425)) (node (node (lf 14698111115) (lf 113261241024556) (lf 14698111115) (lf 14698111115)) (node (lf 1654980) (lf 107764958068804) (lf 1654980) (lf 1654980)) (lf 7718199347) (lf 3506545)) (node (node (lf 88255274414891845003001860) (lf 1135030259721961524) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 48934106587159) (lf 7231925392399170682888) (lf 48934106587159) (lf 48934106587159)) (lf 2072701) (lf 1080966176089964602)))) (node (node (node (node (lf 1335429) (lf 702640708586242064) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 131954281152576) (lf 1384489) (lf 1384489)) (node (lf 123159866687700) (lf 13153894412) (lf 123159866687700) (lf 123159866687700)) (lf 115457138689183988937637950)) (node (node (lf 13624369291) (lf 102258474123288) (lf 13624369291) (lf 13624369291)) (node (lf 64324987297813) (lf 1826828) (lf 64324987297813) (lf 64324987297813)) (node (lf 7852630117) (lf 134148203872292) (lf 7852630117) (lf 7852630117)) (lf 3408153)) (node (node (lf 10182836929063844724740) (lf 94569274638376) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1441222253865320480) (lf 1004418177033715754) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16980484331) (lf 129756465823826) (lf 16980484331) (lf 16980484331)) (lf 3244363)) (node (node (lf 1319067) (lf 963865983540690990) (lf 1319067) (lf 1319067)) (node (lf 53331750412305) (lf 122609640030288) (lf 53331750412305) (lf 53331750412305)) (lf 16980549861) (lf 774708755769425936))) (node (node (node (lf 2483134469) (lf 8855193839290336739344) (lf 2483134469) (lf 2483134469)) (node (lf 129204361732267) (lf 16913170556) (lf 129204361732267) (lf 129204361732267)) (node (lf 1126021967331803290) (lf 93468420816916) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 8658067569)) (node (node (lf 5301723143) (lf 123159530176536) (lf 5301723143) (lf 5301723143)) (node (lf 9076653868811560468630) (lf 882810540257738772) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7047274567) (lf 1044926379995037734) (lf 7047274567) (lf 7047274567)) (lf 3309861)) (node (node (lf 5838921751) (lf 100066832859176) (lf 5838921751) (lf 5838921751)) (node (lf 1459221259480481796) (lf 14094426194) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175194347) (lf 107758314192964) (lf 16175194347) (lf 16175194347)) (lf 3277145)) (node (node (lf 2214830097) (lf 12214255668) (lf 2214830097) (lf 2214830097)) (node (lf 133604958691475) (lf 765686706262343688) (lf 133604958691475) (lf 133604958691475)) (lf 2023669) (lf 123156241842200))) (node (node (node (lf 11208302727) (lf 954865385248079888) (lf 11208302727) (lf 11208302727)) (node (lf 1433647) (lf 1008923978503028822) (lf 1433647) (lf 1433647)) (node (lf 53332555800657) (lf 1098959680724140052) (lf 53332555800657) (lf 53332555800657)) (lf 3162371)) (node (node (lf 10035389081661512728588) (lf 7084333436405832597532) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 16845856923) (lf 107764957872164) (lf 16845856923) (lf 16845856923)) (node (lf 1621353597059760168) (lf 115460666966066) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3162419)) (node (node (lf 3959660571) (lf 8855446054063609479208) (lf 3959660571) (lf 3959660571)) (node (lf 8486466157489704943750) (lf 1004418177570586674) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 141303419347177) (lf 3211625)) (node (node (lf 303139) (lf 14630469684) (lf 303139) (lf 303139)) (node (lf 119311307415701) (lf 93467615510536) (lf 119311307415701) (lf 119311307415701)) (lf 8255332411) (lf 864786790262095907))) (node (node (node (lf 9740061028098951421956) (lf 10469212184) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 32439284424723) (lf 12818907144) (lf 32439284424723) (lf 32439284424723)) (node (lf 1892581) (lf 753700) (lf 1892581) (lf 1892581)) (lf 3195149)) (node (node (lf 12013707411) (lf 117658213859356) (lf 12013707411) (lf 12013707411)) (node (lf 138551351525532) (lf 122606687223846) (lf 138551351525532) (lf 138551351525532)) (node (lf 15906726059) (lf 118760544075846) (lf 15906726059) (lf 15906726059)) (lf 3506497)) (node (node (lf 51129237069837) (lf 123156845821996) (lf 51129237069837) (lf 51129237069837)) (node (lf 1933508) (lf 1099000917779185732) (lf 1933508) (lf 1933508)) (lf 16443662547) (lf 3228021)) (node (node (lf 30239321546759) (lf 117659958689846) (lf 30239321546759) (lf 30239321546759)) (node (lf 103367511432038939215052822) (lf 81366276538380) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 14020102025499227619420) (lf 1736739)))) (node (node (node (node (lf 1597575) (lf 1008885487810838544) (lf 1597575) (lf 1597575)) (node (lf 57727112224777) (lf 1008922877649223744) (lf 57727112224777) (lf 57727112224777)) (node (lf 67626206978123) (lf 15570108428) (lf 67626206978123) (lf 67626206978123)) (lf 2105567)) (node (node (lf 15944059559941) (lf 12214255640) (lf 15944059559941) (lf 15944059559941)) (node (lf 1499191) (lf 122609103093772) (lf 1499191) (lf 1499191)) (node (lf 7852564517) (lf 93469628776486) (lf 7852564517) (lf 7852564517)) (lf 3490077)) (node (node (lf 117108525670533) (lf 8264916056523206393896) (lf 117108525670533) (lf 117108525670533)) (node (lf 565315) (lf 1099000916034355242) (lf 565315) (lf 565315)) (node (lf 132507057823917) (lf 134154915053656) (lf 132507057823917) (lf 132507057823917)) (lf 3359055)) (node (node (lf 1826977) (lf 7084369475098456277038) (lf 1826977) (lf 1826977)) (node (lf 1513262256791076880) (lf 134155384815696) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 7986896983) (lf 864780748316999696))) (node (node (node (lf 4630814725) (lf 94567664025616) (lf 4630814725) (lf 4630814725)) (node (lf 8633913991695816810658) (lf 138552827412566) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 68725718605853) (lf 111060607123476) (lf 68725718605853) (lf 68725718605853)) (lf 8657969217)) (node (node (lf 11745239183) (lf 1008926169741606936) (lf 11745239183) (lf 11745239183)) (node (lf 1581225) (lf 105013293219860) (lf 1581225) (lf 1581225)) (node (lf 16040927463) (lf 111062083518506) (lf 16040927463) (lf 16040927463)) (lf 3227943)) (node (node (lf 14429642887) (lf 113260972589096) (lf 14429642887) (lf 14429642887)) (node (lf 1026937276495052932) (lf 1564764) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040943823) (lf 9003074065242245660740) (lf 16040943823) (lf 16040943823)) (lf 3318163)) (node (node (lf 4362346521) (lf 12482723892) (lf 4362346521) (lf 4362346521)) (node (lf 8929206034056162730178) (lf 1062924286097981448) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 2105589) (lf 774711505823563816))) (node (node (node (lf 11208417415) (lf 14228258832) (lf 11208417415) (lf 11208417415)) (node (lf 96218744414351) (lf 1135026967092887642) (lf 96218744414351) (lf 96218744414351)) (node (lf 106390194929471084095471648) (lf 91264834125860) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3227907)) (node (node (lf 87970662170760) (lf 10469408796) (lf 87970662170760) (lf 87970662170760)) (node (lf 12953542829) (lf 14965932068) (lf 12953542829) (lf 12953542829)) (node (lf 15638257833) (lf 129754318340146) (lf 15638257833) (lf 15638257833)) (lf 3506487)) (node (node (lf 6107389979) (lf 11543150636) (lf 6107389979) (lf 6107389979)) (node (lf 12175328519691862294538) (lf 1099000916571226162) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 140753663541484) (lf 3244397)) (node (node (lf 1368227) (lf 1135020364117164084) (lf 1368227) (lf 1368227)) (node (lf 972894631594852500) (lf 108860778528776) (lf 972894631594852500) (lf 972894631594852500)) (lf 16980599003) (lf 1335348))) (node (node (node (lf 79174032212100) (lf 1134992876326060056) (lf 79174032212100) (lf 79174032212100)) (node (lf 92487031319405306755432466) (lf 1004410478170505224) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1925351) (lf 97861903990820) (lf 1925351) (lf 1925351)) (lf 3326221)) (node (node (lf 12013756563) (lf 138548935098396) (lf 12013756563) (lf 12013756563)) (node (lf 532543) (lf 1044957720237375526) (lf 532543) (lf 532543)) (node (lf 16846250155) (lf 13556645962) (lf 16846250155) (lf 16846250155)) (lf 3195205)) (node (node (lf 10478164982626875818004) (lf 8265069181109560524844) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 44535523106831) (lf 122608834805830) (lf 44535523106831) (lf 44535523106831)) (lf 16846315731) (lf 3252619)) (node (node (lf 100617059377319) (lf 954868686601584698) (lf 100617059377319) (lf 100617059377319)) (node (lf 8191327264458147414166) (lf 81369229328396) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 139105067245805) (lf 15033720928))))))
set_option maxRecDepth 524288 in
private def p26585 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd7e191835e87570c941d5445d888a117222dc44508b538b60e38e2c867f0c9c19f4e1b865a386a6edc4cf1bb537b60e28dec8633190418c4def839e37ba6efc5831bbd361618f8d849b27126c6c94e4d839a14426dec3011b7936b61908dac9b83113c6e04123861a048a725c4a71ad509a6186826884df0c34137439388a60e4a11ec1e1047909060f08240847f078411f4431889e10c21b5c32b06d535560f18d54871b114c1c6438b88a60e2a1c8c45307210ade18582b685bb0c2416e421383be084a107c1df041d08560ef8214848707841214d4f8122353a143c1e3050d0a2e0f1828a878f0cb41e343c1865a0f02106c1df04190d561948354880b1144202440388a2100a200c45108010a3e0f1828e8513078c144428d83c60a32122c1e104890d5e194835686a70ca41a9434f86520d3a1a8c32906a10f1619683c487fb11441fe43ff88a20ffa21cc44f087110d622784348867113c2194437889e10da232c44d08c9118e226846288cf11342334e31865238c21dfc32d077d38260f08e089afb11446be4db583c636d2286c1df0a19392629e85609bd303ac13e8de90231391e0a58e458e8a1a663c086989c8731f42fa8c769c8303e40934e3f80da2faa71ec267018e02fc03e46a58d4a065271dc04502411b763c086dc9c73163419b8e378e0a1dea71ac6910ef538ce31a8265036138c603184cf06ad38be06380c300510cde18f83369c5b1114320845c87870cb41e14e2b861a02fc0914e298372389e0ab817e8d4306ec3a6817f0df61a8270ec1c71c3911862228460867f010c19f4e258a7214dc2464e2380ae010403e4e218c36188c3064e1f863e00f408b8df7066d0f0e2c1810307853876222864108ba36fc18b46cb8dda1b2a70dc0f90789386670b805704250efe2278451077d385e26684c90c6909f60ee827c9b7319146dc4e15865a0f0a709c4b7009e135c03a8e118eb219c639f86709c1f01040414e0d8652130c1a94dc383be1314107471381620c0c299863d0736370c2a986cf8e261b3a705c0b104b9382628080990485381e0e480e284db0c341364e058926135a701c2691c0315142a0848c88170fac2054333863e0cca6ffc1db011608c26fec493066d367627681db0116367411886c50ce937ee31b85f69bf30c242ba857905b935b619184ef1ada076c04782308673126419c47058e7e1c12348c73f0d2137de38386938dda1a4a6fac47f090217b26acc4cf1ab137ce32a84669be314cc18280b104b537be05f80e2862b18ec18a4ded888a18f41cd845e9b3b022c6ce4deb8d8a1aba6f4c0e70d11379e2ed86430c693796194845308a20d5a234c65508d1378e2dc85c70c691b5e047822e81cf1e0c36b40e181ce066c0704469889a074c2344c898182037a643cc87093e126c69f4c87990e125c6444de198d608646514ddf82060f1a152c3030549377633786fe86330bfc18c433580660cd26edc2a91ab137663778dd78f1a1b3a6eac19d035a037a6e9cc2b043230d26e8c7431b9f1e2434e471f8e261c7a2edc5dd0bb612326e6cc71194e08645f04dcb89f21522108c1df042135660ef8d589b93064406b4dc7839e039a6e2c5330aa5370e29981f504b90e3e22980cb071d37062f183b3086936fe37b87498e961d2218cc1c7063136f62ec815f059136ee18485e91b7314dc31a4db7889e0c242f586349b6b160c081828a9b6702fc0e780dc9b2f11d46cb850e9b630a5407581189b5f12540f74dad897a01441a34dab9a9601cc6d4c6b10cdf1e143374da78a7a157a6d2c6450c19368e3af86b28e67177c30646958e661e3434a4da1843e352a6cfc5f50a1d367601680d30149366e32c86fc9b3311d46cbc75b0f061d3a6cac5f50b1d364e0eb8037049e07c26c8c54d1b1f13ac2854d8d85a606c26c5c3350a1e3626380875f8efe1d7a331c6630ef2163a6c3c019002601fa0f6c03903b6092425081ec9b0b127401e83389b07155c2aa86349b0303b408c4d7f893e0a5c0f84d7d8b6605042004d7b823235e635a868f8ece1a3a2dec1950e761e2435245b58b6a16f431a41298a76157a091c53d04d9021e09480150245021604380110109144622684688a1b131411182af00be084a236c51108da14322b1cd75024115762ae861d0ac535de23784d49aeb03d407981b0871f151c1c7426b861a09aa6b9c4530a8e0e4a241c1e309051b0e229838e8cd719ac361470f8e7e1c3a389c78d0ed11c263c187128cb319643844d718e121e0c3aa46c58f061b126b7c70b0e291cbe331872e8eaf12dc1a2465d8cba1d5a396c4d708e2162a385c65d0e151c5e38b877f0e5935b61ae86670d911c6e38987830eb51af63c286bc84cf0c3413346678cce1c6a6b5c3d71ad11aee3c186ba9ad30c9c19f4d678972135a6b2c0f9079a049a6b1c7470d071db43414d61827604fc0144139827a04e40144d5f8bbe059c21a4d5d816203626adc55f094615826acc0630425355e2278361071d0c5e17f83169aab03dc1454d5380f201ec0144cc9981e093c6644d51980631ec1268c609a9f077c12f823c9a9b093c611448381ee15e4145401f83be007c24182149a97075c0f64d4983be120414082149a8f03dc01484890519351602d805f03612ece6a28bb3005a00c45fb4bb39a8a2f0401b8bb29a8b00bc01a803b1769) (q (ReplayFast.packedGroup 6 0x10aa79cc1c31be218fc6eb86ef062d35fe2ec8d7e8ed31d3c3b44dc9836e1a1434f8dc89e6f358c06b4f35826e16840ca86df05491aa635480d69e670eb420046a38d461a640a44f239e4605ac1434f31809a07f2789c5471e253cbe13381a9056d3c8e6da8f2305113cb627f82429e57063c1654f29821e06d40bf4f278ba617e2727ce4f02fd3c961498bec9e47160421a4f21808201fa0b0c161023a062278fc2731b793c7613982c89e3703dc1434f198282100a2fbce330bed3a5631c8e949e2f38bc1364f0f9e1e0eb431184349e2b0cb419584329e27032c1364d7f845a37c46bf82ca9e2316841524f0f875a10cc20083691ac13c361c78e091cad05be0b784369e17010403f8f0980360482783c3611e0d1a5e34b817c8d031a040a44f078c32187421b8f0583461b0a727c69f0dd135fe37286d08c2b14241cd86391bda393c3a386151afd36e602684b91b711a76220869c9e0708d41354f01834610da23ac65d08e93bfe267806306a93bf60ad82c89caf032c72b4efb8cfe1c1a364c231009a19943644ea982163aa277cc4d70cba1bfa77bc0411be600a277ac6990de60c5a779c5010d853bc61ed8d689cd3071c7344e9b81ee04925fac241047a140474d4bd58bba090a5e7cbf5179e086c5ea4eef8caa074c2334eed9cea0c62775c06d01b13ba618b81811dcf1a7c37b4ee59d620cda771c6471d213b0e29d8ec29dc305840b18d529d9b055c7664edf82c2058c01442b385660a2a354c6830d511da63b485508ecb19fc3b24edd8b5618d229ac53507013b6e2be86349db314d412d4ed789ae3b5632e86b09da71bdc3a484609da3016403f4db1816214cc6d84ecf888218e422f4dc58e8e1dac34187411bae02c42998dc50ee6087406c4ecd8baa0b2a765c4f7047d3b262568d689d8f19447484ec58c763b02761c6530ac13b0618b85f91d7f1d9c3784ebd845a0b2a33bc0a909ae197433b4e5f9cbe1542722c4611c8a053a75dc11f0311393e31e8e4f1bd93ae61ac83809d6f191c7304eb584ce09b42a082428d031a643404eb3894200fc19881ef1d631ae43834eaf80f60382756c3171cba053a736c4411cd93aae2f584389d5305540bf4e6d83760e6c0508ded1cda1d1c0c8868301ad0fde09b83f69d4f14942ae4ea5873639a2751c6511cc1399e2988e669d430c5c73a80d69d3f17940b4828505b93a762998e791cc6154274dc171086d304e609824f19a110ae0af842a9d3302fc7034e9780ae084274ace4f08bd37266e481809d2713141084e91839a119a747c167086d3a360d180de9d17056421f85d308553a2630583e69d0f126c1278d931b46143a736c1bb1cd93a161b2809a9d070d841c74e818182038a73fc3611cfb05c42f584369cf718ac2014e79837239de31f83169ceb1a1437b4e73817e09aa738c641062d39be0bd8c489cdb37b46e881809cd702fc72c4e698c820c5c6df845e9ccf02cc1c04e658ed6154a731c6f90ee139860e884668d2f373c34b4e5f9cb6118272ec69b0ded396e3a4876e9cb314f41354e578a8e09aa72ac53504b9394e39787029ca3174c2144e4f8bf238ce3b387429c3337b4705cd6301b1380e10e8c789bfb01b405080da9be7014c02a81b09b7319943554751832a1d426d8c0d70aa21a1e34387709b5f006403e4d9f893a38e26cec0b301b13656635849d18f9362e31c844108b935fe3b585509adb14f413446eb8dd61d326aec1030b060a326a3c5f7092e17e23c8c30d1c651e3e18f8d8a8e5b1244396478d861a380a3c5c1df1c311e2624b8d948f0f125c6cf478583c6351a3c1c24d1b391e060198dfc8eff17746dc4779811e35b23b9c3051c151db62268df2862b0bfc18a4339863e0ce219ac31f06691b5e27786d68eaf0c843ab474b807635fa39fc1d71b5d1cf601e8db083d3075c0f4425b860a096a118c1db046108be0ed822e8df7070c6ae445f888a117a1a3c321068d0a9e18182a683fb07640fe41fb83b207ea12ec30504b90966182825886bb0c8c1ae41ef83ae07ba0f5c1d703d507c60eb81f084ff077413f431385fe0c4a188c2ff06210cc618f833087530c941d4434586420d121d3c325074d109e22384268857111c215438188960e02212c44708491a9e37d86a68df31bec37c46eb8df61baa370c6fb0dc11a1e37d8686832b1d2c0ca469f8e961a7a391c74b0e451bb63a5873c8d0b1d2c342469b8e961a6a007c6ed001d1ae637686b88cff1bb433f46738dda19ca332c73f0cc919f639f867c8e631cfc398476b8eda1daa390c76d0e411b663c086d88ecf1e243c3473b8f121cea372c7890dc91b363c486cc8e9f1e343a746698f1a19a239cc78d0e711b8e3c686e28db71e3436d47538ece1de239bc7670e6d1ca63bf87288cf31dfc33c47358f0a1cd2393c7850e4d1ab63c186ac8caf1e0c32b472b8f061caa30bc78f0c2d1d463c886168e9f1e2c30b45718ee615c223ac75108e91ab63a784748d571d4c23a41958d560652354c6a903291a9e35681948d471a9c0ca46698d460652007c669001d1996332800e8cc31984007465f8cbe003a32dc65b001d195e32b800e8d3b06ec222845f0e861e2434e815702fe1e1c2ea85f70e821e34371829505930c0416442cb86020b2a214c44708510fd622483f487ef11241fb438588960e121c1c44b0705) (ReplayFast.packedGroup 6 0x40661e7833e9d1b065c74650178c9a398280ac4910b19404e1618242a02313147cb500f849e1d2a5ecc24917b1401e23983aa8d1f13dc803467b8d1e19ea806cd7b1b2540262fa858a9fa30b3415482869b3336647e85007859a090a800c481042529d62478a751ff33b546a54feb811a02927f2c5a7082d3f66166828c9fab0234275835c9f3713b41268dfe9f2f0aa41094f5f89723cc235ec6bd0cb53ba6154828a9dcb1a4c08b4e53807e07c25ddc03700622eea5d7ce53066d2e5601f8f5e970f19a43774b7b83723ba25b7c0f10ade0eaa5b0c4a90b392cb60a3807496533b940f8450f89da143a58ace050eb21c141984b0f88360eaa335c66b0e0d2c2e32b868895db0c241858fb895af00841434abf8ace3e6a55bc30906163c6a54cc24f1a952a4627687869513023420d835e8a17368c285401f95da3f64544801f16512a268038ad115da085c10f8ad6803f401c00f8feb175e2b4424a8d4b0d6219745998a75896e29b62a684d4803f2d1c54a81ad14da0db47f58baf15a2401c24a8aed1fb20c2c186801f03be069453a8f8900ae010c10b8d4b0d5e1adc384867d1512026c0148b0501163edc5488b7b170e2afc27780f906be2e541ae4a9181162bb47ec8b29201a2cb2544caed04a63f5253acfeb175e2b44803849506120c3453b821f1fca352c35b867d1fde029453a80891ff129d67f58baf15a2401c24a8aed1fb22a445878a75162a013c10f80d31b5529b67f58baf15a2401c24a8aed1fb229b410f8d4b0d6e1ac4382865d20122d8453ec4b709ad29b65d78ad1200e1254576830906160c3454c8d4b1512085c106820f1f1229b400c847f14fa091419b8a750e0e1c04276808b0cfe1d7c7cb4a99975e2b4480384950d6e1c1419b86b70cfa2bb454c8a7d1616015c05280a9019e2dbc0bd8f21156d2b5e7c48a7695132b44803849520022bb46a581f1042e2b5c7c48a88a01b13bc1bd835c9fd73fac5684baf95a200dc54a4a6d975e29b2805cfbf1a9540265688031066d401e8008b42a00b039442e50039fda1d726b7cd6f06b94006576830b061a088c6e14feb95da091c7ea8b0504922a5270ac5771c292d962fa878e9617022c0468b0b1fd62d927fdc033066e37740394ff989ee09127fbc6ff0cba38127eac30906160c3411f8fd504793f6e3388b4e97071c0c2b48b758ea616325b4c03f1fee07ba5a7c04f00e92b5e7ec8309060e3fd45c18b6115ae2d3c7fc832103ae0a445ba8ffd156e12a43058baf20020bd453e83d3048e094c018804f16d22a647ed8b0a9d631d4c2c54b8395a20c24183803f1ff63ff45c1860b05ea091c758500186160c342ce8481042a3ffe008801b02492ebe1108f8897073ff401f8fd917062ebc25b8ef89ffb085c7c54ffb9fea0a4c5904ff995ae0a4c5a74ff78d6219747d34fe386120c2c186820d041e006c7f14ff586120c2c1868ff385120a1c2408ff1803608527f7c08b01493fb632e84d49fd70c241868fe98a0202641224fe780620a4c39f447588ea135a5cdc4ef06b92e561bd8b9b08362e5255fcb9b02f62afa7f2c0d316653f8e240828e9fc3124414a8f8e8e1b0ea4397870c9fbf125476b873e9fbb127c14981ee8e171c2c32d4d7981d60a446bc4fdb811603c46a586650d6d3f66185830d1faf133c03182149fab11fc00c82149fa702347e34fd18a9a142a7e7c3f91f9b01641aa4fcb811e13bc1af4fc9811202a27e3c6b70cfa02a27e2c6630d693f0e184830b1f83040c2c1828e9c9701147254fbf9f6602927dec309061a3b2a7ddc1171c6a16327dcc57905113ede04580a89f6b00840924fb38cf21aca778c0451de13ec67cd81ee9f5f1c1419b4d79822e35e439f4fad896e3eae02783469f5300ec08b8d7903dd3e9e25b8e049f4b0fe47d1c4c306a93e8607c81249f3f12b41ea833e9de312b47784f9d83e23e6e2c68f998ea61ad27cbc309060e143c05485ef02ea0bda7cac3db1f2701146b44f91895a0cfa7c7c5690b193e36253833e9c3715dc70d4f8b86160c1c1604f8986160c347c3c05704193e1629985508db704dc2d08273054a0c5436d86ee9f0718fc750c1c31d4121767c1885d14520e64432485d87360e5442e4f8390ce28ac1cb8a469f0300fc758c3311d62352a7bec48106a63df27bfc1e103be09a27bec3bd08093b6e2c08eda8bf317542fc4f03805238bc7814f7b84d609b411b820309193de60e886510a2114d605c85349eef186c315855a8bef10ec2e98639037617dc7674da980ea36a40f74f75809a00cc03a8f739bba0cca7b8c1710bd610d27b7c0bb017a00a2726c64d1c993db632384669ed739d418b4f6982ae17541644f678b620ada7b2c6390876117a7b1c5a1026e0a9a7b0c6dd0dcd3d7e25083369ebb10fc5314f5b872a23f27accc1f049e31e27abcc751a3a093c60d4e458382391243fc43b10fd35360e0814e820331f46a68d2a81fb040407e81b09eab010c0414f53875a0ff27a8c0130032020a7a7c1bf06293d36184816503610d9e0b38367086d3d2e19e8376856735241594f499d7605840144ef3848214fc7794f478a8e032c1c84e37893a0cdc71b858a9e8b09245684e85818a3a12788c1371e213d0e1b2836e9e83061c6ba4e71845a17640af8e711e7f0b2c79ec6e50de13be677c83369e7713dc120442b8bb2))) (q (q (ReplayFast.packedGroup 6 0x2bc481183bf1606159414a8e3894e7404c30f84510c5a134c203905f15e641946f28a73028e229c45483eb15f20f3c2e6505f89a6417c832c00f151d417e82f8afca0c3114422780ed01d62be480f8af0a0bf041c2268451033e069c227905f147228ec21e818911ed417e82e901309260cdc3838693089a114422783eb15f20cb46ef8af101d64184831905f1c3d418e204810f13b14186075811920bf0a44566505d807e2b326f2d013020e11440cf81a715fa379458184ad20322a3c0c48af902f60fac47b4deb83ae1d2c6f586d6a0b71144227841b1471415606980a2a02711442298b2b1c622bba13fc0e703ba1ab413f84e92025414622884531c622caa813c01b051536a625b84b11b512dfe0218b7e9fcf087c0f74f999f3207ba6f2c4071bc93f662cc82fc8d1719bc3454e238076045a6f2c5870c3e18b426985cc9b532cac2288453069d366610f8fe6973b086c10f8a7294f3087c53c4b91809a36a25b2c41b1bc92ae61e990209527015c7aa4a8b85520a22537c03f066d2636549903f153d262e77a814a874b2e4420d8ba4801f2b4c0078b451fb2409c1d28ac91316114422984b9096e29ba4c5d03f163a00dc4c58a8b1572087c6d086b70ce201cc0698b9c9317114c24a903f163a00dc226898b1a961adc358867d0cba3fbc26a80cf0a96388a4c5c21b171e2c021d2cab3204e13b4007903f1fb22c7401b8b45092a18c430f855b04aa0e9459c904520422c9c1e98b4116ca2d321d2c1d7092a0e9471a8b2a874b13b425b8b35064a1144227854d1b32262c1d2898ca04f003c583d03f160d2c76127824916393f66007903f1fb209245834fd9806e2d1424a90270e0e0cdc7ec5027889e003c22984f506d600840448013006e19fc054817502422aca7ecc00f06da2c9a711c85d1739381607b81209bff0dec82a475b8eb61c247ea4da1892a3682563c4951a952ae62288453009e0134537cb811c622c0238cc4f70485199e1928780801f2d140078667158e2af438c8acb158e2ae42488039066e1bf4384808d1bfe0d7c2398a6f089e0e8c1f28a3094df124401c83370e061d4c228844f15860cb46ef8a6f156937fe2488039066e1c0c3a98451089e106c561832d1bbe2ad42b48a6f8b1a0a4c55447198c3e18b42e6872f1586106c0d7819f089e2b046f28abb20961c645374de5889e114c1bd8a268e5f114422783c920a1199e007866706dd1c6606f80d310c5199e30f844d08a218b42e683d7082d1986249821f09ad003620d832315121c64333872f0d5600341d540f1864607b407886608843108420f8750971f01045bfc22120512dc6228844f204d2dbe02c8e0e96d701145adc4ab1ad1003e0078ab307b20dba4bac4f70a591b2e305859c8adf113451943d9895a3e4a1d3c6790145003e0078ab283db106c5b7400f968a0f6c1e983d912ea0e9c04581db03da2ea45d18b8f16e20c94277849300720cdc37e87070d8a1cac3658b1b16b603c42b783a9001e1ab41f58049096237945bf46cb858637fc1248ae483db2d141ed83d307b225d41d3808b03b61b2c5c58b8d16ce124c01c83370dfa1c1c39586b916d611cc7028add03da086c82e4e0587a62e2c19283d9171a114422980f10752003c1f5804906a22de25b5c72b0d8a0c9404581db16d62c6c5aa80f10ade0ea400786ad07d601242588de516f12dae1618dff04922b72365c4ef1c0a2dac20d8a890e3a1c64365872f16de2d4458d82c31bfe092456c4e0589de124c01c83370dfa1c245448b38963715e458bc0f705190e9e2288453161a2c4c58b8b191636124c01c841b066e1bf437f87090e561974544846f08e60e9c1f58b111c622b3c575821b1c0925d61ed837507a60f6c5a2897515b22b945708add092600e419b841b0dfa1cac5b78ad50af203dc7ec497587a60f6c5a2844f092a00dc82d82531682417c19b87070cfe1ae46a582170436087c59c8b2f1c4625d282fc44f16d62d9c20d89749c47023420d80a5150e2bf40678e22a0bb2bd45aa82a90905416e01b8247092a13dc254844f0c1614b42a58b2716722cbc5a0833708361bfc4eb865d03ca136a729c4a11ca541662bc8fd8a0af28ec1ca8a3ca0ab014425e8344a0a7159c45f8d809207113c229837b0836240a330c72f0cc141461e083bf002a11ec6b4504f879e408a826c4ad07aa3e4a825c45108a6406a824c6630e05411e1ca8a5ca08b0f44810504387920cfa548c24d15213b967728706a0831134227890d14be10f4531503f889e114c81ec0990a020daa81dc579051915662ac887ea07311342288416816f113422988b711660e5445c40b5816a02dc32b503780722eba81ac2cd05e921e6226844f10f13dd6228844f203d38d6228844f08a60d3c1a8847f00320daa461c04507ae0492460c2191ee922fe71a858e90f721ec46188bf08822302461c43d087e230a43cc8b5116e10f443c4ed981723b62819d01f07c940c66fb81128e6b1cd437f502f8c7e14c40e18399205b399418b4e5b8c7a0e6c6f68e5b0aa5197e33c865ea05718fc1894e659cca1bd2814c0570105409e07c83c6a04b0aa41604faf9f5e1d62810c451089e4082811c577077d408607c83c0a03f0cb46ef501d852e07ba80dc05906a13d6e4868ec18876241a479c63b0ba63b0243fcf5b11e521ee43d887f10f9) (ReplayFast.packedGroup 6 0x428e07f81b08d371a6c0a750a1803601fa842c0ff21091cee39d86f0a13f0744071507f806e41fc7f7509d806e000c83fcfb31a95062e2e5907e82a300ec6a5414d82a2062c0a6418f831e05fa84dce0906e924766de891ca1330a5c535509788823b3c6e881828d3b18e434e483786a6031c13341fb897a014483c81fa906320dc4189095872a20d2849c05f042542462048a46a11f357415b508d910a043c465508b82e20b726eec063042101de6ee8076a0ef017c83b5089809a3fea838c1a320e2099a843c17102ce0bea842c2cf0519420e1d683dca10319b4039507f8b8a12ba83ec05700aa0ada83dc2cd056d41e6360870f1b5941de15782128cf3071c33c4f638dba3d8a83ac02f179941ce0e88510a0e30b4c04a8eb49da70b4c1214e479c8e11820bec14b031e05f235fc1a901b919e63208ed3063102ae25c8ef8814f000c33c86be800702ac00180a6a0df01647064981872e2602836cddd066941ae05f826681e302340784b0b96160462834c0fb0515419e02c8352a0cb12e426a50638232418600580a8a0bf072406e427d81d609f2813c2a9204e3e5a806c261047d03c60ee80f09df3124c77c5009806e4032781cf7f1e053dee7008f7a9e6b112479a4dfd836e37f23c7c4990f1d2d960e18b6494eb00dc53a4f89892e4022536c48f14d93e062508f809af300ec6bc4b6989262da2159c05f05653a7631f8e9c8f173e243c5505d89320cc2628c4bf18a12a0e0e28a8294d712845354fe7892a3f9a54cc0371531403e0eb900ea0a700e419b4d91891e36427aec43d1eb93a960e28ea4845f09341174da1806236827afc21d1ebd40662569018977700fc5dd431583720c52767c1bb1d9d1db60e7876c8e97075c3a54e1b87a6386a6afc4151c992bfe2278d5e877f0efc57f5023832e068c071500783c607847cac2f51efb0bf40b282dc9eb7124c19a422f811613b41174f37896e0d1a78cc49d066d38e602081249c3f16cc78c4de5897e130431a4ddf9482218c1cb8a269bb3059c21a4d7b808601fa699c62b0c4a161471243b98bc60ee2698c1a1033206221dcc167077210d262cc01b02763df262bc4f906d5314627884a30919313e11380849753131c1a94ba380ba06c25c9cd0917ca034c60d4b65862237643b94b3d839202f40d84b2981d62a3a593cb2705220a5c6984b2798ae0a4c6274b1f963e34cc14b8c50963f0a4c1488c5894ef007c10c8a76961f3b6c1464afd88a603040d84af9837e052a57bc1b9038606fc40b4af58a7e1232575c36115cb3c1c2338197033610dc543c6250d852a0e058839b1e6e37b253dc0b3073214c41c14a6b807e2ca2534c61d0c4a1832481c6430b9922ae06088a9839e038a3d9c1bb02fd1e060dd81808e5f06bc0cf80e28daf00ec14b90528bef2e4c81f8b1e84fb15a413e4559889a113c52088f908822912213c297052a2b5205ad013033e069c26985c5016a413c2138aa51742003c083818909a6003c5d4817b09a62e6448185591719109e05a904f084e2e8c05a84ad1f2a404c1f58ab3016a109c1df8b7f08a22a1c0a388a8884f404c05a84d3084e0fac2268451033e069c2fb88f70312041c1ed800f14ae115c55045f787d61134228844f147210f451d4427816a413c1df819f034e134c551800f02f6041c0c48b7f1506051c43b434381da2c3a05ac0b5164e2acc2499013077e0c845c783430eb21c14537878114e10d0e7d38a7915a502d62138343164e124c2e280b516b203ac70f829115c502d61a183bf016a015c59385c52026124c01e83370dfe197437e86c5089e114c7ba857917422b8c07681d71c3e08841548f97041a0a2c144847f1f4e095c01082cd06d6079458c86d71719109e1a18b27092617dc70f80e901da109c59c45f786862c9c8098493007a0cdc38187370e0e1a4c2fb8b231eea102c59c45f781d60a4439781128b7b03ac1488e1e884f114422783f18aee0f1a1a1c3bf016a015c5939013092600f419b86ff0cba114422783430aee0f1c00a8083042e3e9a1a1c5c5167a171408383df089a11441f940b5964e1714249803d066e1c1c35c8693020e113422880b507e20d0c1ef83f3945e102451943f188a2113c1968ddf07e22a145ac8ae305223f9a1f8c44f0aee11441e380e9065a377c226814714f629c4148811920c627521a1c5c5167902d62e29013164e124c01e83370e0e19cc34986fd077e1134228844f08a622a445388ab114a22b43d9834315ca17dc05a80e901da03ac5ab835b8af23ba205ac3430642110c08980b50cae06ec0ac835b07e229ac5428ba100e20fcc1cb809d0d510fc622183f107d629a42de84268bef11344568453114a113c45588a708a200f419b87070ce61a4c2c38577078e2a1c0748071022616641cb85f711612b960838451089e10f41ef81130aee03a41e34a8f807635ec0f74a75849e29d2544cf5b12111cbe546817b15c90efe269906515fa1cbc579905d09260cdc383867f0dfa1cac38483bf15f24184547817b14e62bd481f8aeb1f6e09245664a738836401c544472f877e2be457e81072026067c0d384d315ee2d9457a8a8f031205ec2acc6310c3e1134229836d0ab223ea1dfca7315f61cbc579849320ba1cbc5798451089e0cb46ef8af1077e0f2c58182950ad238e21dfc72f15e61144227832d1bbe)) (q (ReplayFast.packedGroup 6 0x100a8bec4f506d545ee2658634a2f311e41b5517786e62d6c1b750ff9dfe09b42a390fe84df077c1375175802e00740405173873227421f8c3e707e20f7a8b8c1c3062d45be7d98fb6a1b7121486d47d38fa21f4c014516d890243e28b5c47708fe14b28b4c08100a601641c8516787323e0a02ec35500ba1b0a8b2c4f30a59423e31286190ab505060a08e1f1afa3774847516389c213742ed51619db214d439186d4a2bf02d45a2411b89ca04563258560800b046c0028114a2bb130c273515b89e6378a8acc1a10352026a737ce6f183d455e1309120a2ab307c1248cc6a20f00bc19b46d7893e1b5a159c0fb056539c60e38e70a197140c8834823837a208a806c5ab21953f9e27d900c98b316ac62c4f1580663c62787c0311fcd2a6624d8a989bbb133c6ee43678bce0d9a210c4470841354678a8f0e992715546494ccf948e290c21e88fc9993005400d8082992b35446098cc904923082632c4bf094e139a613cc65199e309c1248c94a2a722344c384091305454600b801d0105453e1ca8800a29b31d468d821b195523be50f88ef087a28728a5ce0906dd45260a791479cba0c428a2c4c7070e419a890c057227d42e60bd81190016028a731cc1f043630326f5c2491bd530a66388d0d0436329a605cc0b1851333e6328cce991307446444cd1817e0372264c4c9041d32de7318e76993342e44bc4c65996e30241268c6498cf24f47348946982735441258cc89793349c5f5821f18f52ede5e48bb69817304c633824d18152f26126824f179130a66688c2904923262731ce632241448e8918e76914b229445751239cc6448a5cdc08f1735326e24e8c9a98bb01340278c5ca287127c6955141892a350a89fc4c9042144f625c8e0384363f7a6cacd95093e12846784caf8ad2163a5e9ccaf17d22f4c5e54caf995e380c62d4caf843e08646574bd3843e086c5e9513b8ea644e62b3858ea26f28d45118395146544d65f28cab043231d265bc24b1981116e0dd845a992712fc62fc4a309cd2f6635f8e8d01ca2bf487c4bd197ca31d410f8d1a979f2f3c5e8821d043e317a5e8cc93043232da5dbcbb704962ed25dfcbbf17b22f42609c24b182544ce1c38dca80ef0cd401980768d7b03b435e5131807a367a88ac583222944be01d8bc4a25b126c0f751078932321a478cc71049e306243ec87d11e1399631f8e651cf123c688388f0a25718ac263832d21fd44a60df81b910ed1ece0ac843d0f65283650a8a0d142d449e60d8d1b18ea330c24a907ea24b33a47c08c74a24718fc2a84a0d872a283272fc63d1cbd448631f854ea23f398c73b507f849241fa43ed107037e06e443e511d82060f8a214c5d302b210fc21441698c4a05a485182dc9d9b03e42c246eb9d9e1bac766511b872e283288ccd870451445e292848883fb01440fe4183821e060a411c1bf036a208a727c1b5021e393a88ac103078905f60da810f02f9444e07c83dca1cb43944dd5111a19a0ada727c2731c9d229645288aca14718cc31880fb2145443e0e88e80a21b088415b4357898e0d5a641c2a9045130ce61982951905442e2bc828aa21303041c64c538526314a6d5c0311b550ec61d88400a20f071c0dd81c110e944164ee89d90876275a881c4fb0489440621e8a30a1ff131c1a750b3a1e208a24fbc133026227da194c32921651afe0cc86bea1db0954172824491e3228c0da88f0a1b315e4876448983c209520c1d0d91dce060a1dbc6250c5612242c283b7005143c631986250c62187487850a78c6618c41308263214d3636319863121ce42c46c650fd81fe43ee1678286a1f301741a950f789f6090287ac2731e2143ce04a81b0a1e3385c10a50978376425a877c02509160f12876d0bb07c5009e01380251d3e3892875c1c920460622874c1a305b943360cc90cca1cf13ec11f4eb58032031c75a50e5821e23a2871c3b31ee122961ca88a49e5f07840ef81e31e5d43864bb90df882a3de286ec4bf09cd436e00e8352a1b306e418b50d7838a0e5c23050d58902121c2a4414b821e06d418b86f30dee1a6434f814aa1a7066420050d1a1a6072429090d106ee408c1ed8188a1a714842ae83771f1a0382868c6250c3a431a0c7c639021e11040c750cf81c2038c8118161031201047b750cd8352038a862c6250c560a0486282b6a1970ebc20050c982ce3702863c5210c1943160d082dca187072474050c187660d84218445d89e214b20c7c1b508ba1d143a186991b9e052e0c7814a9c9f3da40ab8e4e95eb150c57a50bf837e42fa85ec411217942fe087898aa17b0ebc196c40107fa04fc1a94329865a0ca41fe50bb83c60cb42c1848c92e710244b950b992ee0e544b750b780c20ada85ac1e103be41aa469c8d3111942ce6b084028f0314742ae445b8f02116a858c09104811a9637286a4a15f1b74152465f8cbe02a2856c2cd047d3db6010801b019932060a082b69863074c7b649619216043c4f248d391a6043c4b046a18d42117a420c39b072a210241ac1c1037a20d258fcb1f1862320464d4b27964e325c617829518fd1e066e88780a15701641c64c81852a0a5c64050a98d2a053a337c4411c39196e337865a8d2f04c4087869698632c7c6184697836a1a5c0a550a7a0e206c2852c4b71fbd3bd66ba81428dbf06fc0878ef502991a6e36f81310d35) (ReplayFast.packedGroup 6 0x59417a45fd8c760c4a2fdc5fd0c1e17ea857c017003a01fa7d7c2bf0109366e1fc8efe8eaf10448bf44d5881242ba028c49300a23ebc26a83950eae366c19b5243949223ec21f8a40a48312e424a821b09ad48fe250849318f140c601e9030a47b278c1cd884ea47718ac30e85cca47316942685031a0620cda91bca31140228bc78889f4a46b066c919c1a30311462e73489c88103010c040502d864e17942f491a89f3b0a4c7ce4f278a760452719c1e303c217ac16e46db8f361e7c3cc87af0f3a1b6c3d34db18c7e40b257cc1bf23162be25dfc1c5073636c25b4cc7116d2339a5dbcbb7177d196e32d80749c5b0e6c2a846398c7238b47198f26a463043c3d94e478382391a86bc1c919a142be0998af89c1707147054dbf8c7245c46df90d68dcf42bc3734f3f8a623cfa39ac38b10b910362068735066548be12a82df048948b631f85529dcf3ca47738f4ea45708645ed4b7b81422dea661cc751986092460d513b834e18d25d7c03f09422ebc0f64761a2761d82914cd5f0b39367e1498d9ea44f12846a5506da0da01d2912c41b1f9507f625e81fc9827140c6094eeb837a3baa911c2b104253916099832b88123912193c32b064e0dba692ccdb1a4a0a4c63b4e958baa3a52910ccb9182a0924634521f84561baa90ec53b071535ce0658d729e7b3cf46de51eb88ee120426e91eaa437356478952199dfe3c4c80d52179e262ea413652158c6a10b4908521384a60bf2908d19d0789483e84382d71be948361ca893e8d4306ec21e86a09d2b11040dd8e94812f025c1b544cb8996169c7e6520b89fe0b54122520980b23d528fbc4f109e618d2854c4a91fb715dc2ce4e738a521464246498f87ce47dc1ef442f885e0dba4c0c4f109ee39ca4abc38f1fb521264248981131d253e4a7839712ad0fde2d0813321520fda903c13b24010ec62d383b0a40b164c2cb848c9fdb1ac42378fec8d2b0e6c34e43f5826610240a7869507e9419632e9064a40716a415b52018b4e10028ffc64b088d47ce27b91f2a3fb094c79d51fb807a0cda8fcc6450ac147de2bb8a86a3eb186c3158560a3e71c6411f809104d947b66da8cd4a37f14ec1ab51b1817e09b222fc1bb087a117a8b3c59b1ed543ce48b883f00da222a640c5b319013fde670829118993d867fb8f5a9e2309cc78f8f611e213f6e8f68e309f7713848c74dc38426370c02d826a9ceb3f6c35b40d59cea03520c0c157030108f611e80c523613ae637b8723073214c40598eb90dea1dac8c6850306e53b762288edc9e7f0e6489143b58ace03b47dd416b82d60ed42194f2b9aea049206dc041237d035606a818d01b537f618181310d4d1dc631d8159087e2dea372c0b322cd184e73c81571e7d0b2630982c8852b0a5463e46e18992370c2b046d388ee12042ce42cb8dc21dc212cc5d5045a09640c8819305963d8415346d1847a02448794259845a175412c86d30da21b743728f2b054d1a0603681bd021e1a046fe51f189ca157277dc4df09c6123277acef50361028e01c83371df6028a8f7c36f22fa0dda24cc499092612746a14c9b8926326a137c1e104dd47b66be8d58a3d738942ad51e98936142c54c51e78042004c09051e58c96157a8f1cd751c7147860df81c3103d477e0ed808b0cad36b61f58daca3bb114422991bca3b70dec8ecc3eb1449475e1128a929f33127c7cc9138a3a7166448151d181da0eae2b383aa94fb125410f8da11daa29f28e5d1851b7e39da8e3c4150a211aa605886a8a387169c1fe459b8b36165424645e7861a151431a44479c4a1582218c4310bce111a8dec4c3069d111e8e68431a37a111c7838430888f111c8e8444983a21192223c64d0863111c8e88449088e11141b08431075a28ca224c449088f470c231840f088e2bac51851c395d6471a869c5750aee3762782c54306920e42543c32b0952472a2b9d1950aee15cc0d58400889311242228a3a887306840d48a8708713c0623285a721a53aae1c5838d0c4a3c02218c431086618947824ae582e23aaa2f3c413238e474c57284132385178e2f185e70919474e224844b23a60d845128413089611148e98361145147560608390a3a7471c2238445082629028e8c447088a2902260c4c10b561232768c0431da1473e02283d11ad147363268462a39713d424647278c8e118a38ac7270e2947262d385cca38f111c2248a38a38b0a5c78751c38896112451251c1852e00128dfc0f9005146f62258445145146ee3268e908ca3194423151b98036081414351b789d60d7a8dac02d00e546ce2208ea4a363439c7f486c2a35f164c2cb8af4a35b0c2c2d48634a35714f408d51a580c646928d4c4e109ba12326a2cd450429469e44c806d109946962678352a34716bc2014f2d85aa3cb28ccc53d0246466413451a19db60a227cec49f1f39467e00c80c30426048a8cec57f0af618d28cdc5ab0c6a15fc20251998186090a87cce0d098643e40318122a32f131410947298e521c028cac5750ae618d2860c5e32181464e2f082dca323047408f8e2e9cab192c6d340b9817239528c7c5a50b4612328c6c5310732154272ec1c31cb93dae2d384110b9939767b580d89a9b01b46a68e5d0631462e72e8e76a313105423451858c7a46128c3c6430c1946160e2839b08c1460e0e48188a303164c481517f8b4e)))) (q (q (ReplayFast.packedGroup 6 0x114c553843b14a60e5c4384aa7889e114c4368397149d2a8e2278453208e293a4c6d01f16710e964c683a5207e2c74573824d159d0e961d2824f1d7926365538a8d1546092c20d898c9d7b2b7420d8ae096af2e9c1498b5696b32d645d646a58d4a3af2857cb8d08362e82853c19f034e062454b8107001d2d661498b589c8f04cc7235095974e0a5c5704ab5884e2b2c5548293156941262988b5f838e448a213c42716be0a445744b7187ce2dc41ee4c53892212545744c3398660a5c6294f498a2a14742464daf8a2e149c64d4a4d88120e54526498b802636ba3f5c397073229823e5cddd1c3d1ec601e83328cef12742fa90490671045e08b813b07fd09be37a876b0c6e14cc1cd91b31f0a19dc2a940178fbe005c8ba87eb04de1ec200bc01703be13947a447a18266262a00bc0170f411ede0f1847d99aa34441498c7080fb300c60a82931845005e03e87eb003a005c03f87b108fa1ed40f1802503c2005c3db8c0301a631c23dbc7b70f73308c0698d108f6f01ac1498297093e32e461c812102ea3054124916f1a9511f6036847c8f63078c792447d83be2f4c2698217026e1ee43d8853303860b042e58db10f4a0e6c0cc84650f6d01f600e8017057e01f423e81df090a139c5e987ca8fd742543f587caa12b00740ef801700fe170c11440d7838a035a83cc63d0aa5394621f8e509f7701b4792cbcb1e4a2f6a7cec43f248e23ca38dc50f0e363f2a33bc5070a1214cc0e280b10dee1bbc3428dd701b2035c6f8825d005a087404584b90ced3dee6268c39052630aa7b7c4e504513d2685782288d9712a43654f3582ce460a5d1c4a30a5901860308ba29e5f0ecc1ee4ea181423a8278bc7ff03113c0e0e48f019aa6062277dc0990a02090277bc0c9005139460ac8e510e760c52408d1d30b32378c4088a689dc337741c791a49dbf01640404e198736071470c45ab8732425208bc3fd1c3e16ac14540018002002408b4ebf85ae0bda75cc4e51e4d136e02280f907a2049226cd07903f911ae26d846b09b12cb60178b2c9ce7131c8bd4327864e47fa71ec327240938be1938e729c4b0c9c8f54e01864e3c5a6f3c3271f753636193916681b70c9c06d4d7f864e3bea2cdc3270b35178e19385e289830c9c2604447864e111a6b0c3272321354e1938ede9a670c9c8b14c9b864e463a628c327235d2efe19391a896cb0c9c7704af5864e2bd253bc327219d204e1938d3290230c9c628480d864e3c0a405c3271edd20261938f7a900f0c9c7a44805864e38023ffc3271ded1fe61938e248f1b0c9c3c647f5864e379a2edc3270bb504e619381388fe70c9c6b046dd864e354a014c32700511236193848c8bf70c5475f85fa854b1bcc37786dd0dc60a923f7d02301350cae099864106551fb62fa846c852b0a5463447eb8b861fa610b81df22a22f4a3f3c03b0fcb15a47ce47db8a662d9213bc2770cad1f3617281208f7b1fd48a787fe8f5f06fc8a447ad81c2085c8a847ab886a47ba3d4c6250ac11e9e0d2913a8f4b078c0ef9202884311ec21047a38a6648b23cfc039066515ce22885728f3b071c8e54381a14e0e021a0c5a306811e6e32692288f3300fc91343b188220ec23cbca7715a11e5624e90528f27128464d4751838e478236dc1c31ced1b3e2098f008917168c8c0444b864e095c09b8e2e886f00d485c43b789160eda210c48121b1060e0df8182870313ec6c64341890242f2181d24b19810b1e0af8d7e858b030436142a38c7a2efa150c5330c7a37c43678e2c84df1e843e5806d0f6904de3ed82a3026e42d43d182c7072e494c3d64137854638f43ed813703c6077c0f090b51efe35b413387950c5614bc31287ad015a068c0d48f2f05ba0afc0f0879f038e09bc3cb8cc118e2092c891426f8f3e071c3ce879b05421ebc36d8e690cf210ec203826e8543071c18182f10f321e4c13981570cf239a479a8407087a1e9c137c7a51e661ea209bce3d0fb6078c0ef81e11efe099c315862503463cbc16e81370f921f1c3e1827319a904de09b82bf0fe104de15184450fb609bc0ef81e10c820b1409b83191d723dfc133862b0a5e02b479782a10fc904de1639253016607140ef81e11efe099c315852f0c4a068c0d48f2f0fd2190417f83191cd219e437b84070e460e0c1c0834106b2100c21b880d1022168409b8420858b1f6c15182c503c6077c0f08f7f1ada099c31290e90fdd0b1e13781df03c235b440442c58c8209bc73483191d721fac7198805087a10ec3de82e910150a8e3fc87db04de201c71e87cd24a6204c298844b03c6077c0f090b51efe099c3d587a30c56189405681a31e5e0b743f387ed05420afc3f942a18606078c0ef81e10c7e070c66a8cc1194e0b1416382a105461d42929c1df03c235b271ec7db03be07846b68e3ca4a3464c179524f8c7645c271ec7db04de42d471e924f0f461eb41cb8808a49f11f4242821703be139c6144e3d8fb642d410b87f903be078400b88130f4638f46e647a38ff21f6c137924f0f461eaa927c7f90fb609bc1cd8399100d1e8e1ca87a2a453105423151c7891611f49144f3f83863cfa137c0cb0a8e09ba3fcc7db1efe07840ef826703361fe430e91c6a49b2f4c11487caa49730641248c70a493051c6bc52478a061222164c1bd00da0522152c2c9054938ce0b88e32a48b) (q (ReplayFast.packedGroup 6 0x6342e58179158a0cbc5524179834e067c0c4844d02f22a84560832f82f6237a0bcc45713b1039e59591dd0319002e0c6845108a605e400591bd1709002e0bc8ad301ce063424f832f077e477455d8b81208a17d45be85670b161dd43bb87090e561d7c1f78b79083646dc00583aa87df40fc5888a9115390efe2288453237a2d8a197c179031a1144229832f0bea46f45c0432f95a6127c0288a6f0e061d4c1978179031a0e941df85cb07b90efe22884531eea46f45a943a5893e0a4c657417995a6039c0c683a507de0fdc2e5832100a20f745b883a31eea15940bc84bd16022bcc578803f052619da0bcc49f03ae05e45378b7316a20a4c2c787750d5a13ac2768b67207e2c320bcc49f03ae1bf438186ad0ea6163c14983bf09d613b40bc903f16110fde0c680e715a60e9419081d700a22c0c5d88b77097a432c53786fd0b962dc42b283f687df06342e580e715a60e9419081d700a22dc42b283ef219617d45818b77097a29bc37e83f78d5a13ac27685f687df039c56983a500a22dc42b283dd07462ec45b983bf07b300fc6cf43a58c3e189c3068051089a11441d28ac9208a0f5c5d28bab07d60fbc13e43a580a20c840eb861f0c4e1834227849b07b20f5c1e48acb15562b0c2fa84bd0ace2914561841b157a40fc1d28aac87b3187c313860d089a11441ec8acb175a411413e8ba707d60fbe1f783f5887628ea1f7c451089e28e21ecc321089e17d413e8afb158a12f48228ba10ace2914857903f16320e961d2827f89da365a13ec44d08a209f453380b7117909f62268a49081222c2073c0e715d22b34573849703b217d413e83d904fe2b7481f8acf1c6a2b6c19084bd1b2e0934546427f95d20f640ec8ae707de09fa1ecc5670ad20f6457043ef88a2114c25884bd069e2b6a13fc32304fa2ba424b86ab0d5a1cc43ba83430f122b847ba842684fb13ac2768add207e2b3a073c0e70936127c5d840e7969a041c0c6805101ce0e8c0fbc5cb07c1039e57782970c3e189c306818d07de2d242fa8591020e014407385cb07c23dd4591417988a2113c5aa901f1715039e14b803b0efa1ae40f8824b048e1dec348877501ce17d410c81d701d615a413e81191c4607e40fb817907ea195c044827e87eb11342288321101e0fd440a427f889e114c356827f09d213ac1b58b1287df0a5c01d81ef0d6a1d4c2c885f51f1e0efe228844f16ba407c5d2418d877e06345a643d99eea2b520c6cb4518a611442278ad3152e086c007817b052e2a3c07580ed131a2c8a088c85d166902de2048a3e80a340e420f83d922be2d146d480b7031a1134228844f07de1544032861708c20afc15e88ef0bb2021c43e8ab321ca04440878909120a10241fb832b00a22db230bc41f07b2457c5a2856f84362b4a2a8c3d9083e457c5a284d507de0f645a28da9016e063422684510bb2021c559810f121224142048b6d1ec22a12221cb4509aa457a05bc0b707b3170c20f40b787b22acc81c85d90886063431891f9016e2e642b783ee816f15442ec8147150202dc1f745d9831a21e22b7c44d08a6043c4b08909072a240205bc18d089a115c05b810f121115467c8841e88c30634226844f08c10f661ec841e89ab07cc5ce821d14e111864678955087a254a20fc61f0c4e110c306841f08a60d642818521035e11340cf844f08c2296c5278a5d083a038c4364461831a187c31384430c1a1484295841f06b2114c23081af089a067c21e8a51130e15443f584d48aa306bc226819f1542028426ac0e310dd118628181af089a067c22989091202242c20e80e3104d110e0c685d92081107e281818d089a113c22985d92082148426a846112122404483890b083e0e542988b5f11de0b8c475830108a62404298844d12120e5431e8451120a110c3b485a1057623a2230c18d0bb241042908503089e15bc21e81bb1546297431e844f08a229542a8876f0e92118420488b48aa3113c2298a4f0a6218f42a845d9831a113422785d91d8224222ecc44d089e110421f8a5a89ab063454f844d09aa24240bd8087157913562279101031a23d220ec531072a18f4733871f1c590fbe0c6844d089e278c4f0843d11c506360cf81a7031a06221f6cf3d06210e1601d8e02831b429c26a818d070a0fbc1f681af033e038c5538b3487df325481f8f9306e90fb617784d5031a408422784530a0614841f68a4f143a2a8c8248a5c87db2ce45698a97083609245838b2e870b128c2538375207e32520c6c44d031a298c1f68a1f0c76041c1c284510f410fb6226845114ae113c52d82e113c60fb45044385889a278c2268385143e0b845048451089a295c2278a5b07db3c4415d89fc870b11342278a5b20420634531845114ae114c52881af08862ce420e83ef070a381c437438585fe02cc92781c3170d0636228844d14ae113c52d845314a2408408384d50c4e187c22182e905de282450f83010bb2260c306852114c214c431f8b1d1672106c1f583ed0e9e185c3778721062e06341c24b1d88a211343d0ca570f4222da4c1c60b07491e860df87a089ab13542278a3089ab11340cf81a7163a411c4c1898905d60624510845114b2041c18c86f30d32135445d4983833e069c0c482f105de25b42268b1d208e041c228898306321bcc34c84d51119411e4c382f114c52c7621d856e954f) (ReplayFast.packedGroup 6 0x25be68f8c750fce33621d9c227076602122bfca8d12dd0ece2e582271eaa015402980e30b8606747c6801d003241bc539801b02ee129c08383e10b72171c54b84e7065e12341d9857f06d6163c1b94a978902137433b83c7085a177c8b2837295230a5c7fb4a8d872e25da542c49f00764072540ca9914ff368c3f6487989ee21e20bbc22702ed29e607b8559024129de2d3832c94e30c841928cf494530cbc24646a38f36139442e417782ee0212197c537065d0dfe79d824121ee11fc8f284e682ef3d54029909f115200747c6855920de01545398a7100ca05e461e8bfb155e21f421885cb188a29dc4568a3b11f628a4099837f0d4605dc6234a7788ae311a539c7571f1929c60428c411eaa00747c6855902f129be6478d41052634ba533c12318ca09b2531c943128e10244424a619fde477c33a4a5d8cc20a2a528c0370fc925564aa8a51184a09246664a518496093c6084a4f89fa0daa513c82f072e24fa50fd11b10b128464348a2d072e292233dc08d02f600d4054867b00091d8624b85f50ec21fb24f3c5df02e52786184902d0add263673e82f68d1331d4622829119b1039e076817b006a039c344811893070fac07685670e1a36b20b6c16d0051258662a8c8f052234ba4aacc0719160934631495188ae490a1cac9db13a20e544ec48f9888210ec47c4909894e25340218908929b14ec86e490b839218d2484d1d522d1241e4a4882f128e4754906490589464572477c2cd1ab923ae02f805b036123a608185831dd1238e10f8eb2919f12446b345bd894216f239ec73d1bee3c62213c30d0616109c00f48bd812a06c2443cc7d1a52087c5f6487984a642b240ac1b11aa6158a1e9c3d321512046292837680c3126c0f5400b80160182407c00b1ce51ffe0058f168feb002c40847eb801646823d8c00b23ed1e8600592148f23002c908478b80163bd23c4c00b1e551b4600586d08bcf002c2f3477f8016478a3bbc00b23351d660058b0e8e63002c8ce472f80164652390c00b1a891c7e005915a8d43002c8d6468b80162cf233bc00b1bc919860058eda8caf002c7a0463580163d3207ec00b01f918c600587fe8c5b002c6f9462780161e4230fc00b0efd185e0058e168bef002c3c545d98016378a2dac00b0fe9164600585b48b1f002c6c1458b801636ea2b1c00b0ac515ee0058d748adf002c31a41b1801606c22acc1c914ed1546443895508122542274c00b00c20d4a26ac00b03be17fc30285171c2e1232230c64d08264722229c4810af60adc8868e9688a313dc129823f1df639f2005c00b16810d76237835c844b015c1128e92889f0e6c4a6444d806e3efa221c48108f6139a213c9f903ea26c21fbc4bd0d590fd60ac86a087df00c47ef43bf9422102445043ab806208645c8432f8a2a157a13ec24f1f010446254811083ef015c0c641af8062013410c8074831b088c808417980223c22073c7090e5629ca05acee50f61003e125850e8017003c828800a80a30104090400f801e002c30f862d031a1734005818d001e11342278223098a06bc273832f220a014400582a9016a13141118f1b031a003c0d784e7065e039c17082c080a302d40289045001606342628223001e06bc273832f15a61134228844f16b22d5c13e83eb07ea28e2028c00b031a003c02883dd1eea07dc005818d098a088c00781af09ce0cbc0bc41af80a211ec2538b70816b003c02880b5168a06bc00584c50446003c028844d089e0cec27385c307c20e8c1df9105065f189c30f90c6816b003c00581f30c3e18b426980b50b9906be2e183e6834f1314273419f816e22c20c6c1f30b86457a007c00b00a2067c0d3818d001e08845bf8057171e020c55983e51d760e8c1df832f152d003e005818d00a2003c1eb83c91566189c0d7861f089a067c0d384530312039c306852101be21745cf8b97154205ec313861f089e039c2f7860d11f21b5c1b68ebc801f002c2e58b4503e6404c00783ab09260cc437f865d14e229e47d343ab8b962d1424983310dfe19746d4866115a5003e2e5800b031a2ddc53f8ad9168a0eac14b800f15350eae10f80311b523f7a0c6c1f30b82457a005c00b0b8a063456683ab20962b6c25e800b15c60fdc56c83ef168a124c19886fd0cb236b45708ab9155200f42b78ef887ef06341d5904b15b6002c8278ae107d611342288a3b08ae2b7a1d5c18d159a002c028844d089e29c402683ab15c60fdc56c83db209e2aa457080ed005e051c2cc85c310f6110c0ba841f80ea1a2c08943f7831a29c4566800b07ee36a426a8f6087ef170c5a2418d831a2d141f7c5c300150636005818d00a2041c0cf81a70b32062407343ab8b8a002a0c6c00b00a2134c55983db001e02d492087590e0a2e5454d411189ee182c129852c80171cbc00540e7889a113c9218559087a10ec47f400b80161134229811080170634005805101ce172c1ee8f7503ef2d3456982931645002e005852102f31134227910481cf039c005818d00a21144227836d02f20eac55a901f03ed0efe2278451156a407c84a8ac28757014482283d707562e645cb8b8907d6416a0bcc00b06da01440738451089e05e482283d707562e645cb8b8907d6106c4f343ab889a11441d5837b171a2e2c22b83eb14750eae226844f08a628a45138457215d05e60d3819f0312))) (q (q (ReplayFast.packedGroup 6 0x1fe429e912121ee431486882f289d3038410b87e916aa13a4325855f0a6e369c7a89151224243dc5df90c505760bd2274c0e10c9616a418587b10aaa13742708f5122a22efc27486610e3241f4735821122212d562ae852116a906960b381a492170bf448582f496ab038432587e90aba39243d482bb042e3d448a88f3b160f2c1c54847e98fd2085c1698b57173a2d5418381cf0b96170c3e8895f042e32ac63a8d1f04320a4c14b8be519b231147a88cc921f618c25aacb5517312e762ae8521042e2d5c5e991510fd20b4c5ce90e105a625c25cec2d308aa257c4b8855916992e66169896a945307d44ae47e9880e3de43258b5505a61fa427084dd12e2222c4b581cf1d020d043e88a288fd3101c32582d323ea15842e685370a721fa42cd897096af192c0ef86e11cd614f472a89811c92356c2748b5696ab085c18782c088a7445422983c4965704cc75641a5834a1e9c0b28b2a92e715e415b488b911625cc4bb46df8c761b7a5a6c88b12f625dc0c788d092cf494417e47af92d6259c3d7888a948b3dc41e18b2e91f307cc10788bb803e185a3e5cddd098642dc1aa47c992d619e44bb43c18f963202013cb2f004e0f023e3c0bb23dd1f0e92188f911fe10f452243819ed610441e7920086ff252c4a3844111950be616d80ff051d0b4e1bf8381048e0be416982bb117607840f185210f521f0c17d82dd22a23a323e1c13703c607841c082e10f5a1f1c3e187c904e608b465c48bb86fe148407082d3039e0e0445d8f5119922d34021880b01c52d3612382d311560be41bf864b1c9247f417d87a90576408c16e8db50f5522ee1c082d3039e0c1c703902301762d5238acc6118da1c5463748b7919622144a5892d031e251a169c2d301c1037e0e48dd50d7e3a3406f868b169922d645a88b7087622ea5cbc8a7141e27d43d7c1310f5d0b4e17c864b1c920dfc2908381048e1ea42b090cd22420bf417a900705820b4c8628a9096ef44a476247778eee468c2464943910a2ddc09989429723308c63e824919952e367318c0285f30be40704b519a26340c8ed8cf889d3326c4f042f989ba0dfc2aa855709460e0481190cd14ce0be415d81cf11563d4466491510b9616e42ec84e9003a18c47a4840316a2162c2f1923713a50be61bf851514ce408c2aa855709460e041238f511992454464d82f903921ffa5c5cc6b19e20a4c6694b89861206c25c3cde117b92e1660b8c6b049232ea169c37f048e072474c82d286ff0dfc2ae4b8189420864844471586f60e8438a8b9a811f13bc047837b1ade37fa5bec4ff047d2de62b48c9686ff0e0412380e1192a138472a8f5106fd2dde49e87af11092d7654a8b47049e2b42539ca7318552d4e1238fbd16ed0e06070838123e20afc272824700f61ea408d853909e21e0429082f505fa401c5a98e06870347c415f8247219a046c1c081c916b92dde5828f4515292dce249848f19dd2dc6405905e96db126c8a14b679f320e9466b4829837a20a25b1c661177d2d7e19681a90d852d7629092128b6b138432584dd0b7216d44f082f496b302547694b5784864664262919e8b5b16b415b4b5599921ffa5a9c48d1d3e202a17cc4dd13c216d417c449d893a12848658c9c95b30b742f28ad896a31cbc39883e2969b02ec4034b4994d216d2570c4c32345162e184856f0b162b825a2c5e505b90b4e79d82d31f7a02ec0d84b419936173259ec60b09522ce63d8852c966b430c8334b1d89fe2c72597c5eb21152cae3d885ec9647149c28b85ac958b00645624b1d85aa08fa58cc3650d851ea630c87a89627002c1aa4b1191d60832587c6170e412c367f8828a961314f412b8137061a144c322851b0c0616b42b74b0785ea0a047be4b03861a09a4135805b15d12c06005835095f724f433c894695e7190c3504af1808a35aa577c53d04ae04dc186864b193615ba574c6170425045e6da811695cf2b04571c4f315c317942464adf9dba16bc2464639887618e256ec48704852b6e0e0881881fb161407e83af02852b662f4848c95ab190c39945b1901e0d4a2d6c5b10b5a1232569c257026e15142a0859b24752b3e27e856e87f70fec2c24acd8b6e16fc2b74acba3e609a2564c4f709192b160108142955f195c0c38185155d0b4e16980950e310efe1df8a149587180c304856e958316ec2e4856e957b03940d68bd8917f22fc08c45db89a2176a55dc4cd244504e609c81b0957319040c14ab5828e441c8188707001219cc5964729a47a27921cfc059234a485a199c457073e1ca41994ab388de135a557c1430361163e6f3858e955b14b4555cc9b0b692aa6397848c954f01fc550885c954b0aa47eb4aa381ee00a2548c51d0a2a2efc193429595220a52550c05321552a7e25683cf1fb52a7640e884f021e209a54dc5db0c192a5e2f18a4e951b121c144457f8afe20fa539cc6f18ee31cc0738c0291e323c468741e983d21ada533c19d035a038a4c6c3730132095202ac055219a01fa1d9c61b0c56157a0f4c0350d2219f483141779f8e07a200ec177020e3e3483784a7044e3d5400e801b00a6015453983b3189e156445485c3131a089c7aa80530766313c4548f8d003a15648eb8a6700aa006411385c3058209542d485c72416183411382c105ee41ec12a498d86da149429585cb07c2139c240898d078d) (ReplayFast.packedGroup 6 0x25ce506839506d63cd443e887f06221bcc34c88a5021e05324a8c30b12e506ce16085a9120648ec04290cd20460c2c08583e71a5e475457e90c306c206cc1bb8d010a06453451b8951141e23cc5184d2f99160f9c89b44fd89f213f45604cb9997200f401c8bfa9a03377405f921304d533de0878c46995f153468e410b821602148a88cc91a8a010c1b74b8d85223352418cc7119ce0c1c4188caf1d66091c614831d1e5a015c6b54aad852e31b2549cc6f052e30fa538d241092a3fe24c0d2091211042e08585cb06e6322c085836f1f3e12ac19f808500864544664880b213e17242ac9029080e26046148afa94c3363c63c4981880e019420a8f6b10fa1fbc88488a510fe28341ca810f228e05324b9cb8f1a5e0ada490c407146e274c51988a7031e43ac47a47efa0363f342a182c489e7339c6388d112132310214dc5e720ee189a085c0850892042a14cc6011aa50a0e74c828184660bda085c373010a0dbc021902314ce378c279852b09e60dbc042920922122424549828309564334904917f0fde146464d8247008624240678c8b04a60a0424092392476161c54f859d058229c42ac82b7010621f4138804914c62e346148a0d10fe0e5418886f30db20a6414d803702f6042c5308cc4850734246808cab1a3631d467b8dff1ae24902140c5191c5e326c16082b705020a0c49044f386de12ac04290cd2412010c4848c8b0fde13cc315845d23a62d6a3f7c7a5058113ce1b792091212322c0428a67095625cc4c0923920462ab427984f70fde145c17e81c923061ffc07b8f949303077c6c5912116ae14b24b9c36f095648244848085219a309405f898119362a4c8d88cc3247625cc1604df38946069a6f3c7e519a934be0208d2f1c09379607c80509bc7073c316808295272a4c1b74de181ee44726eacadf05191fa610d87e9196536ee62082971a2136a627f84fb1599369e56f903a9b3f3d5c5d04d978aa244926c7cc49052e34a2633c5bf18cd1f9e6ca87e71b1b0a547bd47779cf61dda6c5c47f13023a5a6c1d17f111535d651a88a7135631545074d6fa4363d1a6b5cabb22ae15ba6b3ce571c1235ca656c03f1959356e25b8c6c88f311fc23c84e6970718941e4833b086a161457a903c8fcf1f9c535833718fa2e0c6344d538c4618642e64d45901622a253acc1b1a3a346c67b8d09229a29d463a4d418c5618942c28af49a6b3bec64a4d2f839218c243fc87f11f5344e326841520e533d67978e2e96af190c5ab4ce59c5e189491c4c8f83c2040c7e082390051253e5a98ac290630c0c65745ab9a6a29ac647444f9062253c41885ab089d333657a8390998720141364cb9982e00d461d4caf98e229ac6734cad8072300a652c42d06dd023e5d58a6b19c633946518ce7011e32ea64bc73d18d1322e27480849903312463c829119b906960d28ebe98cf16dc3d8859a81533edc054808d197d278632589e089ab149c26a43ef843e0fba631c4091c8d1fbe05d87ee98ab06fc608473d807a1cf2007c49b001d2d567bf8e008843121c2104809984a20223c6cc250f1916062c08b5498a706ec6c5490992120072627c11b1e910ec61cc8e6685f3160417c413b82760ec208dc11b002d309685a8016917707cc45d4c118a66448a2d9c24f23d105062d981408e3f13c438f4c07985630dc1248bfa97b3330c5d04a97952e1eaa1c2c4b907091fa614b87e918912ec66358cef049e305a5d6cc2b1896093c5fd40b5807a02d25d5cc6d18de316c638808f18c12e9e61d8c6b0522334a066c38b01992e866748c4518ea426468f4b9d99e231ac14b8c3a8fcf33c46698c6b0fce30ea0a5c63b02952d8e0ab8f28969b00a440587ee960f09541228adf859a0952548c64b03c615545b1492185ee202c703491f806e402a48cc7310801243e11c82dc918b03fc0d8488186fe319a408cfeb0eca363a3e8cca5043231b23d7c7af14291efe15f82f68f5f29243e18ec48dbf29244568a1511f61b7c4ec4427884e251a3c0c7f3080119be3228e250ab614dc71e923a8c2f2f9c656821918ed046e88b811a89d30384274811b0c2e007440846179d4e046a274c64b02361494094432795be15ba169cd330bb1046e08d8b9d044615742908ea3173a46ac5ce811b0446157411091f50f523a340f9801f05a6192c15e8b0f0f62185c0e487d1064d046e08d84e517390a560838294864f2d344af411b823608a45ce411b8f5e06740e781d103921574290855d0f02145419380790f521574169864b1d72046c2d88539200e2e84548432789d20b4c3df8921123e2454462864b064e19bc24087d08f5f1ebc2ae82bb057a148427482d31c56243c32585610a76246444087bf122a15743d489211e9e1bbc6eb8ed904562c1a5d2d0a3050d1f463e889711b1a222a5d0c97111161d5c2d38d8d03561ec2548c8d112f625dc337896a8f5f2e7403d807900ca3ae415f82d301c602ec3d790df12e11ebe3d4855d0a42401c0148a9118b20b4c44587ae973f3b543cc4b9d85a613a448b4b998a7a13225abcc9b168217fc2b74b5585a20a22108c8eb04211fa610d8c348f5b0b443ac44e98fd20c2c10b85a916aa1374274861f16ae1eb431285550d7e1e9471e8da48f5b1fa42d4830b09d2187c5aa84dd09c21eb45554b578b520c2c30f84dd09c20aec7a891511556)) (q (ReplayFast.packedGroup 6 0x16fc39788e6916b22d420488c693d3286450a843b142525ce51d8a3f087628e24abc8fb14823944524487f914a043c43f48ed8f8623b24a8c3eb09b1176e53485da92432de463f490b893e350a483cd39052634b2473c5ed1599233647389e9139a39444f743578a8e0d5a463ca5908762952462ca63116d22ae2a68d229153153462546218c5e18842e6483192ae37723ffcd09195e346a3f4c28d21aa1d623d2c0fb11891e8662784d18a7213423cfc2c10c9a16a42e6476d89521ec42ff852c8a7f082491c42818502095227ec1850c5912864ec889908122752229cd8d13a50a0e61e8aad19f903fe07f80fb17120a22112c29718e9042e1668c94803b46c453482828007000c00e8c190216343c63892091212343424a8cf3096e089476b8a98844b007400192091212010c8148c288217000c1b6810a8007000c04284fd115202ec6f780cf003a339c0858c19007231c4112867f0e0e2e52112cc1911e2114c7f78efb1981000e04284fd1156073c6f79023019e00746738c190072042c1ac8c710942000c2e58d0d044a33cc19b86ff0cba0aec7d38f87185108966858c7118322dbc6ee8c41031230a40bd907f119a45844634003803a042c27e8085115622a405d917d18e20c1c6f78ce7191634245ca86fd0cb2000c112906f194e33cc6d68d07194a193c2ec86771b95000e00e8ce709fa021445480bb18e2342c5ca87070cfe073c81180cf18320c1c418915119921ffc3188c4102f642340f2800289fb00746738c7109420b042d48085219a1e948118c1900722ccc0858c8b0a7e172c2e385c303ce344419b86fd0e0e1c0c32c86b90ea613f466a81f7194e1db42518d0f1ea233244a8900f18811db6684915d19e6387c6d68d07203e357485d84bf1b6d14fe1608085003a31c468680cf19ce30645ca87070dfe1a4c33f865d2482329c1548cd5171e31046858291086d13f667384a11a220a4c7c744f98a5609541738fe8895f229c4e9810f11e9114e12a8501245d00760858c8b003a0c1c04291511ea2332481190cd1bde073c6a2863115fa010c22985cb0576405c27e8f87072a22941b58f3510fe043c3d044538eda021400e9151199235140218307219a408c0e78afd1ea218c46f7810b191611a41ca864f05763e1c27c84af22fe14fc2e18d8d17b2297464984528a7f1e7c1f886cb0a7d1e7e91d8a5d1b1912be26584ae8edb021400e9151199235140219023060e073c8668afd1ea218c46f78c8b0f3e172c3b68395114a3aec43f810f05763e1c3d0cc3b185631245ca86ff0cba490461a479f810a00748a88cc91a8a010c0158307219a408c0e78afd1ea218c46f780cf0216322c2348395114a3aec43f810f17f630ec3cf87070cfe13e46038fef186d14fe2298a7489f33bec16f8fe888a7325412a915287e3435439743bb9df231e20f3c4f9159d007600e82c1010a3d442d491511992408c86689510776172c2e181e712120f9c4a041e79916079a1ddc3bb0216322c00e82c1010a3d4480b8361219a408c2d491511992254406783f10b8a14fc4838f470a863a5c3d08453082d1e862d490cd056e3d1c1b083630182104480f87a107c914fe4a082c1241217142088eff1f9a40cc7b343f182160eec645801d0582021480b8363219a033c8a885a907e2241c70f8f470a8648ec74b859b056e15442bc8a8714e90fc600e8941021648241dd82c1010a3d441b08363018216a48a88cc9204643344a883f107cd0eee16085a9010a45447a88cc9204643344a8810b0616405c00e8c8b00ca0eec20384fd12e50eee04280cf1ea2042c64580650776241c70f84f914c625ca1ddc085219a3d44085805906a6406c23f920106d60eb44a040838776480200ec2c10b5202148a88f511992408c86689510106172c2248c8b08f2170c085801d0a7e242470f91d519260f9c6cf83f387e6229a29fcc8b0106079e904915d09460dda00ec065003a41bc45289731c3e0f9c51a8a4d146506ce1238d3481070b042d4830b021602148a88f511992408c8668951202e06cc0218083101641f40f385c5095a0db419f8da723a6242a0f3c085219a408c02180830d1633248a8880b205248247a8810b1916079c8ea8f470a7e1e861b68a69160e242a0f3c395114a21fc530810f0fd230aa0d9c10b058202147a890170b5245446649023219a25446458cb90366079c49087a123aa3d1c6289121056e0ddc2bc8b608f4316fc2e285a906164514566872f0f4235f477f8fcd056e11dc81d85e10b3924861b08363018217141f8c59b1e0a0fc20f3c5bf0b8a16a41858065141a0e5445281bf03ce12bc4908f3510fe043c1888c2b189230ec61e86f3172a12dc34c86fd02921964099812f068d24865278c570d4112be02c8ba920361e8490041e7837e156443f810f062230ac6248c3b0de6086c0f383370d3230d437e8149234a1964099812f1e6e30f20d9c2c10b5202148a88f511992408c86689510616042c64580650366101c27e897301820d8468084171e0a12bc229cf4708a61012257d151010a45144908aab0a4e12ba476c6df1c3a22864e48a191142063c4764d01858216a404291511ea2332481190cd12a206cc2088c8b02160c2c032840709fa25cc1b08d0123aa3d1c2a18e9720660ada680c5c919920b042d4830b228a3bfc56087ad056d) (ReplayFast.packedGroup 6 0x101c281816905ca05b41f28d5d10ba2c9c42689db13921e744ec416d85ca395c1868017023e35840c281871c4a09ac0d88e01040207fc3158625100a2e9407e41699cae14ac00b83c10a060bdc0ea866b008e38041148453040207fc20885c904ca05a40a1816c8cd70bdc72b8247079a16ae7b88e0110ba1f0c10b89ec8aa339fc3e18a6f1b4505b629480170a06395c70082290402080c2298e2f15c618ac74f816d0c4d10863358f5e87ff2f0c5ee8bdb0e7a2fb21e0c52b048e0f0421082e50f4e16ac72885030aa21b4c85486cb0af21a2c11482bd042a3f5c02f83ff0d111a2e16081410d1515463d78ba1109e12042a88229057a46e410a4551858205041548bd30aa1213e6ae8a8b05122f4c1148d7d0aa116ae3d3852b078210841238e5721ae213c36990a90b6e1b2c2bc832d07e621744b085aa909f48ec40ad23504d51e9e29583c108420b941238187030a1e9c07088150da61b2c2df8575109e1c86114872103e6007a427c2c102820c2c1088bd31c6920562818621102a085c15e87211e3612c451083bb171520561608141102a2f4c6cb4815a04a0fcc657472184520af439047a78842061c2818e5719a21e9c3d5cbd3045224fa3d3c52b078210844f28e57030a1e9c85486cb0aea1eaa3d3c421030e0f041728e5719a2091c91d826b0352205415e8f1b234a21748bf83f30f4d2056210818719a2385a3d7cd8d0e531ca442744218a560f0417b842121521b2c6fc8579034248043d746898d1228823d7c0870d17274c344c3f30d11108629582f70782021c0238df7048e140c91d8421042e08a415e84531fae038451084c9973a29847c08d5b0775114e10182011c5e3a7c40644218782021c160845305522f4c4a043c19bee091c1e08217045207cc00f84c9008e10841f38c670962133c1038f031e021a2c0cd8ccc884303842648bb3008e0f0411481f3003e085c2958df7048e140c15e87bf0f5e288421084b107762e9c1ef8b9c8843091c6338e2f08421f9a3d7c2031b963a7c71744c9878208a40f9801f042e37dc12382bd0992061c08e811f030a23ac6e58029042a12c47428b710d1721741dd8ce689930f042958df7048e0bdc0bc82bd0452085c2648fd7042a12c41dd8ced17ba31ac53e8ce289930af411481f3003e2b4c101826b18ce068c6a982dd1b6a0f72211c87d1cd229244ab88fb148222b43d784231dcd0f061e084c9102a2f4c0238f8b1bee378c1728e031d1a1afc3458f029c07391c1604de381c214ac1e08bd31bc50f0626480471bee0f047018e519d1a460a701c5031c0637747008ccd033605840624ccd87ce12a42ca8ccc87830b04154852b1bee0f02264c52b1bee13245e980e1102a0b042958de305ca391e0a08e3594c638b669b8afa902b2b4c13444c981c20b041578f8b0a0613240c3811d023e06144758815018a3802264d02505820f0617b8b2f09920f0446287c314dd13267c58ad304d613240d18e2b9aa60b72712c2690f1a099c3158625089603dc7664e178a06380e72b8e01927e21746ffcc711a1a087c5f04df783be49326f1cd3711010eee6568f810775372e569844b04d5370e1ee8db5165e2e2c3e18f8118ed369e3e18da398ee3e046754a6f98ee348410f8be68f4f29bc2d542db85560ab416d87a70361367e37f865d119d2dde4e8884d13923cfc4ed453f90fa1f0c3d78b77016d132663382c1099e14fa1c9cddd041a132402d839298c7110443b8c6311ed0f7e2418db507bd34de41789490736251a151c0d3054532462c183dc8a9315242b740c5818a3bda1c8c05b072127b669b8f811921266e33c89ed1822266a532c99313b6213453289c89443276c5108d8f909a0e6c4ec49e580263ed22a4c8bb0a91265624f8fc503e1213e42789cb132a2794532c1c31821294e5198a0f146a1e7442f4a219132264c4ed8c5513910b6e0d882db142521c65108a6514a63cfc4384d8b88260d4244fca3711ea10fc5184853913e01b44294d71914e2504036885e864f186c193443382ce10ca17ccfe305f10c9e311862b064d0be61078b1105f222ea354c3050d5135ae311862b0c5e0c9a07fc0ff0515295e51a885f14130e6c51949fd93fa295c5048f1114b5350e17b8db70f85279e10788bb0bc207cc00f820f041a2c4445d80190036279a1dcc0190e310d9e1b383b9091934e600d8fa2917b024445e406188da368c0304d3581ee1d62697d2390b3534b632584e9002e27843ac4d0197962f5c1248bb891c72f846388d0d11c6339a674cbfb01a6310250fca1f142933260cd8d61031124662f082f2903f06dc40f4817838a06ec40b44c195c2123426089188a17126c28581f0995f2f9468f8cd919d231d401987e4994b14f45aa4c8b90be28cc1cb8a2298ff129c7c94a7f893629fc6a5405d80ba46f20b9c01b02e524fe417893d127e3cfc4a44c299c9a0bf2108c8bb0421289e513894697b30fac8ec8a3b072e21825c7c4c316252e2605088fa96f313146e14173803205cc47540b5801202d25b7c4a7034d2b3e5f58bcb049e2ee2038c03300e12ab628b848c950f06fc73b454f8b121ab2165c4b91ec10a9e29981f50a9e0b2c1534a7589d2213252ccd7d1ab20ff41ff84cd212529562998e5e949b129c8ae4a39817e42c2509c7a5051927be1458db5240d239e57a838a918f))))) (q (q (q (ReplayFast.packedGroup 6 0x299c560837f07d20fe4208836921b60ea40e48e07101603a47808581020e0cc44528a0d029a06fc8a34331866216aa1d4c2bf0b92101c3df8db711d90da620390c306d20b121bfc40700ca406c3f790c306d30d8447643318662241c64243318f263e044908c8d181240dc1d442a7808e01540018221042e0164123850300fe01042e28faf057a0a9c2098411078e0cc2153c05900fe010401580151f9a120414587e684670c24143405580aa011c041d14506dd0156023823300b214ac1238003042e01ec04180552046132c22485bf08b20a9c9008f3307a6460c6d342a78892299c81182470fde0dfc80d83610392369a041c047000608cc03d805501060a9c900908307ce379470390c30f8d0a9e3f7901b1f9a0d8424082a6810708cc023800300b2085c03d80550a3214a422484cb0b9a10b490083bd20ce120486d920106de0da4010808286d31b741b483c4877b0d2478390ef091a0ef41dd4083810647ba216c0cf07e6094c89343bb8052031458c4233802e011c02c852b048e140c001821704420afc15e807f002a010421685bf2216146411984590b3612c43cd8a2107762e9a22cc6d316c215cc1aa42338b7e132c02c830d243204e490b82330e5e06a44638f3316c110b602c807f008200ac26582470a06173432683c706620f8c6da87e6878f094c09c43319b2a1ca45ce8a6107fe3e041e3833088470b7c14443c79b3e316a112c225188907ae2b482931f8a07aa1d7c01f164a2d0c5688b4b173e233a1bfcafd160101be018806e86a304e47eb42cb8446069a153c3dd06fe0f1a09cce570271031e87f80c701960d4209cc2cb234a11dc41b40478272172c8e68046833f2fcc1498bee827b31f4659821917d9011e09e8dc7027a0c1c09c85c70b721ec415f85cb008e14ac4828443192617640cf8f5305be17b20cfc139094604f415f81a708860bac15d852b09a6140c462819f149222b452389f91476094c4fb86370b421e3415389b0833f04f4123852b0272172c15f82eb060e128c0d383af0942231464985d90576170c2c082950c2e115c22c8c63033d0ebe89a9124834b2f2c0698c02808f04e409e8017060e14ac251825305be0bac2e585b9057e021c4a089051926139c0d38047226a17641f98df515c2470c194842d22b104f609c85cb0279023e0478bab02db3e045ce413d81c204e40b6852b05820c2c2e385b90b86128c1238503002e094c1d78d95120a110c64984e71c3e17640d28e350b9e44d45c383f3077e32b419b87510e0e19fc09e8de10f5904f61f984a11ece01f40cc813d08460efc17b8d43165e3b1429f88b0884705d47e48806875f04e46f9816d8272170c070816c853704dc40087f118aa1ed20b6c2530272088c10b852b0946134c1238503002e171c15e84df0a3238bc2118a21224a1954172877719ea0a6c1f383dd1b4606140c38f1b0e620ebc4f48973162605b42978751196e42423bbd1251466368c22b8d748cab0af410b87bf1b8615460438a5709e5108e00b82170a060c3472b826705962ddc42e81a3033606a406180c70eee108c40383f32249108e15e85030f7e2b646da8a9715ca1f0c2a88423077d0dfe88983e6863b32b471b429b964a1e5c7c08ad082db2e2c6ca8cad1f022f2c62e906c827304e46e38139057605b213bcbd303a70aa46c6416d848e04e40b682eb05be0afc0e9865504ee462416f81d30caa250418e8bd3051215f414d431d85d6021c6c685c508d109de18387e10fba213449689b711be26fc5e982650d1632b491f8a6b066e2f2c6018c690dfa01a404e827684cb3fcc3f58265174905b609c8dc702720bac18e82df05da094c1bf885d1cae0afc69b8bd3057605b21bfc503057e0aec3ed8dff110a252c49b88cb06fe393c49c47db93ba276446f8e95137d0a6e87e858105363fca0c7c7db0736292c45788fd031e276a3edc82510d2206c0c7884c8f5f0984406414b96be100209cc13902960a8e32681698b8a118a0a5c0e10a3214a46fb81390a06052c0b488b705821e7c20384130fb62f4c41787af0546250a3edc1f30552363442689db13921f6c4c948b78c9a21c445b4169829614642948df70272091c2818871042e0af4427840710be05a46ba80d3172d22866da8d8c90e31054427414b84a604e472b852b0a0622842038b770c9a10542098e9105ee291447a88a7141e21c444f814a916f3a4404348a19bee04e42948519109f19345a047af910a24f44a48c5512491e9e019803d17811cf60f0820304c22aaa09cc25302711b2e52a89ce8d1731ac676821f17b91a261548ff28cd73bfc6be8fd68aa315444508a148aa31f0c70e842313b104e6070813887830e341c580c9227d04e609c8551078116ae4e5867913c515462038a5287ff31f47c08cf08597395c8d2878d22da099a151c0d3181a307c1658c1682db083c1c988bb06c237d20b4cc031f02305a09cc1390b8a0f0209cc169048e140c0b6817505ca04e41f28d5d1b1a0ffc532884d1326276c15189d88273005c08e811f030a061c09c8217045207cc00f88eb00523a1442e845398e23e046734139802e0b047c58e01018a3a1409c416d82d214ac1e082470a060bdc0ea830902da2ecc22982290b920af43f382cf05a22c3a229c407058222dc5e982a90fcd05b61e685510b5505a672b85290782) (q (ReplayFast.packedGroup 6 0x45a36fcd0d16d233ca319c64b0c651b5e393846918511b2e5e184a189422fb22f6cd8d0bd91a8e0e28ada846708cc52e45fb9a3e33641498c748bdb17b46358c3b1652334a2f6ceb30bda31f2245c48b1206169429385fa8cab0614090463798e236ec4714633a37e15822fdc017155917b67598c971855179e57b887481cf306467f8c4101ce342a2e4c53d227d16ae29280248ae738f464d85e68aa322ec10a40cd819a342a079c1251f4203ca2a4c525014d14fe0998d4c8a5303b454740098ce2002403a4519916622e41cc881c89fb309466143d38c320f4a279cb5316b9098e27d82628997078c551442d83c22b221efc01709d2200207ec1a901f9009e1e1802687a718943d643a990922104423839912fd05de01b8176823f047c08e802881e703cc2024355877a32ca0e0c1c1102d098e13190b085bb201413541639336264436589cc81e3186c6b540a98f4a0a1a04dc1630135029e01284ab0a06029c295836d01521934078846308ce172c2dd84150826066c0ce81cd067e35a43d882f7002204e45bb8d8d05a215243d541398d860e342a1835481e302a401280a704a614ac326836d0956091c2818e5702721e6c7488463067e0bdc2e58e7d16ee298444f80f081530094295836d04a6029c255824705ba0f4c054842d0b960f7c12380a90b9621741bc83d3067a104455383a90d122f4c1148e3489932f0c250c29717950f7e19f83df0d1211665e982291a6d10b612380a704a600941b680a910ba0f4c00b84ab085a0cf41f0858302060f1a216c025014e14ac123825306da02a442e83d3095635a400a83df05ee48d414386c3071a0af4482923a87bf21741bc824707530b0c1728e7d0f860f7a054c3a91a1631046888c1918e205ec0548fb30e950f4e6c6842307520f4a211cd8f13b50b76012836d04a6029c12b8e5710ba0b7466043f18dae341a1efccc50ef2340a1e9cc711bce3442040c8fb11ee102443b405780ae02021d5c3ab1a110e4e6ac8d7307250f061c78ddd0781039e0738d06878f031457a86c2877f42140c443ab988234446388297188234445f08c71194e127c0a383aa877b30d414b8c5a875f159c2b48cd687530ea401a803b18110ea6617803717fd0c2e5eb8c0f01a6330216eccff1882344460c8deb18e103365f380d31839029e01284ab05ba0ebc1e880cd05820c2c2d480a70b8e0db429584331926139c2b782e51be9029e01283af07a20f5c16e80cd058235f414f80031abe05d4123923b06da0ea45e98a63014d0ea6001902510621cd402340cd804a0b7402284ab019a16e416081211c0a03cc0d382b6819b0b7401283af07a20f5c02280171f1648ec6a9836d0f3e0b040908e0502f207542d4802101e615ec2c282b71c5e20c410480cc85bb1464295802506da0b740228e4b044e005c25584db1f26094c1df811d030a0b940c385b9057a35fc26f8f1b0b0a18941d491c314ee0d2c1dd43a98b0a18a400b83bd171e03141d443bf82420bdc74f8d7e877b137c2c286250d8601741d4c6a3008d0b76012804505ba03dc0908ab705ca0ea46418f1a85bb00941b6804509b60ebc1eb83bd023a06140c38e4d077e08a414d82dd008d0efe00b8d870c4218c21dec2530a56048417b80f51c550b7616e885c875f2dac012430984021eba16ed23b07150a6e8d2838f0cd5063e1498cdc81e32f9c63b8a7d19f1029e5f28d1b1956306c5c980a71ebd011e5f08c7119e6342c66a8cff1832341c018804f01e100960238025029b089c001408f88463632012c047004a000a02acee909023e5a012c2bf004a14ac281808f00aa430c0a691c70f7a0a6a0a6c055011e14ac01290c3008e0884129906b0b7e299c2ac83f116c10156023808f019e00942548221042e0154295825305ee146481190cd1bf22d842e282bd0f361d5c893887d077e053471987bb10063e743fe414d9bf2123491c862507be0b72047c047004a023c1988221042e0154123850304a60b9481d85c51c9a14640c78309029a2882184d23504cd063e00b83a91c7218cc697408f808e3c2c0128587042e015429582470a060cc412982f7057a442c5978cb9011e27244ee88df13ae10fc2fd414d9972023e5d38c811f02356c77c4025857e023c01290eb0a560bdc0128253008e023c110821700aa091c15e814d1b6a0f9426489d2829b0f1c81183bc804b011c0478079004a381c05d807b05ca1e148618055048e02ec10b8453029a047468987bd0db905364e9830901062e2c25b814c804b023c8118253008e01ec11080550a560bdc0908e0505ba3a7c0128ce4811f011c7d782bd011e011c123818f05ca140c1d78331050e36348dd8a20875f085c1d783a8831f011c29582471e1613cc03283d3080e063c36f8415172d0f4e1f391cd0aa10f1e0f18d8d0fbd0ef616e8b4519c90ea6790837f830e13f2047c0470442094c8358faf008e0884129906b04ce014c790819b03460624023822104a641ac13380531e42030c0d182690a8a18947898c25042e0154295824705ee0b7415e8db506620a2c23d8a97011d0da63128dd923dd0cc600a90a0861331b47c08ce2854f0c24573414d89262c52041cced1f0231e202ac047010601542e282a7008e015402c814d221e362a0a6c04700aa000c15e82bf09960a9c03d821700b2101c2958065048e) (ReplayFast.packedGroup 6 0xc348c186570392078431686311c1e08ec15f82f486e31a94255845123fa3d0c20b4353817e13f211ac2bd221503ce0a7848501e613a464c823503660dc20a7c003057a03cc274814f000601ec3de90cd00f205341ca840306a62ea423b847f22d616d45338b568b6b104489b44038b4e100c20285c5116e2282242d0cd029e169c242833f08ee419c7c88043029e13a42018405116e0e5400182bd1141121600185b501e6053c0a682bf0822474c2f28485200e0cb480c8d528bcb156417e45b58b4e053a079c5b51216000c8669023029e05342f285a701e6156409d841106820e0436e828b23a6186448787be81e713a40018395029e169c2da890b00f601e48668f91067e2d6c23b825520ce10140798c8f1b19179627487bc846b053c05f839f046916d62d58376829f13a44528919141a053c34c86f30b69053e48c84e90f7a229450681bf100604cc032814f02920fcc2ac86bd072916d65438319148d0fa68f384ca846b0fa42748f471006000c74c8c2500f608848d8906b0c5616d401082350476351417945b5800601ec27486dd06521fcc2e28405020635946c6839488b331c46208b8d01cd0d3606c868720f10d262da85430d86066c1c583490986133c232834d179e08a45318d08869b150c361819b08ca16d41c58349069a130c26782c50c6611622f1ca150736285a2dac54307160d341628d7b06dd16ce42680a111bd1696046802d01a60d1484045a38b96011a1f1c3e307e5168624a854d1aee16ca2c7c2170005155e0698daa8983013c3858fac888b0cc4114442781a6422220bd03d06dd0d76181895e868b1c2432c804f06f60d741a243fd8c4a376462b41afa48238440d743b587ae021a193c32707ae0cfc23b90171fca105c0208b3501e50c9e19888c284f7175c13d8efc8603045c1e142db8c9617342d285a31eee147421642d381222482156c38b04c60e3207ac0f50ca909660a383b4847f198416d4233806e093c7df8a98845b086c53841f581ee1f3478d419d8b320f820afcac51179052e30d82ad046504ae2b3858c808f1394023405d864e0ff2023c52509d2021402384e9002e14545df40478256145402e85550bca011c0a58aca808f04ac28a805d0bca15542ab872f0e62011c2748b7d07ba28044b8885f135608b418540478ca2011a02ec4e9002e163a023c52509d2242402e80470256155400b85d9205a0db490e815f0297052c15d85b482bf2e4c89a91f31056289c181414ba32e0ee45bc404789d2242409585570aaa128c00b851500ba011c19383fd0e622efa023c12b09d21454484852100ba0db453185550aae13a400b8bbf0e62137425185d90bc62a442e1921d1212011c5a8845710ca44147dd88ac825713945998557033a144459d842708ae2cfa02ec4c30a4a16e42ab855502be04ac4db836d0e62052c02e415f8986313a095c4c30aaa13a400b85250b7227842ab848711da08fc0fa812b0f2e245c49c8925045a2c12095c4870aaa13a400b85b913c2170c2ab84a30bb21cc426085cf0bc61b3c09583dd146628044d5885f12e228c422281c502be0c020fac5550aae23b427480170a4a16e44f085c3136e0b4c39886610f960f7451b89f5140226ac4b88941145e07d42d08258936f13cc3cb891691db0c3447680c70e622962236c54d08d9266e1118b6e87b70f6c74d4991808a0f5c74d47af89521eba4bfc0d3170125ce0208d64816b12544b94071816a01c2484cedf121125de110800292e72a647f685b292c323ac8cb40d581aa1b6a4abc8052205250e699908e927f2d640c4493d806e3f4c4244937806e00c45dc49219e5a098c2b747659f6e1d942874919857e000a488cb650005242e15e8002854308b415042db85b603fa483c47b08ee409a47dcdb51ee23c8a2dac4e9002e16d247bcf2d230d23b678990f8918f31a49158ca0917f15a407588be918b000c07048b98006371a45bc3cd1f41228e143828900422b7243fc95914522442118c4ed04611c7e38f8ba290ef2fe4600824b17ed21d60f08ef31df6008409c83c70822403242dd11f0f451a961298974876f0edc20b4301860202c43524849806e352a1c8cfd707220852420c979107e0e6c4bb483794460e6442f45238a460092418c3490805202e4058be8904b33745ed821f18d1207e51a8a0f14463cfc42f481798062ee410f8c1e901b23ac55d40dd8d7e037405f86d09017051c62448079ec627e21dbc0bf23620edc27e4803a0ae2892400c4ff04811af6274887e864b0c9435e47fd88ee11ec58647f1857e0bf23f7c4ab0049131e26391328fcf285c47e8a430ee2292a16cc2ab05b206c23efcd53230d1f2644587c88fb7125c2478d288bb7183471085da8f8f1ccc527860c833f3e040cf4095812a36a412147bb895a16fc6d48aa8893b127464347b59232183216cc09505b22b74509449989321ed469e84971a751ed624784911a7d01c60198f7300e11ebe2df85b716711db631186190ed91eb624a8491091e32723d5cb6d18f6123c63c4307860e3a346d98b108f4b2b7c5468b068f2707bc896890a8f1b0bf417985e1230d1e163bd86911c451d464eb843d11bd1a8e3a886a28eaf1d443ab81bd10b51de66778eb318f51dde0da881e8eaf1d4435188a28d5306f43544735a47e31ac24a8cec8e53455463c41179c3e))) (q (q (ReplayFast.packedGroup 6 0x30c429384ad0c8e18342f08ee304aa0bca063c4a7095a1184063415f86061a3c478401f803e057a1bfc01f06fd1fd600f88bc8f5f007c3d7471f803e1c7a02ec01f00b91fce00f896085b3007c16c423f803e08fa3f7c01f16911eee00f87ba812b007c04a40a9803e02a23f5c01f1a591fa600f8d348423007c1084173803e05ca3b6c01f0ed91f3600f87e883cf007c0f347cb803e2cf23dfc01f15851ef600f8c668f63007c55745b1803e16c23cbc01f161d1e4600f8ae88f17007c5664789803e2b023bfc01f16211dde00f88ea8017007c0054759803e203a3abc01f0fe91cf600f87ea8e63007c3d8472f803e1e4238ec01f0f151b4600f86d08e1b007c3bf470b803e1d6236fc01f0e5d19de00f86768caf007c32b462d803e18b230fc01f0c3d164600f85908ac7007c2b1457b803e15ea2b7c01f0add06c600f81b08a7f217c5198a0f114e28bc1f9853f12811b3e42f8971014223d235ec5cb08c51a8e5448f5d14be110452d41bb888206ec7678dd103011a361ea8ec8858f0b1c4b84687985630f46248a7d17850b1e42f8a35140228c416389aa89ab007c26a45d9803e176233dd1e70485191600f86530246030c490458d888239a2219c4110b4e3cca099c1330c82102485f442d886610b45f544338b1a14944b88521146e13a442f843311ea16860508bb888672f9c2748be11d8e28cc6458457087614ec5f28a311aae0d8474784331d5603247d287a88b1b2f8451a8bb901c2217c41b839b14662bac5f391bb11ea227c050852b12e110b6070885f0a062f842168a3319160e6c51a864b025110b621691bb11e9151608789d2886f28cc42f8c8b073628d42908645025110b60ba8be7177205ec0438bc28833085c0018bd2855b3d1c77d82ac878b168476a8a98874f4194358435f829a038219fc0451c090a3e51183991469082617f8305134d046664a8d0f183231c466080e9806e126c3b240e7808a0dda034cc191882342c0bd8297093e10dc383905319ce0d7c68784ab06da33fc0738323011a01a407480eb19aa160c19f83c91a12051c33d8247060610b41668879051e15141048aca80d300ec0eb8a8f02322c2c3468069074d0d7e2fa8686867f31c4620829709562d6c19f8c1906da00546858be119fe039c04684370e3a1634239856506be10641e2458d8efa0a5c24f858c886f05ec14b86930cfe1ae421b800500da2a12343cc410cc30a5c32ac49f1b263a1c35a84730cc518ce00f80250f5d18c668684b719e5188624d84951a4d179e05880d68397072c16044eb811a13ac6dc44f380620864538421b87a231fa004c2970011053e0a788230bcd07ae1138980803f086c5a585c303d62ac4568821b16962bb459082910076007c89e8b4284372b440f58ab1052e127c10d8b4309e62a1435a82d30ea62cdc7e18f8f164113ce318821713021e5a10dcad103d62ac414b849f0076007c10d873f0d6a0b4c3a98b371fc23f0c59041eb95a23ff427981ea864f0c9c1da41eb8c662adc59086311de22d2c31081eb07ae2dac5a385f5167d18ce55b8b21152a170c5288b4a8c633ff42798ad11f022c92317c70d1f5518a61fc8e14871b03141c6461b9842034c68740f181e21e0220fc02f028e107a30cc873119201b441045e5809a46d470885b48227418408945b5843a233a2d9c5691bd116962d1811487ef0c841fb44ef8b4e222a12ec53304b9131610b84c5178626042d244c58b66085c5588c4709de31246e981df098a069c2dc85cb008e170c5a48c4b189a17d42da83e1146d16d62e188e91b1a27722d9c4a70b4b3124277c4ef1855013e02785a489df085c10f846d80062f0a006cc2b0b1e00347cf8c4d093e410c621856717f600dc7d8400d988e410c6218f9f189a36340a68b7f1892163c5fd8c350972127c2b3804308da312c1b68c3f001a13bc61b80dd059a21e41298eb500fd11b62fa8a99049e1acc3af846d188116be82184771f9d002601d8a851f52002435b451fa40e35f414542d38d6a1d4c14b812a835b06b4169445183c2255a20bc62f1019100e4008bf4829718ac0a543d38b5e20c21dbc75708aa1a8a1cfc1bb0eed0e5e31483d2872b147c3f740dd89d2037216ec2130902077c23b82dd041906ae1ea8b8281fb06ac07e437188aa22d2186c30d0e790d4e4a78c9483d7127c0f542659fea0992142c19b1d76031211dc599230d06de4ec89d1072a0e5c53a41638b66257a0a7c1b5036e06e440c41119c121c64009917681bb094c0a7897501c20374088814d09ee07843048b40829f038427b82531472149c0018e070fe1037680b814f02c614ac06e8def050a08ec1794285829e058c0888527118a078407086dd0a561c6403c807b061a13dc64d83710e7a0d4c1428c59076d0dc618685471585058e129814f02c6342c07080f312ee3c4a0b1c9750956452c4ba84ab09ee2e8c0a780dd0222078411d80bf0f863a0c7b880e1118a1b74079839f12e6085c0818d8d0dbd053e1b8852b0a4e13dc12080131d96044401080dd01c2014485682e3003242c477d84070a063adc43e8d8d02c6053c866887522ed0376201852b01ba0ba476540dd882e100c2958fbd03920ba448580dc882f100c17782c1017e14ac7de81c903c23344488807b00f2460c55784110f11100e27b837104a62d6405f905f017e) (ReplayFast.packedGroup 6 0x9a413680c311ed002e06280e3002e002c7108029003e240a02ec3a9023100a60718029018a002c0718017003e190c0c2818706ee230c1eb80210cae01743e3837280bb032c39084771f2500a61bf8f20803f138c26f85b90fdd002e014811d0a4e145c290800b01c6148c0e580c5002e0bbc77185ef05d2061c0c286090c0606c400f80190c5a017c09f87190452326c2e587570aca017442087c880bb0c745c8401f802e3c8400f82291afe0af464d8f1b01f900a629385170a42002c07185230396031400b82e9030e061430486030cae1c340d889e51ffe1c6400f822904ce19dc15e814306ce0b1a00fc223055e22ec78d8143091a326c1fd8b4080172dac1e881cb05e20f5c290836d0016145c25580c501c6005c1748187030a182430187191d9606c400c8f0d0b62017400f81ff05562c8c2c284fc80170114062821701c6005c77181750136090c0c381850cae00a442e800b0719072e0e582f101c63b8c29082e90c120842121c3031a2231c460c8cff093e24f2108c091008a068c00b8b5b023a3584142885d0f9a11f41ae41cb8396149c28b852101c6148c00b8ee305d202441b7830310ba0e2464d87be839714840718523018a085c771884108a5031617882770006098c07182ef018a090c16082b121e60aa45e58bdd17a63e02062c277056a180c30482e90a4e145c29082f1039606a40cd81a304c6038c00b82ef1dc60114062811d062103160d4819b0346005c22580c50f9a08441d48ca70b5a11f443f431185823a6c5918311056d0ad613b82ef058216a415a87be854343cc792409181221c62131c27705e2072c17782a10c56187431282e9030e061415a81a90622098c0d4862b05820adc07b8b170aca090c5c8862b0bde240c461831d863a2e12188c62704210ad60e58185030e18ac13b80e305de3b8c0d882c1055e148412189030832101c71642a185de0b04150827785e2072c177818714d209dc64a82c115e6190c34782af099909de0e58a6900060bc407182ef04ee04741608af3072e0ac68798bed17962f6c5288bb884ef1f3c00182f101c60bbc771891b130e25b442183190dde1b8c4018f2500da22320e5c1cb04860bbc16081cb04ee074c2e5864301c6005c306894316de0f9c4e9427783960bbc2e582c105d216e469882b71aba35f40ce80e31dc614fa121c603192617620e5c64303960ba417880e31dc617bc0ba8243056234c413b8ecb16120a843158fe70a8e0adc2278d5d07e10a863018af284ef000c5d982b10486072c14f827705e229a43068101175a13340e982a08563090c0e582770e52000c13b8c0717220a7c1748bb3054236340e98297077a35746018c611796076425c8c73011601341928f3085430ba41778ee30bde05d4495893112520c6437786e3054216cc188424383960a7c13b82e905e205d420c81d304863f9c5c88c0700062ecc2d982a91049090e0e5841905620bc417482770396106415a81d301c617bc0ba87bf0ade0d4c3d58101175a1774121898b176613e215ac2b50e1615bc1a9802117a90c466708c3918d2127c5428a8f0d6a09ec33142a185d224a41388d5d1b7a2bfc49741cb85e20a84312827705d217bc0ba81cb0bee1e447f38bb300362e443948c07050e12446c688bf2441072e13b82e905e20bbc7718419039606240b390fd20e2144a150c27705d20bc407180171dc60c4415084a10bba1312289cd8d125624c4494892f1ce2248a266c623163a06b413644c584ee0bc464a81cb127d128677180e305e20ba413b801706221834150c73d0a06180c3df8d8d077210645658931105a24cc49482a112450ee647c84cd04260ee458143118ab61efc289851b193509de3e78d8d05d235743e782f101c60bbc13b896d122a0f9487984c50006128213bcee305de038c17882e904e2357457f880d0f9e070c18886ef0dc6200c3e9819d0b960b042c78276901b20f4423883b108a3cf418c480385d225a41388d5d1b7a2bfc4c247d3923a244a3e7c2f112bd0fc66388c4107e23442368cd71085905862038d8281c7072481181890392038c05d88c501c201ec811862d05d21f3c05f80c1219a200c17886d102c23e8457f91ee82c3058418187d28f9f072407180bb017e030446280e100f6408c31690cd10060bc4406918305d2136c3688aff0606203c08f87b70f9d203e5b58d6922f20dca406cef10311200e77187fa9003038407180c101e51fee86180f301c11fde2bf84e9193118a6750819116f517fe0ba85ec87970f2c31445918bfe16423d6c0310432352a3acc4a90c0a145c3ac848c8f27124c19b43a58bea0e92397c9cb143628744ff8f1113e51af61d184288c27134c20c45db8eee1e422e7c6010add031e39385c5018d12c639f879288cf005c1148ed10bb509fe1e4872e818f09fc1b685210a06191c233819b08c6031c6188eb70f36104c6b4881f002204e213fc27f0c8e1af213fc6470c1a423c6188ee30bc20bcc12380c71d6e005c54d84b10b9e29a439985ef0f36053c0438d6913a6283c47a87f71402229c51a87fb002a043c3858c4d07da184c58f8c330ad21eb413f43ed941e28c41f68a008feb3c3c0188e748d1f1fd479644f9917e2092063c527018e0dca230c2a90b01031e2938647095a18342308c310bc23b8c179873309f240f40638f4688c3)) (q (ReplayFast.packedGroup 6 0x11c2dc82770a96176458e8cad192a185c3f2819c81ff2f4c27084e901eb045c6e640e58ad20f6204ac21700062f4c2698c95042e000c15082aa805700a410b800317a6172c2e185b9063603942348dcd012a35bc07a80131de600ac10b800317a604f418d84431082108c07f81e51b1a31a40228569192a2e1c38f85ef1c6d03d610b8d6f00062f4c6e684690636039405f84431082108c07f8d8d0ac63254170823c817f1c7c25190dd0f7d025610b800300522f4c6e685cb08d20c6c8024029842e193c18d820f005214f42b087f303421762014c171042e193c18d80f5017e083c04a80030052058c00c87770342421c0b9871f0bb2315c5b7837482e744145374163842e0c6c04a800304260c1c0b140298c9e0c6c10781df05c600a40b98791232e0a620b9c00b041605cc3998c5f055d05c605f846881eb083c6ac82851acd02fe10b864f0636083c0b880950006172c2e28825110e15a405f81a10f221e24008826101ea07fc20a895f192a301c5ad91310d1507fe05f82170c9e0c6c10781a10f12151c2e5809503fd083e107800b13cd06860d181a10c4a1a3c13540bf842e0c6c2e580951ab21dfc05f8d671dde07fe10b8003036e37fa0b1d16b042e000c426889903fe38fa05fc31b042e0b8400183070b96058c04ac2170c9e0c6c04a82e102e209940d182b5017e3632132c2170c9e0c6c0b8809505c60b840ef87f30bb61ddc2f485eb042602fc23b8217000620946c68887010e0a4c43887c318ed05c62c090fd0bb502fe10b864f06360254171820f05c2000c2e185c5017e176c2f58a6f08ca1f0a05fc5c50b6e170c17182e10636085c001864f05ae05c42b78ad314de119435140958636085c3278265017e002c1638d8d041e085c2e180030b8a2f4418d92330b8a16dc2e1800b1ab2077c17780110032006c3bb8329012a119472c8dcb0f5e32548a942ef84260b7423f893e858f085c327831b017e002c6ac81df030a176c3bb84170efe084c6fa82c70b8a1b4c7a98d610e390b1e10b831b0c9e02fc0c287770bb6000c3f9877f1b66354c16387b108221b42163c1df042e000c6b086d0817f09940ef800305f6279c0148d8d1e4a05e415a87911a9e02fc3018c9521e500a62db80290b26165c40242b582f2479c3c88f2d05b9058e0b18816855f173491d8d5307710aae41c895d12c625643898964850b0e4c17182851cae083e107877f241e23e2142c50116b20b542ed427f841e106201cc039006600fc5da42778c8a35b2138c1c3037a2222133c0f71fa10026248821f0011098e01d8297150a3f7c35a84710ea64052108c96f1889045e29d85390a6e3dbc0db8a270832172c2e1913504c63c9410890bb022e2f7c5ec8be284c714ec91d84e5144e08443e8923b0a761394513813d042206dc29c853704c6316c1498ca12176045c5ec8ca884c748ec29d84e5144e155429c862b0432098c1968bd918e5098e29d80170ff206dc2c18d8d239e0dda108c4e1002e1fe426e834f0682322a0ffc95f13ba14244ed41cb85ee2b7c17e419d979631ec63e80330fda362478c4195806244ba0c5c03b150a1adc34886af0e560a5c7cc91d1087e36020bbc37f0241050e6c4800e80bb181c30586010b2e050c350817704aa1804305823b0286165c30386a100ba05de2bc82cd20b2008422841438c02182c11d85c51f720b9c1668143181625c20a1c6010c1608ec2bc86070b8a36d48349201028641cc1f941438c02182c11d85791f720b9c145848312e20b340058331176e217c47a88a70142051c43b41419f0231ea09bcd632309038e27480170ff1007e12b81371009002e00f80e305de0bc40bb800b0b86050c00b866f0b26165c2cc85b705823b8c174802918a22014873814110ba3424613915282ef171400541438c16002a00fc00b0c16007a09fccdf18f60a44625411d88621aa208cc4310ed104462188dfc81fb10c40ca40cb886219a2062c4310d4d030e218874e8053181c2e7401f803e002c300878a803f0ba406280c305e2002c0718ee302ea139425286250c3a005c2f78029003d030e06180c581c6005c628800a81870ba417880e31dc6030c1b9855d1c1232541d440c385d20bc42f7817506e6382408c405d992a25c2014c5410ae5007e1b98e0903660172005c01f0016038c77185210196026c06282bd1b6a032c00f8521018616ec01480e31dc60ba43df8287003603f46bd82291fe6151c42e40fd8016038c77183e5086d032e01480c5057a002c2f7817507e234346888c71188236d4248803b052e22fc66a40c38052007c071848a8053031400f852b01c60bbc77183b7057a002c10b817509ca089c2e582e90052030c0ce8fc11b1a108c6888c7100d22f82061c36d16b6044400a8243050e026e6c6842280533a246ca85ed04e223ec1f6401f818a038c00b801f018a038c3ef85bb0136032c0148643002e030c233402994d2031415e82e908f60a24065809b05e21f7c005821702ea1e242ef8029044220546c686430bde382447b8bb30112008413f8a7309621ad43a98b67184604040bb40cb94d20bc406287df0b76190c17482bd00161e2439e8b7d1b1a0d4c4af409b85e21f7c0c585bb018a038c00b809b0052030e10187ee81370ba406282bd01c6026c14386890889026e24c80c50016085c2ff402994d2) (ReplayFast.packedGroup 6 0x4d4688814b19aa11f40af8f8e8297003c09a8d111a1e04640778c7102960f446838d0b0ace3e240afc77d0d722a6460c414b8232011474d41359de2046600780ef18e2339c7c088f11a16339c638800f172a1bfc32e87030ea600fc0778d0d1662140c09a8d1103d212cc25a872d08d617cc2f88118826b339c638800f01de34345ca86ff0cba182c319854b08d504769208ca681df085c05fc0031bfd003e0078d0a80e7018c0c6400f8b860534020800f00e60f7405f847d13a502fe688800f1a0e01040398ce717c23c5438187530ace0f7405f8f891a1d02fe023802502ee25c2039c00f1a0e31c40208d09094e02fc0238ef11a2205342b3849f17c200c44cd8ca71b9a01340af847d029633cc1f58dad097a13640fd87110c5e04d412b86730d7203bc43c807500e61eb466082490239052e07b814b094e01140708a4d0b8e0afc7028731014e002c296415f9a22127c7cc81ef0bde1abc1b6870919fe1a9420d8fcb198102fe05f80f99de2344205fcd0f001e341c2b380bf0ef63e2205fc70f001e341c6388d0f0bea161c0a68be1006202fc2a584e5076623c453f87611b9a11f415480f717321faa05fc00f1a0e31c40208587029a2f8401884a7008a34244cd8ca71b9a3e6423e87b701ee052c6d68cf3098629343f788f1057a07d44bd400f98e202fc2e18d110436342c68785f519ce2e5438187010ea61d7c1d2800f19aa23bc66040bf81f231c402084a3008e170c0a691cf0596339c0128dcd1d6611f42c18d5502960af405f4091896612d408c404183ba31042e58041008a22dc048404181220f340208ce711c631c46ff85c51f02279423e824702bd07762e5804117c2343463881dd0c620fbc08385c51b75077608381e719aa343463881dd092a0a443a985c51f1e34420f3c09107f2010408183c307960f2431b41dd83ba31c435a81ec812302440eec5c51a2102460ee804103f231c404883d703ce3102048cc7103f2161c02080911b76172c471409180822f8463880310b0e172c6868dff11c62b1c23e824711e20c0c27b82cd0cf6024478d818705b107e6683856703ba1abc35a872b03f20f5c6208d0b068633fc1b681611a1d07e635b870500822f8478a8ce683bb341c2e28d1118e2127c0ee8dbb157e07746208c710b8a34440f6c04103cf2a142e58dfe83bb01045f08c710062171468885cb1a1a37fc0ee8fdd158e3354123817683bb172c6868d0700822f8435786b70e0a07743338ce683bb1cac68385c50b9601046ff8be118e200c4688899119aa11f468581ed1f3233fc2fa836d1a1d05de0af80131d3505c60ee8be0808301042c78c7102e217146738dbb1d6505c62c78041188231c47cf8d11150a1abc35d814d1a1a125401d8977194e05c42d78cf303fa0a7c0f341718b1e01047cf81711a1501060bb83d719ce0104001807f0b8a085c6388eb30f6e29e423e417798e2010400185c51d360c9c673847d042e3aca03fc04100fe006c020817683d33be467341e7852e1cfc35a87531f1e04ac8f68d0683bf10847ad41dd969e33ca0d8c5930a4e145c00b8af5091a13542c89238835b31ec1498cde83532a846bd41a188e626520cec0e509cd06160c281870361046e01f87a6817700f401d907480d334247268c4102ea306405d8c7100d223c4687837306ee0cec1e78d0701da40241488cd50af20efc28f85bf0b6e066c44581e705ca263412a90ed1516114413640bb9a223064620817518e201a44788dbb03d21d2a034cc711c9a002c0ba8d31017634441f3806906760db45f08003042e090c1298975008e0b6a05dcc19188231c401d8d0b0176091c1298cc11f6e19d433f87090e0e2e54673836d079e33fc9128d068177165425480bb06de13d4296811b177e1ea43fc878a817734241b683cf24021164445815f0606008482c404380062f82011ced100b2010c0108023017606a40ce80bb1da206a41b940bb804600847688059008602ec1b6819d81ba2d3205dced1000602ec84f8089019e085c0f581ad033a068463c8c71090a0de41b28c6f0eb636420d6ced10176000c1108059242e06cc1b941a98176427c1b28485183106862268a98833b3b440678003042e07ac63d8c210c42247a0c5ce8d086905ce4558d2082e3341c6888c71031631020b1c56f05a21c2a0b0c7531f11045e3b686050dbe1d6208ac94d0715044e33e869102f6044a07fc3e11ad1039607280471ca903d600186d081cb14f408a40c18346332205ec1c50699025610f83c48057166c5a0402980520c6c10b800317a6172c3278511042e000c0148bd30b7203d405f864f005606b42e585c3063603942ec82690b02085c0018bd3226a02540d480c1017a383464a816081cb085c0018bd3088612fc632821700062f4c2e591350b8604f45c3831f1b2a03fc46381dd0ad203945e58c5b18c231ec78a84ed0dfa1c1435583f703f231b455e885281ff36d46aa851f07c503d6014821700062f4c2e584e909c203fc2c080f50bb100ae014821700062f4c2e5831b0c9e00ac27484e101fe08fc07ac46901e903fe2748017042e000c0148bd309c2170c2e585b904ee03fc2348117102614ec8e78dcd1b1a06da08bc4e90b96011c2e180030bb22c7464a82b081ff085c0018bd30b962e1c08b846901fd045e10b800317a6172c2e1813d118e)))) (q (q (q (ReplayFast.packedGroup 6 0x3c81180dd012e03840798e850ff6013c04082fd03d2259c293860303c61b7474f8af50295025e80b82a3012e3bbc2a480a301ea3bbc06382fc81eb3bbc06381cd1c9a0f5c0c440a3812e3bbc06385490a060db4255845d16d60bf477792350d86207a04bc04f057e1e6c0128503012e028c7718727080e274c40f8aeb11ea28c436789f5114e056434b40ab81560d52051c64d004a3a4417e4097857a013a044c2bf009f013c044864702d2231400b804f0112145c29380c7034e21c407a4089812e022438f916b0146231407a40a3809e231400b84150f7a11a43cf4097809e0a8c044804f118a3bbc05340939856087c62440898a4a013c76385211dde0bf2027c04f001d015e01482c0809f045404b804f0ca639244628117144e045420c809700ae013e4628117144e05c4027836d012e0454051811f1df6106413f80930111047e08a811f012d05c604b811501462314793857e809f025c08a804f023f147428a87a915dd015e15d827e809f045c4628115144e028c2bf80970832152c02791fd003244fc2d2404f88323b84462836f00ae205c680804f01a61c5208bc1151e4e025e08a88c510ba34dc0f688c51a6e028c42e8115010a045c23b809710ba0aec0b84097814604544628d3706da025c042868b102e29bc42e8841022e12a444387950e0e19fc1b085270f8605d44f4815f080e140c11e85fd0de21b3408f8bcb04a2022c82a411f918a028c4208d3703ca108a08bc36d02be13d446280170a5a17bc08b8419110e1a2c3048603117612342b28e36822b231425185a310ba172c08a836d012d028e1ca88c50b5614941b6885d1a6e0f0408a8418812f16ac0d38097118a005c69b885d108210641bc83c106ca000c0af88170d162f4453780a30666115c00580d3146645ac6809077131e3bec12f8265023d028e0af88170d162f44537833308ae2e2204bc5ab0dad024e20c82a9165e07a2044c1a7170a106427a8735012e45f404480190126262c16e8d01102e0aa406980a302ea259a0d3cc930b4611e40128ba30c061762046cc0f18c22f5c65d897f193d013e680824901c2003c185804f170a25fc4178c9f043e331c25185a3034d013e007824906da32fc04682b1198e0ad465e837b068a013c39282190742327c2a58b6e856b168c52642b1843e20ba0e0c39f038220a2157c00f0d9633a406987b9052e300a0becab908ae05f2155c3991b390a860f9861284ff192c370411d9bbe287c5088313023a18e440386f2831349140c44115920a045208bc52b002e06c41c3811682e305c46b7827e808f011c38f417182e2003a142cbc317b60a445e540a981521cf2077c10d1a8e2042054c28701de02a213bc0250b6e16fc3e5426989364502132c18502f109664378827087a21b2129c3150e763a2a126c7730d92096a121c89b10e6110444e423f8c6a02a211eca1910d229243ce8a4a843700b40fd421398621ed2107c39b0bcd082e2cc8ad4832b00fc0ca40ef89d203ba0d5c62b035507fe7ec878c83fb0c8426041fb849a1d920f0c1e10f7505ae00b885d06c205ac19d836e82d70d840b590c1078e0cf41b7418b875a062a0fcc3931e2503ae07586e883eb05e407383e883df469c49641b58e92314c76786ed0d3e06d43d981591d1605141be80fc83db0f0420c41e985ea002c17941e798fa34ac6788c23110e09f20bbc85d001d039e0bb80e683bb13ec27f85d8835f37542438b0682ef01142d541719a6e3b0c513415f80722eec5e6802d1809052e3218daf0add04d63da82fc805700ac6b4411d947e28ec5128dbf10c103e6790822881df14f429d8f6c81d71d247b240bf8baa3c72040c2bf117101a60ab8f1c80870a445e1404181e62172007c06901de02fc03480430102003c0778d0d18e21254620803b008201a47098cf31bb606bc653404180d2003c62080411a12051c021408199aa01a40018c7101de34340078c41008234245f08dff249101a6040806901d634447c880f8810331c4034821701de34340758d1101f212b40078c41008234245f08147010235e466a40818af201742ce4069842e03bc68680eb1a22003c62080411a1201a45f08147010231c46bc8cd50af20aa477485810233006c3c58ad321e1020603480ef045101a66388041001e03ac68880f900d231041e78d0b1a1208846538119052233542bc805d057a147c3cd88fb0102043c43d411981de34340078385188103e6077800f18e2339c620803d1a1a1e4c37f865d01f225dc08e40f9801e3104673803d008203ac6888d0917c2051c0778d0d1eb6124c6388dff0e0e2ad446085bd1f0219cc0ba8ca719aa0174123817105520bec166835081df03ac2e18d1081d703ac001800f188231c414b849f042e0af454286b505a61d4c6838f8f23d903ae020800f17c2161c1d580411a12003c620814718e2127c14b803b04b2341c4748cd501d61e147c74009828e0022048c02d091e13aa007c119026a03e466a814b1a22342c281800f01de31c46868495166202446388c19006e046409a80f70956011400780ef1a1a2b1c123830309ee21e413382cd16aa329433d800b08b9024635a86b10ea61974396846b09ae17cc2f88090829701141ed40f98232003c0778c711a1a03e424a82931f1e1df435c8fdd006e306209ac00f01de31c468684951a1e) (ReplayFast.packedGroup 6 0xdc6108cb1074e212201bc02300060034046809900f2085c123816514fe17d401b803b00c22fec053807c82cb000c10b80b51839028e2a687ed18ed008e006800f0026000c11082550912408c8668eaf014a3bc43469019089203cc1b9898d1e26140458381050db9003600685c5004602040b282fc8047029400685991f210036006800f10023adc04091bb05f90036052800f0006085c0408013029a13a406781c903a2008c64a897911a2059c19d800d224e13bc48182fc801b0f5c006817302f6028c737416789d2004c0118c9512f20724007814d010e257c46988a914c1008e0018221001e07440798f130336029477980230559059600781c91c9a20020afce7d08062df40b7414382860ce20a5c1c51dda367209cc29f03bd04be009855e825b059c2198d5103323aea091cf1302ed0486009855c823f004c8f8411d896e12e465a4117851627bc69c411598ca48ea086c5810c19042624f826881f31e9412a823915ad03d64c18c7281df0384274901700810396096812f0cc903760e78801001d03260648bc7005a2ff2064c02f006a2ef205ec21d0bc902ee63d8d2b1a4e098c62540af8346112c3bf40ab85020bf2053c0e709950296009837681471534610409b8162386204bc01319290236009825481130d8c87640859f82481c143407b8a6602c41cd80bc80ef2eb456781471ead01a600380a480c702ec616405b978a0a445f7405980b60992029c0631466217c51a839b00c6229c03481c100a60b8c16f805900ee234c4c486cf212d01de51a806300d2217c45381c100a60b8c16f80591cda28da02cc90d11a2185428480590d45014e04388f5057628d4453807b0736014c50589c313e20bb409889690d0201da029ca35073618f445389d3021e0fd44fa88a7021e09cc15f8053187223ec4a9407b873618f42208ecf0e8a1d043a1874d0d321b8c6e78767057601ec0ab85d50d2a389c37581bb1ed2351c6fd87e3137604340848f8f02221dd405791de80f7270c4f8810f02620b2403bc2bf127501a6175806900ee0afc4a04077914e085c03680850859018e031864f1d2101a615f82bb005220ca031c8f5114e151404382bf1ae211b202cce7d1cfe0d6420e890080a701b4236404f857e0bac15d804780ae2522015c5d30c7606fc0ac843f04a61dc401080ef02fd009e0ab81b9026209cc15283170c1e184437380688043094c214841b11e5004e009804f09ca014c023851d0a2a00ac27480170c960afc2d28f27088e14e402c802106da44641b583fd06ce10bc6e0802703d1008602c8013009e13a41b78f6f004235ea02cc013009e13943d4802100ed014e029802b1e76013c00984e50f52006427480772231014e009853d0056011c2748017009e147401082bf01ca014c10182a703d1014e29e84e509d209b407c92348057149400940218026013c0108f6f040e0804102802b0a760e42015c01900261494027802100223dbc1008f3b040e313c102806300be016c0238ec700921394274821700561cd400781b70afe2e146808ffb030a0abc86991ee8057004c02784e523ea313c7b781f3008e3b1c28e800b09d2140c6b490c9005615e411f8db50636061c20283e1080e003c5088a1f0c760472015cd69001e00ac0db83d515e23632010c04f057e013c00984e500b2088427480170032011c28a851d0042014c09185250482326c3d084d10c9607a40b28ad90b16160c29d83688043014c009804f0442048c02c80190022011c27284ab1ad214948fa85151d8e1e8479d84d10aca00ac009804f044213948fa84d109d20db40d48525095601fc1ea800f036e15fc141802117220dec549402b802612ac28a84e9002e013c272864b0055011e0098525008d01de8d5864b057a1542023c0130a421fc402740259cfa3a3c179401380ee00941b6801300f6013c2e187af008e08a2012c013095201dc0448d6900220094295836d012e01ec02785c316c215d415e878b001e21741c790b28113004c03b8025002e025c1ea87bd06da0d240bb407b80ee0db40128097035205da03bc2770025011e04b802502ee004c26a81b10aee171414d4013801e004c01280970112029c420885d009e085c211804700ee3c4c77d8b85195a01ec113807f01561ca203dc04f042e009404b8089014e21040098423008e01dc42e8f131df6023411482bd0b9636d403d408d970a36546c6807d00fe02346808249084e316a03bc025012e011c21180130112365442e8379009e085c110815f01362e2c14a8f2500fa3494069885906663fec03b8867025e2be204dc097004a022405384f503d2217416682cf05a20aa472b87fd0a5a002c30481d50f2d011e1b78013804a005c04b885d09560224053836d0026026c0d180c903d2028c21183791082013c0d482290b9616e42e384df008e1cc41748ad9091a0cfc2b2802081470e3c05188e7099e2a9456c40a39a922d1204dc097004a217400b84ab0112029c1b686c315ea159422e800b0a8613c40098379108207a42118e9f1c7600865c88d8d180e2a4c85d829718c231cc63b8b9b0e2e0d0a009c0250112029c04b885d06da0e3c25584f70d4a3cec856800b00260084090809a80f70f7452b4025812e013c0518395004a0db4070807b1ad201e4866835f001e2004079819b058a04e430e83808147)) (q (ReplayFast.packedGroup 6 0x171428881970332464c15b808d004e028a012c59903de002c011814f010e165c2c981710026038c00f8205135628d431f83170dde375c297877303e637c405886f70d0a17bc063828f1822216c37d8ea1091e019410e850f06ea131c06440238b2e164c0b88601004616640f7801f01c628d44d5852f0402002c2c385ef10fa44dc519863d02a6009418b8c1110b6029c37b86ef091e02c47c186851bae036410d825a804b18f421e8e791cca3a7437b86ef091e1c8c6eb817f039e033429a8ed906b21c6c123802482ff39e43778dd70dee1a1437986d91cca02c47c18ea10df61dcc0bd84f30539054e2cc809183de283a011c59903de283c10285990b26165c00f80e3146a26ac0b8800b037239e437b86ef0d3e375c01180cd1db208ac0c3817f1c5201740a991930119008e10285990b26165c0718a3503de007c73c86f70d3e18fc4d5820902e214bc1008587004602446e4818303990246050897d05ce281c5b188b2804739e43778dd71be2076c3b980b103721bdc34f8ea90e461a1437c863f07323cfc3728d9d076229ec732862909da027c04e8323012207f4126859f0bae09d40118570840b166400588f4840316644e941ef80c2014a0cdc4ad07aa1672094c411002d02be0cd80ae8227004c094409183b2024201ac035022503a612580e883db087c3fa41e5982a0e9460e41378f06332a06bc39b026e035a0f1c159087a116a0efc39b1c1646120eac021141203f2079c5e301e50496073812482bf151c878411d9df6057a08dc11b189103263b1875d0e0a197426b84b7023a032419b4195850e0a2400d9000831b06c488540c5860a02c406241519162252c03680f0823722a400740638236065403141418c420542096c14119dd048e0288a61031a363200bc0170259007600e812283a300740f74053803a014a03fc01d00fd073e00e825882ef00740bb41cd803a1462060c0170181072600e8d7083830074420414f803a053a0dfc01d0c3106ee00b8d40836b007421141b1803a0cc20d5c017077506a600e8d36834f005c42741a3803a289a0c5c0170f01062600e8f0a830f007454e4185803a43ca0bec0170b3505c600b8af482df007441a416b802e204a0b4c01d10b9059e00e81d482cb007440e4145803a21420a1c01d109904ce00e882c820b007442140fd803a217a079c01d10b103c600e886881df007441740e1803a206a06fc01d107d037600e886281b7007442540d1803a2192067c01d10c1033600e886a814f007441340a3803a2152046c01d10ad005e00e8016801b0034768403f807e17d40a140818a9a0082034c03101a601a42ab407988de29b2030c0610b8613a400b80130b8a19ba030c0130aba13a400b80131a663692028c13d0d960a5c6e9404f880e4732023c9af041626aa020c11f0043008451a402b85760afc0234021915e00ac010879b0082333c47e804f0662276c0288cf6809f00ac433802100821e6c66780cc805702040154041809e00ae015800b0f36291c50b8641003a219c0108a4311fa05646678b7b12f200ac29591710dee1bb41b982e706b210ac501402b803a219c3cd8a47142e19040e3802114860f7c52585d3087645c44798e691c3a1bdc281885d080e1bb47a5837706e60cec1ac836306ca22bc2128409074603c451e40218042292c2ef8013047500860208021142e00ac4574021a3120082020cd5f00430084020800e8043219c03c8a170042292c75b806080f3344c06e402190ce22bc007800d07be037c01040618102285c52383df0ab2276c47e88af0bbe0034099818b14790106067816a8057003c010c1bf0c760c5c37b869f0de61a6447e8021146a1e6c523817d13b50086010879b146900860df863b062e1bc43b386f70e9223f45238c53146a102451e80610056290c219802100821afc42e4061837e18ec18b86f70e9223f46298409147a28d417f80a110ce003401086bf145610cc0da8a42804306fc31d83170dee1bb43a488fd00c200840508867001a1afc6448a4718a628d42038409147a10cc90086bd148501860df863b0bde0c3c18b86f70d3e23f43f38aeb148e11040c08e7f140500861bc81bf0c760c5c37b86ed11fa0184523839d15d61c9452187091d163f540104061837e18ec18b86f10ece1bdc3a488fd18a628d42038409147a169c0158a4306c23ccc1d6843880571d2462986ed0d3e06fc17f81590f6600ac0a280d101f900de6938d290bea3482011c56b0ada030a00ec0e1001b004c1bb800d00260dca006c00d011a004c007814d0a02026401b8173003a43ac001800d00261224011808d01321b742808081219a408c007824700c20b9c56f82d5020a36341d180790f12405c077821106c2115c4664079801a004c011808d0a0202640308adf05ce1224811800f029a187473080f324760d840d586a280c3008c001800d011a08840098081048a01e417b401d8046000c006808d0442004c0408061003a091203cca6923610186006800300f2004c24480db001e05340b982e705ca3dc41da84490f8500de0118003001a053400987ab0442085c0078247006e31e462d8c7d18f612e480180a2806f004c001821700460034123814d006e349c6948c1f1502348201bc0030026008c10b8037184602d469540378046000c006814d00261eac1108217048e) (ReplayFast.packedGroup 6 0x404003403399e207dc6598b950dfa196401980110886242c08b40339a3e33f46d683e706023462003c0051a3e31f46c68d9519e231340328147220e3e0438180510e6e01cc4748cfd08163462002c03303d631f40098005001e308c0098c7d16da36345f68c4d01a6001c10b805103a6065416182cd026d001e1278a990466427435b8007021e19c40374033801e00440098001010234a2017cadf005d00c609e8b87066e1e3c38184731d6100be1548194805b00440bb400d80fe004c004c001001200b42c3800d005e2ee403e8991182e307401f8f81181e08641338c0c805f00b4004800d0526161c00085cb0062264466e802f1e4900c62e5802d001200341498031042e106441282a904ce0b0412a80288063002401685cb00022a64358865d0d661d7c24d827d19da368c5598786805b000401685c50062172c0f3403197da392c694802f812a003a016c009126e000424d8bb91846170440b8d4b0d6e1c148268335182d002600485c50201002600080091eb22b3c127802d182a366435a875303c900b60008c13048e26440858267182e228c09c8c0c8013000412785c11c960404004802f00f900360078001092e24dc0f886b10cba1acc3af80091c9600342a687ed0a1629bc03c400d801200047258587183e00dc32a40098002002467585f517ba00c460b8bb103423a1a004c0390002125c19b8a6b06ea1c0c123824f18261d4c70482cd03c900060048beb00fe0002004cc21001231ec31080651792349c0068da10d6e19f4034800e801b00346958001192a00246938c210c3602f46588267035a050a006c00d001201945e48cef025a32540198d2b005a32c401e80490076348a024c2d5009100ee000803b19be32541238c7b023a06cc70d8d05175e345a024c2610f1500f60048065179204b464a8247213500b6610800900ca2f240168d268077042c58d403398f633bc5ca86ff0cba00240328bc9025a32547598d27000206b42da8098801b3bc40004009801233bc01985c318f634ac5ca87070d7200340178cdf035a3f7410b81d0805f3254123810b03d20aec451400d802200246778c7b172a1c1c35c85c3093a34ac3cc8e530f5a085c0d68cb1120e0b2a004c0011c9634746918c7f001e186c22b879b01a100060048d2718f600042e18d2b19de00345f58c4b2132308401785cb00ed00be6c287070d26426414b807101424702004c00116e600346778c4b17d647ec38386b9001234ac8e28c7a801300342698bc918f600045b9800d19de312c8fd87070d722fac0178f810e7e04fc2bc8001001a2fac610810b005a2a2c6584001989600345f5802f18f600146938621179200f40008297027e02ec695857900ba347454f8d170a3e384c0768cfb0012107c024804d19620aa42308e3102be1e2a004cc4b0076348a000c03d001a31ec0028bc91a4e312c5f5802f0e7e1adc3488671001234740008b2c801302a40068c7b000a2f246258beb005e349c39f86b50ea600f40f68cfb001a2fac62580051a4e00240648d1c807b00346258beb028e347405d803c819300143108d27189600345f5802f0256345c6cd913d196102ee63d8c4b052e02a201ecc4b001a2fac0a38d1d1a4630840bd8c7b000a2f2431085291a2e0f2401e40a98b8a34aa01ec00d179231ec3108beb18962ca40e48cdf11d208a2002cc4b001a2fac00281470b963472002cd230022312c2e18d2b052e129c0068beb059632c410c8a850d6e1a44002803b82f63082006c03b12ee32c4001803d1a3a089c10b80a9001a33ec05d81b12032442c68b829f12a100ee6258c7b0076000c1138d270152003467d8217027e4292054c003044e085c06480ba807b053400182171896349c63d803b007a1c1c35c81410e7e2a1409f80a91a5500f66258c7b0076349c0018217007a00347cf8cfb1a560a5c85240c998f633bc3bc8f81027e02a62bc81b102160a3201eccef189600f46c28d2b0b82349c5b983368133099c658402d897200b477c8cee8023048400882bb023e192c07284dd09c2170c2e5831b033a044c04c82df0152003c19781b705d6004c91791e71b190266325801102260aec072811f00ae068c0074019803e1f7a008c121023e0444270814d01b2039400781a3036e172c2e180e30a6e14f426e84d30026033489a8011175200641b981b30fee0954073903d1fd2026426582e521c639040b54019827a0d546c684c90246374c14190bb01e9004608f80e5001e068c09e9135036e038c29b853d0c56004c00c801b00220d546c684c900a2374c0d790bb019231cc4c187f722562552008c01b0032004400780e500260dcc0d9836b0fee09548768fe921c6049a066c5c3023e2e64066850d00b2074a088c64b0225039632885cb02410366325812e819b047c2e440cb913a05140368934819342b430f9034817317d433040a780062f9a051c02d00ce197a048c11101963d7c07286c0811b02c40ab8155049901d6276808b005a01d432d866d0d8a1ab413d823080c3007c3da4027803e2b52011c061036a002c009801f0c86050c46f89d9004618342ef89d6804b05dc00e8d591acd008e05081e2803f18043c58599012216640f7800b0046053c2cb859302e2190c02e801f01c628d44d5862b040218fc18b86ef1bae009405380cd02ca02e476c81f30456))) (q (q (ReplayFast.packedGroup 6 0x1862a38f47069606aa02bd1cd082a283a025c19102b6057406b80a303bd00de2c48f888057004402b8916804f1a740034025816614c431f81c305fe1bdc37786f50d0a1c8c3b582ab0706463403384b70a0e141423a84d70ba21d5406186590b3e0d1a003c0070f36274a003c14313a60094003807b004200444ec801305e2028446f89930fc21f7402540258042276401289c90152001c015802711a900ae010802513921b6c37a876b0dee1a1403089d90c7a3ce4137820f0df63e143d180371139009e00380251392008403089d91cd219e44e9899d111e10ec20489990252265a012c027004a00fa013c2ed00f5009615f89d9038a008431e80610022004c0008505004e0c1429980b1010a00942208ecf00562a0c04d87410e9a371404f809d1bae1f143e0808d0ee6024444140258042009c29982bf13b218f403088c9004a1b543b787730542154a042c2eb00f5009e003807b004e0bac46a4027857e276422080071246223c03680a6804b008403089d90e923b3c46f400780f6021c00382eb004a276422088de804b001c03d82ed010e0bac0128242800f2764003802700161d440434027800e004c0134007802601ec1408085010e44144e990c900f6004c06088090676001c1ba40a9a36601d2042c0211392021c4ec801313a602148d9843d00ea028610589d6810b01ec04280a1220a021a050c8df1392274c094802100c227640e8889906562752043c9d9004202a415d807b010e02844de82ed13b20084054cea5139102864ec80211bda021c050874d0df20afc92789c881431d3437c87470d0627640e2807b00420184493889500da3bac5438d9d015a27244dc82df05d6151c4da826b243e236a043c9d9004201848c5807b057e021c17689d9004237b43a38683038a02844ef80cb05550286010807b05be271c4ec8ded0e821ce40fc835908560d844f5408780f60afc17582df13b200846f687410e721d1c0e2808711ba028447081f906b20d8421588e481431a0c0df82aa810f0afc03d82df13b200846f687470d061d0439c825700c2021c49480a1138202cc7758896814307e41ac83611d162712043cded0e861d9c6e787410dc6071431e85d5030217e43758f691a8e37ec117827916ea1b1a042c2f111bd01ee008895e80e7007c3994061828601cc8b98aeb13ae018477789c880c300cc01f80132376237c129835906e500ce06380a4805714cc2208e5a8053004401d807c804701f4082839912f900460098001002200fc28480208023004c00582470046101c0308085002600442f0823a80230044005824705e5004600982e30046101c0198247003e461c14c802b05760afc01484d303a204cc008893100f6248a042c0130016091c321801f00a61ed2030c64708d20182011c0130046002c123801f0109008e0198022810b191c10940338016091c00f8033095e091c02780131759013e00580550066021a01fc8b1004b01d4524804f010a281401f80a1015201d452480f1004a23fc16f85a112f502a64ee801300ea292401288ff03120b7c0878bad12f502160508919014200fc07881bd057627ec34d89dd058600fc03a8a4913f609cc87a8a3f082602145f840a1807e03c40de80751492008450c863f165628fc51b840f239900fe01f8a1902a22774010863f00ea292415e89fb026242fc01288fe8117395c016407581e20084035c39b001d01260788021073619e451b840711620544024404b873618f422f87470ed61a0c3a086e31bae1d340ac843d038a0c1429980b1018a09746f8820f013637147c28e5b009612e4045809f091e024403a4049809204ec010863d01e206f40098e690632035472e814b0de6064c0588a2d0d3226cc0a4810702f623fc698917f07a60d2c03583e706ea0d8c0be406b8a8e0cf40d54049804218f405b8a3f0cf2391450c803f857e054201bc48f00d607ea012c00b1abe28da006c013192a015404382fd0066257a004c0130002003c01f80130002003c0248009001a33b4012801300023d6453540258b8a2982004c0130002003c010854d0b8a00dc00440118022009204cc01103a9025e00880f280430044010402b802200aa04ac01102290076008801c80a700440294083802228d2040c011129101f6008897880f300440e040778022266a039c011036901c600882ca80df00440d440698022110a032c01102d1017e20c8f81010608b465140559de20292028c0130002170c60f800f009300440404009983e34a4009800118f2002402280490526136c66e8d1501ee159c69080511532085c20c82a900aa02bc02f826480a3004c00081610d6901260228c1f1a52004c00087db1b261ad43a991391a2a0f4474d8d21074a3372004c0091a36004c0008f5918f2307c6948c491016403c35b80351a4100260048c78807f00440408c78807b0a5c00240098012004c00040099a52140c60f80091a4202e4624403b8a9a0002019c00b0066191c61880130f6900ce0198013001607fc32182bb021a3632019c0a507ae0f4419e80131c4229a4005803305c619243f4860d0bba19ec04b91e70316222c2fd40338016004c0ff400786c200b2002c007000a00cc2c788868067004c0008c7d006633c2003c00519e231f4003821700260004019c27d1845001e2e5801318fa3634002803317da) (ReplayFast.packedGroup 6 0x2c63c4023801631aa00fc00b185500760058bca802f002c63e400d98b6002e009801700aa002c003800d008e3c9410f8055000e008c00a8376802f0034003801d0b86002c0238025104a087c021400d802e003410b8007003e0154008800b1f022e2a006c00d000e00960058d8d0b86320200fc00d000e005400f80550047002c028401f802a0034003800b1901003615f80470022001c10b800b003e003402a819f00aa0044003800b1b421adc3828f5b1715003600f8011000e085c0068011008e018c56386b70e0a002c7ad8ba6803f008c02a8047000e00941498bed0026007c014800e803f008c0088007004a0a4c53e84db008a015400f804709a608a4013866b19f90096003802300aa009400580471e49009e009825504be0c2432b857b015600cc0b340258026008c02a84db0022368435a87530016338400083af1f12336a011c025042e001c00f804700222ecc56386b700460a4426980130022046c03e40238016011c0118bda804b001c00e804709a608a40098255004a080c13081e0804b001c00f80250522011c003801f003a012c269822909a60044023866b0d0d0096023800b17b6004410b804717662b1c35b80238016004466c8c151872336c0a38034801b3e04006401f8012001c2e2801d80163632006c00b008e016a005c00b057e0034005c00b002a0074033802a803b002c00a801b805e009a006c00b002a011c114801d001a118415480150af212b400d805d06b604642ce401d8016005402382290552011407b800904ce3a6c6e5804e801b002c00a8047000e08a41548013042e00445d980490d5e1b14006801d001600540238007045223a4154801301f2095456f823715160a1c23d857d01f6100418681a707c223ec04189fd0e5e007c1b881731cd1007e005801500261ffa00ec011001600540238013042e2ecc02486af0d8a001c11482a9003a00360f4800d0586000401e8c371f362fea00ec2a908c2004c07c825504c21e2200dc01f0335003616688a28017075c00d8009002200c42418f1b1b6a0b3400e8e57001a002c17082e500560f7403e8217111a1f54082897d004625b44c48025150d007600d80311e3636d42418011001200b4006800b05c20b941ee896d00fa2624082902b003a09bc519400d8062003401b802a809f35542408f1b042a0acc02c400d803600dc0188f1b059a0afc006403783ea006a018c01b0026015424e82a9006e00440238001002e2eec30b813d0bea00c201bc0470036013c5dd800b02ea085c00880070026015415c849d1a961ad43a98057000240d46d18f8107fe00dc65d80e9182d015e02a800901ee01946488124809f006c0038013057207d402781ca8037018400880570b86011c03185bf00ce442c2c0801b0f22017a033c2a9004d018602b85c300c215e4023822908c22a2c16685c3008e08a41ad801b055223a400885790b7e1e2c28f855115a60d5c34384af1c9a022a030c5c500af00440038047173a1b2c01e8f810126085c0038047007a1b2c6e9890700e101460c78d28808f01fc023404b803e2a7a023c0470096015c00a80071902004c000858f00a20f14007405792160632025c04700260054003858f0002298401e8bfb023602d2023c04700fe0044003858f1f022e9a023c1b10b1e005c11a807f0b1e00440b68006805f004c01740418a0a153a013c419002f005c7778011122e011c00b804100de251c01f88cb004e0b7c49c40478022245c175801792821e6c0208017128e0204077839b1101005e0378afb002e251a020c885000e01040058057010200cc0b780471cee1bdc34f88cb0c86004c03992311289011e0198946808300441768916805b00b449282bf134a0184009806701b6010446c91b300ea3a9421e8046808300444ad806105e20b9401f802d124a012c020806d1346036c035806911ad01ae8d988d88097036c03389ab00d6001c03689a30f3a1f643eb91850e821b8c0ba802d124a0af44cf8891009602fa035c02d124a0e6c03b81c500da04a400382bd00d63a9421d89ae80ef26b4204889280db00b415f892480d7267c4d089a901d63c7a033c02d00822492016c217005a224c492806d01b500b6033802d0c9e000c00382eb124a0c6c15d806b0832170c36581f51e4901ae0018007041a0be40bc828480d30e6c01340678022256a016c02d00c326c43cd89aa805b00844d5805701b600b43ce801711b100b602b80db073616340098e69087a26cc10589ae803b11a4009864d1c9a04d200ac0150b96473200ac0150022018200ac5c300d601a42dc85c70026005415e8adf00ce172c03b82f701f2393400e40158b9600b4253809502c6005408180fe80d7001c0168d8c80d3171c03485cb005a0b9c0038d8d0066004c6ae810d1afa0f841f94069805a172c63a8c45007a001a033c02d0b860afc15d8069011e001a016c4a700e200b4008806118fe392c01984691abe0bf2016ce4b0b8e118c00984a71de2473c0168f13131a004c12a81dd160e482c0dd85d880cb004c56f8b1680c301e400740498212352a004c04900fe0022024ce4b01490096012902e802f00840358017019e1024070401780d603f420384550026015c0e3801101c2037c005813b150e012437b8749002e03747b280651e960dcc03083650111015e02b8097001d)) (q (ReplayFast.packedGroup 3 0xe0088003003a00140c24001800a001c10b80110026000400780150b86088c1138023002e3654006801d007201347fd8271001600140ec831f09a601f4004802912d5002682e802100821bf2002c00f0b8600ac0098001048e001400a8023002e000c0124005800a002400980010032009c01f4005800e004c0008005048e007c00d80150b9605340118cb9044a1b2c01081470bea103422a83e700a6283c04c8e688037001c015801b1b1900ae01585c3001d00ae0098001001e00541238023002e089c012c039004e00863c784731c6d003e0108025002600ec0074029897636c2005c00b0349009e0058e42804b) (ReplayFast.packedGroup 0 0x182bf0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26585 : (runProg 6 (evenMask 217) (s26585,get4 s26585 0) p26585).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6113 := (m.poolC false [9, 23] [30] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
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
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h42 h70 h76 h82 h88 h90 h92 h94 h100 h102 h104 h110 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u28 := (R u92 Z1394 92)
  have u30 := (R u94 Z1500 94)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26585 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4578 u36 36) u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z949,(R (R (R Z5665 u36 36) u42 42) u100 100),Z949,Z949⟩,⟨Z2238,(R Z6899 u70 70),Z2238,Z2238⟩,(R u94 Z3210 94)⟩,⟨⟨(R Z190 u100 100),(R Z4921 u76 76),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1274,(R Z6004 u104 104),Z1274,Z1274⟩,⟨(R u113 Z2531 113),(R Z7224 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3394⟩,⟨⟨(R u65 Z450 65),(R Z5165 u42 42),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6288,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2745 113),(R (R Z7541 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3635⟩,⟨⟨(R Z695 u30 30),Z5394,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z2001,Z6596,Z2001,Z2001⟩,(R u113 Z2956 113),Z3861⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4754 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u92 Z1004 92),(R Z5737 u42 42),(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2304,(R (R (R Z6957 u24 24) u70 70) u88 88),Z2304,Z2304⟩,(R u127 Z3252 127)⟩,⟨⟨Z261,(R (R (R Z5002 u36 36) u76 76) u100 100),Z261,Z261⟩,⟨Z1355,(R (R Z6076 u70 70) u104 104),Z1355,Z1355⟩,⟨(R u49 Z2551 49),(R (R Z7307 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3458⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z5207,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6350 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u102 Z2793 102),(R (R (R Z7561 u24 24) u88 88) u110 110),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3684⟩,⟨⟨(R u79 Z747 79),Z5443,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6656,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,(R u63 Z3037 63),(R (R Z4010 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4791,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1072,(R (R Z5779 u36 36) u100 100),Z1072,Z1072⟩,⟨Z2364,(R (R (R Z7088 u24 24) u88 88) u104 104),Z2364,Z2364⟩,(R u63 Z3274 63)⟩,⟨⟨(R u79 Z335 79),(R Z5050 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u92 (R (R Z1441 u76 76) u90 90) 92),(R Z6144 u104 104),(R u92 (R (R Z1441 u76 76) u90 90) 92),(R u92 (R (R Z1441 u76 76) u90 90) 92)⟩,⟨(R u113 Z2622 113),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3505⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5270 u36 36) u42 42) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1765,(R (R (R Z6388 u24 24) u88 88) u110 110),Z1765,Z1765⟩,⟨(R u127 Z2847 127),(R Z7826 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3758⟩,⟨⟨(R u15 Z765 15),(R Z5524 u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2131,(R Z6731 u82 82),Z2131,Z2131⟩,(R u124 Z3111 124),(R Z4197 u90 90)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4862 u36 36) u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1168,(R Z5847 u42 42),Z1168,Z1168⟩,⟨Z2479,(R (R (R Z7188 u24 24) u82 82) u88 88),Z2479,Z2479⟩,Z3323⟩,⟨⟨(R (R (R Z402 u70 70) u88 88) u104 104),(R Z5107 u90 90),(R (R (R Z402 u70 70) u88 88) u104 104),(R (R (R Z402 u70 70) u88 88) u104 104)⟩,⟨(R u94 Z1529 94),(R Z6212 u82 82),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u124 Z2684 124),(R (R Z7500 u24 24) u88 88),(R u124 Z2684 124),(R u124 Z2684 124)⟩,Z3579⟩,⟨⟨(R u79 Z645 79),(R (R Z5333 u42 42) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u102 Z1899 102),Z6534,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R (R Z2910 u88 88) u104 104),Z3814⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5567 u42 42) u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2185 u110 110),(R (R (R Z6799 u24 24) u88 88) u104 104),(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R u127 Z3154 127),(R (R (R Z4383 u36 36) u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4638,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z961,(R Z5689 u42 42),Z961,Z961⟩,⟨Z2249,(R (R (R Z6910 u70 70) u82 82) u104 104),Z2249,Z2249⟩,(R u94 Z3218 94)⟩,⟨⟨Z194,(R Z4941 u76 76),Z194,Z194⟩,⟨(R Z1283 u90 90),Z6022,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u113 Z2537 113),(R Z7256 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3412⟩,⟨⟨Z460,(R Z5174 u42 42),Z460,Z460⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6300,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2768,(R (R (R Z7547 u24 24) u88 88) u104 104),Z2768,Z2768⟩,Z3642⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R Z5402 u42 42),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨Z2019,(R Z6604 u104 104),Z2019,Z2019⟩,Z2972,Z3875⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4764,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z5764 u36 36) u100 100),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2318,(R Z7029 u70 70),Z2318,Z2318⟩,(R u127 Z3256 127)⟩,⟨⟨(R Z272 u38 38),(R (R (R Z5015 u36 36) u76 76) u100 100),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u92 Z1369 92),(R Z6104 u82 82),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u113 Z2572 113),(R (R Z7314 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3464⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z5223 u90 90),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6366 u24 24) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u102 Z2798 102),(R (R Z7565 u24 24) u88 88),(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3691⟩,⟨⟨(R u79 Z751 79),Z5459,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2107 u42 42),(R Z6676 u110 110),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u127 (R u124 Z3051 124) 127),Z4030⟩⟩,⟨⟨⟨Z88,Z4796,Z88,Z88⟩,⟨Z1082,(R (R Z5785 u36 36) u100 100),Z1082,Z1082⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7092 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u79 Z344 79),(R Z5059 u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1470 u30 30),Z6164,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2633 113),(R (R Z7409 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3524⟩,⟨⟨(R Z586 u28 28),(R (R Z5274 u36 36) u100 100),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z1808,(R (R Z6396 u24 24) u88 88),Z1808,Z1808⟩,Z2855,Z3762⟩,⟨⟨(R u79 Z786 79),(R (R (R Z5532 u36 36) u90 90) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2164,(R Z6749 u82 82),Z2164,Z2164⟩,(R u124 (R u92 Z3116 92) 124),Z4206⟩⟩,⟨⟨⟨Z147,(R (R Z4867 u36 36) u100 100),Z147,Z147⟩,⟨(R Z1177 u88 88),Z5930,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2505 u104 104),(R (R (R Z7202 u24 24) u82 82) u88 88),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3327⟩,⟨⟨Z406,(R Z5120 u42 42),Z406,Z406⟩,⟨(R u94 Z1536 94),(R Z6232 u82 82),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2700,(R (R Z7526 u24 24) u88 88),Z2700,Z2700⟩,Z3595⟩,⟨⟨(R u79 Z656 79),(R Z5356 u42 42),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u102 Z1906 102),Z6546,(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R u49 Z2921 49),Z3826⟩,⟨⟨Z885,(R Z5577 u90 90),Z885,Z885⟩,⟨Z2189,(R (R Z6803 u24 24) u88 88),Z2189,Z2189⟩,(R u127 Z3165 127),Z4458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4698,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z966,(R (R Z5711 u36 36) u100 100),Z966,Z966⟩,⟨(R u124 Z2271 124),(R Z6937 u70 70),(R u124 Z2271 124),(R u124 Z2271 124)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u65 Z232 65),(R Z4955 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1296,(R Z6042 u70 70),Z1296,Z1296⟩,⟨(R u49 Z2543 49),(R (R (R Z7274 u82 82) u104 104) u110 110),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3418⟩,⟨⟨Z473,(R Z5194 u90 90),Z473,Z473⟩,⟨(R (R (R Z1627 u24 24) u28 28) u30 30),Z6316,(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R (R Z1627 u24 24) u28 28) u30 30)⟩,⟨(R Z2779 u38 38),(R (R (R Z7551 u24 24) u88 88) u104 104),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3651⟩,⟨⟨(R u15 Z732 15),(R Z5420 u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z2028 u104 104),Z6624,(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R (R Z2991 u42 42) u60 60),Z3885⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4776,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1048,(R (R (R Z5769 u36 36) u42 42) u100 100),Z1048,Z1048⟩,⟨(R Z2342 u110 110),(R Z7050 u82 82),(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u15 Z308 15),(R (R (R Z5020 u36 36) u76 76) u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u92 Z1376 92),(R (R Z6114 u24 24) u88 88),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2594,(R (R Z7318 u24 24) u88 88),Z2594,Z2594⟩,Z3489⟩,⟨⟨(R u15 Z518 15),(R Z5231 u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z6373 u24 24) u88 88) u104 104),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u63 Z2814 63),(R Z7617 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3704⟩,⟨⟨(R u79 Z757 79),(R (R Z5469 u36 36) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2113,Z6712,Z2113,Z2113⟩,(R u127 Z3062 127),(R Z4078 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4825 u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1098 u24 24) u30 30),(R Z5819 u42 42),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7104,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3298 127)⟩,⟨⟨Z357,(R (R Z5078 u36 36) u100 100),Z357,Z357⟩,⟨(R u94 Z1480 94),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2645,Z7481,Z2645,Z2645⟩,Z3538⟩,⟨⟨(R Z591 u28 28),(R Z5292 u42 42),(R Z591 u28 28),(R Z591 u28 28)⟩,⟨(R Z1813 u100 100),Z6412,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R Z2883 u24 24),Z3767⟩,⟨⟨(R u79 Z793 79),(R (R (R Z5543 u36 36) u90 90) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2171,(R Z6762 u82 82),Z2171,Z2171⟩,(R u63 Z3125 63),(R (R Z4274 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4888 u42 42),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1235,(R Z5964 u82 82),Z1235,Z1235⟩,⟨(R u49 Z2515 49),(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3357⟩,⟨⟨(R u1 Z426 1),Z5144,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 Z1546 94),Z6244,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u113 Z2727 113),(R (R Z7530 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3615⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5375 u36 36) u42 42) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u104 104),(R Z6556 u110 110),(R (R u102 (R Z1973 u70 70) 102) u104 104),(R (R u102 (R Z1973 u70 70) 102) u104 104)⟩,Z2935,Z3832⟩,⟨⟨Z889,(R Z5591 u42 42),Z889,Z889⟩,⟨Z2198,Z6813,Z2198,Z2198⟩,Z3183,(R (R Z4514 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4740 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z973,(R (R Z5716 u36 36) u100 100),Z973,Z973⟩,⟨Z2295,(R (R (R (R Z6952 u24 24) u70 70) u88 88) u104 104),Z2295,Z2295⟩,(R u127 Z3248 127)⟩,⟨⟨(R u65 Z239 65),(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z6062 u70 70),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u49 Z2547 49),(R Z7285 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3434⟩,⟨⟨(R Z484 u42 42),Z5200,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R (R Z1631 u24 24) u28 28),Z6332,(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u102 Z2789 102),(R (R Z7556 u24 24) u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3666⟩,⟨⟨(R u79 Z743 79),(R Z5426 u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2040,(R Z6636 u104 104),Z2040,Z2040⟩,(R u124 Z3003 124),(R Z3994 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4785 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1057,(R (R Z5774 u36 36) u100 100),Z1057,Z1057⟩,⟨Z2347,(R (R Z7082 u24 24) u88 88),Z2347,Z2347⟩,(R u63 Z3267 63)⟩,⟨⟨(R u15 Z320 15),(R (R Z5039 u42 42) u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u92 Z1425 92),Z6132,(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R u49 Z2598 49),(R (R Z7398 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3496⟩,⟨⟨(R u79 Z550 79),(R (R Z5248 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z6380 u24 24) u88 88),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u127 Z2837 127),(R Z7753 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3733⟩,⟨⟨(R u15 Z761 15),(R Z5513 u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2121,(R (R (R Z6717 u24 24) u70 70) u88 88),Z2121,Z2121⟩,(R u124 (R u92 Z3106 92) 124),(R Z4110 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4849 u36 36) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1150 u24 24),(R Z5842 u42 42),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2466,Z7171,Z2466,Z2466⟩,Z3318⟩,⟨⟨(R Z378 u24 24),(R (R Z5092 u36 36) u100 100),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1490,(R Z6196 u82 82),Z1490,Z1490⟩,⟨(R (R Z2672 u36 36) u60 60),(R (R Z7496 u24 24) u88 88),(R (R Z2672 u36 36) u60 60),(R (R Z2672 u36 36) u60 60)⟩,Z3566⟩,⟨⟨(R u15 Z622 15),(R Z5313 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1871,Z6432,Z1871,Z1871⟩,(R Z2906 u104 104),Z3799⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5547 u36 36) u90 90) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2178,Z6791,Z2178,Z2178⟩,(R u63 Z3140 63),Z4327⟩⟩,⟨⟨⟨Z173,(R (R Z4914 u42 42) u76 76),Z173,Z173⟩,⟨Z1248,(R (R Z5976 u24 24) u88 88),Z1248,Z1248⟩,⟨(R u113 Z2526 113),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3375⟩,⟨⟨(R u65 Z441 65),(R (R Z5152 u36 36) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 Z1550 94),Z6272,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u113 Z2738 113),(R (R (R Z7535 u24 24) u88 88) u110 110),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3619⟩,⟨⟨Z684,(R (R Z5379 u36 36) u100 100),Z684,Z684⟩,⟨Z1977,Z6572,Z1977,Z1977⟩,(R u113 Z2947 113),Z3847⟩,⟨⟨Z926,(R (R Z5613 u36 36) u100 100),Z926,Z926⟩,⟨Z2217,(R Z6886 u70 70),Z2217,Z2217⟩,(R Z3201 u30 30),(R (R (R Z4562 u36 36) u42 42) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4586 u36 36) u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z950,(R (R Z5669 u36 36) u100 100),Z950,Z950⟩,⟨Z2240,(R (R (R (R Z6903 u24 24) u70 70) u82 82) u88 88),Z2240,Z2240⟩,(R u94 Z3212 94)⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4923 u76 76) u90 90),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1277,Z6008,Z1277,Z1277⟩,⟨(R u113 Z2532 113),(R Z7225 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3395⟩,⟨⟨(R u65 Z452 65),Z5167,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6292,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2753,(R (R (R Z7542 u24 24) u88 88) u110 110),Z2753,Z2753⟩,Z3637⟩,⟨⟨(R Z697 u30 30),(R Z5397 u42 42),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z2002,Z6598,Z2002,Z2002⟩,(R u113 Z2958 113),Z3866⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4757,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u92 Z1005 92),(R (R (R Z5761 u36 36) u42 42) u100 100),(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2314,(R (R (R Z6958 u24 24) u70 70) u88 88),Z2314,Z2314⟩,(R u127 Z3253 127)⟩,⟨⟨(R Z269 u38 38),(R Z5008 u76 76),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1356,(R Z6080 u70 70),Z1356,Z1356⟩,⟨(R u113 Z2568 113),(R (R Z7310 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3460⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z5208 u90 90),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6352 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2794,(R (R (R Z7562 u24 24) u88 88) u110 110),Z2794,Z2794⟩,Z3686⟩,⟨⟨(R u79 Z748 79),(R (R Z5444 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2083,(R Z6660 u110 110),Z2083,Z2083⟩,(R u127 (R u124 Z3045 124) 127),Z4018⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4792 u42 42),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1074,(R (R Z5780 u36 36) u100 100),Z1074,Z1074⟩,⟨Z2401,(R (R Z7089 u24 24) u88 88),Z2401,Z2401⟩,(R u127 (R u124 Z3291 124) 127)⟩,⟨⟨(R u79 Z340 79),(R Z5053 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1447,Z6148,Z1447,Z1447⟩,⟨(R u113 Z2623 113),(R (R Z7406 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3506⟩,⟨⟨(R Z562 u76 76),(R (R Z5271 u36 36) u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1783,(R (R Z6390 u24 24) u88 88),Z1783,Z1783⟩,⟨(R u127 Z2849 127),Z7852,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3759⟩,⟨⟨(R u15 Z766 15),(R (R Z5525 u42 42) u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2133,(R (R Z6734 u24 24) u88 88),Z2133,Z2133⟩,(R u124 (R u92 Z3112 92) 124),(R Z4198 u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4863 u36 36) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1171,(R Z5849 u42 42),Z1171,Z1171⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z7193 u82 82),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,Z3324⟩,⟨⟨(R (R (R Z403 u70 70) u88 88) u104 104),(R (R Z5108 u42 42) u90 90),(R (R (R Z403 u70 70) u88 88) u104 104),(R (R (R Z403 u70 70) u88 88) u104 104)⟩,⟨(R u94 Z1530 94),(R Z6216 u82 82),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u124 Z2688 124),(R (R Z7522 u24 24) u88 88),(R u124 Z2688 124),(R u124 Z2688 124)⟩,Z3589⟩,⟨⟨(R u79 Z646 79),(R Z5336 u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u102 Z1900 102),Z6536,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R (R Z2911 u88 88) u104 104),Z3816⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5568 u42 42) u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2186,(R (R Z6800 u24 24) u88 88),Z2186,Z2186⟩,(R u127 Z3162 127),(R (R Z4395 u42 42) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4646,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z962,(R Z5692 u42 42),Z962,Z962⟩,⟨(R (R (R Z2266 u36 36) u42 42) u60 60),(R (R Z6912 u70 70) u82 82),(R (R (R Z2266 u36 36) u42 42) u60 60),(R (R (R Z2266 u36 36) u42 42) u60 60)⟩,(R u94 Z3221 94)⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4942 u36 36) u76 76) u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1285 u90 90),Z6024,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u113 Z2538 113),(R Z7263 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3413⟩,⟨⟨Z465,(R Z5175 u42 42),Z465,Z465⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6310,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2776 u38 38),(R (R (R (R Z7548 u24 24) u88 88) u104 104) u110 110),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3644⟩,⟨⟨(R u15 Z727 15),Z5405,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z2024 u104 104),Z6608,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R (R Z2986 u42 42) u60 60),Z3880⟩⟩,⟨⟨⟨Z35,Z4768,Z35,Z35⟩,⟨Z1023,(R (R Z5765 u36 36) u100 100),Z1023,Z1023⟩,⟨Z2319,(R (R (R Z7039 u24 24) u82 82) u88 88),Z2319,Z2319⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z273 u38 38),(R (R (R Z5016 u36 36) u76 76) u100 100),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u92 Z1370 92),Z6108,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u113 Z2573 113),(R (R Z7315 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3465⟩,⟨⟨Z512,(R Z5224 u90 90),Z512,Z512⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6368 u24 24) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u102 Z2799 102),(R (R Z7566 u24 24) u88 88),(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3697⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5466 u36 36) u42 42) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2108 u42 42),Z6684,(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u127 Z3056 127),Z4034⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4803 u36 36) u100 100),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1083,(R (R Z5787 u36 36) u100 100),Z1083,Z1083⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7093 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 (R u124 Z3295 124) 127)⟩,⟨⟨(R u79 Z346 79),(R (R Z5063 u36 36) u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1471 u30 30),Z6168,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2634 113),(R (R Z7410 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3525⟩,⟨⟨(R Z588 u28 28),(R (R Z5276 u36 36) u100 100),(R Z588 u28 28),(R Z588 u28 28)⟩,⟨Z1809,(R (R Z6398 u24 24) u88 88),Z1809,Z1809⟩,Z2859,Z3763⟩,⟨⟨(R u79 Z787 79),(R (R Z5535 u42 42) u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2165,(R (R (R Z6750 u24 24) u82 82) u88 88),Z2165,Z2165⟩,(R u124 (R u92 Z3117 92) 124),(R (R Z4214 u36 36) u100 100)⟩⟩,⟨⟨⟨Z152,(R Z4876 u42 42),Z152,Z152⟩,⟨(R Z1179 u88 88),Z5934,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u49 Z2509 49),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3328⟩,⟨⟨(R u1 Z414 1),(R Z5131 u42 42),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 Z1540 94),Z6236,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u49 Z2706 49),(R (R (R Z7527 u24 24) u88 88) u110 110),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3596⟩,⟨⟨(R u79 Z657 79),(R (R Z5363 u36 36) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1923,Z6548,Z1923,Z1923⟩,(R u49 Z2926 49),Z3829⟩,⟨⟨Z886,(R Z5580 u90 90),Z886,Z886⟩,⟨Z2191,(R (R Z6804 u24 24) u88 88),Z2191,Z2191⟩,(R u127 Z3166 127),Z4482⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4710,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z967,(R (R Z5712 u36 36) u100 100),Z967,Z967⟩,⟨(R u124 Z2274 124),(R Z6941 u70 70),(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4956 u36 36) u76 76) u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1297,(R Z6044 u70 70),Z1297,Z1297⟩,⟨(R u49 Z2544 49),(R (R Z7275 u82 82) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3420⟩,⟨⟨(R Z481 u42 42),Z5196,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u30 30),Z6320,(R (R (R Z1628 u24 24) u28 28) u30 30),(R (R (R Z1628 u24 24) u28 28) u30 30)⟩,⟨Z2781,(R (R (R Z7553 u24 24) u88 88) u110 110),Z2781,Z2781⟩,Z3661⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5421 u36 36) u90 90) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2029,Z6628,Z2029,Z2029⟩,(R u124 Z2992 124),Z3978⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4777 u42 42),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1051,(R (R (R Z5770 u36 36) u42 42) u100 100),Z1051,Z1051⟩,⟨(R Z2343 u110 110),(R Z7051 u82 82),(R Z2343 u110 110),(R Z2343 u110 110)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u15 Z309 15),(R (R Z5029 u42 42) u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1381,(R (R Z6116 u24 24) u88 88),Z1381,Z1381⟩,⟨(R u49 Z2595 49),(R (R Z7319 u24 24) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3491⟩,⟨⟨(R u15 Z519 15),(R Z5232 u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z6374 u24 24) u88 88) u104 104),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u63 Z2815 63),Z7631,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3716⟩,⟨⟨Z758,(R (R Z5472 u36 36) u100 100),Z758,Z758⟩,⟨Z2115,(R Z6713 u70 70),Z2115,Z2115⟩,(R u127 Z3063 127),(R (R (R Z4081 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4828 u36 36) u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u94 Z1111 94),(R Z5822 u42 42),(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7105,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3299 127)⟩,⟨⟨Z366,(R Z5081 u42 42),Z366,Z366⟩,⟨(R u94 Z1481 94),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2647,(R (R Z7491 u24 24) u88 88),Z2647,Z2647⟩,Z3539⟩,⟨⟨Z618,(R Z5293 u42 42),Z618,Z618⟩,⟨(R Z1814 u100 100),Z6416,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R Z2884 u24 24),Z3773⟩,⟨⟨(R u79 Z794 79),(R (R (R (R Z5544 u36 36) u42 42) u90 90) u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2172,(R (R Z6765 u24 24) u88 88),Z2172,Z2172⟩,(R u63 Z3127 63),(R (R Z4276 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4907 u76 76) u90 90),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1236,Z5968,Z1236,Z1236⟩,⟨(R u49 Z2518 49),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3359⟩,⟨⟨(R u65 Z434 65),(R (R Z5149 u36 36) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 (R Z1547 u90 90) 94),Z6256,(R u94 (R Z1547 u90 90) 94),(R u94 (R Z1547 u90 90) 94)⟩,⟨(R u113 Z2731 113),(R (R (R Z7532 u24 24) u88 88) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3616⟩,⟨⟨Z669,(R (R Z5376 u36 36) u100 100),Z669,Z669⟩,⟨(R (R (R u102 (R Z1974 u70 70) 102) u104 104) u110 110),Z6564,(R (R (R u102 (R Z1974 u70 70) 102) u104 104) u110 110),(R (R (R u102 (R Z1974 u70 70) 102) u104 104) u110 110)⟩,(R u113 Z2940 113),Z3841⟩,⟨⟨Z917,(R Z5601 u42 42),Z917,Z917⟩,⟨Z2204,Z6847,Z2204,Z2204⟩,Z3189,Z4538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4741 u36 36) u76 76) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z974,(R Z5732 u42 42),Z974,Z974⟩,⟨Z2300,(R (R (R Z6954 u24 24) u70 70) u88 88),Z2300,Z2300⟩,(R u127 Z3249 127)⟩,⟨⟨(R Z244 u70 70),(R (R Z4975 u76 76) u90 90),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z6064 u70 70),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u49 Z2548 49),(R Z7291 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3437⟩,⟨⟨(R Z485 u42 42),(R Z5201 u42 42),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u94 (R u92 Z1644 92) 94),(R Z6336 u110 110),(R u94 (R u92 Z1644 92) 94),(R u94 (R u92 Z1644 92) 94)⟩,⟨Z2790,(R (R Z7558 u24 24) u88 88),Z2790,Z2790⟩,Z3668⟩,⟨⟨(R u79 Z744 79),(R Z5427 u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2050,(R (R Z6638 u104 104) u110 110),Z2050,Z2050⟩,(R u124 Z3005 124),Z3998⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4787,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1063,(R (R Z5775 u36 36) u100 100),Z1063,Z1063⟩,⟨Z2351,(R (R Z7085 u24 24) u88 88),Z2351,Z2351⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z328 79),(R (R Z5041 u42 42) u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u124 (R u92 Z1427 92) 124),Z6136,(R u124 (R u92 Z1427 92) 124),(R u124 (R u92 Z1427 92) 124)⟩,⟨(R u49 Z2607 49),(R (R Z7401 u24 24) u88 88),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3498⟩,⟨⟨(R u79 Z551 79),(R Z5251 u42 42),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u102 Z1755 102),(R (R Z6382 u24 24) u88 88),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u127 Z2840 127),Z7766,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3735⟩,⟨⟨(R u15 Z762 15),(R (R Z5514 u42 42) u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2122,(R Z6721 u70 70),Z2122,Z2122⟩,(R u124 (R u92 Z3107 92) 124),(R (R Z4150 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4855,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1153 u24 24),(R Z5843 u42 42),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2476,(R (R (R Z7174 u24 24) u82 82) u88 88),Z2476,Z2476⟩,Z3319⟩,⟨⟨(R Z379 u24 24),(R Z5102 u90 90),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1492,(R Z6200 u82 82),Z1492,Z1492⟩,⟨(R (R Z2673 u36 36) u60 60),(R (R (R Z7497 u24 24) u88 88) u110 110),(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩,Z3572⟩,⟨⟨(R u15 Z630 15),(R (R Z5317 u36 36) u100 100),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1886,(R Z6436 u110 110),Z1886,Z1886⟩,(R Z2907 u88 88),Z3810⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5548 u36 36) u90 90) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2182,(R (R Z6793 u24 24) u88 88),Z2182,Z2182⟩,(R u127 Z3151 127),(R (R Z4330 u36 36) u100 100)⟩⟩,⟨⟨⟨Z179,(R Z4916 u76 76),Z179,Z179⟩,⟨Z1254,Z5980,Z1254,Z1254⟩,⟨(R u113 Z2527 113),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3376⟩,⟨⟨(R u65 Z446 65),(R (R Z5153 u36 36) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 (R Z1551 u90 90) 94),Z6276,(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,⟨(R u113 Z2739 113),(R (R Z7537 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3620⟩,⟨⟨Z689,(R (R Z5381 u36 36) u100 100),Z689,Z689⟩,⟨Z1978,(R Z6574 u104 104),Z1978,Z1978⟩,(R u113 Z2952 113),Z3848⟩,⟨⟨Z940,(R (R Z5616 u36 36) u100 100),Z940,Z940⟩,⟨Z2219,(R (R (R Z6887 u24 24) u70 70) u88 88),Z2219,Z2219⟩,(R Z3202 u30 30),(R (R (R Z4563 u36 36) u42 42) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4630,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z951,(R (R Z5671 u36 36) u100 100),Z951,Z951⟩,⟨Z2241,(R (R Z6907 u70 70) u82 82),Z2241,Z2241⟩,Z3214⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R (R (R Z4927 u36 36) u76 76) u100 100),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1280,Z6012,Z1280,Z1280⟩,⟨(R u113 Z2533 113),(R (R Z7250 u82 82) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3397⟩,⟨⟨Z455,(R Z5172 u42 42),Z455,Z455⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6294 u24 24) u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2755,(R (R Z7544 u24 24) u88 88),Z2755,Z2755⟩,Z3639⟩,⟨⟨(R u94 Z703 94),(R Z5398 u42 42),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z2003,Z6600,Z2003,Z2003⟩,Z2961,Z3868⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4758 u36 36) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1006,(R (R Z5762 u36 36) u100 100),Z1006,Z1006⟩,⟨Z2316,(R Z7007 u70 70),Z2316,Z2316⟩,(R u127 Z3254 127)⟩,⟨⟨(R Z270 u38 38),(R (R (R Z5013 u36 36) u76 76) u100 100),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1364 u28 28),(R Z6084 u70 70),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u113 Z2569 113),(R (R Z7311 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3462⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5212 u36 36) u100 100),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6362 u24 24) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u102 Z2795 102),(R (R (R Z7563 u24 24) u88 88) u110 110),(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3689⟩,⟨⟨(R u79 Z749 79),(R (R Z5454 u36 36) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2095,Z6668,Z2095,Z2095⟩,(R u127 (R u124 Z3049 124) 127),(R Z4022 u42 42)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4794,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1075,(R (R Z5782 u36 36) u100 100),Z1075,Z1075⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7090 u24 24) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z341 79),Z5057,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1464,Z6152,Z1464,Z1464⟩,⟨(R u113 Z2624 113),(R (R (R Z7407 u24 24) u88 88) u110 110),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3517⟩,⟨⟨Z569,(R (R Z5272 u36 36) u100 100),Z569,Z569⟩,⟨(R Z1788 u36 36),(R (R Z6392 u24 24) u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u127 Z2850 127),Z3760⟩,⟨⟨(R u15 Z767 15),(R Z5527 u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2134,Z6738,Z2134,Z2134⟩,(R u124 (R u92 Z3113 92) 124),(R Z4199 u90 90)⟩⟩,⟨⟨⟨Z141,(R (R Z4864 u36 36) u100 100),Z141,Z141⟩,⟨Z1174,(R Z5851 u42 42),Z1174,Z1174⟩,⟨(R (R Z2502 u104 104) u110 110),(R (R Z7195 u82 82) u104 104),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,Z3325⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z5110 u90 90),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u94 Z1534 94),(R (R Z6220 u82 82) u110 110),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u124 Z2691 124),(R (R Z7523 u24 24) u88 88),(R u124 Z2691 124),(R u124 Z2691 124)⟩,Z3591⟩,⟨⟨(R u79 Z647 79),(R Z5337 u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u102 Z1901 102),Z6538,(R u102 Z1901 102),(R u102 Z1901 102)⟩,Z2912,Z3817⟩,⟨⟨Z875,(R (R Z5569 u42 42) u90 90),Z875,Z875⟩,⟨(R Z2187 u110 110),(R (R Z6801 u24 24) u88 88),(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R u127 Z3163 127),Z4438⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4682,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z964,(R (R Z5709 u36 36) u100 100),Z964,Z964⟩,⟨(R (R (R Z2268 u36 36) u42 42) u60 60),(R (R (R Z6918 u24 24) u70 70) u88 88),(R (R (R Z2268 u36 36) u42 42) u60 60),(R (R (R Z2268 u36 36) u42 42) u60 60)⟩,(R Z3224 u110 110)⟩,⟨⟨(R u1 Z201 1),(R (R Z4945 u42 42) u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1286 u90 90),(R (R Z6036 u70 70) u82 82),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u113 Z2540 113),(R (R Z7272 u82 82) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3415⟩,⟨⟨Z470,(R Z5177 u42 42),Z470,Z470⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6312,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2777 u38 38),(R (R (R Z7549 u24 24) u88 88) u104 104),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3647⟩,⟨⟨(R u15 Z728 15),Z5409,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z2025 u104 104),Z6612,(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R (R Z2989 u42 42) u60 60),Z3881⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4770 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1025,(R (R Z5767 u36 36) u100 100),Z1025,Z1025⟩,⟨Z2338,(R Z7043 u82 82),Z2338,Z2338⟩,(R u127 Z3258 127)⟩,⟨⟨Z300,(R (R (R Z5017 u36 36) u76 76) u100 100),Z300,Z300⟩,⟨(R u92 Z1371 92),Z6112,(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R u113 Z2575 113),(R (R (R Z7316 u24 24) u88 88) u110 110),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3467⟩,⟨⟨(R u15 Z513 15),(R (R (R Z5225 u36 36) u90 90) u100 100),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6370 u24 24) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2801,(R Z7590 u104 104),Z2801,Z2801⟩,Z3701⟩,⟨⟨(R u79 Z754 79),(R (R Z5467 u36 36) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2110,Z6688,Z2110,Z2110⟩,(R u127 Z3057 127),Z4038⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4816 u36 36) u90 90) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1086,(R Z5817 u42 42),Z1086,Z1086⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7094 u24 24) u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 (R u124 Z3296 124) 127)⟩,⟨⟨Z349,Z5065,Z349,Z349⟩,⟨(R u94 Z1478 94),(R Z6172 u82 82),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2635 113),Z7459,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3528⟩,⟨⟨(R Z589 u28 28),Z5288,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1810,(R (R Z6400 u24 24) u88 88),Z1810,Z1810⟩,Z2871,Z3764⟩,⟨⟨(R u79 Z788 79),(R Z5538 u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2166,(R Z6754 u82 82),Z2166,Z2166⟩,(R u124 Z3118 124),Z4238⟩⟩,⟨⟨⟨Z158,(R Z4884 u42 42),Z158,Z158⟩,⟨(R Z1180 u88 88),(R Z5954 u70 70),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u49 Z2510 49),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3351⟩,⟨⟨(R u1 Z415 1),(R (R Z5138 u36 36) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 Z1541 94),(R (R Z6238 u24 24) u88 88),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u49 Z2707 49),(R (R Z7528 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3613⟩,⟨⟨(R u79 Z658 79),(R Z5366 u42 42),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u102 Z1956 102),Z6552,(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u49 Z2929 49),Z3830⟩,⟨⟨Z887,(R Z5581 u90 90),Z887,Z887⟩,⟨Z2192,(R (R Z6805 u24 24) u88 88),Z2192,Z2192⟩,Z3175,Z4498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4719,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z969,(R (R Z5713 u36 36) u100 100),Z969,Z969⟩,⟨(R u124 Z2280 124),(R (R (R Z6946 u24 24) u70 70) u88 88),(R u124 Z2280 124),(R u124 Z2280 124)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u65 Z237 65),(R (R Z4966 u76 76) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1298,(R (R (R Z6046 u24 24) u70 70) u88 88),Z1298,Z1298⟩,⟨(R u49 Z2545 49),(R (R Z7276 u82 82) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3432⟩,⟨⟨(R Z482 u42 42),Z5197,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R (R Z1629 u28 28) u30 30),(R Z6322 u104 104),(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R u102 Z2782 102),(R (R Z7554 u24 24) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3663⟩,⟨⟨(R u15 Z741 15),(R (R Z5424 u42 42) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2038,(R Z6630 u104 104),Z2038,Z2038⟩,(R u124 Z2994 124),Z3982⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4780,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1052,(R (R (R Z5771 u36 36) u42 42) u100 100),Z1052,Z1052⟩,⟨(R Z2344 u110 110),(R (R Z7054 u24 24) u88 88),(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u15 Z315 15),(R (R Z5037 u42 42) u76 76),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1382,Z6120,Z1382,Z1382⟩,⟨(R u49 Z2596 49),Z7353,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3493⟩,⟨⟨(R u15 Z524 15),(R Z5234 u90 90),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z6376 u24 24) u88 88) u104 104),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u63 Z2826 63),(R Z7749 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3726⟩,⟨⟨(R u15 Z759 15),(R Z5509 u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2116,(R (R Z6714 u70 70) u82 82),Z2116,Z2116⟩,(R u124 Z3099 124),(R (R (R Z4082 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4831 u42 42),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),(R Z5838 u42 42),(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨Z2454,(R Z7153 u104 104),Z2454,Z2454⟩,(R u127 Z3300 127)⟩,⟨⟨(R Z376 u24 24),(R Z5088 u90 90),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u94 Z1482 94),(R Z6184 u82 82),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R Z2670 u36 36),(R (R (R Z7494 u24 24) u88 88) u104 104),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3542⟩,⟨⟨(R u15 Z619 15),(R Z5294 u42 42),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1815 u100 100),Z6420,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2886,Z3793⟩,⟨⟨(R Z810 u76 76),(R (R (R Z5545 u36 36) u90 90) u100 100),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2176,(R Z6772 u104 104),Z2176,Z2176⟩,(R u63 Z3128 63),(R Z4287 u42 42)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4910 u76 76),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1242,Z5970,Z1242,Z1242⟩,⟨(R u49 Z2524 49),(R (R (R Z7210 u24 24) u82 82) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3372⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5150 u36 36) u42 42) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 (R Z1548 u90 90) 94),Z6264,(R u94 (R Z1548 u90 90) 94),(R u94 (R Z1548 u90 90) 94)⟩,⟨(R u113 Z2732 113),(R (R Z7533 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3617⟩,⟨⟨Z671,(R (R Z5377 u36 36) u100 100),Z671,Z671⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u110 110),Z6566,(R (R u102 (R Z1975 u70 70) 102) u110 110),(R (R u102 (R Z1975 u70 70) 102) u110 110)⟩,(R u113 Z2943 113),Z3842⟩,⟨⟨Z922,(R (R (R Z5610 u36 36) u42 42) u100 100),Z922,Z922⟩,⟨Z2211,(R Z6866 u104 104),Z2211,Z2211⟩,Z3194,(R (R Z4558 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4744 u42 42) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z980,(R Z5733 u42 42),Z980,Z980⟩,⟨Z2302,(R (R (R (R Z6955 u24 24) u70 70) u88 88) u110 110),Z2302,Z2302⟩,(R u127 Z3250 127)⟩,⟨⟨Z249,(R (R Z4978 u76 76) u90 90),Z249,Z249⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z6068 u70 70),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u49 Z2549 49),(R Z7292 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3452⟩,⟨⟨Z492,Z5203,Z492,Z492⟩,⟨(R u94 (R u92 Z1645 92) 94),Z6344,(R u94 (R u92 Z1645 92) 94),(R u94 (R u92 Z1645 92) 94)⟩,⟨(R u102 Z2791 102),(R (R Z7559 u24 24) u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3670⟩,⟨⟨(R u79 Z745 79),(R Z5430 u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z6648 u104 104),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,(R Z3016 u90 90),Z4002⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4788,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1070,(R (R Z5776 u36 36) u100 100),Z1070,Z1070⟩,⟨Z2352,(R (R Z7086 u24 24) u88 88),Z2352,Z2352⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z331 79),(R Z5046 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u124 (R u92 Z1429 92) 124),Z6140,(R u124 (R u92 Z1429 92) 124),(R u124 (R u92 Z1429 92) 124)⟩,⟨(R u49 Z2610 49),(R (R Z7402 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3500⟩,⟨⟨(R u79 Z555 79),(R (R Z5258 u36 36) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u102 Z1756 102),(R (R Z6384 u24 24) u88 88),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u127 Z2841 127),Z7767,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3739⟩,⟨⟨(R u15 Z763 15),(R Z5520 u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2125,(R Z6722 u70 70),Z2125,Z2125⟩,(R u124 Z3108 124),Z4158⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4860 u36 36) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1154 u24 24),(R Z5844 u42 42),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2477,(R Z7179 u82 82),Z2477,Z2477⟩,Z3320⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R Z5103 u90 90),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1499,(R Z6204 u82 82),Z1499,Z1499⟩,⟨(R u124 Z2678 124),(R (R Z7498 u24 24) u88 88),(R u124 Z2678 124),(R u124 Z2678 124)⟩,Z3575⟩,⟨⟨(R u15 Z632 15),(R Z5327 u90 90),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1894 u38 38),Z6444,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R (R Z2908 u88 88) u104 104),Z3811⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5550 u36 36) u90 90) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2183 u110 110),(R (R Z6796 u24 24) u88 88),(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R u127 Z3152 127),(R (R (R Z4381 u36 36) u90 90) u100 100)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4917 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1259,Z5990,Z1259,Z1259⟩,⟨(R u113 Z2529 113),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3378⟩,⟨⟨(R u65 Z447 65),(R (R Z5154 u36 36) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 (R Z1552 u90 90) 94),(R Z6280 u110 110),(R u94 (R Z1552 u90 90) 94),(R u94 (R Z1552 u90 90) 94)⟩,⟨(R u113 Z2743 113),(R (R Z7538 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3632⟩,⟨⟨(R Z692 u30 30),(R Z5390 u42 42),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1981,Z6580,Z1981,Z1981⟩,(R u113 Z2953 113),Z3849⟩,⟨⟨Z941,(R Z5634 u42 42),Z941,Z941⟩,⟨Z2236,(R Z6892 u70 70),Z2236,Z2236⟩,(R Z3203 u30 30),(R (R Z4570 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4634,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z953,(R Z5680 u42 42),Z953,Z953⟩,⟨Z2242,(R (R Z6908 u70 70) u82 82),Z2242,Z2242⟩,(R u94 Z3216 94)⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z4930 u42 42) u76 76),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1282 u90 90),(R Z6016 u110 110),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u113 Z2534 113),(R Z7255 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3399⟩,⟨⟨Z459,(R Z5173 u42 42),Z459,Z459⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6296 u24 24) u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2764,(R (R (R Z7546 u24 24) u88 88) u104 104),Z2764,Z2764⟩,Z3641⟩,⟨⟨(R u94 Z709 94),(R Z5399 u42 42),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z2015,(R Z6602 u104 104),Z2015,Z2015⟩,Z2965,Z3874⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4761 u42 42),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u92 Z1016 92),(R (R Z5763 u36 36) u100 100),(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨Z2317,(R (R Z7020 u70 70) u104 104),Z2317,Z2317⟩,(R u127 Z3255 127)⟩,⟨⟨(R Z271 u38 38),(R (R (R (R Z5014 u36 36) u42 42) u76 76) u100 100),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1366 u28 28),(R Z6096 u70 70),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u113 Z2570 113),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3463⟩,⟨⟨(R Z510 u90 90),(R Z5222 u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6364 u24 24) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u102 Z2796 102),(R (R Z7564 u24 24) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3690⟩,⟨⟨(R u79 Z750 79),(R Z5457 u42 42),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2104 u42 42),Z6672,(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u127 (R u124 Z3050 124) 127),Z4026⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z4795,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1076,(R (R Z5783 u36 36) u100 100),Z1076,Z1076⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z7091 u24 24) u88 88) u110 110),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u79 Z343 79),Z5058,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1465,(R Z6156 u110 110),Z1465,Z1465⟩,⟨(R u113 Z2632 113),(R (R Z7408 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3522⟩,⟨⟨Z580,(R (R Z5273 u36 36) u100 100),Z580,Z580⟩,⟨(R Z1789 u36 36),(R (R Z6394 u24 24) u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u127 Z2852 127),Z3761⟩,⟨⟨(R u15 Z768 15),(R Z5531 u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2135,Z6739,Z2135,Z2135⟩,(R u124 (R u92 Z3115 92) 124),Z4202⟩⟩,⟨⟨⟨Z146,(R (R Z4865 u36 36) u100 100),Z146,Z146⟩,⟨(R Z1176 u88 88),Z5859,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z7197 u82 82),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,Z3326⟩,⟨⟨(R (R (R Z405 u70 70) u88 88) u104 104),(R Z5111 u90 90),(R (R (R Z405 u70 70) u88 88) u104 104),(R (R (R Z405 u70 70) u88 88) u104 104)⟩,⟨(R u94 Z1535 94),(R Z6228 u82 82),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R Z2696 u100 100),(R (R (R Z7524 u24 24) u88 88) u104 104),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3593⟩,⟨⟨(R u79 Z648 79),(R (R Z5342 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u102 Z1905 102),Z6540,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u49 Z2920 49),Z3823⟩,⟨⟨Z879,(R Z5572 u90 90),Z879,Z879⟩,⟨(R Z2188 u110 110),(R (R (R Z6802 u24 24) u88 88) u110 110),(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R u127 Z3164 127),Z4454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4691,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z965,(R (R (R Z5710 u36 36) u42 42) u100 100),Z965,Z965⟩,⟨Z2269,(R (R (R Z6932 u24 24) u70 70) u88 88),Z2269,Z2269⟩,(R u63 Z3232 63)⟩,⟨⟨(R u1 Z213 1),(R (R Z4952 u76 76) u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1287,(R Z6040 u70 70),Z1287,Z1287⟩,⟨(R u49 Z2542 49),(R (R Z7273 u82 82) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3417⟩,⟨⟨Z471,Z5193,Z471,Z471⟩,⟨Z1606,Z6314,Z1606,Z1606⟩,⟨(R Z2778 u38 38),(R (R (R Z7550 u24 24) u88 88) u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3649⟩,⟨⟨(R u15 Z731 15),Z5412,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2027 u104 104),(R Z6616 u110 110),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R Z2990 u42 42),Z3884⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4774 u36 36) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1046,(R (R (R Z5768 u36 36) u42 42) u100 100),Z1046,Z1046⟩,⟨Z2339,(R (R Z7046 u82 82) u104 104),Z2339,Z2339⟩,(R u127 Z3259 127)⟩,⟨⟨(R u15 Z305 15),(R (R (R Z5018 u36 36) u76 76) u100 100),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u92 Z1375 92),(R (R Z6113 u24 24) u88 88),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R Z2593 u82 82),(R (R Z7317 u24 24) u88 88),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3488⟩,⟨⟨(R u15 Z517 15),(R Z5230 u90 90),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1712,(R (R Z6372 u24 24) u88 88),Z1712,Z1712⟩,⟨Z2806,(R Z7613 u104 104),Z2806,Z2806⟩,Z3703⟩,⟨⟨(R u79 Z755 79),(R (R Z5468 u36 36) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2112,Z6706,Z2112,Z2112⟩,(R u127 Z3061 127),Z4046⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4819 u42 42) u90 90),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1095,(R Z5818 u42 42),Z1095,Z1095⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7100 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 (R u124 Z3297 124) 127)⟩,⟨⟨Z353,(R Z5066 u42 42),Z353,Z353⟩,⟨(R u94 Z1479 94),(R Z6176 u82 82),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2636 113),(R Z7472 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3536⟩,⟨⟨(R Z590 u28 28),Z5289,(R Z590 u28 28),(R Z590 u28 28)⟩,⟨(R Z1812 u100 100),Z6410,(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R Z2881 u24 24),Z3765⟩,⟨⟨(R u79 Z792 79),(R Z5539 u90 90),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2170,(R (R Z6757 u82 82) u104 104),Z2170,Z2170⟩,Z3124,(R Z4258 u90 90)⟩⟩,⟨⟨⟨Z162,(R Z4885 u42 42),Z162,Z162⟩,⟨Z1181,Z5960,Z1181,Z1181⟩,⟨(R u49 Z2514 49),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3352⟩,⟨⟨(R u1 Z424 1),(R Z5141 u42 42),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u94 Z1542 94),(R (R Z6240 u24 24) u88 88),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2719 49),(R (R Z7529 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3614⟩,⟨⟨(R u79 Z659 79),(R (R Z5374 u36 36) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R (R u102 (R Z1972 u70 70) 102) u104 104) u110 110),(R Z6554 u110 110),(R (R (R u102 (R Z1972 u70 70) 102) u104 104) u110 110),(R (R (R u102 (R Z1972 u70 70) 102) u104 104) u110 110)⟩,(R u49 Z2932 49),Z3831⟩,⟨⟨Z888,(R Z5583 u90 90),Z888,Z888⟩,⟨Z2193,Z6808,Z2193,Z2193⟩,Z3177,Z4502⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4733 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z970,(R (R Z5714 u36 36) u100 100),Z970,Z970⟩,⟨(R (R Z2290 u76 76) u100 100),(R (R (R Z6949 u24 24) u70 70) u88 88),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u65 Z238 65),(R (R Z4967 u76 76) u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1308,(R (R (R Z6048 u24 24) u70 70) u88 88),Z1308,Z1308⟩,⟨(R u49 Z2546 49),(R (R Z7277 u82 82) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3433⟩,⟨⟨(R Z483 u42 42),(R (R Z5198 u36 36) u100 100),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R (R Z1630 u24 24) u30 30),Z6328,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u102 Z2787 102),(R (R Z7555 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3665⟩,⟨⟨(R u79 Z742 79),(R Z5425 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2039,(R Z6632 u104 104),Z2039,Z2039⟩,(R u124 Z3002 124),Z3986⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4781,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1053,(R (R (R Z5773 u36 36) u42 42) u100 100),Z1053,Z1053⟩,⟨(R Z2345 u110 110),(R (R Z7068 u24 24) u88 88),(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u15 Z318 15),(R (R Z5038 u42 42) u76 76),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1393,Z6130,Z1393,Z1393⟩,⟨(R u49 Z2597 49),(R Z7380 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3495⟩,⟨⟨(R u15 Z531 15),(R (R Z5237 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z6378 u24 24) u88 88),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u127 Z2834 127),(R (R Z7750 u104 104) u110 110),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3729⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5511 u36 36) u90 90) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2119,(R Z6716 u70 70),Z2119,Z2119⟩,(R u124 (R u92 Z3101 92) 124),(R Z4106 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4842 u42 42),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1129,(R Z5839 u42 42),Z1129,Z1129⟩,⟨Z2465,(R Z7157 u104 104),Z2465,Z2465⟩,Z3317⟩,⟨⟨(R Z377 u24 24),Z5091,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u94 Z1483 94),(R Z6194 u82 82),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R (R Z2671 u36 36) u60 60),(R (R Z7495 u24 24) u88 88),(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩,Z3553⟩,⟨⟨(R u15 Z621 15),Z5307,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1817,Z6428,Z1817,Z1817⟩,Z2896,Z3794⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5546 u36 36) u90 90) u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2177,(R (R Z6779 u24 24) u88 88),Z2177,Z2177⟩,(R u63 Z3137 63),Z4325⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R (R Z4911 u36 36) u76 76) u100 100),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1247,(R (R Z5974 u24 24) u88 88),Z1247,Z1247⟩,⟨(R u113 Z2525 113),(R (R (R (R Z7211 u24 24) u82 82) u88 88) u110 110),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3373⟩,⟨⟨(R u65 Z440 65),(R (R Z5151 u36 36) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 (R Z1549 u90 90) 94),(R Z6268 u104 104),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u113 Z2733 113),(R (R Z7534 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3618⟩,⟨⟨Z680,(R (R Z5378 u36 36) u100 100),Z680,Z680⟩,⟨(R (R (R u102 (R Z1976 u70 70) 102) u104 104) u110 110),Z6568,(R (R (R u102 (R Z1976 u70 70) 102) u104 104) u110 110),(R (R (R u102 (R Z1976 u70 70) 102) u104 104) u110 110)⟩,(R u113 Z2946 113),Z3845⟩,⟨⟨Z925,(R (R Z5611 u36 36) u100 100),Z925,Z925⟩,⟨Z2214,(R (R Z6884 u70 70) u82 82),Z2214,Z2214⟩,(R Z3200 u30 30),(R (R (R Z4561 u36 36) u42 42) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4747 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z986,(R Z5734 u42 42),Z986,Z986⟩,⟨Z2303,(R (R (R Z6956 u24 24) u70 70) u88 88),Z2303,Z2303⟩,(R u127 Z3251 127)⟩,⟨⟨Z258,(R (R (R Z4981 u36 36) u76 76) u100 100),Z258,Z258⟩,⟨Z1341,(R Z6072 u70 70),Z1341,Z1341⟩,⟨(R u49 Z2550 49),(R (R Z7293 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3456⟩,⟨⟨Z503,Z5204,Z503,Z503⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6348,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2792,(R (R Z7560 u24 24) u88 88),Z2792,Z2792⟩,Z3680⟩,⟨⟨(R u79 Z746 79),Z5432,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6652 u104 104),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,(R u63 Z3030 63),Z4006⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4789 u36 36) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1071,(R (R Z5778 u36 36) u100 100),Z1071,Z1071⟩,⟨Z2358,(R (R Z7087 u24 24) u88 88),Z2358,Z2358⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z334 79),(R Z5047 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u124 (R u92 Z1438 92) 124),(R Z6142 u104 104),(R u124 (R u92 Z1438 92) 124),(R u124 (R u92 Z1438 92) 124)⟩,⟨(R u113 Z2621 113),(R (R Z7403 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3501⟩,⟨⟨(R u79 Z556 79),(R (R Z5269 u36 36) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1762 u100 100),(R (R (R Z6386 u24 24) u88 88) u110 110),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u127 Z2846 127),Z7768,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3756⟩,⟨⟨(R u15 Z764 15),(R (R (R Z5522 u36 36) u90 90) u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2130,(R Z6729 u70 70),Z2130,Z2130⟩,(R u124 (R u92 Z3110 92) 124),Z4190⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4861 u36 36) u42 42) u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1167,(R Z5846 u42 42),Z1167,Z1167⟩,⟨Z2478,(R (R Z7181 u82 82) u104 104),Z2478,Z2478⟩,Z3321⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R (R (R Z5105 u36 36) u90 90) u100 100),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R u94 Z1528 94),(R (R Z6208 u82 82) u104 104),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u124 Z2682 124),(R (R Z7499 u24 24) u88 88),(R u124 Z2682 124),(R u124 Z2682 124)⟩,Z3578⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5330 u36 36) u90 90) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1896 u38 38),Z6448,(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R (R Z2909 u88 88) u104 104),Z3813⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5565 u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2184 u110 110),(R (R Z6797 u24 24) u88 88),(R Z2184 u110 110),(R Z2184 u110 110)⟩,(R u127 Z3153 127),(R (R (R Z4382 u36 36) u90 90) u100 100)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4920 u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1260,Z5992,Z1260,Z1260⟩,⟨(R u113 Z2530 113),(R (R Z7220 u82 82) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3380⟩,⟨⟨(R u65 Z449 65),(R (R Z5156 u36 36) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6284,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2744 113),(R (R (R Z7539 u24 24) u88 88) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3633⟩,⟨⟨(R Z694 u30 30),Z5393,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1984,(R Z6588 u110 110),Z1984,Z1984⟩,(R u113 Z2955 113),Z3854⟩,⟨⟨Z948,(R Z5656 u42 42),Z948,Z948⟩,⟨Z2237,(R (R Z6894 u70 70) u104 104),Z2237,Z2237⟩,Z3208,(R (R Z4574 u36 36) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26585 ok26585)
