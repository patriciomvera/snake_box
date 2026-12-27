import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s26292 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9298140883638609985564) (lf 57349) (lf 57349)) (node (lf 96218744414351) (lf 122610043633734) (lf 96218744414351) (lf 96218744414351)) (node (lf 942181) (lf 6567806583544469602324) (lf 942181) (lf 942181)) (node (lf 3391803) (lf 101162318266424) (lf 3391803) (lf 3391803))) (node (node (lf 1187981) (lf 927847082797678656) (lf 1187981) (lf 1187981)) (node (lf 12953526455) (lf 6936606350433440595976) (lf 12953526455) (lf 12953526455)) (node (lf 7852679251) (lf 1098959680724336660) (lf 7852679251) (lf 7852679251)) (node (lf 3309933) (lf 118761215295568) (lf 3309933) (lf 3309933))) (node (node (lf 3691175955) (lf 666609717040283660) (lf 3691175955) (lf 3691175955)) (node (lf 5839118407) (lf 846751503984590856) (lf 5839118407) (lf 5839118407)) (node (lf 16980599019) (lf 891806190882308138) (lf 16980599019) (lf 16980599019)) (lf 7084369458605781860368)) (node (node (lf 1826971) (lf 105014501277734) (lf 1826971) (lf 1826971)) (node (lf 12470512453668770955282) (lf 846753699786522636) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1157563659344281792) (lf 1098993765584617520) (lf 1157563659344281792) (lf 1157563659344281792)) (lf 1135009369000722456))) (node (node (node (lf 1105927) (lf 7600923345159537033262) (lf 1105927) (lf 1105927)) (node (lf 133602945163411) (lf 111057922941002) (lf 133602945163411) (lf 133602945163411)) (node (lf 7047274567) (lf 945837291111579668) (lf 7047274567) (lf 7047274567)) (node (lf 3260747) (lf 972891881338437692) (lf 3260747) (lf 3260747))) (node (node (lf 1187857) (lf 9298276011418640646208) (lf 1187857) (lf 1187857)) (node (lf 9224227824150620029098) (lf 972858892499451912) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139104933028083) (lf 972880884745601062) (lf 139104933028083) (lf 139104933028083)) (node (lf 3391869) (lf 14496399452) (lf 3391869) (lf 3391869))) (node (node (lf 6107144219) (lf 936825694683004940) (lf 6107144219) (lf 6107144219)) (node (lf 1663051) (lf 945830695518486536) (lf 1663051) (lf 1663051)) (node (lf 114852675792889672658419804) (lf 93465736970282) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 9150449830861283524624)) (node (node (lf 6509830161) (lf 122606955888682) (lf 6509830161) (lf 6509830161)) (node (lf 1777813) (lf 7748461250260765179916) (lf 1777813) (lf 1777813)) (node (lf 3326221) (lf 846774593728774194) (lf 3326221) (lf 3326221)) (lf 1117012562409111576))) (node (node (node (lf 1677795335) (lf 9298276001523035996206) (lf 1677795335) (lf 1677795335)) (node (lf 1387172460931514418) (lf 115455701016658) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 8255266891) (lf 972878684514353172) (lf 8255266891) (lf 8255266891)) (node (lf 3342675) (lf 103361341620284) (lf 3342675) (lf 3342675))) (node (node (lf 720655664502898824) (lf 131956025851994) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 139101174472891) (lf 765686710691774472) (lf 139101174472891) (lf 139101174472891)) (node (lf 16577880247) (lf 118758396756006) (lf 16577880247) (lf 16577880247)) (lf 85768349966364)) (node (node (lf 33537050976269) (lf 1004393986301149204) (lf 33537050976269) (lf 33537050976269)) (node (lf 13960298636) (lf 6789068428839538032652) (lf 13960298636) (lf 13960298636)) (node (lf 1007711) (lf 101162049536048) (lf 1007711) (lf 1007711)) (lf 1135039057157390352)) (node (node (lf 15503581351) (lf 134148203995184) (lf 15503581351) (lf 15503581351)) (node (lf 16644776150) (lf 972886380558991372) (lf 16644776150) (lf 16644776150)) (node (lf 3490077) (lf 7748479288848530505784) (lf 3490077) (lf 3490077)) (lf 7600878299267658596380))) (node (node (node (lf 13624500363) (lf 9298276005921082507318) (lf 13624500363) (lf 13624500363)) (node (lf 7010591510958326464662) (lf 6980100188) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16175194343) (lf 891794097328144404) (lf 16175194343) (lf 16175194343)) (node (lf 3490145) (lf 1098997069622706246) (lf 3490145) (lf 3490145))) (node (node (lf 14161207443) (lf 105012487651336) (lf 14161207443) (lf 14161207443)) (node (lf 35738222010417) (lf 7305739390291907379208) (lf 35738222010417) (lf 35738222010417)) (node (lf 141303956283577) (lf 93465736511530) (lf 141303956283577) (lf 141303956283577)) (lf 6715317483540607893520)) (node (node (lf 270359) (lf 122605479493652) (lf 270359) (lf 270359)) (node (lf 8781650092566125265038) (lf 747674510131773452) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1958111) (lf 1098987168514752560) (lf 1958111) (lf 1958111)) (lf 95663954444312)) (node (node (lf 12550758539) (lf 101161445851192) (lf 12550758539) (lf 12550758539)) (node (lf 1826911) (lf 118756651925516) (lf 1826911) (lf 1826911)) (node (lf 3506479) (lf 909828287046959160) (lf 3506479) (lf 3506479)) (lf 1080969474154692636)))) (node (node (node (node (lf 90119) (lf 1117024659453181980) (lf 90119) (lf 90119)) (node (lf 1071961176664260750) (lf 108864469827654) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 942187) (lf 7748398204264028389396) (lf 942187) (lf 942187)) (node (lf 3375425) (lf 1098979471933669432) (lf 3375425) (lf 3375425))) (node (node (lf 5301739535) (lf 963875879816708160) (lf 5301739535) (lf 5301739535)) (node (lf 136352328261814) (lf 972854494452875272) (lf 136352328261814) (lf 136352328261814)) (node (lf 16846332147) (lf 846767993437683750) (lf 16846332147) (lf 16846332147)) (node (lf 3178869) (lf 114356457799760) (lf 3178869) (lf 3178869))) (node (node (lf 14429642899) (lf 860280996711710732) (lf 14429642899) (lf 14429642899)) (node (lf 127007486173319) (lf 891787500258377736) (lf 127007486173319) (lf 127007486173319)) (node (lf 16846315707) (lf 909820590197129258) (lf 16846315707) (lf 16846315707)) (lf 9297978747454954586128)) (node (node (lf 1564815) (lf 122606687453222) (lf 1564815) (lf 1564815)) (node (lf 16309248211) (lf 945832893065068556) (lf 16309248211) (lf 16309248211)) (node (lf 3227907) (lf 134154915053616) (lf 3227907) (lf 3227907)) (lf 105559559241752))) (node (node (node (lf 9597689991) (lf 9298023799943902789678) (lf 9597689991) (lf 9597689991)) (node (lf 133053122240658) (lf 122610043715664) (lf 133053122240658) (lf 133053122240658)) (node (lf 16040911015) (lf 81371108605972) (lf 16040911015) (lf 16040911015)) (node (lf 3408207) (lf 9002947960054632546364) (lf 3408207) (lf 3408207))) (node (node (lf 44531361882121) (lf 131955220545614) (lf 44531361882121) (lf 44531361882121)) (node (lf 1548349) (lf 9002677715489687502856) (lf 1548349) (lf 1548349)) (node (lf 138555110105330) (lf 9002857875967457067046) (lf 138555110105330) (lf 138555110105330)) (node (lf 3383707) (lf 134154915053676) (lf 3383707) (lf 3383707))) (node (node (lf 10537361547) (lf 118756651819020) (lf 10537361547) (lf 10537361547)) (node (lf 12175328519691862294538) (lf 118756383457288) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 139105067245757) (lf 846774590507466800) (lf 139105067245757) (lf 139105067245757)) (lf 9150512881256066826256)) (node (node (lf 12953329809) (lf 122608163455024) (lf 12953329809) (lf 12953329809)) (node (lf 1761367) (lf 828739304498331660) (lf 1761367) (lf 1761367)) (node (lf 3178773) (lf 9002947954557074407474) (lf 3178773) (lf 3178773)) (lf 138546787385368))) (node (node (node (lf 9664798854) (lf 9150449851752004452406) (lf 9664798854) (lf 9664798854)) (node (lf 31339772796967) (lf 14497079388) (lf 31339772796967) (lf 31339772796967)) (node (lf 16846250187) (lf 9002839851673342902292) (lf 16846250187) (lf 16846250187)) (node (lf 3490135) (lf 909835982554611782) (lf 3490135) (lf 3490135))) (node (node (lf 936836693155233928) (lf 1135039062123446362) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 16980123837) (lf 945830694041813000) (lf 16980123837) (lf 16980123837)) (node (lf 2039929) (lf 91266713714726) (lf 2039929) (lf 2039929)) (lf 702640708586242064)) (node (node (lf 85835946946058649289785356) (lf 1004406080929234964) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 100949364644900102929432590) (lf 666609716838957068) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2105595) (lf 909830483788398640) (lf 2105595) (lf 2105595)) (lf 837755296490422296)) (node (node (lf 1515687) (lf 122610043469874) (lf 1515687) (lf 1515687)) (node (lf 999919527894007962) (lf 9002902897670079692812) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3490079) (lf 846777892263657528) (lf 3490079) (lf 3490079)) (lf 1080963976596471836))) (node (node (node (lf 15944059559941) (lf 1080977172749467706) (lf 15944059559941) (lf 15944059559941)) (node (lf 9076653868811560468630) (lf 134148203995228) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16040943791) (lf 972891878654083092) (lf 16040943791) (lf 16040943791)) (node (lf 3228003) (lf 1098987168515031110) (lf 3228003) (lf 3228003))) (node (node (lf 7748434236364146507923) (lf 909832137216704520) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 96718788228421268019740704) (lf 972878683709046792) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1153058410315284664) (lf 6936804527508742930474) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 8043483056850111528976)) (node (node (lf 778267) (lf 1004396186532397094) (lf 778267) (lf 778267)) (node (lf 5436465169) (lf 765688905688498188) (lf 5436465169) (lf 5436465169)) (node (lf 8658067577) (lf 111057654333488) (lf 8658067577) (lf 8658067577)) (lf 837769590141796376)) (node (node (lf 1548459) (lf 122607895412792) (lf 1548459) (lf 1548459)) (node (lf 778319) (lf 1098955282677727244) (lf 778319) (lf 778319)) (node (lf 3309873) (lf 936849884542795832) (lf 3309873) (lf 3309873)) (lf 8043708243428550230044)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819750796135940142) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1369129474381430800) (lf 945866978798223434) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1990891) (lf 765693307761541140) (lf 1990891) (lf 1990891)) (node (lf 3522881) (lf 891816086486958140) (lf 3522881) (lf 3522881))) (node (node (lf 11745239183) (lf 981890278326222912) (lf 11745239183) (lf 11745239183)) (node (lf 94905178124558541550665770) (lf 9002641686692668473352) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16846315699) (lf 118758396264486) (lf 16846315699) (lf 16846315699)) (node (lf 3408249) (lf 1098992666073202768) (lf 3408249) (lf 3408249))) (node (node (lf 31337759285257) (lf 1004400582834143244) (lf 31337759285257) (lf 31337759285257)) (node (lf 126457663250566) (lf 909801898499457032) (lf 126457663250566) (lf 126457663250566)) (node (lf 9298289549712696230074) (lf 936842188229836842) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 1080966174814453776)) (node (node (lf 2214830105) (lf 860288695306485802) (lf 2214830105) (lf 2214830105)) (node (lf 133605092909203) (lf 76973062094860) (lf 133605092909203) (lf 133605092909203)) (node (lf 3318163) (lf 7248609328) (lf 3318163) (lf 3318163)) (lf 981897974504865816))) (node (node (node (lf 11208351879) (lf 1080981569990737966) (lf 11208351879) (lf 11208351879)) (node (lf 4094058517) (lf 122609505992784) (lf 4094058517) (lf 4094058517)) (node (lf 1108016365720617126) (lf 7674647256766074994708) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3539279) (lf 9002956967253887303740) (lf 3539279) (lf 3539279))) (node (node (lf 82209907356971112272592904) (lf 1135039061318139982) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 8389107771) (lf 747672311913824264) (lf 8389107771) (lf 8389107771)) (node (lf 8121147479) (lf 909818391173873702) (lf 8121147479) (lf 8121147479)) (node (lf 3539327) (lf 134148204101736) (lf 3539327) (lf 3539327))) (node (node (lf 14698111123) (lf 105012756545548) (lf 14698111123) (lf 14698111123)) (node (lf 15772377291) (lf 74774039199752) (lf 15772377291) (lf 15772377291)) (node (lf 1153060609606975676) (lf 1098976173398310960) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 9298122862643030704144)) (node (node (lf 417827) (lf 14497079344) (lf 417827) (lf 417827)) (node (lf 135804250415303) (lf 7748479264659274694668) (lf 135804250415303) (lf 135804250415303)) (node (lf 3408153) (lf 118759202062386) (lf 3408153) (lf 3408153)) (lf 7084333436405832597532))) (node (node (node (lf 5033385995) (lf 963870382258569270) (lf 5033385995) (lf 5033385995)) (node (lf 93696104730989123407855638) (lf 14496366687) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1639378441399517284) (lf 7748479269057321205780) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3244381) (lf 936857580318883910) (lf 3244381) (lf 3244381))) (node (node (lf 3422724115) (lf 1135043453861691488) (lf 3422724115) (lf 3422724115)) (node (lf 516155) (lf 74774038839304) (lf 516155) (lf 516155)) (node (lf 13872528070710259515448) (lf 828755793683021866) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 864770297587499024)) (node (node (lf 103914386186389) (lf 1004418175557320724) (lf 103914386186389) (lf 103914386186389)) (node (lf 114912858267791) (lf 6272640659568023879692) (lf 114912858267791) (lf 114912858267791)) (node (lf 2105535) (lf 103360267518000) (lf 2105535) (lf 2105535)) (lf 981870486713761816)) (node (node (lf 12349390984) (lf 1098976173398679602) (lf 12349390984) (lf 12349390984)) (node (lf 68725987057755) (lf 972891878117212172) (lf 68725987057755) (lf 68725987057755)) (node (lf 3309863) (lf 891813887463702584) (lf 3309863) (lf 3309863)) (lf 837755299040804892))) (node (node (node (lf 1206980094170578948) (lf 131953878368314) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 8120639543) (lf 134155384815720) (lf 8120639543) (lf 8120639543)) (node (lf 8855513644349823500462) (lf 118757188665364) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3211625) (lf 118760812675146) (lf 3211625) (lf 3211625))) (node (node (lf 1946361877) (lf 122610043125768) (lf 1946361877) (lf 1946361877)) (node (lf 1153027620231151800) (lf 9002839845076273135624) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153058410180837560) (lf 972878685990748202) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 9297861653864642740240)) (node (node (lf 1319067) (lf 860288695038050342) (lf 1319067) (lf 1319067)) (node (lf 16174948559) (lf 7748398199865981878284) (lf 16174948559) (lf 16174948559)) (node (lf 8658034753) (lf 114355383959600) (lf 8658034753) (lf 8658034753)) (lf 1116992771199516696)) (node (node (lf 1433647) (lf 122610043551804) (lf 1433647) (lf 1433647)) (node (lf 70925010313297) (lf 747678905225494548) (lf 70925010313297) (lf 70925010313297)) (node (lf 3424565) (lf 945857082992246840) (lf 3424565) (lf 3424565)) (lf 9298086840443081441308)))) (node (node (node (node (lf 9799024774) (lf 8043618181331607306286) (lf 9799024774) (lf 9799024774)) (node (lf 1466419) (lf 111057050501194) (lf 1466419) (lf 1466419)) (node (lf 7852630117) (lf 846758097833033748) (lf 7852630117) (lf 7852630117)) (node (lf 3457353) (lf 909830484996472892) (lf 3457353) (lf 3457353))) (node (node (lf 11745222791) (lf 1116998268757999680) (lf 11745222791) (lf 11745222791)) (node (lf 138001394393267) (lf 6789068426640514777096) (lf 138001394393267) (lf 138001394393267)) (node (lf 8121131123) (lf 7748461264554416341030) (lf 8121131123) (lf 8121131123)) (node (lf 3539321) (lf 115455969525842) (lf 3539321) (lf 3539321))) (node (node (lf 10330428896601853558792) (lf 891817738975625228) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 5436399625) (lf 936823495458422792) (lf 5436399625) (lf 5436399625)) (node (lf 68727329366109) (lf 118758665158698) (lf 68727329366109) (lf 68727329366109)) (lf 7896071233846752313360)) (node (node (lf 2214797329) (lf 118760074985514) (lf 2214797329) (lf 2214797329)) (node (lf 2007251) (lf 6936804511016068513804) (lf 2007251) (lf 2007251)) (node (lf 3195149) (lf 972878686527619122) (lf 3195149) (lf 3195149)) (lf 1135020364117164056))) (node (node (node (lf 13356032135) (lf 1116988373153349678) (lf 13356032135) (lf 13356032135)) (node (lf 7852236857) (lf 1098992666073096272) (lf 7852236857) (lf 7852236857)) (node (lf 1925227) (lf 7305739396888977145876) (lf 1925227) (lf 1925227)) (node (lf 3162451) (lf 1098997068951617596) (lf 3162451) (lf 3162451))) (node (node (lf 114908697059465) (lf 1135024762163822678) (lf 114908697059465) (lf 114908697059465)) (node (lf 68723839311901) (lf 7453250292487068925960) (lf 68723839311901) (lf 68723839311901)) (node (lf 16712130791) (lf 936839989206581286) (lf 16712130791) (lf 16712130791)) (lf 138546786885656)) (node (node (lf 8043618171440365453450) (lf 122604942622732) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1712331) (lf 1098953083654602760) (lf 1712331) (lf 1712331)) (node (lf 1056887) (lf 936849882931986480) (lf 1056887) (lf 1056887)) (lf 131951059795984)) (node (node (lf 10847144907794593103878) (lf 12818645040) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 9076798002144061571222) (lf 846753703007846412) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3244315) (lf 1098976173398753330) (lf 3244315) (lf 3244315)) (lf 9150368772665060474908))) (node (node (node (lf 13624254603) (lf 1116992771199860790) (lf 13624254603) (lf 13624254603)) (node (lf 135802102669491) (lf 14967046252) (lf 135802102669491) (lf 135802102669491)) (node (lf 200119438647396) (lf 846758101054357524) (lf 200119438647396) (lf 200119438647396)) (node (lf 3375457) (lf 945864780647383110) (lf 3375457) (lf 3375457))) (node (node (lf 10403094675) (lf 1004379691844468744) (lf 10403094675) (lf 10403094675)) (node (lf 1564859) (lf 972875385174114312) (lf 1564859) (lf 1564859)) (node (lf 136905775554777) (lf 945849385739485226) (lf 136905775554777) (lf 136905775554777)) (lf 131951059206160)) (node (node (lf 846764701413228692) (lf 81370236551188) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 131405532684431) (lf 7305658327697637818380) (lf 131405532684431) (lf 131405532684431)) (node (lf 2056383) (lf 909835981346619440) (lf 2056383) (lf 2056383)) (lf 1134992876326060056)) (node (node (lf 10994736881380117200906) (lf 1004417078461595704) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1567320846489067610) (lf 945832894541742092) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 3244331) (lf 7748542339243313807416) (lf 3244331) (lf 3244331)) (lf 7600923335263932383260))) (node (node (node (lf 10537246859) (lf 1135039059975962682) (lf 10537246859) (lf 10537246859)) (node (lf 4362543129) (lf 6124949611188743929864) (lf 4362543129) (lf 4362543129)) (node (lf 140753663541456) (lf 81370840530964) (lf 140753663541456) (lf 140753663541456)) (node (lf 3178861) (lf 111057923014730) (lf 3178861) (lf 3178861))) (node (node (lf 10470203538) (lf 122604674154504) (lf 10470203538) (lf 10470203538)) (node (lf 581699) (lf 7748479262460251439112) (lf 581699) (lf 581699)) (node (lf 8389615675) (lf 846770195682263082) (lf 8389615675) (lf 8389615675)) (lf 8043564121643404345360)) (node (node (lf 1826977) (lf 1004411579695415334) (lf 1826977) (lf 1826977)) (node (lf 1728595) (lf 765688909715030028) (lf 1728595) (lf 1728595)) (node (lf 17249050817) (lf 118761349333040) (lf 17249050817) (lf 17249050817)) (lf 981886979388424216)) (node (node (lf 61026184060967) (lf 1099000917242314812) (lf 61026184060967) (lf 61026184060967)) (node (lf 106390194929471084095471648) (lf 747678908983590932) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3424567) (lf 118759604682808) (lf 3424567) (lf 3424567)) (lf 9150548916650155622428))))) (node (node (node (node (node (lf 90117) (lf 131951865102364) (lf 90117) (lf 90117)) (node (lf 131403384971431) (lf 122608834805830) (lf 131403384971431) (lf 131403384971431)) (node (lf 876647) (lf 6789167512429386874900) (lf 876647) (lf 876647)) (node (lf 3440955) (lf 1098979471933538360) (lf 3440955) (lf 3440955))) (node (node (lf 1286285) (lf 1080977173152120896) (lf 1286285) (lf 1286285)) (node (lf 136902151184567) (lf 7305541231908302716936) (lf 136902151184567) (lf 136902151184567)) (node (lf 7852679219) (lf 1098959680724369428) (lf 7852679219) (lf 7852679219)) (node (lf 3342701) (lf 118761215328336) (lf 3342701) (lf 3342701))) (node (node (lf 5838659603) (lf 1004384090159480844) (lf 5838659603) (lf 5838659603)) (node (lf 5302181895) (lf 9002857859474782650376) (lf 5302181895) (lf 5302181895)) (node (lf 16980599003) (lf 7674755355251759988778) (lf 16980599003) (lf 16980599003)) (lf 819734303461523472)) (node (node (lf 1237135) (lf 122606687322150) (lf 1237135) (lf 1237135)) (node (lf 14698602707) (lf 891789696731316236) (lf 14698602707) (lf 14698602707)) (node (lf 3162371) (lf 14496268336) (lf 3162371) (lf 3162371)) (lf 927847081589604376))) (node (node (node (lf 2617319431) (lf 864786792409727022) (lf 2617319431) (lf 2617319431)) (node (lf 133603213598867) (lf 1098989367538212938) (lf 133603213598867) (lf 133603213598867)) (node (lf 7047274535) (lf 118757188304916) (lf 7047274535) (lf 7047274535)) (node (lf 3293515) (lf 936852082760745020) (lf 3293515) (lf 3293515))) (node (node (lf 26939175854093) (lf 963883576398102606) (lf 26939175854093) (lf 26939175854093)) (node (lf 9224227824150620029082) (lf 666607517815701512) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16712114419) (lf 846767995585265702) (lf 16712114419) (lf 16712114419)) (node (lf 3416479) (lf 134154915053660) (lf 3416479) (lf 3416479))) (node (node (lf 6107389979) (lf 1004417075508805644) (lf 6107389979) (lf 6107389979)) (node (lf 12175328519692063694914) (lf 945830695786921992) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 114852675792889672658419772) (lf 1098971775352242218) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 9298023783451228373008)) (node (node (lf 6510092321) (lf 105015306240048) (lf 6510092321) (lf 6510092321)) (node (lf 16443449493) (lf 972878683977482252) (lf 16443449493) (lf 16443449493)) (node (lf 3440913) (lf 9002857882564526833714) (lf 3440913) (lf 3440913)) (lf 1135026961187029016))) (node (node (node (lf 1677795333) (lf 1080966177364590646) (lf 1677795333) (lf 1677795333)) (node (lf 11363716799950966112276) (lf 122609640210514) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 7181262891) (lf 828743701471100948) (lf 7181262891) (lf 7181262891)) (node (lf 3359063) (lf 1098981670956892220) (lf 3359063) (lf 3359063))) (node (node (lf 7674566190327676371080) (lf 1117012562409160794) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12685107357) (lf 828737101985349640) (lf 12685107357) (lf 12685107357)) (node (lf 16577781975) (lf 1098997067475222566) (lf 16577781975) (lf 16577781975)) (lf 864786790262095907)) (node (node (lf 51129237020685) (lf 1004396185324437524) (lf 51129237020685) (lf 51129237020685)) (node (lf 1695823) (lf 6936642381429482881036) (lf 1695823) (lf 1695823)) (node (lf 974959) (lf 101162317971504) (lf 974959) (lf 974959)) (lf 9298275985030361579536)) (node (node (lf 12282290311) (lf 860288695843356722) (lf 12282290311) (lf 12282290311)) (node (lf 1794139) (lf 891789698207891468) (lf 1794139) (lf 1794139)) (node (lf 3522845) (lf 972880885953560632) (lf 3522845) (lf 3522845)) (lf 7896026204447548293148))) (node (node (node (lf 7453250302387237781643) (lf 864793389479493690) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9076653869361651925158) (lf 14966128732) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16175194319) (lf 9002902902068126203924) (lf 16175194319) (lf 16175194319)) (node (lf 3514795) (lf 108858631225414) (lf 3514795) (lf 3514795))) (node (node (lf 12013756563) (lf 860288693024784392) (lf 12013756563) (lf 12013756563)) (node (lf 96716463925156082222497824) (lf 7453313342881852227592) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 136905641107641) (lf 1098971775351783466) (lf 136905641107641) (lf 136905641107641)) (lf 6862891436130552741904)) (node (node (lf 270351) (lf 1098959680724262932) (lf 270351) (lf 270351)) (node (lf 8781650092016033906830) (lf 747674510937079820) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1958079) (lf 945866977925742640) (lf 1958079) (lf 1958079)) (lf 131953072652312)) (node (node (lf 15772115115) (lf 122607895281720) (lf 15772115115) (lf 15772115115)) (node (lf 794719) (lf 1098997065730392076) (lf 794719) (lf 794719)) (node (lf 3178801) (lf 9002920936257845018680) (lf 3178801) (lf 3178801)) (lf 9150449837458353291292)))) (node (node (node (node (lf 155655) (lf 1135039057962696732) (lf 155655) (lf 155655)) (node (lf 1071961176664227982) (lf 1099000917913403462) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 106994141370981130044981282) (lf 972870987932844052) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408193) (lf 7453376421863937851452) (lf 3408193) (lf 3408193))) (node (node (lf 5301985295) (lf 1080981571198697536) (lf 5301985295) (lf 5301985295)) (node (lf 1531963) (lf 630578720796672008) (lf 1531963) (lf 1531963)) (node (lf 16443662547) (lf 891803990382477350) (lf 16443662547) (lf 16443662547)) (node (lf 3277173) (lf 1098992666073071696) (lf 3277173) (lf 3277173))) (node (node (lf 12282159239) (lf 1004396184787566604) (lf 12282159239) (lf 12282159239)) (node (lf 127008023044231) (lf 9002902895471056437256) (lf 127008023044231) (lf 127008023044231)) (node (lf 16846250203) (lf 909820590465564714) (lf 16846250203) (lf 16846250203)) (lf 7084387473004291375120)) (node (node (lf 1826959) (lf 1098983323579875366) (lf 1826959) (lf 1826959)) (node (lf 14698569875) (lf 118756651433996) (lf 14698569875) (lf 14698569875)) (node (lf 3260675) (lf 6980075568) (lf 3260675) (lf 3260675)) (lf 131954280759320))) (node (node (node (lf 10134560903) (lf 927837187193028654) (lf 10134560903) (lf 10134560903)) (node (lf 133053390676114) (lf 114355585384528) (lf 133053390676114) (lf 133053390676114)) (node (lf 16577781959) (lf 1098959680723877908) (lf 16577781959) (lf 16577781959)) (node (lf 3440975) (lf 945859282015502396) (lf 3440975) (lf 3440975))) (node (node (lf 44532435656717) (lf 1117005965339394126) (lf 44532435656717) (lf 44532435656717)) (node (lf 4362575931) (lf 747672308155727880) (lf 4362575931) (lf 4362575931)) (node (lf 2023543) (lf 972886382303821862) (lf 2023543) (lf 2023543)) (node (lf 3408255) (lf 7248609372) (lf 3408255) (lf 3408255))) (node (node (lf 12550643867) (lf 122610043158540) (lf 12550643867) (lf 12550643867)) (node (lf 14698537163) (lf 118756383490056) (lf 14698537163) (lf 14698537163)) (node (lf 141304224719037) (lf 945853783786012720) (lf 141304224719037) (lf 141304224719037)) (lf 9298086833846011674640)) (node (node (lf 105563922071696) (lf 108864469516336) (lf 105563922071696) (lf 105563922071696)) (node (lf 12618104422856248672278) (lf 9002839847275296391180) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3277077) (lf 9002956961756329164850) (lf 3277077) (lf 3277077)) (lf 136355548954648))) (node (node (node (lf 1138699) (lf 9298023804341949300790) (lf 1138699) (lf 1138699)) (node (lf 31339772698647) (lf 14496292956) (lf 31339772698647) (lf 31339772698647)) (node (lf 16846250155) (lf 7305757411287486660628) (lf 16846250155) (lf 16846250155)) (node (lf 3539287) (lf 909835983628353606) (lf 3539287) (lf 3539287))) (node (node (lf 936836693155217544) (lf 9298276025712291807322) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 16980091037) (lf 118756382998536) (lf 16980091037) (lf 16980091037)) (node (lf 66528306077753) (lf 1098969576328986662) (lf 66528306077753) (lf 66528306077753)) (lf 783705503086870544)) (node (node (lf 85837127663781805736280084) (lf 1004411578487455764) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 114912858300615) (lf 666609717644263436) (lf 114912858300615) (lf 114912858300615)) (node (lf 2105591) (lf 936852081955274800) (lf 2105591) (lf 2105591)) (lf 864776894657298456)) (node (node (lf 1368201) (lf 122607492628530) (lf 1368201) (lf 1368201)) (node (lf 1126021967331868826) (lf 909804096717406220) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3162407) (lf 9002857885863061717048) (lf 3162407) (lf 3162407)) (lf 9150404801462079504412))) (node (node (node (lf 9887580933094851559428) (lf 963872581281824826) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1515577) (lf 134155384815708) (lf 1515577) (lf 1515577)) (node (lf 16040911055) (lf 936830093601931284) (lf 16040911055) (lf 16040911055)) (node (lf 3260771) (lf 1098987168515063878) (lf 3260771) (lf 3260771))) (node (node (lf 1220629) (lf 936853734980976648) (lf 1220629) (lf 1220629)) (node (lf 106115557171361) (lf 828737104401334280) (lf 106115557171361) (lf 106115557171361)) (node (lf 9445854497302812229816) (lf 7453313361573549899818) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 702640713149677584)) (node (node (lf 188431) (lf 105014500917286) (lf 188431) (lf 188431)) (node (lf 53331750412305) (lf 6789167508031340363788) (lf 53331750412305) (lf 53331750412305)) (node (lf 8658067553) (lf 111057922768944) (lf 8658067553) (lf 8658067553)) (lf 864791188308672536)) (node (node (lf 1400973) (lf 1099000916973879352) (lf 1400973) (lf 1400973)) (node (lf 1827035) (lf 76973062553612) (lf 1827035) (lf 1827035)) (node (lf 3326257) (lf 936849884811231288) (lf 3326257) (lf 3326257)) (lf 927827291588378652)))) (node (node (node (node (lf 1138823) (lf 1080963977804431406) (lf 1138823) (lf 1138823)) (node (lf 167130062790702) (lf 118760813355082) (lf 167130062790702) (lf 167130062790702)) (node (lf 16242262246) (lf 9002776801278559600660) (lf 16242262246) (lf 16242262246)) (node (lf 3547567) (lf 891816087292264508) (lf 3547567) (lf 3547567))) (node (node (lf 13892722831) (lf 1080983770221985856) (lf 13892722831) (lf 13892722831)) (node (lf 94905178124558541550665754) (lf 6124985639985762959368) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16309182643) (lf 91265639514150) (lf 16309182643) (lf 16309182643)) (node (lf 3424633) (lf 118761349513298) (lf 3424633) (lf 3424633))) (node (node (lf 84626873552489231146975240) (lf 860288693293219852) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 126458200121478) (lf 909801898767892488) (lf 126458200121478) (lf 126458200121478)) (node (lf 2072701) (lf 972892979642122282) (lf 2072701) (lf 2072701)) (lf 9150422809263519252496)) (node (node (lf 2214830097) (lf 1004406082405629994) (lf 2214830097) (lf 2214830097)) (node (lf 1089990970954113170) (lf 1098955282677366796) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 3326211) (lf 134148204068912) (lf 3326211) (lf 3326211)) (lf 113256140750872))) (node (node (node (lf 13355835527) (lf 981880382721572910) (lf 13355835527) (lf 13355835527)) (node (lf 7852236851) (lf 114362027966544) (lf 7852236851) (lf 7852236851)) (node (lf 8121032807) (lf 972875385979420692) (lf 8121032807) (lf 8121032807)) (node (lf 3211601) (lf 118759873019964) (lf 3211601) (lf 3211601))) (node (node (lf 82209907429036952849072136) (lf 9298276019115222040654) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 68723570860061) (lf 747672312182259720) (lf 68723570860061) (lf 68723570860061)) (node (lf 8121147447) (lf 909818391442309158) (lf 8121147447) (lf 8121147447)) (lf 783705504496336912)) (node (node (lf 12550627467) (lf 122604942589964) (lf 12550627467) (lf 12550627467)) (node (lf 14698504331) (lf 1098953083654471688) (lf 14698504331) (lf 14698504331)) (node (lf 140754468946108) (lf 846777889042399280) (lf 140754468946108) (lf 140754468946108)) (lf 981863890047156240)) (node (node (lf 1368103) (lf 14496292912) (lf 1368103) (lf 1368103)) (node (lf 119311441649815) (lf 972880883000770572) (lf 119311441649815) (lf 119311441649815)) (node (lf 3424537) (lf 1098997068280528946) (lf 3424537) (lf 3424537)) (lf 7895990175650529263644))) (node (node (node (lf 5033517067) (lf 1080981570527608886) (lf 5033517067) (lf 5033517067)) (node (lf 93696104730989123407757334) (lf 14967046248) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 200118431989860) (lf 972880883537641492) (lf 200118431989860) (lf 200118431989860)) (node (lf 3277149) (lf 936857581392625734) (lf 3277149) (lf 3277149))) (node (node (lf 5570207763) (lf 1135043461646352504) (lf 5570207763) (lf 5570207763)) (node (lf 516151) (lf 1098953083654111240) (lf 516151) (lf 516151)) (node (lf 13872496543863466164280) (lf 846770192460939306) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 927820693310210064)) (node (node (lf 103914654638229) (lf 118760074805268) (lf 103914654638229) (lf 103914654638229)) (node (lf 131405666967695) (lf 747674507178983436) (lf 131405666967695) (lf 131405666967695)) (node (lf 2056439) (lf 103361072824368) (lf 2056439) (lf 2056439)) (lf 85768349646872)) (node (node (lf 1400875) (lf 860290895269298232) (lf 1400875) (lf 1400875)) (node (lf 53332555816989) (lf 936825695286984716) (lf 53332555816989) (lf 53332555816989)) (node (lf 3326247) (lf 891813888269008952) (lf 3326247) (lf 3326247)) (lf 1080966175619760156))) (node (node (node (lf 1206980094371930116) (lf 1116994970223116346) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 35737953558553) (lf 134148204101727) (lf 35737953558553) (lf 35737953558553)) (node (lf 140753663541456) (lf 118757188763668) (lf 140753663541456) (lf 140753663541456)) (node (lf 3228009) (lf 1098997069891141706) (lf 3228009) (lf 3228009))) (node (node (lf 1677893637) (lf 74773166784520) (lf 1677893637) (lf 1677893637)) (node (lf 9445602264933595545760) (lf 7305757404690416893960) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 2056315) (lf 828755796099006506) (lf 2056315) (lf 2056315)) (lf 6715398548333900709904)) (node (node (lf 1319063) (lf 1004403883113906214) (lf 1319063) (lf 1319063)) (node (lf 14027448465) (lf 972870987395973132) (lf 14027448465) (lf 14027448465)) (node (lf 8657838145) (lf 114356189265968) (lf 8657838145) (lf 8657838145)) (lf 1135007169977434136)) (node (node (lf 26941189349415) (lf 105015977672764) (lf 26941189349415) (lf 26941189349415)) (node (lf 12987084341976450695248) (lf 6936723450620822208532) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3506485) (lf 945857083797553208) (lf 3506485) (lf 3506485)) (lf 8043744272225569259548)))) (node (node (node (node (lf 872488965) (lf 837765194645454894) (lf 872488965) (lf 872488965)) (node (lf 3959873587) (lf 122609103241290) (lf 3959873587) (lf 3959873587)) (node (lf 1892455) (lf 891794094777827348) (lf 1892455) (lf 1892455)) (node (lf 3539273) (lf 909830485801779260) (lf 3539273) (lf 3539273))) (node (node (lf 13892706439) (lf 1135012667535917120) (lf 13892706439) (lf 13892706439)) (node (lf 102816351084699) (lf 6936642379230459625480) (lf 102816351084699) (lf 102816351084699)) (node (lf 8389599349) (lf 972878685722312742) (lf 8389599349) (lf 8389599349)) (node (lf 3187075) (lf 1098993765584797778) (lf 3187075) (lf 3187075))) (node (node (lf 10330428900450345598984) (lf 1004411577950584844) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 7047012361) (lf 936823496532164616) (lf 7047012361) (lf 7047012361)) (node (lf 68727329366077) (lf 118758665191466) (lf 68727329366077) (lf 68727329366077)) (lf 8043645186436697161744)) (node (node (lf 4362346521) (lf 122610043404330) (lf 4362346521) (lf 4362346521)) (node (lf 1728661) (lf 7305739392490930634764) (lf 1728661) (lf 1728661)) (node (lf 3244301) (lf 9002839868166017318962) (lf 3244301) (lf 3244301)) (lf 117654187327512))) (node (node (node (lf 7305658333200028598407) (lf 1135002771931267118) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7852204053) (lf 1099000918584492112) (lf 7852204053) (lf 7852204053)) (node (lf 8255283307) (lf 7453313349478921994260) (lf 8255283307) (lf 8255283307)) (node (lf 3227987) (lf 103361073086524) (lf 3227987) (lf 3227987))) (node (node (lf 114908697043081) (lf 1117024663345496150) (lf 114908697043081) (lf 114908697043081)) (node (lf 8389107741) (lf 972870987127537672) (lf 8389107741) (lf 8389107741)) (node (lf 16712130775) (lf 945847188461338662) (lf 16712130775) (lf 16712130775)) (lf 138546787147800)) (node (node (lf 1286173) (lf 1098955282677751820) (lf 1286173) (lf 1286173)) (node (lf 14027415693) (lf 6124985642184786214924) (lf 14027415693) (lf 14027415693)) (node (lf 1056879) (lf 945857082320945200) (lf 1056879) (lf 1056879)) (lf 1116971880478933008)) (node (node (lf 10847144912192639614982) (lf 12818677808) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 9076798002144061472918) (lf 9002857861673805905932) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3375389) (lf 1098976173398786098) (lf 3375389) (lf 3375389)) (lf 9297942725255005323292))) (node (node (node (lf 11476787339) (lf 1135007169977778230) (lf 11476787339) (lf 11476787339)) (node (lf 100617327796375) (lf 134154915668084) (lf 100617327796375) (lf 100617327796375)) (node (lf 1957999) (lf 9002857866071852417044) (lf 1957999) (lf 1957999)) (node (lf 3408225) (lf 118760544108614) (lf 3408225) (lf 3408225))) (node (node (lf 12013707411) (lf 860278797419986952) (lf 12013707411) (lf 12013707411)) (node (lf 1564855) (lf 801715507710803976) (lf 1564855) (lf 1564855)) (node (lf 136905775554745) (lf 118758664699946) (lf 136905775554745) (lf 136905775554745)) (lf 1116971880478343184)) (node (node (lf 846764701413228684) (lf 122605479362580) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 8781650092566125297862) (lf 7453232280287582666764) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023663) (lf 945864778902454320) (lf 2023663) (lf 2023663)) (lf 819750793317302296)) (node (node (lf 12550791339) (lf 118760075100216) (lf 12550791339) (lf 12550791339)) (node (lf 1567305453124927516) (lf 945832894810177548) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 3309867) (lf 972888582535069752) (lf 3309867) (lf 3309867)) (lf 7896071240443822080028))) (node (node (node (lf 1155211) (lf 9298276008120105762874) (lf 1155211) (lf 1155211)) (node (lf 8120705081) (lf 6272523563778688778248) (lf 8120705081) (lf 8120705081)) (node (lf 140753663541456) (lf 81371108966420) (lf 140753663541456) (lf 140753663541456)) (node (lf 3195245) (lf 972892982192259152) (lf 3195245) (lf 3195245))) (node (node (lf 1237015) (lf 105012488142856) (lf 1237015) (lf 1237015)) (node (lf 614467) (lf 972880882732335112) (lf 614467) (lf 614467)) (node (lf 8255332411) (lf 9002857878166480322602) (lf 8255332411) (lf 8255332411)) (lf 783705506442493968)) (node (node (lf 1269911) (lf 1004413778718703654) (lf 1269911) (lf 1269911)) (node (lf 12470512453668972421186) (lf 9002776796880513089548) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 17249018097) (lf 115454895603760) (lf 17249018097) (lf 17249018097)) (lf 102261024309272)) (node (node (lf 61026049810471) (lf 909835989198389318) (lf 61026049810471) (lf 61026049810471)) (node (lf 12987084341976450596896) (lf 747678909252026388) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3506487) (lf 118759604715576) (lf 3506487) (lf 3506487)) (lf 9298122869240100470812))))) (node (node (node (node (node (lf 155653) (lf 1116978477548699676) (lf 155653) (lf 155653)) (node (lf 855780147877691534) (lf 108864469794886) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 942183) (lf 7305676346494193844244) (lf 942183) (lf 942183)) (node (lf 3506491) (lf 101162318364728) (lf 3506491) (lf 3506491))) (node (node (lf 1171471) (lf 9150512907644345892928) (lf 1171471) (lf 1171471)) (node (lf 16711622839) (lf 7453115184498247565320) (lf 16711622839) (lf 16711622839)) (node (lf 7718199347) (lf 765703199339659302) (lf 7718199347) (lf 7718199347)) (node (lf 3285391) (lf 1098997070293794896) (lf 3285391) (lf 3285391))) (node (node (lf 5838921751) (lf 860278797688422412) (lf 5838921751) (lf 5838921751)) (node (lf 127008023109831) (lf 972886380290555912) (lf 127008023109831) (lf 127008023109831)) (node (lf 16980598971) (lf 972888581595545642) (lf 16980598971) (lf 16980598971)) (lf 1080963975791165456)) (node (node (lf 1564823) (lf 105014501376038) (lf 1564823) (lf 1564823)) (node (lf 16309215443) (lf 909804095509233676) (lf 16309215443) (lf 16309215443)) (node (lf 3195139) (lf 14496366640) (lf 3195139) (lf 3195139)) (lf 963875879145439256))) (node (node (node (lf 4764803079) (lf 1080969475362652206) (lf 4764803079) (lf 4764803079)) (node (lf 102266796662930) (lf 945870277333106768) (lf 102266796662930) (lf 102266796662930)) (node (lf 6912794663) (lf 81370034864148) (lf 6912794663) (lf 6912794663)) (node (lf 3342667) (lf 936852083566051388) (lf 3342667) (lf 3342667))) (node (node (lf 26939175854089) (lf 1080981572138221646) (lf 26939175854089) (lf 26939175854089)) (node (lf 9224227824150619963546) (lf 666607518621007880) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16980549875) (lf 846767996390572070) (lf 16980549875) (lf 16980549875)) (node (lf 3539325) (lf 14496399464) (lf 3539325) (lf 3539325))) (node (node (lf 85232590957988797898440714) (lf 945832893937762316) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12175256455500754599946) (lf 9002956938666584981512) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 114852675792889672658288700) (lf 1098971775352274986) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 927820694518611984)) (node (node (lf 10805813393) (lf 105015708942384) (lf 10805813393) (lf 10805813393)) (node (lf 2007189) (lf 828739303424589836) (lf 2007189) (lf 2007189)) (node (lf 3457297) (lf 972888582132416562) (lf 3457297) (lf 3457297)) (lf 16106913816))) (node (node (node (lf 1677860873) (lf 864791190456238134) (lf 1677860873) (lf 1677860873)) (node (lf 1387172460931514388) (lf 115455969452114) (lf 1387172460931514388) (lf 1387172460931514388)) (node (lf 16040943819) (lf 828743702276407316) (lf 16040943819) (lf 16040943819)) (node (lf 3424599) (lf 1098981670956924988) (lf 3424599) (lf 3424599))) (node (node (lf 936828446616682632) (lf 1135026961187078234) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16980091067) (lf 846751500763267080) (lf 16980091067) (lf 16980091067)) (node (lf 16577781943) (lf 91266445180966) (lf 16577781943) (lf 16577781943)) (lf 95663954616366)) (node (node (lf 51131384569877) (lf 105013292957716) (lf 51131384569877) (lf 51131384569877)) (node (lf 44535523139655) (lf 7674512144379207122956) (lf 44535523139655) (lf 44535523139655)) (node (lf 974943) (lf 1098979471933243440) (lf 974943) (lf 974943)) (lf 783712100156669976)) (node (node (lf 15503646887) (lf 1004411580500721714) (lf 15503646887) (lf 15503646887)) (node (lf 51133398278219) (lf 891789699013197836) (lf 51133398278219) (lf 51133398278219)) (node (lf 3359007) (lf 846777891189915704) (lf 3359007) (lf 3359007)) (lf 8043600157037493141532))) (node (node (node (lf 1155085) (lf 1080969476167958586) (lf 1155085) (lf 1155085)) (node (lf 9076653869361651925142) (lf 7248535644) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16175194287) (lf 972888580119150612) (lf 16175194287) (lf 16175194287)) (node (lf 3539297) (lf 108858899660870) (lf 3539297) (lf 3539297))) (node (node (lf 14161240211) (lf 891817738707189768) (lf 14161240211) (lf 14161240211)) (node (lf 96718788228421268288241696) (lf 7674674271766769500168) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 141303956054201) (lf 972875387455815722) (lf 141303956054201) (lf 141303956054201)) (lf 7084252365015470014480)) (node (node (lf 778273) (lf 1099000914557960212) (lf 778273) (lf 778273)) (node (lf 1712209) (lf 747674511205515276) (lf 1712209) (lf 1712209)) (node (lf 9445859000902036996286) (lf 118760812396592) (lf 9445859000902036996286) (lf 9445859000902036996286)) (lf 1116988373152940056)) (node (node (lf 129205167022219) (lf 105015709368376) (lf 129205167022219) (lf 129205167022219)) (node (lf 778331) (lf 76972794019852) (lf 778331) (lf 778331)) (node (lf 3211569) (lf 972891881070002232) (lf 3211569) (lf 3211569)) (lf 9298023790048298139676)))) (node (node (node (node (lf 155659) (lf 9298275991627431346204) (lf 155659) (lf 155659)) (node (lf 8781505959233624260750) (lf 936859785985917002) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1925351) (lf 765693306687799316) (lf 1925351) (lf 1925351)) (node (lf 3440961) (lf 7674737350748855124028) (lf 3440961) (lf 3440961))) (node (node (lf 9731956875) (lf 9150548936441364922432) (lf 9731956875) (lf 9731956875)) (node (lf 33539064487979) (lf 630578721601978376) (lf 33539064487979) (lf 33539064487979)) (node (lf 16443662515) (lf 909818389160394790) (lf 16443662515) (lf 16443662515)) (node (lf 3252619) (lf 114356457898064) (lf 3252619) (lf 3252619))) (node (node (lf 14429642887) (lf 105012756086796) (lf 14429642887) (lf 14429642887)) (node (lf 126458200178887) (lf 972888579313844232) (lf 126458200178887) (lf 126458200178887)) (node (lf 16846250171) (lf 972891880130478122) (lf 16846250171) (lf 16846250171)) (lf 7896044212248988041232)) (node (node (lf 8191210140627507527822) (lf 1099000915765919782) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 16309182611) (lf 76971988353036) (lf 16309182611) (lf 16309182611)) (node (lf 3285391) (lf 7248511024) (lf 3285391) (lf 3285391)) (lf 1116998268757737496))) (node (node (node (lf 11208302727) (lf 9150512897748741242926) (lf 11208302727) (lf 11208302727)) (node (lf 3825623061) (lf 122609505894480) (lf 3825623061) (lf 3825623061)) (node (lf 16577781927) (lf 6789203541226405904404) (lf 16577781927) (lf 16577781927)) (node (lf 3457359) (lf 945859282820808764) (lf 3457359) (lf 3457359))) (node (node (lf 44533509398541) (lf 1135020364117311566) (lf 44533509398541) (lf 44533509398541)) (node (lf 35738222026781) (lf 6789149491433807593480) (lf 35738222026781) (lf 35738222026781)) (node (lf 8121147507) (lf 9002902911963730853926) (lf 8121147507) (lf 8121147507)) (node (lf 3441023) (lf 134148204068956) (lf 3441023) (lf 3441023))) (node (node (lf 14698127515) (lf 76972190040076) (lf 14698127515) (lf 14698127515)) (node (lf 15772278987) (lf 1098997065461956616) (lf 15772278987) (lf 15772278987)) (node (lf 140754468946164) (lf 118759201587248) (lf 140754468946164) (lf 140754468946164)) (lf 963849491537641488)) (node (node (lf 319523) (lf 111063492804656) (lf 319523) (lf 319523)) (node (lf 12618104422856248573974) (lf 7453331359479384997900) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3293461) (lf 118759201931314) (lf 3293461) (lf 3293461)) (lf 138554572242968))) (node (node (node (lf 2885787659) (lf 927841585239539766) (lf 2885787659) (lf 2885787659)) (node (lf 65424767508519) (lf 14967046236) (lf 65424767508519) (lf 65424767508519)) (node (lf 15772246187) (lf 7453331363877431509012) (lf 15772246187) (lf 15772246187)) (node (lf 3178845) (lf 9002920943954426413126) (lf 3178845) (lf 3178845))) (node (node (lf 1204243) (lf 136355548954720) (lf 1204243) (lf 1204243)) (node (lf 1135012671898730652) (lf 74772965097480) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 70926621024313) (lf 1098969576329019430) (lf 70926621024313) (lf 70926621024313)) (lf 819734300642705424)) (node (node (lf 85837127663781805736280076) (lf 1004413777510744084) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 131405666967755) (lf 666609717912698892) (lf 131405666967755) (lf 131405666967755)) (node (lf 2105583) (lf 945859281344233520) (lf 2105583) (lf 2105583)) (lf 927827290380009496)) (node (node (lf 12416508041) (lf 122607492759602) (lf 12416508041) (lf 12416508041)) (node (lf 1126021967331803290) (lf 909804097522712588) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3211559) (lf 7674737348549831868472) (lf 3211559) (lf 3211559)) (lf 9297978754052024352796))) (node (node (node (lf 1206973497100812292) (lf 1080981570796044346) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 4362543159) (lf 7248609375) (lf 4362543159) (lf 4362543159)) (node (lf 16040911023) (lf 9002947938064399990804) (lf 16040911023) (lf 16040911023)) (node (lf 3309923) (lf 936859780415881290) (lf 3309923) (lf 3309923))) (node (node (lf 1677893651) (lf 1004417075240370184) (lf 1677893651) (lf 1677893651)) (node (lf 141300197728441) (lf 828737105206640648) (lf 141300197728441) (lf 141300197728441)) (node (lf 1121531563521802424) (lf 7674674290458467172394) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 1080949682139791376)) (node (node (lf 778263) (lf 860285396503117862) (lf 778263) (lf 778263)) (node (lf 6510223377) (lf 7305676342096147333132) (lf 6510223377) (lf 6510223377)) (node (lf 8658067521) (lf 1098989367538040880) (lf 8658067521) (lf 8658067521)) (lf 100062001020952)) (node (node (lf 1548429) (lf 1004411581171810364) (lf 1548429) (lf 1548429)) (node (lf 1827031) (lf 1098955282677825548) (lf 1827031) (lf 1827031)) (node (lf 3375413) (lf 9002947957855609290808) (lf 3375413) (lf 3375413)) (lf 1080977170736201756)))) (node (node (node (node (lf 1204359) (lf 9150404811357684154414) (lf 1204359) (lf 1204359)) (node (lf 167129056133136) (lf 118760812568650) (lf 167129056133136) (lf 167129056133136)) (node (lf 7315726437) (lf 801722100888240148) (lf 7315726437) (lf 7315726437)) (node (lf 3375433) (lf 891816087560699964) (lf 3375433) (lf 3375433))) (node (node (lf 11745222795) (lf 9298140903429819285568) (lf 11745222795) (lf 11745222795)) (node (lf 94905178124558541550600218) (lf 6272559592575707807752) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224480056519836713138) (lf 91266713255974) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3449251) (lf 118761349546066) (lf 3449251) (lf 3449251))) (node (node (lf 10330320810210796666888) (lf 1004403881369075724) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1035945575865442438) (lf 9002920909869565952008) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 68727732084829) (lf 945849387484594218) (lf 68727732084829) (lf 68727732084829)) (lf 9297996761853464100880)) (node (node (lf 4362346525) (lf 891817740988891178) (lf 4362346525) (lf 4362346525)) (node (lf 1777875) (lf 972875385442549772) (lf 1777875) (lf 1777875)) (node (lf 3350935) (lf 134148204101680) (lf 3350935) (lf 3350935)) (lf 131955220398104))) (node (node (node (lf 11208417415) (lf 1080983769014026286) (lf 11208417415) (lf 11208417415)) (node (lf 7852154901) (lf 114356457824336) (lf 7852154901) (lf 7852154901)) (node (lf 8121032805) (lf 9002812830075578630164) (lf 8121032805) (lf 8121032805)) (node (lf 3260753) (lf 118759873118268) (lf 3260753) (lf 3260753))) (node (node (lf 82209907429036952849055752) (lf 131955757416534) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4362575901) (lf 765686706665242632) (lf 4362575901) (lf 4362575901)) (node (lf 7986667575) (lf 972891879862042662) (lf 7986667575) (lf 7986667575)) (lf 105557411520536)) (node (node (lf 14698111115) (lf 105012756578316) (lf 14698111115) (lf 14698111115)) (node (lf 15772246155) (lf 74774039298056) (lf 15772246155) (lf 15772246155)) (node (lf 139105000128700) (lf 891813885987192880) (lf 139105000128700) (lf 139105000128700)) (lf 1080983767000760336)) (node (node (lf 10846928735012479320070) (lf 12818546736) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 9076798002144061571270) (lf 846753701934104588) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3490073) (lf 97863783383090) (lf 3490073) (lf 3490073)) (lf 783712103512260636))) (node (node (node (lf 9597722763) (lf 981884780768084022) (lf 9597722763) (lf 9597722763)) (node (lf 101717107957927) (lf 14497079404) (lf 101717107957927) (lf 101717107957927)) (node (lf 200119438647402) (lf 846758099980615700) (lf 200119438647402) (lf 200119438647402)) (node (lf 3293533) (lf 9002947965552190685254) (lf 3293533) (lf 3293533))) (node (node (lf 5570453523) (lf 14967046207) (lf 5570453523) (lf 5570453523)) (node (lf 516143) (lf 6789203534629336137736) (lf 516143) (lf 516143)) (node (lf 13872528070710259417144) (lf 909820588183650346) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 981863889643962384)) (node (node (lf 6936696433977169445004) (lf 118757188689940) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 131405532717255) (lf 6789149493632830849036) (lf 131405532717255) (lf 131405532717255)) (node (lf 2056431) (lf 103361341259824) (lf 2056431) (lf 2056431)) (lf 131951864545304)) (node (node (lf 10994520702000933650442) (lf 1004406083345154104) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 68725718605853) (lf 936825695555420172) (lf 68725718605853) (lf 68725718605853)) (node (lf 3162411) (lf 891813888537444408) (lf 3162411) (lf 3162411)) (lf 9150422815860589019164))) (node (node (node (lf 86321394720907) (lf 1135009369001033786) (lf 86321394720907) (lf 86321394720907)) (node (lf 66524816023607) (lf 134155384815724) (lf 66524816023607) (lf 66524816023607)) (node (lf 17181843694) (lf 118757188796436) (lf 17181843694) (lf 17181843694)) (node (lf 3260777) (lf 111057654480970) (lf 3260777) (lf 3260777))) (node (node (lf 10182728842672787832836) (lf 122604674056200) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1153027620231151776) (lf 7453331357280361742344) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 8389615731) (lf 9002839863767970807850) (lf 8389615731) (lf 8389615731)) (lf 6862972500923845558288)) (node (node (lf 1319055) (lf 860290894061338662) (lf 1319055) (lf 1319055)) (node (lf 16174948497) (lf 765688908641288204) (lf 16174948497) (lf 16174948497)) (node (lf 17249050873) (lf 114356457701424) (lf 17249050873) (lf 17249050873)) (lf 864793387331960856)) (node (node (lf 61026184060971) (lf 122608163717180) (lf 61026184060971) (lf 61026184060971)) (node (lf 12986944728738600452128) (lf 972868788909555732) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3359031) (lf 945857084065988664) (lf 3359031) (lf 3359031)) (lf 963856088607408156)))) (node (node (node (node (lf 1409359877) (lf 1080966176827719726) (lf 1409359877) (lf 1409359877)) (node (lf 102816619585683) (lf 111063493050442) (lf 102816619585683) (lf 102816619585683)) (node (lf 7449944167) (lf 909808493555744788) (lf 7449944167) (lf 7449944167)) (node (lf 3162443) (lf 909830486070214716) (lf 3162443) (lf 3162443))) (node (node (lf 13892968591) (lf 1117024661869101120) (lf 13892968591) (lf 13892968591)) (node (lf 138001260109995) (lf 7674512142180183867400) (lf 138001260109995) (lf 138001260109995)) (node (lf 8121131109) (lf 828753597075750950) (lf 8121131109) (lf 8121131109)) (node (lf 3219847) (lf 1098993765584830546) (lf 3219847) (lf 3219847))) (node (node (lf 10330428900450345582600) (lf 909832137485139980) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 7047094281) (lf 9002947931467330224136) (lf 7047094281) (lf 7047094281)) (node (lf 68727329235005) (lf 1098997067743658026) (lf 68727329235005) (lf 68727329235005)) (lf 864770299735310352)) (node (node (lf 6509830169) (lf 122606955757610) (lf 6509830169) (lf 6509830169)) (node (lf 16443400341) (lf 7453313345080875483148) (lf 16443400341) (lf 16443400341)) (node (lf 3260685) (lf 7674692309255023198258) (lf 3260685) (lf 3260685)) (lf 119853210615832))) (node (node (node (lf 1122313) (lf 1117024660661141550) (lf 1122313) (lf 1122313)) (node (lf 7852236821) (lf 122610043732050) (lf 7852236821) (lf 7852236821)) (node (lf 7315742795) (lf 7674674278363839266836) (lf 7315742795) (lf 7315742795)) (node (lf 3277139) (lf 103361341521980) (lf 3277139) (lf 3277139))) (node (node (lf 114909770817677) (lf 1135039061855010902) (lf 114909770817677) (lf 114909770817677)) (node (lf 12953559227) (lf 765686709618032648) (lf 12953559227) (lf 12953559227)) (node (lf 16712130743) (lf 118758396624934) (lf 16712130743) (lf 16712130743)) (lf 981870486713819164)) (node (node (lf 33537051025421) (lf 1099000914021089292) (lf 33537051025421) (lf 33537051025421)) (node (lf 1663117) (lf 6272559594774731063308) (lf 1663117) (lf 1663117)) (node (lf 1056863) (lf 118759604289584) (lf 1056863) (lf 1056863)) (lf 1134986279256850448)) (node (node (lf 12282355879) (lf 14966161456) (lf 12282355879) (lf 12282355879)) (node (lf 9076798001593970114710) (lf 7453376395475658784780) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3391773) (lf 7453331383668640809016) (lf 3391773) (lf 3391773)) (lf 6863008536317934354460))) (node (node (node (lf 11476885643) (lf 1117024661198012470) (lf 11476885643) (lf 11476885643)) (node (lf 135801968418983) (lf 134154915053663) (lf 135801968418983) (lf 135801968418983)) (node (lf 7449731119) (lf 7453376399873705295892) (lf 7449731119) (lf 7449731119)) (node (lf 3440993) (lf 118760544206918) (lf 3440993) (lf 3440993))) (node (node (lf 14161191059) (lf 1004393985495842824) (lf 14161191059) (lf 14161191059)) (node (lf 1564847) (lf 9002812823478508863496) (lf 1564847) (lf 1564847)) (node (lf 136905775325369) (lf 93464662769706) (lf 136905775325369) (lf 136905775325369)) (lf 1134986279256260624)) (node (node (lf 846763051944411276) (lf 122605479460884) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8191291231262545068174) (lf 7748380185467472363532) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2023647) (lf 118760543928368) (lf 2023647) (lf 2023647)) (lf 864786790262095896)) (node (node (lf 11745452171) (lf 122610043519032) (lf 11745452171) (lf 11745452171)) (node (lf 1567320846287716380) (lf 118756651794444) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 3326251) (lf 909828285973217336) (lf 3326251) (lf 3326251)) (lf 8043645193033766928412))) (node (node (node (lf 10537279629) (lf 7896134310629814681664) (lf 10537279629) (lf 10537279629)) (node (lf 8120639513) (lf 630578717843881992) (lf 8120639513) (lf 8120639513)) (node (lf 17181843664) (lf 1098959680724238356) (lf 17181843664) (lf 17181843664)) (node (lf 3244397) (lf 945870278205522000) (lf 3244397) (lf 3244397))) (node (node (lf 3691192343) (lf 74774039224328) (lf 3691192343) (lf 3691192343)) (node (lf 680003) (lf 846751502910849032) (lf 680003) (lf 680003)) (node (lf 8255135803) (lf 7453376411968333201450) (lf 8255135803) (lf 8255135803)) (lf 1080959577744588816)) (node (node (lf 1269903) (lf 1004418176765280294) (lf 1269903) (lf 1269903)) (node (lf 12470404365078690807826) (lf 801717702841729036) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 17249018049) (lf 115455700910128) (lf 17249018049) (lf 17249018049)) (lf 131953878056984)) (node (node (lf 91277957943850287122169870) (lf 936857586962661446) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 843877) (lf 9002758786880050085908) (lf 843877) (lf 843877)) (node (lf 3522871) (lf 1098997068683182136) (lf 3522871) (lf 3522871)) (lf 1080983767806066716))))) (node (node (node (node (node (lf 286725) (lf 1134992876326617116) (lf 286725) (lf 286725)) (node (lf 1071961176664260774) (lf 122608834904134) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 843843) (lf 7453250299084138692628) (lf 843843) (lf 843843)) (node (lf 3350935) (lf 1098979471933636664) (lf 3350935) (lf 3350935))) (node (node (lf 3154255887) (lf 9298086860234290741312) (lf 3154255887) (lf 3154255887)) (node (lf 16711688377) (lf 7748263089678137262088) (lf 16711688377) (lf 16711688377)) (node (lf 16577896691) (lf 765703203366191142) (lf 16577896691) (lf 16577896691)) (node (lf 3482023) (lf 114356189364304) (lf 3482023) (lf 3482023))) (node (node (lf 12282159251) (lf 1004393985764278284) (lf 12282159251) (lf 12282159251)) (node (lf 118211393151111) (lf 891787499184635912) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846315739) (lf 909820589391822890) (lf 16846315739) (lf 16846315739)) (lf 9150404794865009737744)) (node (node (lf 1826967) (lf 105014501408806) (lf 1826967) (lf 1826967)) (node (lf 14430134419) (lf 936825693676109836) (lf 14430134419) (lf 14430134419)) (node (lf 3219847) (lf 14496399408) (lf 3219847) (lf 3219847)) (lf 981890277923356696))) (node (node (node (lf 4765048839) (lf 9150449847353957941294) (lf 4765048839) (lf 4765048839)) (node (lf 133053390700723) (lf 118761215221840) (lf 133053390700723) (lf 133053390700723)) (node (lf 16040911047) (lf 81370840170516) (lf 16040911047) (lf 16040911047)) (node (lf 3359055) (lf 936852083834486844) (lf 3359055) (lf 3359055))) (node (node (lf 26939175837705) (lf 981897974907617358) (lf 26939175837705) (lf 26939175837705)) (node (lf 9224227823600260169882) (lf 666607518889443336) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980582645) (lf 846767996659007526) (lf 16980582645) (lf 16980582645)) (node (lf 3359103) (lf 134154915053672) (lf 3359103) (lf 3359103))) (node (node (lf 10537361555) (lf 118760074739724) (lf 10537361555) (lf 10537361555)) (node (lf 12175328513094792527882) (lf 118756383358984) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 114852675792886373586534460) (lf 828760191729549360) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 1080977169930895376)) (node (node (lf 12953329821) (lf 105015977410608) (lf 12953329821) (lf 12953329821)) (node (lf 134154915823764) (lf 828739304229896204) (lf 134154915823764) (lf 134154915823764)) (node (lf 3490065) (lf 9002920932959310135346) (lf 3490065) (lf 3490065)) (lf 136347495694360))) (node (node (node (lf 9731907719) (lf 1080969475899523126) (lf 9731907719) (lf 9731907719)) (node (lf 1499191) (lf 1098993765584724050) (lf 1499191) (lf 1499191)) (node (lf 16040943787) (lf 828743702544842772) (lf 16040943787) (lf 16040943787)) (node (lf 3473751) (lf 972888583474593862) (lf 3473751) (lf 3473751))) (node (node (lf 936836693155233932) (lf 1117024663613931610) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 12953559197) (lf 909801896485978120) (lf 12953559197) (lf 12953559197)) (node (lf 16577650871) (lf 91266713616422) (lf 16577650871) (lf 16577650871)) (lf 1117012562409111587)) (node (node (lf 51131384569869) (lf 122605479002132) (lf 51131384569869) (lf 51131384569869)) (node (lf 100949364644900102929465358) (lf 972858892767887372) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 115457138689183988937637950) (lf 891816085010481200) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 819740897712504856)) (node (node (lf 1035927981531652230) (lf 118760075051058) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1126021967331868874) (lf 891789699281633292) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3440927) (lf 846777891995222072) (lf 3440927) (lf 3440927)) (lf 819740900531290140))) (node (node (node (lf 15944059559947) (lf 9298023806540972556346) (lf 15944059559947) (lf 15944059559947)) (node (lf 9076653869361651826838) (lf 14966161500) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16040943823) (lf 9002920916466635718676) (lf 16040943823) (lf 16040943823)) (node (lf 3162467) (lf 108858899759174) (lf 3162467) (lf 3162467))) (node (node (lf 14161436819) (lf 1004411577682149384) (lf 14161436819) (lf 14161436819)) (node (lf 96718788228421268288176160) (lf 7748461248061741924360) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1153058410315284696) (lf 9002812842170206535722) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 7600761199080276983824)) (node (node (lf 221207) (lf 860280998456541222) (lf 221207) (lf 221207)) (node (lf 6510223439) (lf 9002758782482003574796) (lf 6510223439) (lf 6510223439)) (node (lf 2105473) (lf 111056849027120) (lf 2105473) (lf 2105473)) (lf 1135002771930857496)) (node (node (lf 1053944579064422538) (lf 101162318291000) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 778327) (lf 76973062455308) (lf 778327) (lf 778327)) (node (lf 3244337) (lf 936849883737489464) (lf 3244337) (lf 3244337)) (lf 7896134290838605381660)))) (node (node (node (node (lf 286739) (lf 7084369475098456277038) (lf 286739) (lf 286739)) (node (lf 35737416622097) (lf 936859779543466058) (lf 35737416622097) (lf 35737416622097)) (node (lf 1990887) (lf 765693307493105684) (lf 1990887) (lf 1990887)) (node (lf 3506497) (lf 972886383780216892) (lf 3506497) (lf 3506497))) (node (node (lf 9731956871) (lf 9298122889031309770816) (lf 9731956871) (lf 9731956871)) (node (lf 94902964506261946789871642) (lf 630578721870413832) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16577880243) (lf 945847186716229670) (lf 16577880243) (lf 16577880243)) (node (lf 3375481) (lf 1098992666073170000) (lf 3375481) (lf 3375481))) (node (node (lf 14429905047) (lf 122604942131212) (lf 14429905047) (lf 14429905047)) (node (lf 117661570228358) (lf 909801897694150664) (lf 117661570228358) (lf 117661570228358)) (node (lf 16846119099) (lf 936842187156095018) (lf 16846119099) (lf 16846119099)) (lf 837748701971038224)) (node (node (lf 1318945) (lf 105014769352746) (lf 1318945) (lf 1318945)) (node (lf 133605361377491) (lf 76972793659404) (lf 133605361377491) (lf 133605361377491)) (node (lf 3293443) (lf 134148203970608) (lf 3293443) (lf 3293443)) (lf 1135012667535654936))) (node (node (node (lf 13355786375) (lf 963865984212058158) (lf 13355786375) (lf 13355786375)) (node (lf 7852204083) (lf 114362027933776) (lf 7852204083) (lf 7852204083)) (node (lf 15503777959) (lf 6936777493816350752788) (lf 15503777959) (lf 15503777959)) (node (lf 3490127) (lf 945859283089244220) (lf 3490127) (lf 3490127))) (node (node (lf 44533509398537) (lf 1117024662808625230) (lf 44533509398537) (lf 44533509398537)) (node (lf 4094124061) (lf 972868788104249352) (lf 4094124061) (lf 4094124061)) (node (lf 8121147495) (lf 909818390368567334) (lf 8121147495) (lf 8121147495)) (node (lf 3506559) (lf 134148204101724) (lf 3506559) (lf 3506559))) (node (node (lf 12550627475) (lf 122604942491660) (lf 12550627475) (lf 12550627475)) (node (lf 13893197963) (lf 74773770764296) (lf 13893197963) (lf 13893197963)) (node (lf 1153060609606975676) (lf 97862709297200) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 1080981567977472016)) (node (node (lf 352291) (lf 122609505796144) (lf 352291) (lf 352291)) (node (lf 119311441748167) (lf 7674692288364302270476) (lf 119311441748167) (lf 119311441748167)) (node (lf 3375385) (lf 118759202029618) (lf 3375385) (lf 3375385)) (lf 1135043453861691416))) (node (node (node (lf 5033271307) (lf 1080977172481032246) (lf 5033271307) (lf 5033271307)) (node (lf 93694038668630720082395158) (lf 14497079400) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1126030764498567338) (lf 7674692292762348781588) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3195229) (lf 972891882009526342) (lf 3195229) (lf 3195229))) (node (node (lf 1812111379) (lf 138554572243040) (lf 1812111379) (lf 1812111379)) (node (lf 532543) (lf 74773770403848) (lf 532543) (lf 532543)) (node (lf 13872528070710259515496) (lf 801734195516145706) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 837748699420622864)) (node (node (lf 85837127663781805736230924) (lf 936830092729516052) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 131405666967751) (lf 9002677717688710758412) (lf 131405666967751) (lf 131405666967751)) (node (lf 2105567) (lf 118759872757808) (lf 2105567) (lf 2105567)) (lf 963856087935844376)) (node (node (lf 1515657) (lf 1098976173398417458) (lf 1515657) (lf 1515657)) (node (lf 9224371956382669815962) (lf 909804097791148044) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227943) (lf 972886383511781432) (lf 3227943) (lf 3227943)) (lf 7084387479601361141788))) (node (node (node (lf 1206980094371930122) (lf 1080983769819332666) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 3825655833) (lf 14966161512) (lf 3825655833) (lf 3825655833)) (node (lf 16040714415) (lf 9002956945263654748180) (lf 16040714415) (lf 16040714415)) (node (lf 3342691) (lf 118760812642378) (lf 3342691) (lf 3342691))) (node (node (lf 1946329107) (lf 118760074706952) (lf 1946329107) (lf 1946329107)) (node (lf 869299194305118368) (lf 828737105475076104) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1153058410315055288) (lf 7748461266753439596586) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 9150287701274697891856)) (node (node (lf 86441664369572614215221262) (lf 1004400584578973734) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1513262256791076880) (lf 7453250294686092181516) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 8658034785) (lf 118761215098928) (lf 8658034785) (lf 8658034785)) (lf 131953609588760)) (node (node (lf 12617859212) (lf 118760075132988) (lf 12617859212) (lf 12617859212)) (node (lf 1827023) (lf 1098955282677858316) (lf 1827023) (lf 1827023)) (node (lf 3391797) (lf 972892980581646392) (lf 3391797) (lf 3391797)) (lf 9150512887853136592924)))) (node (node (node (node (lf 1204363) (lf 9297978763947629002798) (lf 1204363) (lf 1204363)) (node (lf 167130062790672) (lf 122610043666506) (lf 167130062790672) (lf 167130062790672)) (node (lf 7852597349) (lf 828743699055116308) (lf 7852597349) (lf 7852597349)) (node (lf 3424585) (lf 972888582803505212) (lf 3424585) (lf 3424585))) (node (node (lf 13892706443) (lf 131954281021504) (lf 13892706443) (lf 13892706443)) (node (lf 103916399648923) (lf 666607514862911496) (lf 103916399648923) (lf 103916399648923)) (node (lf 2007157) (lf 9002812839971183280166) (lf 2007157) (lf 2007157)) (node (lf 3506553) (lf 115455969427538) (lf 3506553) (lf 3506553))) (node (node (lf 10330428900450345598996) (lf 1004406080392364044) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 7047094343) (lf 972891877848776712) (lf 7047094343) (lf 7047094343)) (node (lf 70926889558109) (lf 118758665060394) (lf 70926889558109) (lf 70926889558109)) (lf 7600923328666862616592)) (node (node (lf 6509830173) (lf 909832139498405930) (lf 6509830173) (lf 6509830173)) (node (lf 16443449555) (lf 9002812825677532119052) (lf 16443449555) (lf 16443449555)) (node (lf 3178765) (lf 6936804531906789441586) (lf 3178765) (lf 3178765)) (lf 1117005965339246616))) (node (node (node (lf 13355901063) (lf 131953073061934) (lf 13355901063) (lf 13355901063)) (node (lf 4094107669) (lf 122609506025552) (lf 4094107669) (lf 4094107669)) (node (lf 1621361843598311524) (lf 6936804515414115024916) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3293521) (lf 118759873151036) (lf 3293521) (lf 3293521))) (node (node (lf 114908697059469) (lf 1117010363385905238) (lf 114908697059469) (lf 114908697059469)) (node (lf 8389140541) (lf 6789167505832317108232) (lf 8389140541) (lf 8389140541)) (node (lf 16712130803) (lf 936839988132839462) (lf 16712130803) (lf 16712130803)) (lf 105557613084696)) (node (node (lf 14698373275) (lf 76973062479884) (lf 14698373275) (lf 14698373275)) (node (lf 1053962173398212746) (lf 1098953083654569992) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 140754468896956) (lf 909828284765110320) (lf 140754468896956) (lf 140754468896956)) (lf 9298140877041540218896)) (node (node (lf 10847144912193109418018) (lf 14966030384) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8191327264458147414166) (lf 846753702739410956) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3522841) (lf 1098976173398655026) (lf 3522841) (lf 3522841)) (lf 1080959578549895196))) (node (node (node (lf 11476770955) (lf 131953609932854) (lf 11476770955) (lf 11476770955)) (node (lf 101717107957911) (lf 14496399455) (lf 101717107957911) (lf 101717107957911)) (node (lf 1639378441399517284) (lf 846758100785922068) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3318163) (lf 972892981521170502) (lf 3318163) (lf 3318163))) (node (node (lf 10134659219) (lf 860264503768612872) (lf 10134659219) (lf 10134659219)) (node (lf 1581247) (lf 7748434226463977652232) (lf 1581247) (lf 1581247)) (node (lf 13872528070710125199416) (lf 936842186350526506) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 79171279847440)) (node (node (lf 720662262378037388) (lf 122610043224084) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 113813078204559) (lf 6936723446222775697420) (lf 113813078204559) (lf 113813078204559)) (node (lf 2056415) (lf 1098981670956531760) (lf 2056415) (lf 2056415)) (lf 1116978477548142616)) (node (node (lf 10994736874783047434250) (lf 1004411580903374904) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 68725987057693) (lf 945832893736435724) (lf 68725987057693) (lf 68725987057693)) (node (lf 3195179) (lf 9002902921859335503928) (lf 3195179) (lf 3195179)) (lf 9297996768450533867548))) (node (node (node (lf 9731940491) (lf 1117024661466447930) (lf 9731940491) (lf 9731940491)) (node (lf 66524279136281) (lf 5460866824533992112136) (lf 66524279136281) (lf 66524279136281)) (node (lf 16175186128) (lf 1098997066267262996) (lf 16175186128) (lf 16175186128)) (node (lf 3342697) (lf 1098989367538188362) (lf 3342697) (lf 3342697))) (node (node (lf 10537312403) (lf 105012488110088) (lf 10537312403) (lf 10537312403)) (node (lf 1153027620231119008) (lf 7674692286165279014920) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8389615707) (lf 846770195413827626) (lf 8389615707) (lf 8389615707)) (lf 7084333429808762830864)) (node (node (lf 1564833) (lf 1004406082137194534) (lf 1564833) (lf 1564833)) (node (lf 131955422773392) (lf 765688909446594572) (lf 131955422773392) (lf 131955422773392)) (node (lf 17249050865) (lf 1098992666072973360) (lf 17249050865) (lf 17249050865)) (lf 927843783054671896)) (node (node (lf 26941189316623) (lf 122608163848252) (lf 26941189316623) (lf 26941189316623)) (node (lf 12987084341976450695200) (lf 747678908178284564) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3408183) (lf 118759604584504) (lf 3408183) (lf 3408183)) (lf 1080981568782778396)))) (node (node (node (node (lf 1409392645) (lf 9297996778346138517550) (lf 1409392645) (lf 1409392645)) (node (lf 133603213631667) (lf 122609103339594) (lf 133603213631667) (lf 133603213631667)) (node (lf 7986815079) (lf 936830091722620948) (lf 7986815079) (lf 7986815079)) (node (lf 3244363) (lf 9002920938456868274236) (lf 3244363) (lf 3244363))) (node (node (lf 7600842263877932630150) (lf 1135039060378615872) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7010609527555859234970) (lf 7748299118475156291592) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 13724936103172250681444) (lf 9002839861568947552294) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3375485) (lf 14496366684) (lf 3375485) (lf 3375485))) (node (node (lf 3959660571) (lf 909804096918732812) (lf 3959660571) (lf 3959660571)) (node (lf 180325276237832) (lf 972892977360420872) (lf 180325276237832) (lf 180325276237832)) (node (lf 68726792364093) (lf 93465736871978) (lf 68726792364093) (lf 68726792364093)) (lf 1080969473349386256)) (node (node (lf 4362346513) (lf 122606955855914) (lf 4362346513) (lf 4362346513)) (node (lf 2007257) (lf 7674674273965792755724) (lf 2007257) (lf 2007257)) (node (lf 3293453) (lf 972880885550907442) (lf 3293453) (lf 3293453)) (lf 131956025802776))) (node (node (node (lf 13745036271623) (lf 1135039059170656302) (lf 13745036271623) (lf 13745036271623)) (node (lf 1387141674337452052) (lf 122609640112210) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 7315742763) (lf 7748461254658811691028) (lf 7315742763) (lf 7315742763)) (node (lf 3293523) (lf 1098981670956793916) (lf 3293523) (lf 3293523))) (node (node (lf 114909770817673) (lf 9298276023513268551766) (lf 114909770817673) (lf 114909770817673)) (node (lf 106115557187741) (lf 765686710423339016) (lf 106115557187741) (lf 106115557187741)) (node (lf 16577880279) (lf 118758396723238) (lf 16577880279) (lf 16577880279)) (lf 85768349704220)) (node (node (lf 33537319477261) (lf 860278798225293332) (lf 33537319477261) (lf 33537319477261)) (node (lf 1712269) (lf 666609713886167052) (lf 1712269) (lf 1712269)) (node (lf 1007735) (lf 101161244229680) (lf 1007735) (lf 1007735)) (lf 1117024658647875600)) (node (node (lf 11745419399) (lf 134153237332016) (lf 11745419399) (lf 11745419399)) (node (lf 16711885015) (lf 7748524300655548481548) (lf 16711885015) (lf 16711885015)) (node (lf 3440925) (lf 7674692312553558081592) (lf 3440925) (lf 3440925)) (lf 7084369465202851627036))) (node (node (node (lf 13624369291) (lf 1135039059707527222) (lf 13624369291) (lf 13624369291)) (node (lf 135801968418967) (lf 134155385634932) (lf 135801968418967) (lf 135801968418967)) (node (lf 16175194347) (lf 891794096254402580) (lf 16175194347) (lf 16175194347)) (node (lf 3473761) (lf 118760544239686) (lf 3473761) (lf 3473761))) (node (node (lf 12013723795) (lf 74771018940424) (lf 12013723795) (lf 12013723795)) (node (lf 1581121) (lf 6936804508817045258248) (lf 1581121) (lf 1581121)) (node (lf 141303956283609) (lf 93465468076074) (lf 141303956283609) (lf 141303956283609)) (lf 6420169578360718196752)) (node (node (lf 846764701413179532) (lf 81371108990996) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 8781650092566125297806) (lf 972868788372684812) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2023615) (lf 108857825738800) (lf 2023615) (lf 2023615)) (lf 927837185984806936)) (node (node (lf 15772016811) (lf 105015709237304) (lf 15772016811) (lf 15772016811)) (node (lf 1567320846489067548) (lf 118756651892748) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 3359023) (lf 909828286778523704) (lf 3359023) (lf 3359023)) (lf 864776896805077020))) (node (node (node (lf 10537279629) (lf 8043708263219759530048) (lf 10537279629) (lf 10537279629)) (node (lf 66524816023577) (lf 6789032397843495747592) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990771) (lf 81371109064724) (lf 1990771) (lf 1990771)) (node (lf 3260781) (lf 118761215197264) (lf 3260781) (lf 3260781))) (node (node (lf 5838675991) (lf 1098983321566609416) (lf 5838675991) (lf 5838675991)) (node (lf 1630279) (lf 846751503716155400) (lf 1630279) (lf 1630279)) (node (lf 16980599027) (lf 972886382572257322) (lf 16980599027) (lf 16980599027)) (lf 9297942718657935556624)) (node (node (lf 1564827) (lf 122610043371558) (lf 1564827) (lf 1564827)) (node (lf 12470512451469747699730) (lf 828739301008605196) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 17248952513) (lf 115455969345584) (lf 17248952513) (lf 17248952513)) (lf 1116994970222805016)) (node (node (lf 91277957943849737030778894) (lf 1004418178912763974) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 876645) (lf 765693303735009300) (lf 876645) (lf 876645)) (node (lf 3359035) (lf 101162049830968) (lf 3359035) (lf 3359035)) (lf 9150566931048665137180))))))
set_option maxRecDepth 524288 in
private def p26292 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1aa6073849304551a9e03280c48d4706bc7a546a185b63c6a34ec3e31dd11a6e16e8f3c8d2b007c773468d88323bfa343c5011e15198e0298ed88caf0b747a442cf859e3c92065c44301950ba616782e883fb0b540fe41d9835e07620ebc1af03ad18be0cf8ec687f30f8c1fc425385a6094a0ddc1ad037506de0d681b6837306b40dc41b5835a06d2193c2fb064d093e169824e85230b4414841ff85aa07fa309c2cf1d650b9616782e485c70b3c171437f85fa0dfa1bdc2fd06f50df617e837c868f0fa41a346118c2618422fec6130bf916de30985b682df198c0b745c18cc61702303c6630c5d169e33185a68b6b198c2da40118c0e00422f5c6070bd5168630385a08b1f195c2c746558cae195231bc6570c6d167e32b859e8c7f195c31f462d8d0e18b230cc6870c3117c634a85f08c8b1a5432246178d2a185a345c6a30d41180635186008bdf1a8c2f746698d5219a22c9c6a90b25190e35486428c4f1aa431345ff8d5217fa2fac6a90be91a16342868a8ca71a1432941258d1a0492328c68d0ca1187e346861e8bcf1a342f3459b8d1a166a319c69d0c65179634e85e48b931a6c2e445838d36160a31cc69b0c71151e35885468cdf1aac2a3466d8d5e151a335c6ad0a8d19a63538546881719ac20546678cd2102a2e4c6670815171e337840a8b8b19b4205416f8b9205ba2dcc5c702dd164e2e2816e824b16e409240118b2600422c7c58f0021162e2c580108b13162400845858b0a00422c1c583002116f60cb83e307f2196c35185bd023e052c35084f90a4a196435485ff046a0a4a147c2d1051d0a4e1688292852b0b4414a43ab87ce0eaa1d6c3e707590d261f48348864b0bec192432985f60ca2191c2fb06450e0617e838087ef0f8c1fb43f387c60fca1fac3e307e93d660d18f589eab0b647aa445987d611627a3c2d91e8d3cb62218f2c9e3f124c78f412385a2048a788c3eb1e213b4616e8ed0840f0b74103420d85ba08321b1c3ef06c50f1e1f583c686bb0fbc1ae435b87de0d6a1b0c3ef06c1098e16d826284cf0b6c133426985b609a2153c2d9054d0a8616c82a0853f0b6414f43bd87da0ef21ddc3ed07750ee61f683b884c30b6c130426585b609921dac3ed07690ede1f683b685e30b5c17842f385ae0bca177c2d705dd0f3e1f583ce87970fac1e543c987d60f221e6c3eb07993bae1f68eea9de30b6c7784f67822e3d9632e85b38d2a16ca7b1c40f09513d862fd86498cc619222fcc6950bf13d7e23284749ebb00e421783149eb7026404a80189eb30f8c2b983f69eaf30946a8814117190ab60ca82ad023e052a2e1c6130b853d5628282a087f70f8c1fd4f5388c2117c2094f518cba1a4e34a86929e9f3d3c7a88145028e29da7a8caa302822a2a7a7ca9b1502050c57e4f4d8a96154c29642a385b20a8a7a5c43f009a102c0eb866f0bbb181c2ee442d885a10a42b24f4983b60a827a3c50505453c2e2bb8f0a854b0b641524f4585b214141524f438256056a7a0c56909361492105c2dd04153cfe16b81a705dd3cd679a8f3883ab06bc02681d49e7b081c79dc46d08d2104a79cc1af009a076279bc1c904ca071a79ac6710b2d3cce7998ac301522dfa799c0ad015e29fa798c5530a9213ba76cc2fb08863b647964f2f85b2122424682a09e5b06bc02981d88b5b195c2d64f2b881a103c2884f298af214ca793c57905e93c962b682e49e4706a417a463d883218f2790c4ff0aea1592065c05303ad0316065817501893c7e073839284a30b4c1284f1d8066027418a4f1b80323b2411082648bbf1aa42ef4f1982ee06240614f178cb63c5635185bc89ff140427f84129e27111423842f785ae0bda1afc3ef013a0d7a788c50707120f2a787c2cb0a693c3630786618cc6198227ec2c90a5d048e27e812305253c2e22f85649e13124c07382289e0f02440afc1a9018105760ae817102bd3bee2058efb08ad3c1602e840d03ce13c6097801889db13c42a584ec9e0715dc2964f018c861aa42d74eff8a32115a77ec40b1df719e434d86669df310f42294ef7887e114a77ac51b08a93bce2e586788cfb1a3433e4ef1898e043c1324eef80260122776c4910a1e08aa775c4c7021e0ee2774c19702de0fdc2e286a90cb116ae34285aa8c3b187434d85969dcf050c0394ee581fe12c408d84d51dc716d433186969dc30dc423cc46308f13b46232820a88b3140c1e5445588b20ffc22a447d9da203e223bc4770a9a11f276fc43d08ad3b4606c80d703190d7e237835e84130b74104453787de11bc1b145358a6a152429b45d387de0d7a2cac5950ba5175676885d48d131a2476ec69b0c39001e0038001084606e2338c69b0ba918f628d84568b1b163431e45878b0e19c276dc61f0d1a18ea76cc3271daf16442ed4ed588ae3b4e30e8ed18d3619e2311c33f1a95173634e85cc840b0b7410245918b22188a767c5cd0d3a175a2e5c69b0b95176634685d89d9b197c2d2c6870b493b2e084810d00313b26085810700310bd616b82f49d8f021c10780b285cf0b3c1734ec5808e00623b8c7711d8a09f4138876a9d8b1dc4424826f0f191dc613d826d04f21dc2761cba5014e2baa760c0db1d7f12341144ebd82e605ec0ad4ebb882e132c24f4eb982ea05f40ad4eb784aa0a2275ac40f043e071a018c031006a0632759c1a305c9) (q (ReplayFast.packedGroup 6 0x75c03688e3130f26ac18d88e091c710540e481cb05b60b5c10780a7108e261c4718271086d246646b831b1231423e22185dd1e59423616c82db0e22086c382508b81aa160a844c0ff2072421e771811691ff23fc26588e2a10b0e8c2775083882212a283dc2d905b60b7483cc227044a103c00a81c693170134036498792d60b6c16e841b0842071c01688e4930b0b6416e8981889a01840f346498c9219b24bac43f0b9125c6221832692db15640bf8395079525ae16d82dd12cf10bc01c81c6927f00bc189490580a6110c19448db809e01c20ecc2d905b625ac0ec89050036007c46d893f039e404c4b8896d045e0e944c541d992d6000c16c82db03d607b44c3896712ea10fc83d893f202625b414681d90ce2261433c908092d7260449f896b20f625d24b5c981210607b4165890512d624fc2b181890aa205dc83c8971039e236c0608475014e1bb407886d8a107261c16c82d7059a04ec0f481ed12ce241421f90750b421a0c4c29081882a114a83cc2d905b608b411d9078a0f70b6416d823d046241e64c5896d20ef12341134981930e0e944c582db05b2404c4b69077074a262c20c898105b60b64809896d05ae0b34289907903da259c4b58905087e013422b86810b3e01b405388db039e08bc4b84981930e0b6c16c901312da0e9483c89670276262c21f907b03da24144c0804d20ff1a3483ecfb700e141ee83b898aa0f3262c0f49077846625d283ac04d00e13ce621f8f38a0e70b6c16b907189c60a22837c2d7051141b615b82cea0d70b4427c8668a0d317d43045067881e0c441c8c391077941962bd8474891f1244247506384f6418624d8dec9fdb00647ad8feca0bf082410581df0382104a7d8c08b1f6141762a5855b08e940361e884f70ad6065c7ce82bb201940660d0808920320fea323c07f0c5b06940ad453b8112191c321862d0cb20d2429d904aa0b704dc28783ca89d715d425384eaa01f15ac8075059833a01141b68fbca0af02340478018a0ab047c27c8292a0a70b147a25051898a09a2827c5732095413616382f4a09706841b683faa09306a4823c287208541161eb814c875703fc25883aa9dcf17e430145279dce149a821c57d05ed41061b387ec9e17065c09083d31e160fda072c27701c9094e13b80fd0966094a81fc145028e2d1a81ec10f077940ee1e88758a07312c426840e581fa40da070c0e501c2063281bc56f1f1306747c4486f89f213dc437503583360adc2b6827905c940ce09582a4a06304b419883cca05f01147e2502d8e420dac442502b8e860dac4595029824e0062813c367115d400e466873f06d622ba7e0c46f013a0d827b4c0971ed13e1e08290028b7f180430542e783460b9a2ddc36d06ce1ca22dcc105096a05bc2fd8250816706847c380b28b27064c07880451f820472052c3830771028e08f82d1032602940a480a3014e16e42d98112814b16fc2dd85b30b2602940895025804606ea803c46f200d408e022811aa043052c80fc1670225407607881910295406e2da85fa9feb3fd40a54107820e098280cc347202f18b432f4f4381060b0c7a14127824e03dc0ab50158436048a2a3c1050a8d404e06d8224a023043c1dd500f87ee403677385248a8f0f9c16884b5043609442fe8546a0170224043882ca0133d6c1055001a0020e0c2a983caa00f02741055005823605ac0595003896a0942800c38307920ee41998eca9fb703f41b68fda9fff01247fec01501f13e3e7c7862a8c6316dc3184ffb8d42104a2d1c5a302253fe60f48ee89fef05f42e94fe58a9615347f24ff58b8218127f9c5a301613fc62f882449fdf008c21186ae8b7b0f5c2de4fed83ba08227f5c2d10bfe164c14980fb1fd308641324fe3837a081c102855b1fc53f9e1a4834708423e9c1944fe5837a082c7f1c18304cd3f86217803906253f7e0ed8ee9813a3ba27eec58f0bb53f6e1378f8a9fb314340f182a49f5f0b647d74fd78d6200627eac36508ed3dae2818f6a9f9707847e54fd38b82183a352c5550d493f460ba82f49f9f190c7e6c65907f53f2e10e80189f93049c0948ec49f8f049c09480189f8b03f408d4f2783523c9a7e1c12d02b53f062d180b29f7f049c07b81589f7b0fec7b2811c9f77152c2a985329f73115c7dbc5a10d053ed62bb84749f6712fc2b24fb188ba0d1a7d7c5090546123e24785649ebf15dc7af4fad8afe0bd27d5c1a71e853ea67bf82e89f4f16442e24fa5805e01227d1c44b03cd3e8628682a49f3f3c241e74f9d87ae15ac1fc4f9b8afe3d7a7ccc3cf1e120a8a7cbc68b0c153e563b88f939f26152c7af4f93837a099c0c18ed09f2319ac7c7c64507593e360968f6a9f1706840228f8987f63d9408d45a38b66168a05ac045016a3e1e76683fa9f0b3dfc1734f8385ca3bfc08d4f819d92099a7bfc60f0cc20fea7bec08b06913dee1ba84769ef301dc00c4f77896a3dd608283ac9ee714240978223054d1a960ed82088b87170c3524f7181fe046a7b7c12d07993db60be80c29ed70cac1e64f69865e018a7a5c32b1e9304dc28783cc9e7b02040634f2581220822173c57305cd3c6e0a18c269e173c5c0a64eff8b6a183a774c46f04113b9e345865a9db33b3405945dd8bba171a763c6690cb13ace0d382f68d6300a4015818c8d5f163c2e246ad82de19b2355c465040d) (ReplayFast.packedGroup 6 0x1eb4154894381fe09e4484c11712073bfc17246c78d8e202a46ac8d51015107e4ad89610206240c2b085570316153c0bc81ed03d602044a48533128e082423a82f50a3e107644f883f041e1d02081c41f12ae040c8538943121201044ad841d082a252c1cf8964929710fc0d78519072a254417e894a883f242420f8102929b146424f494b89023bea20fc3a50742297c1d090a713360e941d0839b00ca01044a5841f1479252e2ae83a50a9e0e8427385570a5a158423a8339031605e41f780c7200628b428c88d2883f120417e843f035e105420f8a4d039214644bf894188463bea499c1f30bcd24264b083a114b1235646486c787a6233a28bc13b00e10f8621180230371040e499810312b60f844a6441d87da0fbc211842112823d744a543e192ca01044ab8417072a2544240841d129610841f0441d87da0fbc186841b07c3003c21e8960820724cc4cf841d12120e841cd80410a9e157427383e107d6235452f8a3d078a1b1c28b81029213267c499841d073601041d08a5f082e28f424080410866003c28bc43d14b1145618b8a28883f297c26589dc883b0e8450b400f878a0bec46b86210b2216342e2800f0701040e1e28481082e0bec46b86210b221a142c685c5093e0dec1c0841d083e108428a851702063e4206ac2fb121203542c54a3187da0fbc4bf8f5d140126361f683ef131a3d745054a1f87da0f02503c8f52152280a4cfc3a1149925764c18f5d140524ce1d2895b129a24cc4b04909878a2422499c93307322542499c43d0082235c76e867911f310f484047e9891a02ae06d822a808301041cf8a52808329c42b085570a9e0fac0208a5314c60e54521833f067a287c537852d08e60f1428c88c8808329c40208a532152281c49983ed02f206041f583ef072a0e845318a4312ba055c0a180ab143e1af61e287e906021fca055c3a112ba0e545218a63007a007c853899f14de10fc05540418082287c52988f914c624cc0c5817903020fbc1d0895d02ae050c19c8a31018602a437383670dd5010649988f9003629c4848817903020fac17d804f14c6294c1ca83a1148625740ab8481078a034c0a186bd070201042c5c58d0b1542b607f819d0ad63d9c1fb50ab887a0f1419150a987da0fbc50450a787d60fbc852c061089a0cda851c48d045542861b387a4a123298c1f590910ea205e40c0903d21420e8c5294f979f2e148a850ca6314e2428428c8a6ea14342442b0854f08ea1eb2848c5570a9e14b41f69090a13f0fb41f58f1ea13b0fb41f583ef061a0c3c2068013066d426e2ab81870a9e157407c852d01b6129c16490998392425e1348288a12b155c2a78532a1271ea424d87a68ea31d44849879d07ae1e8a849c3d307aa1ea2848c4a70782294a846c2650ee141ee1658532a07b055c0f68158a07713a41e04f6d81820dda72fc16107f522961b388a49467068c2b984f707a20adc8368f970a4928be0f981b88ceb1a1433a4a1d81b603e2506c91b1eba241a504c02f061d28161d6831b09a91d463a8903b0ea527f62bd84ee93f705c47b646558cde16b63008292881310241c045ab8b5616721efc0d302860f1483a83810c72165a055c48101a6050c34686790d0219fc31c85ad0caa1a141bf80f501fe106424080d30286146434680f507be127c055823b206d02ae28c81430832120406986790d0219fc31c85ad0b3e1954342837f01ea1a541ef849f047602ac1f88ee49387156c23949ad8a060f1a4d5c0a900e52656027806c864f013c21e8326930f0c6c72f4985884640924b5c5cd0b0924d6263903c9263013c21e8ed5064d179e0dc82150bce173a48ec57105ca246647b84d092130354242838091f710fc22b48f78c221a62477cefd08a523ae342867e91d30f141c048e585b20b6c809421383e6084a471c43f0d19235e02783c506510e5e1cb84ee868b013c19341d983b2238c1a288d71262072c00d88f691af07640e588e3068a07644b588d70036246246bc1d9068a235c0e4896b11ca23ec2b181890aa205dc060847511c223bc339867d210210f44e14345921223a40c48177067e03241a289b891d3242447d81d912d606240bb88eb067e032447489aa91d7242418d8317067e23aa484c1cb03b123ee47181d90396247449a801b11f5238e4718909123b26ec0ec81cb0ac606242a88177067e11cc51980c911f602bc4ca490983b225ac48481cb130e26e2484c8e303b206240bb81cb11d223fe19f80c891d3158c2a8847503b2072c1a288ff132a10f419f833d141a02bc4744345868a0cf450e48ff83b207240e585630aa211d44b58415132a114c33d8587067e23bc4fe80af11c90d162b181d912d6062419083630aa211d450288f7067e28bc1a280af0e4d238e0ec8563031215440bb81cb018211d447188f7137224c4053899491c7158c2a881d908ea06240bb81cb018223fc471843f087a24244e1898f130a26b2484c909130a24724e1c1d90396265405380ad11d60ce4474499583920b6c16b871f0e0a41ec846826d138523fe0ec896b14120c6c47d48e391c64202477c41511dd238e0ec81c9039625ac340867b0b3e161c48c88e3130e105447f88ef884223bc21b48ff83b225ac4728995014e2614036804f13f523be18d88ff073e23ba471c67b0b0e1a042cf86790ce207640e5896b009a))) (q (q (ReplayFast.packedGroup 6 0xae430950dd81fa3e2286cc0ff21b1436e07e8250a1b30c0486bc4b1075943561b39044a1a715cc7c44903833603c415a89030231434628f851b1c05433e2b98696a19b034c74c4e4b8636392a771c56f02363b8c26850cb83e632e2864c10f04cd3a3653d8b6d06362dda5e3cbeb151e0c6c5e34e5396363a3418d8e529d9b06841fd8ecd01610a5e0718296a18f065415c82ce82c32c0418d8e14823b318418d8c7e823304740b08118a043064c1eb89f51e2e197432d80a70b663c5481050c582ce052a78bc3d713ea3c5c0a74f5d8ad616f278ecf5d1e3a0812861c12f1d8943062b88696a17f42fc13e82710d9942fe383826f0db53e0e7c1827d04e21dba7c1c85d04de1eaa34bc19b1f05094e01583bc82df04dc153409591060d9c44b4057812a015a092c5710336094a067c78b0c261e92028c0ff01fa214a01fc49b0ad202241f4819909a21a5c34785b50c0e05bc8358669022e046c1a380cf00a213dc07880f3007e04942c450bd806e0ecc1894297852e08aa85dc7052173067425980fd0ade0fec32e90b58b6617e434990b4a16f13e42a350b584a2045c11a84d0a16715a424d84d0a163086412050af83360d9c81750a78ade42760ce83faa137181c34b50919d9e06e2847c1f30d4541a61a780390621094e129906905c942360cd902ea10b3a9c63982351b5d015e02b8204a0cf3d9c1fd505f86020eb282ac117209b059c0a45045834640ba7acc1830181184e7ac8f0d0c2540be2b98f7f0c25166e0d482f689ab167c4ca40738006166c2e7406f89661352001c073000601ba7a8cf5107f540660d2807f0181404615180df1d893f3e04882049f7b3e7413d82790f553e7644e827d0f153e4644f849b11393e2e24d827b1b953cf60b8817d01813bee0d2815494eb00bc1884a7181c608a2537c34f1325298e0d280c081ab06c406a4a5985f6423a529cf3b20bd16e61f385b8948706747de40b5833202d24a6c419129926ae00d89aa8a770da429d4a3186d64062506c197208927fe0cc902e93f30db47c545bd856216f24b7c19712dd05361e9814c92ff15fc17b410b821625fa1c8c4bf072127de159905493eb065c7ce40cb835e032a309c5730c2527b6075841e93c705c40be80c693ab013421f81d6939b131c80849c5834e4132128c4b304a126f61fc9017069126de1c189a0935339bc74f83c51d25268609683ca933f00dc187499d82f605cc0ab499b802a042483347278e4e266c1b488a893371c9c39c4337888a0cda393c36d06ce1c9a4c9c427062126362b1855b07da04341dd8989806606324bfc1c304cd25f61b4888092f725ec4be80a9015e2e2a4beca89015a2b2a4bdcd6f162e029c5e84979834a023c0c64977884606e24bac48f045525ce1f78093031925be1e983f692d306540cf819b0d912596328863a92c306640ce873a9297086c121494985923c9a49cc4670825246e2a685550a59245e2ba84e692230dcc04981a91e790bce0d382f2829b04840a6490b832e052a0a6c19702991af62b79038875715bc0ce8fcf0755040e2d4817903020e7c1cc890b125628f408180eb02ae040c526814307da0fac1f7851506721af450b490b873e16a417f8819867e2062474c0d311d1241e24684a891cf40e4321868e88130f1420488d691bb10f400745a99292237420f801d07da0fbc4b0898d129628c41ca89110b52044448589391eba260c84e823d12f6246c0f6890703d20f7c4b445a994620e544888961131a252c4a488dd083e00742d481c90476242a2d4c91712f2260c473909d0b5225ec31c88e892c30e7c51848e7922e03d40a2814311ce246a4a8c4e3143d245e06980d112a22444249891692370fb41f7891a929342a44a4495187da0fac06680d3072624424a5c3ed07d6120424189111e3e245a4a4c1cb12f1245e1f683ef122d243e210842314621084211890f1216251c1cf898c928f08ec20f490f8836243c2108423127307244bc491b93da3d744bb4917938a3d744b7491187da0fbc4be8f5d13fd239e0f6890691bb0fb41f788e71eba2372487c3ed07de0c32485c3ed07de275c7ae8972920f0fb41f78a0c91b306bc0f980ca903328a418b8a008d8f095411346758cea10da228c1af082a25d220fc1030082155c2a783ed03020fbc20f86c70a2614b429981e903da414c165890b1272243c3f4843f082a244422886790b96426c48a8819120e3d740e5891b0636236240cc42303e609240db46c7883e040c2b085570316153c0c083eb0d8e252448b81ed03d611d410482a5128e252c3f481c912a2299c4c489bd13ee26844e681f3051a20641e8881a92a306042ab82a5031615841048951136e272c4fa899d1306256e14681f3103925460c5856104120fac28f89a912ee25444c949178ac2062c2a783eb125e24e428f891703d20724104890b08ea243c483895183e620d41e88836929729d4535851f13f125262a7817912920bdc4a8894b122a27a44f181ed0a3e27524a8c54f0aba42124a5c1870aba12a4246908c9293251c49e8a7514d6147c0f689f8928f251c28c851d127207b44fb4947925e299c28d81ed13e91b1e08185610aae153c0bc818108ea251c363892f03da07ac17a89f5054a227c1558878928f0fac46446c78a9e0fb40bc8181119e22f4363904d113e020c0d1857302b6) (ReplayFast.packedGroup 6 0x79a216c42d1fa522ee58b8e810636393a2f7c11118d110b61b9836512920ebc1ba85550a9a156c299852d05520b14165849701023cf47ac8399074a0ce41dc83cb22fe36642168e5b1f3a09ec40488cd07a6231a216c5630aaa15842a6855b117610b40e48f371bee31045d18219028617bc3f048bb8ab622f410c85ef1176463e44b819d0f1517be82285ef119922ee45d82410bde17cc44b866121f936662b185550ac2153400a808f0076428c6cb842d0ee20a242388df718822e8c6ed8ae91bde3664223801d090a0f7c678517f884e0c327acc1731eb1365e00981c31d9200ea45ed09703a121be1188d9a8a8f372c61b82351b2d058e0b188bd01e215a443787f70f92151c3e946918ee61e0480a87a28bdf15c42f7819b05ca18342f882408bdf15c412085f10bde1834348915320721d3a8b3c74b05761e3a1d7c081075d457e01c8992a29715542a684a50a5d42f62ad90bc875f0f048a5915f018240640d483aea2bf023c04689931e25452e062855b01260d3c0608173217b457c49c43af8782156c1d78f13011a03040b99106912b1f941e988949e270f042ad8ecb220d0ebe1ba80c506ca3cf41e0855508b6156c17f8427132642f401c9165075e11c478981d101820f3c223916704d642640c781ef04320aa47b38751218a23348be88030ae203c48a9823f0bde182a862d045229645fa7b3cf67119a45f44018571218a1e928bec89b0fbe1e2486c88909ecf411489e83f50cb2196c3138f151ece45f272dce5b1d3e0c6c5934e0f9c6a383c18d8afaa31b042c350518b8ee23fee0858ffaa3130aac15a82b70fad461e40387eb0f6a41b48ab8f7ca30b03c4159513da27a1e328c1c423195546063c481910fbd45fe3f19141114145a68b4913d224315bc89050ff8ab6264c18680390772074487f8288a2fb1ec47be87d8a2f70f048bcc55b22ef457c7a95175a296225a7e9c0810189053e15a91531fa6053a8b9c1ef0546079a8b8c0db20ad0dd604083749f170adc7c54149832a0ad48a98fd3029145be15a916d85561f4a3ddc2b5056e1eea8b5c2b5056e202a7c7c2a7059922ee4669045113922be45788bb1f1e21728b4c88f226a1f6a8b3c39f1235397e2588301069218ac31386450cb2397c82f516580660c428b1c21b1f0d458624b852ea297227c89a87e0885310a40e8513d8f1e44d43a551098fde20343e5880501fa0d9c88450ffa23609a286cc0f109ed3fd62b583f6929705cc89e486d81e206442b4849b228d21a617f83bc89ef13dc1ea81212295214e2f682409087126c2b78ff48c931b8c37084f90966192234ec3d302421a72347c0fd0966067424d90b9015e3b8a324d0b50cd50b4610c90fe82c722f424d856900a20b44259894b09a2058c0b2868f20d621a47c7886c85a315a4427884310a60fa41688648917b014442f88b110f222f410d90d91ec209424a5c117228e16c42b485ef129621e28afc3850779457685c87c8a2b715542a6852ea243067487e865d0d2615542ad83ab224240e285ac0fd096642d28acc19d0ad6405a8abc6070c1d405e1b3830107f6405c7be515581160d9c7c75153832a0ad4172515183420dac1fd514f81fa252c10d824f0bd9192686c84b109f219228a6c40f082211c2862c0f1056a4312502c0ff0962066c2b882b9059e1a5c30686450d262812862c19105ca183430785b30b8243128a5c14b0b87170c7a0514993260ef28a3c0fd0966421a8a2c4b31231450e252891aa28315ac07883d707ed44fe03f80c7024e415a89ec183018d44be2aa855b043e44bc134513b8aaa0e0c49a83c7084e0cac789437586ea031248cc27f206a126c48c512186f2448289cc2af014544de0789058a26b15a40cb9114a26715542a68532a2630c4449a512f82f60a9a896c1a5012601fc1b980c6a25703c410d901b822e406c12851298712449e19583c6a22b0aec88a43f783220fdc32e865b0b663c54862d0c5022d44561eb849b1feb44541fb4f67833a03c40a581671ecd0ace4fb82b3023e3fd2881c99312693f36140859a927311ac49c4f658332440a29dc0ff01120c0429d8349075a189c29c8fcc822b3d9408a512584f22422891c389134124260cd8908a23f0efc88f490981e20ad44845121892e125288fc385223b0ee41da810d0621446e249841289af3b2c1dd44d389ae14e42695117893615bc88b5119832e1b9288bc3f3222b197432d86930d16134429f8f40a227203485c87cca2230f3c0bd83bc902f20ec42090b9102d443e0458f8f820a3e3a846c27f2119443619083ce8a47126c2914f8f860212d47c7510b81fa44262b58f88a20f0e541de510587ae0f4437289b70e35440e02290e0a10f421c268510189f23faa366c26b0502134425986cca1ff03c411f4f1781e23c5a87ec56f07f5093e2fa824ea1f7005c00a809e849f17fc12781f30521168e2d180b09ecf3d9c1fa50f9821e09a287bc3670ade290a87ac0f1057627d41eb865d0cb616cc78a811502ce242a78bc2bb1e2d43ce27c856b0a8d149e2b7849b07ae27d415d8526a1e306741fd865b1e2a03c48338a4302ce029c0a450ef850613a2876c04f12d5148e291853f09a143ae017835ca1d315342ad828709d1439e2d280b09f1f3e3c1a450e581fa434a871c2191e8d438607f90d91e033c0408d50df87ae)) (q (ReplayFast.packedGroup 6 0x67c87f874505721d9a324c56f07c6067437a86490de1453e2b8871ea28b083c4095055860e00ea37ac19101e24152379c6df0dea1bcc37f821b13ed44be2b7804506da27e40b58ecca25b1cf436b870310da1baa27ec5550a9a13f286fc74121be1bb20b1c49b02c54486078890902ce05227d6c8310e5d222e7d68738906320c4107888aa2331e24888c20f0ec1430e41c820f1131423e3c6820f0ec93eb644b820f106d3cde39f889d041e20f2634c71f22a61bb25e0c1a322312dce3c586d9041e1d8a5afc97d0e3923be477820f0f7523be15a86ea88cf0db436c405b80a2029c55d81f3155d01465af81f316e5010e02d9111019e0144231847722fe0f042a6845b0ab60ce402190c303d23d4c23f914320f60bdc0b8817500c6463485f804516562ca45828abb087e108420a82f9035e23ba021c4770672119c16f81e903923d4c23f8043008a2cac5448b29160a2aec5578421082a0be48474043842e178c2f485eb0ce2167c3418f3700862cac5948abb140b10fc840404380860c6c5ef89951cdd119e0f481c908ce3d4a45ecafb014e2eca02dc05108c645fc1e0854d08b63d4c8a5805b05e241ec861405b87820144231917f08ee033c72d91111ea6452c70781ef06ca117c0e4805b05be3eb4140817102e605d401d82570096005c0f080f9044a281410b85e90b3e22f45448695154122f6021806d0e1b2f0418d8bde84af07bc2aa88bd18d245ca02dc26b0782158c2b081ab0512426400b805b03c2017407c818d04ae1c34502c045154208c456c470da1a628148b4912105561c3284cc2890ab622f4764821f213144461ac80509f3b0bdc0b982668bdf2c5c2f78de49e6f32ac72388d919fd119e8a1846698d3088c00c4a058e7a1cb43758a050e390d6619f847680a30d6402883c1075e109c18683550681119e166912f05110d6602880cf078215542a683af084e0c4c7f0830d06aa0d6401b8013002a0744233826b03da07ac07c89390a663cdc1408435008a31a458b4f378ac615542b0855b03560a2484c818d225e446c1e3813898d30db4022880301e22a8221ad0f70e7d014619f8435019e0ddc1a6835308ce11ac2a6855b00a209ac0f48939228631a417b817100c646347c14c6984d6462c79b82cc80a30f040678377069e396c19f843505520d4c1b290c322220b24175828118d23e7402890f7008a2a2481b8aa10286200a888c28903d2072449c912f22860b32861cae91b9e0c6c6fc4435867e033c1bb834f069a0d0c1e085550a9a430c178826b050214cc7078e5b21ca43dc0228b2b15122ca4586851f086a24c287bc6ed0e8221b438250e5919a234c1eb8808a1b3051c37850d38e761d0c1eb86eea1870f040678377069e15542a68e0f0a66231a83dc27d04f2221444c8827111a456445050698aaa156c88850639bda30f411e8dbe81cb1f1c42d80e510a93e462b4889a819f3dec0674f899d9645e22f3c0270bcd22c689a88b082c703c427c914e819f058c2a680cf039e166a1fbc803119e21b442b40e583224362067c0cf01ca1e2c7de87a5225a1e5442790d5056e1eb2072c163019e3ef40d2803d0ac615842ad83f7225a45340e7916f1f92063405c8f89109e12a40728f91112e220c1b38dec81cb3f34072484f8aaa153483d40e58952213c0728857228a233a072c36701c9213e42791451161039683180e510bd3e26466889d204e439442e43f782c602047de803d0aaa03ec0bd818312960d948349037112e3e2415482ab03de0fdc4385069919a434c44e501183c2018a7b5c13321850fde0f09010819f02040b1803d0ab645f47de906922ea0fdc3d2878b0eaa033c1ba902f21aa0f4c1b287950f3e278c7b543f79f9a461c44b87e101e2290c1fb90f706ca0f4c44189e31ed6224a8c3cfcd0aaa15348c3908d0a5a129449c8903208145d62ad816322fa41a42aa854d218b0aa429950699f7a231c8ba9069218a1e92834d175007a430407d80fd20d245be0e7916e899f0dd43a5878f22ce126c1eb84cf0a7e403a8c3c903100545f60b1803d119a1eac4048fbd113a15cc481516f8396099a763cfcd112e20948c78865113e222c1f183fb05aa13e42588ec69f130d947c487a5208a1e2a7c4cfcd007a158c2b08365017e063407d8f892182225a771c19d1dc543fe2b882e4a18b1d5486f87aca0d3211c42f87c921be215a463d16b118d40a68b78865055e1f827e6c56f0ae2225a7cec8cd0f5620248a088d29ecf023c01d4f378266018a055ca1d058602aa45dc01b003a2d1a216c387077110a613e9134875f22ec1d7831d062e2c121d7cb29063239720b1c1631fa50dd60d18197033a1d2a0b1c0811eb23cf41ba8365085a0ebc2b185550a9a116c2ad84291e4627140d4859b1f9a0af415480c112e609ac042808f13260ce41dd83cd02c5393e66081f31a35058e72d81630ea110a61b98f591e7a0dd421683af0ac615542b08339079a10a40d2901912f2263604690288853453425485550ab626341dd8f37085211c422381ef059a393c1534f37a132393e50e8f1f074d26368a684a906ca116c17f8427062241a418690ff002a07444c6844701f209ac0c781ef05523d9c3a890c5119a45f48c380f118ee126c4674d999a2e07cc65e4c698ac6158423e48c7913e22be15d87e082c7058c45748bd888e) (ReplayFast.packedGroup 6 0x10d4162819901fa09dc09287e101e2045c2d785f521b6086c4324435819e2dcc79b8ff307ee0aa421a8125113d119e0678b731fe63cdc1fb82a908ce0b1434880fd04ee0494372912b0e15119e7f9914f0e8212cc13b891910da1b9221ac569096609dc48c886d0fc1049607e82772182049401e81b31e150fde2a683f704d60bc43b843f788ce10d406784fd11161e942a682f502e2066435083f689fb119c21a80cf0d9a0db45b981a109f91b3621a84670aaa1b344b785552172457489a90c48d9b119c21a80cf1fe61a3c899864888cf10d406785550a9a3cdc3d58961119a0bc413589ff014e02b48b4902e886b033c2a690bf231e10d444587a50dd60bd40c881710e1d10d68c780cf0d9a119c85f90370aaa45a421a46cd819e42fc8c7903721761b242a682f5031e0bc406786cca06f15bc5b983751fe642d43068c688e1f1c0c07e86eb01e244b408b85af0bea436c10c821b1e8e1c3a817c8cd101243d44694ff3a09a1c127ccce5f113641ac15888529f232fd40f98c0a9f130abc15887e49eff1d9c107878e9e971e2488886d6905f083c41d85a3105d3c2e14481d09cbf15c47c84bc18112021c4154a0d908a083c40848f7a1861cea021c359008518be15d8874829f03c40a745a3893615a40cf827b20da23dc81c40438106010c067854d119a18bc2d182c905e20bd413582810f4a063c0b887390d43200c42b80f101fa1a8408b853d0b5e44e42fa887121c6436a410c04502311bce13e857121bd1a460cd81910dc918be02187a50c5e010c466827d0332200c46780f1057615a424d886d211213dc42b88b522762302324c89f041e20fa317c0cf00861ce22d1c0cf0086222a0a6cde51d0a132c74040438c5e3f542a68043141a07ac2aa81ed0a9a010c17a8171054a18bc4e2847723220cec140826b0b4606840a6856f00ca0fec32e86590d2617fc1e68649216612cc7f94649a25e1e043ac82af0d21168e3178fd50a9a010c506854d00860534067855503da07ac17a9191031e05c415280650a9a2714140826b0ade116c7cc83fb0cba196432d85b30bfe3c5437982d52172192437082bb0e11010e041862f08c6168c7ea8bc10342118422f814d0ade01942ad83fb0cbe1694410803d03a246443dd807b231644f48af8f890085232613e878e8f7709ec3dd4821834202c44648089010e208413f875e8fbb0f443ee47bb8342083c3dd902e9783020c5e0481f8342083c817906d0556207a5e0c26b0b46053403285550a9a07b42998bc1225e44f25e0c1a10ade0fec3328611225e0ae2464c1a101623d2c04480870ebd168e3178fd50106168a38ac1a31efe068c38a45a3829a033c2aa854d22fa461c5e0856f1192168a38ad02f20da0aac38a48c9a2b240ba317c54d0c5e397c50648b184fa15bc78591151162449c4644f4b8ade0fec81b865f02d6439a371c56f07c643f452190370cb203c40b581670dc644043784e5f9cbe0db43178e5f04d60a047a5814d0a9a06844e284fd8ade0fec32e86930eaa1dbc88a84b30f5a13f42684f4b8a9a27140a6855521ee25be057836b12de1f243479169101525be2b780f1023216cc32e896f22d206842b7911501e20f8c458885f119203f47a5913910f143de0d0856f21721f2488a90c5a2d2217a72fc62f029a033c72f84670c5e033c0a68e5f1f3315344e286c9032e09ac366c56f222a0fec36e865d0d261b3427ec49709f9397e140826b0a9a27142b7819d21ee1bb438282c90d43456c0788497228d18be0a680cf16e618bc72f80830d411e8615888648d4309f40ce856f00ca156c86f87e10f4203c47cc810b0d4243127ccc5550a9a41348a381ed22c1397e04180cf16e606740a6856f00ca45f472f462f810618ba290c68b0a4118be135814d019e2dcc2b780650c5e3e6486f87e1218a0dac4419143127143162b785550a9a431487850df841e44843db504da28a211a7ccc0cf00ca05341358b73033a15bc72fc71f18d21bb430780f112120ad42e0904c8c5f09ac5b9819d0ade18bc3d0820f0f6e445441f47a18ade1f8488a889e8c5f09ac5b9819d0ade437c2d1c6e5222a1c8a0a6c065019e15542d186db0f561d9484784631faa1e5c0a691690f5d05362a689c50eae15542b582bb0b7a27d43bf86590cb60af43138f1505e20bd47d8814d050205c41908f990f41168e041854d0c5e397c8c985a29cbf15548b445a39cbe46547ea862f0a9a168c1408a0c8b47118c80580650b46011488445a3833a03c478b886101fa01142d151958c5e397c032854d13fe464e1358a0c93ff15348c982c905e20a040ce836d008a20f44ff885ca327234c404856b226d18be72f80cf1e6e118c032862f232315542a6918783da14ca3f1c7e3041e1ee2317d10b0ad606742dd904b1e2e011432f87e30f7216943174e5f8106019406786ef230e463c2318555033a45a472f518f819e1cfa8c3c0cf1e6e45f43908463056a42bc394510b9082083c45048499142442c4244a0d83da0bc22e1c7550efa1eb408f83d709f2170c5064e5f8db61cec37787430b763c5a350c55b06d6220c49c807b0d411c6639086f70e2e1c7438c808b06ce15bc72f517da2fa1c8413e86d0a2fb09e413d86daa2eb09f48974ff3a25e1d1c89a877293ff27fc0438ff2a2d30b247945159856e0ad437842b9841e)))) (q (q (ReplayFast.packedGroup 6 0x3b3403480670b1e3f9c080869c8483049423180cf0d921b2c36d86dd0da6126c2b7808b06ce15342aa845b13ea16f480686590d9e1b5431382bd026e0d1c17882a306420a047cf4169829e05a4156843506da15bc0ce854d024a118c2aa845b0ab643f432e86590be21a4c313842904fa126c347903904820224518834906420bfc169828105e20bdc15482bd02e205cc421826507a21aa41e689350fe50b4e22d819d21fa1964313834905fe15bc32e869304fa126c81c87c309ea0aa442183d105a61f1227ac5550a9a156c17a817102e60ef478482a30f7a0ac442183d1079a1f12120c49b207215343e087e705023bc4178821905520902267c0fb22ed10d6156856f02d206742a6814f024a118c2aa845b0ab60db487e84350cb21fc42ff8a3104fa0c84889828105e20bdc15482bd02e205cc3eb826504321aa409183cf100110d6156856f02d209f40788a43014e44ba1fac2bd0d510ab60b4819d0a9a053c0928463019e155422d855b07ea15ac2dd82ad0f721fbc1fd8a31086a1964190826b04de17fc17882f70f960aa415e817102e61f5413282190d52048c1e787fe886b118c15687ef0ad6067422d83fb0cb2189c7be82ff08c61fbc0ce845b008a27e480b910901f613f43fc42ad833a0ab21fac46320161534067855b20560fd4135826f05e20bdc43082bd02e6042c13286a908c622cc0ce845b132624d429d88be87eb203407884631166067422d8045023216bc2d986270cba0d241fa830107a622fc46582d387060ae20b4c14f024a118c067816905a610a436f86e70116126c1b3854d04fa067422d855b21fa42e432e86590dc21a4c313828109a60d24178831b05520af437142d388c61bfc378872b01e2022c1b3854d04fa15bc0ce845b0ab643f485c90670cb21c2407d80ff0c4e0a04132873106920bc417f82bd02db1aa449a4169833a15340a780cf0ab61bbc3a190d3057603c47fa826b217e0bc417b82bd02e63fa40b4414f824a118c067816d029e4464067812508c605b40a781632186397c169897d019e0494231816d029e430c72f816305a6126c0cc827d0fbe03c484488891102208c4368a0d04fa116c1fb804505fe04643188f7c85a709f40cc8bc1041e23bc41790350f6a20ac306860f01e216cc30384f710660e0c15c80ad015e407c0a442b988b60d241a382ff064241a20a7c0cf024a118c0b6845b06ea053c2b782d31efe0ae43c1874b0eba1adc35a916701120dac1eb849b0a4e16f44fa89bd0cba196432d86930bbe189c34583470a4a13d489e8271099e10f421084150b8e29642ca81ff05cb009c0dd42b984f6083c15c87450ebe183c1b5866113e90b4e22d80cf024a118c0b6814f0ade0b4c17284350f621f64043836b22a209f424d868f0cba19643df86930c4e40e41a487db05fe0fda27ed17b139910d60928463019e05b40a7827d0869119e3b8846308b60fdc83d4435819e0494231816d029e0dd416982e50ade44521fbc9cd021e45ea172c56f119244dc3f242d386da1eea0a7c375211e1f8c885814f205a0ab678b80a721e9053e1eb856b057603c413c814f015a40820b6d17d02da1c7439d86d70e7a1bac4b4915921fe126c0788ff10c1905b68be837502da1b4436486db0dba15cc88a416d82da1b9439191350e4105b68ac857305ca183c330816d1faa42320b6c6ef0e8616ec4fa41639136083c41d4125824a213c067854d024a27145b9816d03323cdc44586491f7a058c156884307a219242aa845b05a6224c4db8f8d1d8e0dac44142d3841e168c41a89b710610ab615b87a082c7033c2a68125138a2dcc0b6888b1e6e010c3248fbd0d1e3fcc161816282db049442780cf0a9a04944e2917d1e6e222c2a689c50e822dcc2aa849b229e1c7c48c8a3309621cd44db872e82c7155409582a3043e0874819844703c2156c00c8ec9082645bc2138eb91b2d049606785550a9a156c092816305020bc417b82a9057a0b240c7817102e6099410c86a902da0ab43d587a50ade170c05687550efa16f43d642ad855a202440587d31006126c27c900f07a20f2c3fe42ad855a03c416988cf09ee0f2c46042d384fa15bc87880ad06d622c2156c0f110ee10d4469416d82da1eac36486cf0dba1e9424d84f907ae403a0b6c16d02d21d0427e873882db1bbc37886eb04fa210c1e883cb0dd105a6389874321a646120b1c163019e2dcc0b48f370fc203c413e888b1f9a41620b4c0cf16e63cdc0b1820f0f6e222c15a857104fa43c405686f282c7033c79b8125229e058c8be8c690dda183c2e080cf1e6e2dcc8be871f01e205a438882ad11161c7c8a783d312121cd407f913b0e5d05a6162913282c7033c5b98f370e821bb446384fd11150496067845b07ee0aa409282bd0592058c23381690ede0b4c25982710eaa1df43d6821b09f215a40b6416982d21f2442f885709fb09f48a0416988b60b4c13b84b309fa202c3e98569043613e486d85f70bf218043358169052513f613b84fd10f21a3c43844fd81e203f413b821b023e44e486d85410b5a17da233c7ab10ba0664404887711a603c410d8435a1ca0aca0b1c1630db105b64fb86030c0217e4337816d04a1058e3828435217e1bb437e871102c61d0221ac7ab0e0e1bbc3898743032203c410d90d3056504961fb82a9019e3cdc5b98ff308ce) (q (ReplayFast.packedGroup 6 0x11842aa812b058640cc0f082a30202241c6fe8af114ea3c4a021c08b06da019c034808b03320494021854d007e271409d84630aaa116c87e865d0cb216cc34985df0c4e09f485c80b1093642cc35e84af019e02241a4856f14620bec044827d22ea2084181804f01e603b403885970b96160c0dd81af03fe1b0a067c27d033221f441080eb136e21fc0ae83d10552210a058c19921fa1964313856f08c6116c2ad888701120d247b289f905fe133c447406980ce022c0cc8125007e15344e2846304fe083c2b880691782058c362882b20da126c15b804506d2183430786090c16430448c81230d26169c2ff868b02ce14fc25684af1036134c0588523052a1054351406981160db4033808b02460aca033c08b0332049401f854d138a118c067845b11ee16ec0338069201615ac1fd86590cca189c3088349206a0bfc4138467202e01144fc888d109203ec27e408b824a00fc2a689c508c6033c8be808b0dba1b4436b86d3056e4352045c0cf0a9a00fc4e2917d024a118c2aa845b0572095c391871d0dee1c5c2b4819d01160d9c38c90b9220a1c044de810f0481095e067812508c6153401f89c522fa0ae422d819b0ae2095c39e86fb0e4a40d4045860d0c1e246485a860709621c0c396810f08ee0d941a482ff09f9095e0928fd50336033c2a6803f138a45f42aa90fd055a423432e812b05860a8c2fc821921b6095a15cc8f700ce01a439082b7215d0ace0cc90fd0cca184413f881e855b15c438a412384fa00fc161812b0aaa0a8c483854d138a083c09181011f15048e01f82c30a9a2714091881684af0adc09187088487083c86a876084830bfc8bc403f824a00fc0c9c5550a9a14b42528f5282d31294209414f8ebe083c3c14123824a118422f80430ab607bc08081e11ff50406092846108be010c0f781e12132104a072cb9f014e2b92037c2bb0e4501a6394882d041e2212033d10b0e8500fe0928463019e15340a78067007e1e9c36b87530f261ea484987611782064c1f482d500de0af41788fd504d601a2037c7a90ea60aec2aa854d08b6156c3bd811f09f201bc3b6828105ee3fac0b881730d3e09947a086a907961d42037c4f90ad212cc10d866f0c0227da034c2d507d20aec2b485550a9a116c17882f5050205c40b9876d096601a43cd806f1e120a8c3bd811f09f2086c32a406f88b6156c1de82ff09a2426c7be40698eda155422d8069054642dc3bd40698eda155422d82191e123e1c2dc85fb0242181c3ce910d068d00fe033814f024a118c0378bc10202048c01f827d00d20da43f54069824a00fc037814f00ce04042318bc102460da4034403f824a053c033806f08c62f0408081230a9a116c2ad80e50fd61ed436086bf05aa05a43e3828102160bc417b82bd02e60994354803f22921fd201fc27d096203fc01f416984fa118c3f586bf0d82116c25980fd007d0396092814f00ce01bc2318bc10202048c13e8125029e019c037810108c62f0409185690332153422d855b00d203c424d82bb2112039414082f105ee0af40b9826504321aa412185f30bda181c2ff834913ee0bfc49a886a81cb04940a7806700de04042318bc1024615a40cc806901e2126c84482bb10da03944288383057218ac31485b31e2a1bd4053811880d315a40cc854d0aaa03c424d82bb211213dc45188a710da01a442641238332118c40288ab02d20da4091416981e215542a6855b04d609bc17882f710b20af40b8817310e6099410c86a905660f541e588c28247118c45583e90a9a0aec07881990ab6048c14082f105ee0af40b9887304ca047c27c913904321aa414980ff0566181445b83d50c0e0ae4461412388c622ac1f480f10aaa153442c80fd227221cc15e82f502e205cc15182191e12048c2f6823e8247116c2ad85f50c4e3e1c1a48869116d040623188d1100e22b413e83e9020203c413e81990aaa153442d80fd227221d415e82f502e20a8c10c901a820322b41f488070a9a03c42ad828102160bc417b82bd02e621d413291390d5203fc88188b880df019c0a780cf0e761cf4375856904fa03c424d82bb032213dc84487330e5a44b42a6855500d30a0417882f71de20af40b886a90795019e0a7812502d20904033806906da15ac2a684630aaa116c2ad806f0e9a126c8a88a310202196c190826b04e21a2c17882f70e8e0aa415e817102e61d2413284f90d5214941e787508203153424d80890ad6116c8a8865d0cb21a4c31386bd21660d243a784b305fe1d1c140893505e20fd4778406f8ad615342aa845b0ab627d432e86590be2189c24d82bb0b7a40340378089068e0c8489a826b04e20bc417b82bd02e205cc3bc876904ca1aa41e7406f8aaa15343bb8791057a04dc17882a304d642c2034c56b03421534092846308be010c067845b201616ec3ab87970b7a0f5c3bf89bd057a0bfc17882f5039207bc0b8817302ea07840e78f530076095a033c2410a9a0494231855508b6156c3ac87af0ece1e641b6856f05aa021c8a88a3100ce1964190826b04e217fc17882f700d21dca033c56f0d721aec2a6855508b6156c8a88a310cb20c842ff80670ee60a0417882f700d30aa415e817102e61e0413282190d52048c1e787a280cf15bc8a886590c4e0d2432e869314620f8c259806f0cd213442108441093212742e283030636) (ReplayFast.packedGroup 6 0x1b86048820a8daf131c87c46d583c6143415346d383be1a6a367c2b1043640547738f868b9b175c13ac5e50429084e21184150d9607cc2eb85cd0b0e17940db843704ea084a366c1f30c611b1676986288bab115c2ea8f2c82db05b4778427384e63f1235fc6bf13de07b44938a5503d226640ec89b103e6275433886790d8a420452746cb83e62752362c2d905ba10fc21e89991302284a35fc6bf055215642a885328d7f1afc4a982a905b205dc0bf82d714920564361c1450d8346247c487ce8d7f0b6416d9013138e0e941198a5a87c307cc1f046bd82ee05fc0ab46bb85920bd2147c3ed1f65047e08f828e826304c41c583c88d7315fc17846b78a0a3ca235ac2c90c551abe2be89c480cf0ac403346a3850612f42774699897a09920aacfc702a91a467a984748c6325ac0dc45ff814e01b22e3c01f028201c22d4c01701f116160cd819f0dad160e22e910e89fb13f459f814517010e4e7db9074802301040088317063a281a008c01114590ae60d7804d0b0500961378ff2802301045338339143610f419f892f009e0bec4878415083e17fc00f801111ea42a4501802514d618c415c81cb13050ae60d682b8804b0e7c5264011867e24bc20f801f0bfe299c20a890f0672286c21e804f05f60fb41f583ef004a0c6c50185a9035a0c3418785850022103c00a85cd0b8e0e4c4c28a3f048e121411489ca804b0fb41f78023004a25722ffc0d301a217fa318c483090217fe4e5909f147d17d62b0854f08e915162538916870312041c044bfa122075a033c271043613e424d806710a50e3e2bf847480cf17d42ff806685ef05cc17b41658946104a09ac135097d02961f1816507d20f9c45183e5114e18c41cf8383071e4004261817b0149059634883e307ca1abc0b2827d0f3914f60d482ee82cb1abc29e86a307ca05941f188c10aee15fc4628699112114f631884970a8a14f426846998d32184483646af8d460f941f188c30af62302351c3e30d220f9435146918c620d9419583990d2104de09b850f05451a8e77088c08d4311ac1828360897f04c400c438f8a0e0e3c34f8412871f0e3c25f911c8d3f0cc41e346338656174a318c6310c66294234ec35b06ba156c0c183bc8d230f1c1e485551fed0f3e1e785078a0e142c20946318c6629843188395148118c6319863107b229b2337c09306c1193e2ad8355077918ce31986310c9e0e844ac823b063a27840e788f28c9f18c4348851900b2194c33f84548c6718cc4948a4b0c621a4420b85190cde0cf450a46338c621a441f483e314960164327863306de02b44d9469194ae18c418e88fd0742257c11d81cf13cd1a3e0f889668cdf10f476a83228cab0c8c32a80588c930f941f3848106f50f661f283e7090201644b2837a80b30f941f1851907b1015602a80590ba50c8e1f483e5087a0c8a318c64912c618c449d8a5d14e60fa41f2833d072a288c523843d064618d676d86688c6319244b1866f0c6a18c2345c1430cd225941ed463187d20f8c318466f87ca0f8c3298a690cd7050c1ed466987ca0f9c069837c8cc30c9432acedd0c9919261d08a5c8c630dbc05689c08c5715e41784629887a0ca21a3c1af068d185e01c8616806300c40e34617885e0c42305c4c30775182624782268c0b0c043f846038912121c2b246018a0e44a22dfc0f71eb50a462df82908bf727744ed818c8bef12e425b84128bdb119483245e789760efc27345e181fe435a2efc57d0b3517760cc90228b8715d429645bd88aa3edc00145bb84f2240a2dcc30d22fe16b621585648b4f004c187400f8902003a2d1cd3f1a8614646a245959fc2082c237917e805b00647ad802d041515c620791648a830c3418980330ba514fe2aa854908e914ee041815c8a4f068c7d445258c0e1782081c103008111ee2bd847a8a473a9c18d8e6089fb050c0a38c1889ef3c6c5c744f58ad6227a269c7df11360f5444844cf9182233c1ea8802895f0664348449d84ee436a24cc45d1ef9119e25f899a8883141c8914435898e43221c8c10907210fde285903084a700bc12943f5805e00ac1de83c086d3105412b4115833a045208dc11b05c73bfc17143498b421a0c22a4347888617740654303882e095a173c43d087e33aa16ac427069e11c2169c05312e10ae601386ae856712042418ad6855b3574565831b1b090a5621e8cd484af10fc0268fb900d9049609282568527441c1e0425786ea4602128c55b084e44748bf424382420f4c48542419a7a36142658d8883ff068c2b98f8482c73c34173414f82e6060c061412586ea066c0ca875282470e1c1e0410181ba125207dd027119903b621285e6819f0a9453882a08163189c7d8408b8ade3d4435e40698c9245ac457406784a2059c149404389a212cc7f9403f807e213c01f854d138a0494231845b0116010c7bf908f029e15a424d80670eba1e240d0836b2096405c32e86590f0a1a4c3138f7d05fe01a41fb877080d3134425983f70ed5019e13d82b70485010e0458125007e15344e2846308b601a40218bc1110225f4022806705fe0d243158617063d019e034854d007e271402180b110c6019c045827d024a118c4408f6511120fdc09284630a9a00fc4e2888107d2058c24d845b141a12cc10d8f988163022c092854d007e2714021804500ce058c24d827d08c6))) (q (q (ReplayFast.packedGroup 6 0x23d628383c68c1300ac304804891e710340f348f19f021dc2477c51f0a3a3a42476c1ad0d3d22de6f881431741100600f804f087a41fa1ffc6791df10df634488d686f70f141ff840111ae3b6c1bd400d9dba18e4314800d06f922460248015201120666c185191b111f1608587708e9f262c15c85968e9b11f411445d5887e1752366cde71b7e147c6f546b18a0e0f321efc01f07bd1a7e21e82fb0832120477e8ef88ccf1204474440b8d523d2478f4381883210f417d83c50902199c205861f0b1a0e02343c3010a5a0b6416644f1818e278c0749056826704cc27846098102252a302cb0d0636391a2ffc01b0bfd180e1428fe28bf7025c04683768beb0e0c34f45b9897a43ba008c0111121109e00884268acb00447eb44d9802213622aec0110c11155e00889748a9f00443014515802216e2018c0110061123e008897888fb004424740e18022038220fc0111f5d0fbe00886b087db004434343eb80223c821cbc01108f90c060088564831b00440c6418b834a44fa0c3c01111220c42002c00d000a01b20c0c0d302f30bec0d680530d99040e24084508193261417e80d321d901060f985cc802300444f6841f03160104064823b14bd03262ae80c90a9e01042748a1e80830e7c18080c90c0a15740c381030366099c02083992152280428a80c90a9e1574277841f0602062c0bc818107d60cfc19c8157125622dc0a187ff04ee1f120c5c0c90a9e0fb42ae83ef0192062c0c38179030217ea180c3970192153c1f6855d060223c41f7c39f20750c062ab89ed083e17d40a1818102f201940ab83ed07de42a41cf874f0e9a0c0450045f58aae0104854839f103224aa2abc5570bea42a44a388ed1279155e0c089ed02f201940ab854f0aae0fac29687508beb42a420f89ed0192155c2a78179030227ac4eb88ef122a055c0a1852d13d214642fa48ef819242a44eb8041067e0c5c4ec48ed9416010419f831714750e5e20f80c90a9e157407588ef11da23cc1cb84e891e703ac47788ed213e05e40c380c903160fb40c083c1139208b42fd48ed91da0e7c51e48ef807a03ac1bc88ed0192040c0d981d091db03242a783ed0aba13a41e083a691833b7431c8408900309bc42246058316061c0bc8181118103260e480c88beb0fb41f786050ff515861e28800870318a400683808193073c4f6841f0ac2062c0bc83ef0bea23bc064833f1ed903260c5817907de032439388ec91df155c0c5854f02f20fbc477833f019214b43938a3b146e14643a080450f5923be0c5817903020fbc0ab80c106ee1c9c49189af11d7050c464c0a70dd91b0e37886e907a21baa2b0c39f0a9e1584361847502f2073c0c581ed01820fbc393837714511b0e84a817913da25442a782f50302056420f85610aae0fb41f789f10d860a8c1528907091a0a1411481e3002a0594463c30f090923161878430918317ec478811112ad22fe0cd8942916f285c1e28a3c91673d848b148b18ab64192457c4a71e9922b62b589f891573cec80448a7864e3b4c77c482f8b2e41d2090c121105d228e47d8ed31209224601b8988911b069403f88899f8e055a442c09b003117362e689d48c7f18fc34047d98f621efc3ec85830fb5220e0b68617086916b62ad854d09d10b2e165815c884f109c2d6487f8a32115243ec48110b3238c475894c85d30b0c07c411b8336046a0cfc19f05d1213e281852c896f12dc42c4585870a213a26fc12f09bd10b61df842c8347068c2c244f58ae613d2052c0a5129d21d60528a2a90e702944904871814a28d2436c0a5141d21ae0528a2490d3029451c4867814a289a430c4c123192166207911e90a30aec8a0484f881e44c205ac36d016921361558f8890933ba478e484384fa42e2419c0930ba50ba610782e890633eec134482f87aa4072416c2870f7520ae0d38fc2904315347e8414b87aa052a17bc26304c2152c17b4799853e05c43cc82a089bf087415344d989b2137c2b244b98ab615342734485897210c2159c2b315ba121459244fd89fa3d5a40fc1111595206e2518a52902f0a1c35a481588ba4552293c5730a4d1fe65618d41063634d23f8c57b09d11fae25e916e82c7058c82747e39d9e3cb23ebc4bd04cd1aee2ad83bc848703c4121465b833a419a2bcc5790b351486290865a832b15e435d414b832a04840a547cf897a098a095c12b053d1f2e2cb87c39dba235a3e0ceed078d1eee2be82f085cb109417247a38ab6081a3d0c1a720851e7625385348f33152417a479795162a1c1e28a848f272fa459980a71b1d14de04e85368f23313462a83c518a11dfe85186a901c611623bdc40f0d211de61b88616852313e41484777a00e264c105477584f641123b9c2670ed310ac263893e8ec304cc808475f8aea129c2744739885612ec49f47358dda083c3db44b5896a03fc7808f748e631b5c0738eea8e3305d42a682088e0f1c1c13787188e5f0424369442d897610b2396c55b0a9a13ba250c4a108251ca61638f3e8d4715f435147218f1e0ac43ba471984da1e2a38ac32d06291c4e4668857119e1c3e03388708e1709bc40a47098576219a383c76f04f2211a0ebc1f3087e25dc00481d68e0707cc5bb4025804a2dca369c4bb0771104620886d28e03326c0f98cf08deb119401f46f38a96270a371c6a91de1178607f8f010bc1) (ReplayFast.packedGroup 6 0x45342ae47d1900e0ac43e8428f8aa6156c2af828e93af275c1144827904e09f43ae446788ce08ec1178c2e88cf316c1168da2883f107c56f846685cb3bcc172492f925e02b40578a8098d32e046a580a91589119e20f8a708273119c0c38311002604e204fc015013e27fa62ad0d11c1214747004b259aae355428c8d50821b04345924c2d808a1d425e0ca7903e629ea559cab303e62b025d7cb3f0152307a592c09b20a901be8ac806f0dc92c2e80390a495f7108c4764815830620522dfc1750b7e055a44cc89915f61e2244cc27d04f22262584c233047a30b257dc27b0f4d230e1ea88c295ef05ec0be803a95e7455c24c4adf83c6104a56bc371133d29d62329008933f185c4cf481f9a7a207c61140cb878a032a072cf3301ca34e24cfc435061a267c215826688df11bc53a49879d4a261c5954a75813a0832538cfa1082529be26082628e670f543994a6d86e619ba535caeb0a322bba533c6b906ed0a9607182a494c327fc1154a5f86363a4a43dc2af057621ea0dbc5cb036d28c682d8a3094b7315c18b8c4a949b29341894a59913e0f444494a578f2a29560788a1294a3025415a8a129287170c48d8942949f1d8400c4a4d9e56109a273c55f0aa2139a083c2db13fe041a3eec55b0fb929267c08a438a960bc2520c50f18b5155e115914d0aad28fe60c8d57046a34a243cc2bb055e21e24ffc0df13fd11862308430947b11a43704447888e059251dc2c702b928e614b822b053607ba51bcf490d51275e07180df13ae089a51acc171a8a08d46934a3391b63072518c9a1059925a62ba84e88a9f45342a74445888a25a24b5c44508d625aa415c2c7105524860498920945b08841344795a1421e5208cc0f1023128ae21f8908889703c43d642838afa12f414144478896111c4b2499985b62662514cbdd028231c2513cd930476309a38ac7fd1bcd16f628f81470b79131626284c70e2a1302512c02f14dd287e2a9854909cd285e50b8980896712cc07e8ee29437415c49044958ab6155424a8938942f04dc8524389871223d2509d04110050dae3f686ed06d6200a507cf3b0415281e2aa843093d313047c049059a9e362411e8c228197032c76b89048beb41d4038804f19a90a0e1418f9c892312444f4450b8a1617d2216c109085918c60d68630868f0bec1a34223825e088a4f5c48d13d5280e50182b7140d28367648264941705bc1664a0785761f7a501c807056a226a2c2c585078128062608266900307a47c7476d900209e4136876c8447088c15249ff81c606324fdc9951f6e3be24fbc023084624ca1c2c38504a5213614382cc8fdf08942338226859f15b47cb82ce8f731ee424c87ee8447078c11182a28e132134384477b9d960ee2290cf530f5512862bb877b08ea117c25084b887f315ac29083f887db15dc4a9905d0ef624f41f684a093eb218420940ed83e603b24f8c0bf01720632147c28f060127be2bd877a93db15dc29949eb891603a24f4c299044d01d603a801893cf0c5c58549e195f638d418e8e2093bb0f0426382928023109c00848878bce0efc1cc86d290973f1c0ad4135826a0f2240ac17b00c63b22150c2a5025e1d3415044f1929613c23adc8871096223c40a8828829f1d6c3c440c380fe069478c814f13f6030c4c6c48f1319276e6c589d9959a0c6c6af44c3898610c24ebc2d90319272e274839f09dd272672989c91cce0c7458449c9862e0c6459a460b8782353a0e3c60b038d271e82b8a62938b2714117823b18612716636822d1b51270e26082688e17069c4bf427184e209f4385427184e21d923d5c44f08251df62b78569119d1dbe3b787ad0f56019c3be4975854e14244ba47fd91aa0f5c1e887fc87d7246c1f547dd8aa6270a091c12301d11dae1eb87dc8eb71dac3c2875d102a1e0a138c2710eb5270e22784c08a1f1e94078880282df143c0b749c1825e063406f82a6937b3bc47f049b7865e174a4d9c17703120302371c6e31dd526c6143894e935f153c25445b98afa16e2008c01106251c3e466870f10ad266e0d28156817b154c14c8268816f02f405b818c93331304180402d802600b24c9c8af0a892626008830e93070f5c8564201840209a2400c8010f110a3e14784c3082525f600a80488e1b1c345444979808a1e22368c19d0da125de792854d0b3525d62868412925724ac595484f8aea213a4b8cae51bd20c6c6e644c1898a1304209496f8a0e11b609a83cc88d311b4234896b82ca12e24b4c4490601045608a909c92cb136c270830091231b84448496381d23d6a39dc7430e762144377496189ba1394180495d9fca1dc21d9c30f14ea0ecc782818c92b33b1482b806292af370c71a84cb1c71254e2a8856308e9251e4a38aff12a62bda4a3c9471c260c647124947928e254e18b831d15e525466e38adf063a36fa4a7c5f709d1251e18d8e0c928710c427f492f925e2eba49fc2f905f6382a49ec5ad20c924be05680a715ed246648c8bb69257044463a416182c23902297c5750a5d00b600a802c92530efc7f0492796be0d9c38b49238aa615242744777805e185c3bb42238446104a490c1a9018d24662658bba922f036c00c49158a32147c6ab490f805243aa485d0cb1ae9242679a898a92070f0421a877083cb08740f2801880bf017c0c648fd826a0f2a47bc1e3089d)) (q (ReplayFast.packedGroup 6 0x101459e801f15462a545548aa5154e10cc42c400b8142002c201841b080a0ff41888021080e115c33c85cb0c721e5c54584230e0606d2545cb5b16ba23a459d479796ea2a2a203cb6508462faa005c0a10f2e2af4005829916a22d9c0dd429997b6034c5a6400581420a645b48403083610141fe83110042101c22b82570cf21a0431c859f000a1a541bf8c08880f101c65d898b0e9e165c18185cb03e606d265dcc87084634825b4c0a10f2e002c00285970b42172c34181bb08aa0c0e5fd80d319750a661818d0708060ff403685a10d06115c66384231d55003e06283c107523d6479e82891e260a4c1ca81c904d20ce41b9824703d23f3c7bd80a11e420a2c14c803f05aa10e44518f1d001d228e5c88b93171a2e145b48b89195e14641bdc3c51145003e4848cd5190a337466c8cdf19c60dec211800e9e4307a47e78f7b01420b342ab85130a5a033427f841b0f2e3c6478e8b3f003a29f278ec01b003e2a5a78cc85b1e322e445c98b53170a2e2478dc1ad07013c665498caf04ae335466c8ce3087a003a657c419082a364a549cd7f19c230a46ca8f191ad5216e6c58b8d1b1a0da466e47978142216c59e87970002007c54a893315252cf600d801d16962cec4fb8b3c90b72af4657885b0f2f2a345428797151e29ec20a88a290b73c6c22a86810b3e262c42d4f1b96462a9c5898ac116723c6624083de995f32bc78b8b51204a2d9e2e7867d08a92d465ad8b5116ba2d9c0d783809e2f2f3c5b28b7902f3008c0bc4caf995e01b44c58003009e050c6034caf8b2e16842e58edd0c721a0c8128455166732cc2048cba957b0c0c55e8a8b003e2a8a55ec01b16e90c0e6578b3315162cc455e8303165d32be6578b751a0e01b25bacb6117ca27dc5ba4caf8b2e16842e58683204a331465788f9198d3a7e0d489731ef60af482b8adf01d1053e078814e9a2f200c82287d8829f3dec0a786138c26143a65ec42303750a5621f8294964f32f45938e9f1b0627dc68b4f138aa609647a68800940f2004503897487d7246c24283ea9a6b103469a48f3884e0c4a1e7c6d720a20c5209bc13711e60f3a786c1c903d60812785cedd1e03013c3144c5f98f22a8c18d8c5e9d9b399418d8eaa9a730a3c1de45ab891a3b3207ac0030b5603d2457cd391e5e12a2275c8af09d526ce82b815e8a8b3eec2a2485b932a2ae242ac9b31e7a26223e3cdff188a050c5d343d590b61f1c1ea88549ba337fc575831b1ba123fe6a48d55170235346ab8d511aa610f420a800e8da323fc06041a383461b4277dc1a31df6066438e4eff830603a44424efb83461b443c448958ad60fea3fdc71b0e3a0f4439147f38ff60f443f9476b8ed6225272fc017070e1dea1aac35513312df659f8b93046a2df2450c18f02ae0492447c89b1142223c1d5878e8da30684368474d9cbe1d32697cc251a5e08d46c74ef382a203e2111c0170446079a776cd831dc72c9c0538bdc8a0f0c0421885069ca341441444b45814e2d12683c04d009e341a4d8ce5116320c6c74342bf857e3eaa261c46b09850ece01783b2918715f44d848059a9e051c6c147ff9186201440683d10ffd1d663ac880c8e330bc438c82ee9a4f05ec0c18d268927039c2498ec69db73b540a381451681232e07b80189187230c1eb83d311950a9611482a5044d3b5661b8dc502862e62769c81504c93b36114822701c63d12763cf5b1e760822147c54b051d151e7668ec688cf119c2a34bc397862f9418d8a8a9d9b3b3461582371aad3b3611c823b18313b2679b827d16e53b1e6998d45047a305a75cc9ff044904a609480629d270d0c66e86631acd35864428d2b9272174a60dcd6106362b4a473ca97184e0c6c60d43ad896203fc47383ac890712042418d2a8a47148c5964e67837e3fb2730c61706be382a039c07313090fbe0a9815107dd1fb63db87c90fee160c3f6429984b20a641804807910a0d823acc759100d397e16c82249ca7077439d49b7803222144db4d9da02628740d38f42931325cc4c447db9c1a1b023dec2ed0b011d263df8f770fb516563ac82b10e92210c3de409d8ae2259a04cc595013202741874c698d363dcc39d4821840a2084103492f925e31a23e6ceb91d7a00ea1c6c38d0f451d663ac88430f9922e642d8f77117129de54b80ad14ed30c60a1814718ad21ee6198e3918ee08c46d9438d8d360e3439d43918d360e4439dcf5b04091b6e39d86da8fab30c46278e29046a36723e8c87b101a0ac43ea462f8fa20abc31748c3918623420cbc19707f52d265a48c24986730cc11e82351b3d30ce619823318a513462b784d096932a8c0538b4880d301a403747819e7a1e0477d4e0d81f2287406c829e9c173f8477589668ae33ba430b869b0ae208126f4c1c9020130c66f48c31047a36a26f4c231046631b2516c4c11387287407c80d704d1258e84189c305111e8e102817d0306258a390c7a30e41271e23482068f0303dc4e34101840e1a6c102855b0aaa3d6c06d81008e431a6c1028183145a3d6a384c72105560adc3c046c18d8246243844dcd8f5e0f5c3ab4d5f87a21ba26aec755093a1f223bec77d0ad6234a442c097110934e67aa9053025e3afa261c305098534d614783b89a4f018c7654cf19d9209a2638c14117c90d4e112855d044e27fc1a9914c985f04b41e44adf844e) (ReplayFast.packedGroup 6 0x387428c8e1e816715ac456816b016506762b5819d07f619742d980ff0bb9102e7bd80950f2a03ec5098fcd0b75101e131848d0825046e13c811a87fb3dec38343f3884a0ff21f5c6650c2240d21e7c30104b21572159d00706ed06d60da91831cb9056e0be8efe826f36b41198ea2800b00140d282d501023cf40ad40058102031409b800501f203740408a1d03920b5482483391eb23cf429a8f7b07420f2415986c107e5035601180d485ab0b54040818685ab04dc00282d50742264a16ac137209200147e9837301023cf47fe82cd039203e450e81e9100210b44ba8555118d061e7ac8f3d034a2634531413781020f3c0d480c1012602347ac8f3d1e0e00147bd8949080e45c407c80dd08163c8c0f78549142e45cc1d08137081a061c72d82d507d5102e00283cf01023cf47ac8407035203e40e4894905da07a406e80c50182023c0508339074204d420f8b2708161ffa20fc0c101263d6442a8d3522c9102e7bd8523093623521e7c0050512072404080c506e63d6479e8407143a3ff44e18a2d0dae0f3c36a83c11e2614d43608e0e880f123c80c808d119510164e1828884d31f7413444038a3a3a821dec6051cdd0e2e7bd880287070e0c81f8a288707314c5d981431c650c367bd8a5686070c0c18e8317160d0c0e7318319165d0bd617a831d13cd0bd67348319166d095658e8e8f063639520a7c25513ad048e6ad831b1af900160408004817b36646c14005800a1e047ac8f3d018a072405e85350672053c181812303520bd4060854b20ae397c4c482ac82470e9c0e48122860707243c0853509fa031419c814f06e60d947ac8f3d04d60e541e4830d0352411c1408f0705ea03041e087590ace152c82b83bd01d20bfc10c8303068f147448a8d94861b280c293876b0fca0a666c6851b1b1d053e6448d53084623fc1ca8d4e82471b040f78339070502f60028781018a0d947ac8f3d039202f416f81a9208e0a047838f2705ea03044b985670a9615240479057067211b40a78123074e397c78489891866148a091cf7b02460a4c10c82ff05320b5646a87fd0576200a14cc0a108060c0c14c8415042e17ac3418ef51df239da14ccbe7028231ea0a7cf7b029e0e541f9414f861a0e2c3ff40bd800a1e0406283651eb23cf40e4826b1ef607bc29a8373067204941a38a030d8213d40f081e303b63d241c183a707f61974322814f053a0a642ad803f05aa0ef414280bd0ffa100e63c823d1d5902f67bd80bd06363d3c3f6438383c60e541598f0908163f2c88d830b13990d1e06283390a6a1e047ac8f3d03923dec1a383a707060fce71983eb9c6e38e428c88d487071ac41c183cd0816287c7284347818a0ce429a87811e7a07247bd839507920c341a383eb0ffa143a1f5cbf30846314462c8c5b17e63c6c626438b9ef623543fe849b14810d1e7218bb71c8238b470d8c310a321582186ce3b1c7e328c71e8e1915f638aa181cf7b06060fcc40143039ef6197432c85f90c4e35743dc42b38546154c50f909685333dec4b082890b0226620a7c6c101d20a8c00c85530a9215547b38269083e0bfc18580bd9ef645ac8b3874910a21d6a002cf3d13360012007c04f009a342a002cf591e7a07247bd81e91f9e00140d4828105da25240af82bd12e63a7c82b8adf072a0e1c1c5800f1a5a362411a8c22801f023c050800f149a2a245ef831b0805003e82b80cd011e0284526800f167a007c550400f880606d400780bd009a002a002c1c903d23f3c79e80c5000a0a140a78299072a0ce445180c51e7a0a6419c837309ca0efc1ca81e901423c74159830d0a2a106c2488f190a260b34145830314562ffc6718235199d0c0e5498d8c85673c740f48fcf1ef602841ca84dd07d60dcc19c82cd080e0a2c24889db11ce25845498695229a28ac2cb822919aa336476e8639019a10220a7c14f05330e9c50f8f090b8620020a7c4c903d20aa41b2826b01420e541df84e506e60ce4202830d061e145420d80210922053c59e82b309aa2a345428a8f14f62f0420a8346829f02840a7879705322d440d6893316e22dec1c08b6e85332a3c14c8f16829f3dec68b80a1060611c40a78143180230246098c0703620e02238c43f1316165c2d086710d061b2c8408bf902863312181c4711316165c2e58edd0c7228bc66383031665101613582a909ba13240f48f7b01420fac166828b080e12444b0914d0452033425f8b3d09aa3a3453c80ed0809135600f8aa3152a2aa454f887d154d12fe7bd8d17014212fc20284d5145634040a18c0489ab39940a18c60897f028425f8e8d01da2d8c18d8a78897f3dec68b80a1097e28ac7bd8d17029e050c54a831b181d053e7bd8d17029e303225fc2f908e224243a78443004e32ca238cd1f02863042203c2cd03d2281a202ca8316da2f144fb8b5888072c146558e5d13ee33fa1fec1f3004e12fa0dac421084a32fa05ecabb06363462007ccbf06362aba005c2f903e6009c3184005839207a47e78f591e7a03147bd80a105120dcc19c8f1304d200141d3840b0d52273414582c5017a1604213868708e200fc21c8cdb17163c7448440059e7a0a240628f1306720dcc12381c903d23d647bd80a1072a0a4c1e083a9001e1604289800511463c7442d8f191526100c1fe845704ae1a0426a8cd4800b02840058b69000a))))) (q (q (q (ReplayFast.packedGroup 6 0x104c1848d9685eb14fc2bb852d094a1a4212ac2f504a90c662058dd306322bb2205c317063a2b82114ceb50826071411443879db63b545d2814118850c3614785f7078103ee0488a0e812b02541b2803d039e062c07d854b0976166c20540fb86ca073c0c580fb008e02044a589e3012a00f4186846b0622103c2058a1b0a7a0af41c38e5f044e0e84074430d9ef60d940e7818b061a145c07d808113c6025482489cb085a12dc52885490aea03e41148801186d11ae14983ba83230ee41db842b062103ee040836512960254263916e812b145c01e8f7b0f2a11ac07d80950a720d7c0c8453983363dc42d7864301fe433c34b853920be22a20c8cf7b14a203ee1af8f7b0f2a284c0c88f7b0f2a00f4824846b01f6178487083171dca15bc45445179ef61e5413c827d012a412407d446b914a22d21afc36503150b4e02782d30cc6189414585a10a2e2132126cd6f1b0a04de18e8aca820b11dc23585d3012e0d6c184883306be0414126842f039e04da2dbcd990df90936235883306b610bc1848116820b11ac1ad8305078211ac2e9817506b60c14184842f05fe20cc1af90471f5a041408bc04903a104160ba9047111605f413582851fe62dcc0d181051eee192c2fe85b71f0e045c10c80eb072a3bfa09bc1d102ea00641a081eb00ae07b404189e102620934034882d026d09361268195205104de207806906d612a414083a71e1204da0dbd007085e3f020aacf310e5a113a02ac15500aa2aa20aacc2b190205545a7831d067e31b20aacc8119061054053801b13f6319c19c862e827f07c4705405580aa3dec33b8fa518c501560e781cb189219dc631802f009204fc02a8c770c0a0c4a09fc1cb039e30ac33b8c63005e012405c8a25041602846408bfd0846312409f8c1303e608543b1826f036e178a09fc1cf039619dc631802f009202fc05d8c4903d2316c29e81550e0e40a47e5813e8cef320418b8c6d18ee0cfc19c839519062d3c63e8c6718de105477c843d0f8619e2317c31d18d9188e72b8a5f163d17a63b3820f0db90f563ff83d50ea1055e0be817502ad16565cf81431879134e6af86f0899f3b2c69c44ab8aaa268419b436b8ffa133a1a3c10f05110a661eb873284d312541b141b18362422a0e3c967038d037659283470531015e0f681eb00ae0e941d0812b105a0d6404180f91c1a287419f897d0a6a278409b80dd0c5d04ae1408f3f0b5228741408a43141903763e887fd02620cac43c836b0b29015e06e81c906b207ac09584ab1e1a3ba46f487210d36081c02b808302fa3b042518f11066e09a2095c12b01ba07ac0f684d30512020c3ce87da89a707240f581ed0106270c7dd87da825703740e781ed158a07b46a9831d0c4503761d281ed01ba04ac2698d571a6608bc694412b89a607ac0f685e9025638322f4c5e903da14d206ec3590956020c0f680dd0caf0e9429a40dd8cae03740f581ed0fb60cfc4a840dd81f2036406e85a903d63ba40f881ed0396040434d82070746129478883370fb636f47198ce90196370232bc1eb06b23f8c38345e981061b022a2c37108ed12ae26984aa89d7218411544d381b6020c07c44ab89a612ac0f68ec9074a14d4266841c89a712ac04183a103da03e427580d700d21a640128dc284d303e414480d704d112ae04183a103da16a40e4826b01d62dcc07c84ab01ba0a2439785451f5a1074034888b09ea260c45f87e089572dcc1358cf10dae0a142558fbb1f5a3cdc20e80ff09363f3484381a31115133662a8dcb1b8a14646e4420383ba080c2ad8f8088773be41ffc04f20f90ba606c8ef285c310fc77e8ef684b7036c174901280bf27fc02f8a4f14c1017e4ff825b00be0062126c1331e89069e3b584d280f30b1c0d388cb00f2212a125c6a50cad06e60dc8ab9039e33ac0e58f7b010207e41fe90491f0507e640a87dd04cd07de04081ee83771f7413141b9837600f44cb81d1037219120ddc1bb19fa0c6c68441bb885e00e4684831106e60c7468141b9873e341209fc76904c504f64be8806801312f44b44001800207b40f48dbb172e34c4673843f00122b7400d80a71316168434190811b7100260008dbb03d2339c0f68b971a620ffc6cd8db90426072c64b400180022e5c1ac83ff1b3600246d18d3105c236ec6db85350a3e227a004c6b905de1eec17881730a9609947c140018002368c69880ad1b5236e419c8dbb1b4e36dc20a843d009e3be433c86811dba167c46b85c71b560e6c61a40018daa2b746dc8da307fe366c4e889cf0002072c2668d31192e178c2f485eb0846172c2cf86770d0606e40dd81f703f2092c1268dbb082a42040018437087604f409f40019b460024000806d0b321794266c3ff1b3634c41708216827f04fc26686ac8dab36ec6988da3014e16f46db43ff9b72073c56e8dbb082a0c746d48db3072a0ce419f83a11b56369c5cb8db7186a034c46083fe80ab0744023840d00aa17e44f48a01002e3de44a54055881a41242d6848507fa1f5c4f4899f00aa252a322c1cf0009181621a83bf0bf33dec7c145dd961221bc6244581904e09ec13c87648597020c16583a51e1d15866cb82888a1f248c29644e7933e24d226ad0751f6e23ea238c88508e23e021eac27707a912fe16d84e70511123e2a885590a6111c62ad876906c5040e17e8102883f) (q (ReplayFast.packedGroup 6 0x41ba064cc6b163635d474488eb17a9010e1b280730096125c0e4826b0732129c06480430d3610444558f3b200e07a420980151f762312021c2f522d20b2c02140c9a2d23bac14440439b0e222c79b83750ade0fec045865d1f5a1a4c775804280e7012c8b481cf039202047e983a506720e641cf84a70512091c7528b2b19823a5463a8be1117639c40d680230191012e00781cf0392154c2aa80730a5213fc280843100961b840408fd303ee3d641b98399073e079c1dc85a6809707240e780730a520e7c1d283991b0e140427f85030a7e003c02580d503d60cf406581050e4d03560f7834116162602025c33f06ee0ce40f7900703ce012c00b822b1d422cac6608e951ce236c445d80d480e70e641cf84a9074a05bc0078285050e14fc2798497039e072413581d50106057415481e90d360864288844906820d941bb834300e6068c20e8ff316e6222c16783f901fa13d44fc87fa843330bc1af83391d050756143800f0d82213471b416f8a7e15640e780811e7a3f4c0c38339079203ba06cd029160101ce5c88ce11ad63c741694053972202a46ba4011851e1dea007c00f03d2014c00886570736416c03982bf143a03e41d080d9054614fc077407380a6003c0f480110736416c32b8073039e0e840b78477074a0ce45f08b2b1c6e361c7508e951d5239c4053851d078a1cda0b7c00f03d2004432b807303b60e9471b8d871d52100c20e401180e6003c0f48053039e004428289ed02de052e0a58b2a82df07a41cf8534829705040ae8d8711922f82008c053001e07a40a08073029600441cc839f20b601ba0a0c14118b22d340a38c7a80df05745f086630d863a82008c06f02820042037cc29169a029c302401182ba0b640378bb91aaa390472280a70de208d424d8e371b421bbc18d84e5077e0a7414d82871c2a06ac008406f847a2fbc6ca8eaf00de029c1bc905b0d8501be5f78d95014e01bc140823100023c2474e414b80a6003c0f4815d00e6073c55381cf001e07a4580814b047a2ce20a5c1cf15a2003c0f48b0103b6052c14384e100d2128c348414b920e08c456d407385b2073c322839f1656072400781e900a60b6432283a5073e02840a582c1094e0a241238ea517c233041c180728297073c00781e900a60b64322839f0732416c79e86471ef603be1b58ea0801f014c16c828b039e07241358c6903de0aa415e82c3058a03bc16a80c51eb20e6429c828509c2138c1d2888716562f840078d91185233842c48d7e801f006c0078c7b198e3a5c68f8eab00460bf406981f3009a192a007c3651ef60dcc19c800f0bfe165c2e5814b18fe30441f08bfa8297050c68b40ef80a607bc16282c3057a0aa40e48c690516073c13580ef01d60e6c0b78b3115822b445598a8f1646052c0ea80ad16260ce458d416f80a607bc07782c505860af415481c918d209ac0b78d911722338464a801b035e013410c85d1130a091c174825b05120a9c1d083a5143d08661cd8d7f05fa072464a80230b1e033407c41d588863cb476b88d682df0a2c0b78cc916ca321c00d867682df03ac145816f17d62de41f081f30b9e052c2ec863d1e5a0ce45e7416f81d6029c0a583a11c9d052e36f86f70dfe431c306860f0be2170411f821902de052c37c40ef80a607bc16181c918d20a2c0e780ef060a2a9c6088c2917f62d340f983e11d9e0752182c05303920a2c0e7830515822b445598a8f03aa013400f85db0b3e01c4318c14316610c1602981ef060a2de4670863105863454053831d20b6347c688814306721ba41e28d0a8c630e5468d430580a60724634828b060a2e4434c8589839232540118423009a06bc00e82fd01a618c42c485d91e5a35ac19c831d12150c1600e830516ca19de053831d121232e4221833919650c160f983e10b9e17640ea8f2d179e0ce423b863d0df903be63f8b351b2233246908beb003a008c05381ad03e6013436f86b303aa03bc7ee4053839e07240f681eb18d2020c706830518fe2cd47208d911992348400e8023035a020419e83591cf21a5c17d805311b20a043cc85db1e1243342c743058392073c04181eb03da020419e83590cee20b41408799115e3c2403d833f01961c9c1d383c10d3a0c14086801902661a967b98a7081973444736890b1d12032c73e4181803a008c21181808cef31a4145833d06b219dc5688c2919c232546b5801d035e008c17d80531e5a176c2c780d30d33361c1ca8d7e8cef0cf414586770d2f0cf40348f4502fa14d419f91330ba62dcc1cf8c7514aa3a0a33bcb0119f2329c70e87e307c119d604080568cc7029c6c3463d814e02bc5ea45c7887a013c31e8fb70b8d0d261a489aa8283198c0a2814117cd198e5dc81431c79192e21186308c67029c4fd462f8c5e05140a18bb68c5f31c471d4625803e27ea302cb4d18b2015463d853502ba147486c428d851a175206bc0f9143a035c34c45fd850a12444b045e1883227ea2d7c39f00aa309c1ca8c21184a072c0e78bf1182e108c2658c29082e120433a894c83630bf40d8457785b227021c4c40f07110b0616086b68347068c77d4539920e258a09cc40f02710a8616c82a08a2f038c51c435f86ca0d7c3938f8d0656155409888850c65102e041882a843f078c7e5821f0982102a25dc4a70b8512de4cf89cc88d73f2479e440ba2de) (ReplayFast.packedGroup 6 0x84e7408de5196a34347418bd1042635ba04fc48d058a089c19b823504ba14ac294899907d20b2c208809f059206aa19bc3e9091a0b1411580170efe0cda1f4c48d0a561a421f3c5951bcd0cde0f68939066e0ddc1a043e58286307a0f2c32d0981028e2b0843103ca104a006c00d01450f8e006866c846b14ac294823487b7245c50643d9805e0742063c5750a1d024e06280c7012602521d1c42119150a3e285828e864b064418740a583a201664de809c801b0c9402c800d10ce0e8c0524059867e0162192c059067e016443a83e9067a0c94438886d0c6a42aa192c00d00b20cfc1cc886a8647185c49a405980b200341d28323014a00341f283e3073221d4345886a86470ce400683a506460e7c4aa4323801a0e7c50a83db149501660068059074a240202cc00d07322494334863b0c3e016448f8323126d016619c8872801b01641ec892d00b20f6449b8325001a195419c891e87b30cfc192c05910e621d4438800d067a19544364059801a0164438832510d60e54433432587b221d202cc3e700b20ce41ca8a1480b30f9c192800d06722844324863b0ca2016450c43e7801a0c9420c83e9114d0f863928f7b11510f6e02783e907ca19841ed432586722884027800d07d20f9419286210b1a194c3248a450736257c53283db87ca0f8c335400d94e621a41f283e707c6297419c833f07420e54511893b14d201545238143001a19341ed41b9809a013c0dc4199808a066432e865f0b66169480243cf893603c402a43cb805e201a1d9c97703d214f21cbcaa70c622a3a1bcc0f102b10dd636284548087010c2fe405f8086017a1afc04307dd0d560218644800b010c002435380860f3a194c04311e5061e02181868633010c223430580863ae2180c0430a0d0b96021898885bb010c1a94139808604e216dc04314c10b6602189fe85af010c22242d58086153a169c04313e10b3e02189ae816f010c05b42bf80860eca15cc043084d0a9e0218564853f010c26c429d8086157214dc0430a2900c6021803084e7010c4b9424b808611f2070c04301c108fe0218396846b010c180418d80860632118c31912e108be493836d16bd027e0218557002e027a111c19b04e50866118823300a9080e13f90fe83b307240a541d59fc606f410186e08367005c72941959cce40220b3c2810d69052607882b5224a16ec8228167007a0d94353814883130ae44174185843a28320c0c067101105fe0f0801882f33f2c0e1814082b3315c0ac8c4f18b2105419c833f189a2d0c21e8ef9009e19e476e83290f220e54629415982f2056418b8fa5189505e618e8a9a82ef19c42e581d682df104c0f385090445056662b808102de2a6c0ac8c4f1ef6072c0e7894b186e14f4383877314b505be0ac803d1fa505660ac8c4b02de0c6c54d416f82b2312c62c84151ef60ce40e781cb189a30dc29e8bf3087a1c1c229824705c905667bd8339189a0cfc1b98b4302b22a6c0e78c370a7a267c383415998b2105400d86331831052e0ed8c688283078c0f089e881df076c14f817d049503660df873a81ab0a1c0ca84a88197365411d8c2880fb010c32281d080df013c21e8fee80970ce41b140438ac6154423a8043039e157c2a889cb00963e940c2855f05261afa025c0a10086073c2af8551139601bc0ec82db05ae1dc404089df122627942de8041009607a44c8404380de07640d9818902ee07444a986d105ae0b745b982db05ae0b747f9826b0ab215440bb817f0d7e0e7c1d0896d111614b427a8fdb083a214481e82d905ae0b34269804280df01bc4d289b900fa26fc20b81cf11c215642b185510abe0b5c06581ed03d226ec486898f003626d4343851902761352065c07d00de26942ac82d90aa20b5c4d380cb0a621b02065c17702fe032c1d0815881970b5c25f407d8d7e01bc83989a480df0b6416d807d134641dc03e89a311ca01bc4a2407d80fa0e9411789be80fb2514037839f0d7d01be11d89be80970b6c16b870713a5010e16c82d7091e1b044f9400f80861294021800f009607b40f581f68097128c1d281cf03923cf47ac89eb136614e201dc07d08d6266a007c043094600ec025839f001e032c1d281c9133a14e201dc39f0086122c24681c905ae0a1c1d2803b03d20bb43d189af007e361a01dc28700960e7c021848b0912121c00781cf039207bc6c3807300de0f1c1e588fd00c226040bd817d00761dec04c40738dea0e3a037c1cf073e0e940258141147601bc1b58b3080970e7c021848b0912123400781c903da07ac02b87a3009620b46c3803f071e020c19e83c71c6e0dac03940c980f61dea039ccc71a3e256c6da404b873e07ac02b81ed0086122c00781cf0392361c04186c1067a2c046538e411c5e316467c81811c39010e039833f019201cc1cf8043095213843488287074a012c00780cb0d7a259449c837681971b041668e36819301cc1cf80430952138434883a50732012c0e7833f1e7a266c1e580ee80e7073c7e9839f008612a4270869100963a0c39389390d7e2592021c043074a0e6423b8073009645a4165800f039e072406491331b0e036406581eb067a113c209841b020a1c9c6358e7d197239b4688801d01a605e2065c4770295032602184a7074a11dc039804b0596073c0f6852b0192272423b872706820cb4209842706aa))) (q (q (ReplayFast.packedGroup 6 0x13b429a81cb07f20d041cd832f065a0cac00889e907fe1254200866f0279100601788cb0ffe38ca1ffc0db122e2214112802f1fbe0d8401f860a87f3073c2338341074e0cb419580e722363c7c44286a087e3025439343ef8fba3b4a1f2c72d090909ce01782728097221402543e382621f02037c01b082a01ba1c0c2371add0dbe30383e2846f08dc1cf8d76846f0e8460f8237047a07b46a542379ae2307c1f2839f1aee08dc11e8d4a846f35c46bb8b87003e08dc6b981e91aea105426a8cd6846f14646ba418d9086217a0a4c239046e01520a2c7bb1f0502b60c68ae9039605246fc8de51a7a0dbc18b8dcf015a02040f6808303d6015c6fb8dc30e0215c419481450f6d05260a48dfa86df37ec23b81499bf2063457481cb1936108c0d6833903ae376c1d2839b1bee37f41c08dee815b37945d1818d15d20fbc04a89211bf637940c68ae9012a062c6fc80ad0d0223e422a8ddb0a260cac1b58df6815b0d0c69e80ad0b3e164431b8003064e0dbc6ed832b1bee0fc41e9889302921e7a1f7cde51bf2063457483171f4a373a0c6cdf9031a37ec20a8d3d0672376c19f838b1745063618e8de482a705440a9818c87cb0f945c3432586a20c921ecc4e50f790f4672c8e9906362c8a1c9c0d305fa013c2c588e886af108c46e4309834a22220dbc01f003a2a020c7ce270a32388a0bec17d0b7d05a61c98ef681eb075c194815d08ee0e1c07a86cd101614d41cf8de481eb11dc0b4839f01ea370a0b4c535099a202a07ac47707a207bc1a0839f01ea34f4056880b0dda14f415b87e081eb01841cc844d073e004423b803d1f7644cc25281691426072c2188309036e3c144f482ff06ae00644c080cd1e8e275c0c78d3d003e02b43fb87c9096a03d21e8cba917322e9428f880b0a6a0e7c5d141d786520f441b4839f07320cfc19c8ba3003e0f641cf8ddb0652007c1cc843d07de34fc6ff90810cf21a0433885cb0b3e072c46d8c9d070e075c0f48cf287df10f400f814307fe0fbc06981e687df42046f943d9975237846fa8e0101a60f621e8c49706720cfc1b483ef07a20e546fd43ef86d20cfc19483d107de0e546fb43ef87de0e546ed43ef8a32106476f86810b3e0fbc0a1801f11b50fbe1ca8ba287a30ca41e88ba11bea37c445b84011bb10f4619480d307a238045d48de107d3007c1ecc14303cd0f4619483d11bfe37740e58afb19390f4620c84810a320f445ce8edf0c7e23a21e8c5190832034c00f814309aa08f41e888c11b7a07a467543d18cf221fa1b4c3291c06382419f83391756381c6f1801f028610f446d85a10d0642021afc0d308110ca61b48b4106520d7c61e438b803618ca1b4c329067e30f2194c36506510d7e6228c47067230ec621843d210219e476e88d7187e0e54620432986be0ca454c8c45187a0c5c7d28c3886bf3114623808118820e5461f839f00aa02845a0848105fa105462185bd10fe146461b86790cfe1a1424f843303d211446014329988a0c7461e416d8b360dda08bc117065209ac385853f0ee20d7c1b4816d05860784819436984d61c2c194877115ae11da1afc26b0652045c38587711de241740858477003208741b88882866f3bbc113c26b039623c208bc26b066e0ca41e0835f055a09ac82e82270216045a1afc32904d61c2c37a847512ba4174135833708ee0ca43858f7b05960d7c3e281179ef609ac0e5811686bf0f041b28987067e0ce48be88990b021c34776820f014e2ca45868415009e10f477c86791dba18a446b83d1111d0cde7f0825e844f0ca41358226865315ec13589ef127a11d418ac45f02c90c2e744851b1d1501d60d28fbf00ea212a0c3c419086e19cc33e887e80ff01fc0c3406d814206e4036429988422c1a14bc42b0616397c00c427380520d8a12fcf7b07b2045a12ec41113d10966761879304762d2211ac4190c6508ae04f890680a718f402942278e161dc210fcbaf015e2d120f3c8c10b2e236a0f2c1e9156d053e58e8519163503ee36182990e6e0f4c39e40b79af6029c5eb40ab80920d7c07c40a385a602e405f8f6b05b5024604f848d012205c40b980a30a0a08ac363801701f63e8c05580b703dd028e05180ab839e3f4a051c09f0156053c299848d013e3c9c2ba8eb701f60a2410e854d0a96159c048817102e60b4c05b836502ea063c165817f014607940f1841306160f020f2ca1d0512087475b826b091a125c0bf80a305fe078c10f841306160e0c1c583fb0cba196434986270f72022c26887e70f66150c7be414f815602440b8817305a602dc04f848d0fd21aa411582270d8e033400b801501f6079c4c08439081a003c1cf814f0e620c4a0a7c0a1046902ae048817102e602dc04f81ee8123123405580fb0122053a055c1e50596287404f8f27014212340f581cf001e3d6428b80c1018a09cc253839f0732023c82b833905123bac06680ab0872103418a82358706396c38686230006165c2d088c10d06420473741e5813e07da055c017043a079a04fc52909760794055823504ba097c12c8337073e123414b852b0a52027c162822b002a0ca4536808103a207a41698095042502ae04f839f091a144c0f68f3b007e028405581e91716361c6c28cdb1846007c1b44337873e3bac16286a883cb0b1483b409f891a0b141138337046a027c0f481e50fb9) (ReplayFast.packedGroup 6 0xce402380bb017214f401486c103de05fc7b58fd90ec205ba14bc297073e3d8c0e581cf07c9037e82480bb008e02fc444833901720b347b5876105a6006406f81cf20920b347b58f3110010a5e1b98a09073e011c1888297017602fc1d28889067202e43b08f6320920de6166837888cf1414162852e84230844432446382620daa0a9c1530e9609b43a3415384f209bc3df403782a600dc46543f3920e420c1f9443989521b0424482a287e729bc3b843e986c606860c18d39078105ae1cf80ac822b034c1f4409b83420db484e816b0229025e04d8157012e232a1bcc6c100510d6e15d8378829f053c58c4187830e06a411584f0856b15f421c429d9f9e0aca141c03f100d08de1ac834d0a9a08dc04d804884a70cf419f835a846f0d8419d836282ef05dc14e422d856a1dd210bc7350fc1084640e820f0e2105de11282370609034636c836d0f4902ae4be80aa81273e94149400b8396073c394800b030e20b417880491dde152c7fe8a4908a60f041298f090405002e0e78729039607b40f480930b5a177c2be828309d201244be874d0e723ff4000805501a208b464f8d45175633d46eb804d003e002a049c05d05be072c0e781ed03d2084415e8729012605dc67a8f83086a0f0468e4093839e072c6a282170352024c1c080b9047e01541f9833903f10fce18283f2842f35140248eef12fa3ff410b8055044a0fce116800082ef10fc0bb80491dde25f401782171f06327c5d58dd7009a0fca10bc4eb05ed05de16f80a1042e178c0bb8cc3193e0f0421a8f828423364c6658bed1a4607cc365804d087e175c1f985e51cd2084401780a10091117e2138d1c88a73e0c0564273884610846564077809209cc1bb405d839e072c6ca8ccd08a616b402e85df105a1ca42be8283009225f40f681e9057a03e414e802f17de349402a80011cd6013400f80d10015017622981cf0396017422f82d50fae3bbc03b88150672252a22fc1cf08a624f43838e0880bb073c2298923127a38240f48e450a5e1c1c0f581e9039e072c16a87cf02f23bbc02e862d0d81114e0e78e0903963aa4229890284bb3f8c0ee825c88a738246ca8ccd00e60f0421a814503d234940f982710ae20e42228cf7b0f1603c43f043cb879602b2224c803208a1f821e5c54b079611167bd8fbc842b2f7c2228ba7039e2a340e48b63171e0e7c1ca83a117da2f945ec8b4b17d6106428c823d176e07a45bb81f306f623ec5e68683067217ac5e980af0429111e53a8e5f013111165ef83a1073e2d2c11d8bec82d705ac76c4443954a029c5a542038406119a21cc5f709dd10ae37a8fb4884f10fc84081770cf11096175823e831f063c7144319890a0c6220fc23d1829086610c8a3e881b146412a427784ee12ca204c50d11ed048615d812081270d940494203829217720c2c0170309066e0cd8202846f3dec11b405f80be275a170cf4d128506be0d782e081670db4059400b884a002a201c36513c110066e687a682630d94393832b026218046b043f98ba615547b743cb81ea166a1aece4f1b0d0d361bb872707010cde4de87ce8403060c100400d81fa0032183c307002a0f2a183c9b7061225f2025c04b06ed0b5625e8f8084930f04056423788ca118c87d419986da066482541e7894e031a0c3c0f50a79057e7658019110a0c1c35d836281eb020448881cf02be3cf4783808d12923dec1438355120e420c254848905aa0bb48b9407586ca11dc3934029839e061c03a839500520bc43dd80490782152c129402980ea0e840ac8395073e00a407a847703ae08dc48c823b003e38fc718814301a6079c19c8e1e846f01d41cf83a1005203d449e847702ba056429a8395046e38fc7188bbb01a6007c0a1880d03ce0ce420f423780ea0e8407a847703ae08ec0ac40f580ea0e8407a8187073e0ddc3938248805301d41cf83a1030e03d419f8477046e0cf41ca81cb03d60cdc102802900910cde0ac8535083a1334233823b07c638fc6548e311c3e33ec1e281f3106908de3938236830f020403a839507420e7c07a809504920ce40238135030d09260ac8e29047636fa0c3c075074205747bd80a102b20e7c29a836b1c7a0cdc71d407580ea13b479883a50732129c0c3833f02ba0ce41e382491ef60bca19bcbb5069a3862179c36b1c65092607a8075030e0ddc82e89fc830f03d403a8e21012a1c9c37989fc80eb03d417983a512ae072c19b80491ef601d450e8d9f015a32840c38249133e217219bc2f3074a255c0e5802f030f38d471b8e331c7206d40c342f3866e00a402480b905e50cde179833f0672056419b80a11c6a38dc5d98e17069b1054312433785e603d453382f303ae353c19b8eef044e417476443378396082c2ad833685e7388407a847707e1099e1ae896b06c103d613380f506720dcc139804884cf03d41a1855b0a9a0d3c1a68463127e0cfc49c847f0712452c0e581cf13960fe4133836b1c7a2ed47088e1919461054210843d064e06b47d342679d7a0574179826707420ffe3b880ac87f311fc49f8e41176e386c7098ca5087a0c9c0d684250b22171420c8e43027b0e7c71a40f581ea0cf44878081009103d60e7813d06820cbc0e5832d13d20e9407a84771f061eec383413d839e04f41d0834102ba03d419583a102b214d423b836b047638fa09ec1cf12ae)) (q (ReplayFast.packedGroup 6 0xe6c0a68e851cf612040f4803a80e30e94276405d801607a40f683a107023a0465a8b1712f627dc68640478016074201dce851cfe3a0c42c8d0c8017073c02e81cb008e18243eb80cf0b5a248c23d83a101c2031c04a81ed001600ec161830712fa089439389c500e1002e02e80e10742011c06781cf0b5a11ec49181cb0c121f5c063809503da0d0403a88c32092002c1968331025e0d341b5810e80eb038402e83a1008e033c0e785ad08f6248c0e586090fae031c04a82a9072a28c403a83fd065211441b5861280eb073c0e580470c121f5c06785ad112211ec7d2897d00ea201c012834c812b072c44881cf005214ec3dd81ef0d8202041508fa500d208da023c477008e00a404a805d0742033c05d814900ba0e8429d802903960e5407080cf039e02f419e8535099a0514360814b083a350c69f8cd11a6e32bc1bd40bd81c207ba05dc04701c207da023c047020d01d60f6805d03960e8407080cf039e0ca4038807508de02ec3e380bd02862dfc5aa8b6b084e2ea205ec1411a7d02ee10b8d4319a22dfc2d18caf003e1352038c05d0742073c19480cf07ce02ec5cf80bd003e01c2083c09500ba072c1d080e1019e073c30483c101263e944be84350722152c2ad8f4d0ee21d344038a3500ea3cdc830841c808f01740f68341012a072c1d0839501c2033c0e780a112960f0402383a9086a1dc4194810707e20cb4261864f082626dc23f80cd028a0dfc320863b0b4219f40c3801f0006262c0a18cf2830f2ea45d5887f1749051664c8df31bea33bc2138d3a820f01741d080cf039e0f9c5cf80bd0005025602e81cb07420e540e780950102252c4f1853d143624441e080e9057a10d43f74095839e017404a81ed020e0d02097c463025e08ec69f8dff0283380464e842719e504be1d081bb0b5d043e65b8e891d0e109c687410780ba3bbc0e78095057a072c39486b5072a18241e080931f4a10d4267828f065a1c9c7c187150e25025617886090a96024a02ec1cf015a033c276810708ee0174040809512423ef202ec477020e073c05680cf09da03847d2804912fa03644be81cb025e043c6c48cc31d4e117c02e412f80ae02ac0f7410f821e08ec639410f899608ec80182831845041e0e580e11d02343465a8381084e3a0a070c1cf019e038427681cb03d207ac30481070e52062c0ae83411f4a3bbc1cd844d076e27a413141078c12073c06780e109da072c0f481eb020e0d041cd8a1d1ffe16a422682610a7a0044131410783d2033c0e780e10052052405640e1839607a423b81eb019e073c1d0834102ba14d4226806113d2038429e83fd099a0e1c40540e1839e033c0f581e90742057429a8547068211343048395039600a423b8fa51a72037c41683c081bf1b040a58068819f033c0708399073e037c17a81cf0c12041c7de8248820f0edc1dc83cb1f49037e06780e103960e641cf81cf07e612a4243860907720922067c0e103960e641d2839f0946129c0a089c7039e1cb423d8f310c121f5c067818b01060c1c0a240cf839e0de482d80cf01be043c1fe80ac81bf07b41bc81cf01be041c0978fa50426201c03a4141839e07ac0f4815d06f205041c181530159043e0878477039e084c1b58d8311160db42db410f83da07ac15240e1873e073c35a83a50732072c07082bd03f207b40878fa50bbe061a0fcc9070d4641da087c1cf0396038423b81ed03d20e7c17b810f2092411c0ba8267028b1c9c109410f839e0e7c23b845281c31ad41cf86b9105a0bc47b190830a96101c0a280ac81bf0de440082a2817f056c69540bb973e013405d40bd9bd616843418ded1bce238c05dcced03d2418a05cc4150715028e05e8355017a028c27683a1014602f402380bb017e22240638339017e02e482480bd1246037c16c80e101760a5c4ac830502f61faa06fc0bd020e080a051c2d301be028c05c80bf0e5207e2051c2d306e63dec08783c101463e0a087c0b9017e037c1698729047e038405e80bb1ef602840e5800b0476308c63a8bf5181601045a340df9ef63ef408782ef01be043c1698373007a3dec13c824901460c2442b82230b66183415f819b11990afe07080bb057d0c26087827905df038405d8365208a0afe15481ee821f0b4c1b983651ef622743c588971f7a210c12488470147267c02389cd1de2043c2c280a2852f038405d80b9017e3dac2bb895881c30a5c17780bf0172038476282bf067202ec3b080bd06f207a429a42ef808e02ec05f839b11110afe05f80f5057d0a5e14b82ef0552011c05d80bf109602f405c823f074d0bbe0f4802885a702f41aa4297817a0d5405d804707420c2405f80b906e60a5c05e81cb05de0b842d6820b090a07a416942ef8742075c05f80b906e60a5c1e089350ee20afe0f482ee852f1ddc15f42638ee20922083c2cd1ed6200205ec107017907567bd836a837731ec6068bf7084e31e209ac285038a0f92083c4a7039e02fc05c80bb008e129409a8949039607540f482630ee2041c53781bb066a3b12131c0b9017e0b2c0fcc23f03ad07564a480b9017e0b2c11f8fbb04c61dc40eb413584560b6c16c817f03dd037e7bd87a4817b073c1d281d7017202f40ea881b07661dc205ec2970176011c05f83a511120b4c1cc8339026a075c1cf80df039607a40fc8271017a1d4413e87fe85a7) (ReplayFast.packedGroup 6 0x73c0108377009200bc0e580f9021201dc196830d0862104c244848b053e0fd2084c939094600fa07cc0f9021243a401f41098102073c0108377009200bc0e58077065a0c34461843107820e1420940f98102073c0108049005625f40e58b7302120b2c07c821701e20ca401287d71d9104261b28081039e0084024802b0396222c27a8109086a1f5c1e0410981022dcc01e802521ba3fca083c3ed085503d619f800a81db0dac6c140e1805e033e0408048818f2c0402b8415018e2a04057833915fa2bd421e8ef90cf21a0476e859f11ae2be41cd81591e9e06dc46d40c7867e02ba002c00506ed02be05789e11602056423b839f0a6a2bf429d8b030a32112c40540b18a7e3c0a054cd911b2614646c5405781520194720808100522bfc71d805702ba30c409e8e430a6a146405886f081532edc19f80a880af00a47208aff0102015c5db801b0152354c0538e3b018e0ce470d40c78102015c5db843d132a023c2d08e2d0d060e743468e42815300a40548e43073e2782054c0c702b202a411d8dc6818f00a4057c3a113c102a60548bb71c4a020401481c908ee2bfc6a981eb194a02bc67b81f301da1bf42b88e128153389405481cf0742100a054ce25039e2bfc054815900ca020423b862f02ba1bb2058c0a71aa5024e0eb800a804302347bd905d0a7e11dc0e5804904be118401081ed03d60cec35c80b10a420e1412440219ef6417477781cb04be3e0423b897d018e25fc039870b0afe0e3c07c817103ae3dec82e8eef009200ac01081cb08c211dc1b2809306721ac426b8c231716359464881931b061a4400f81ad07aa1d440a187ff08fe1fcc1c983aa818f3dec82e8eef044e3dec82e80490056024c05640c58ef211da061c77904bd02c67bd905d1dde0234113405d80ba063a023c0c5018e0ccc1ca89a109561524239839507ee031c1998047134215242a980c50956133c1e08441073e104c21881c9129d011e09680c70666011c0d280c3024e0a9a023c0c706660e5406286170956416c023898102fa082a023c40b034604b41ca8459018e0ccc09880c50c2e12ac190839f07423e940ae815705520834023826b069a222c5b9841d208a053c44a80450cb21c5c05886f6818f0e5461740c5865630bc1fc839b02ad0306803834c817b1c141b688568147005421683128103020405140bb844e0922051c00500160312050c21b04da0aac148906c812306f412e408d91621fc44f7831520c901fe42180af04ed01f616686c102b101b63ae80f10f6101ae0788c2280c709ac06340098bf6018a002c06d074201b419f837301463dec1cf8005001205b42ef8f590a960a4c30b807c8013028c19f800500da0e7c1ca806b06720284004832906d2024420c80bd0176144c29a81e9011900261fe800501460dcc4cf806d067e3d644ee839f001202f419c806b00fe028406084151786317c00f89fb047639da060cead047631e203fc06d072a0ce419f80a31e7a0f2403f81d4817b01b41ca8339067e028c79e83c900fe00140358f7b014202441b580bb9bfe2e946ee80b915d502461948d3b16fe34dc69f801f011d023617384570d02167c34a8b6b17420dec5ce408b8f5207fc3c7400580da028c1cf800480db022c046833f0672028c7bd8993039201f479e807f07320f24036836b17b901b60518339067e02340e4807d0732022c7ac86d31e7a0f2403f828513260dcc7bd806d1d7e0054187836b1cb501b60518339067e01ac04681c900fa0e9405e801f0732022c7ac86d31e7a0f2451e807f050a264c07a837306ca3dec074806d07060bcc8b587d880db415c050884d03d20a2c3b081b900da28ac00c85971a26339401081b0811f10f43e589948117028c19f808d0176023c07a8005092e0e9479e8f5900fe022c0e480c1012214e2060c2a9106210e2045c0a306720cfc03580bd011a03d479e88a101763bac13583651ef6022c07884488117022c3cd87890f4e12c448e408ba08a1e14045878c817b31cc5a38c65184602e455040bb81ea0a22047c0a307320012046c0ad011a3dec04785df0e0d023e2fc808d811a12f41b9899f0ebe042c09a84ed074a1cb479885df06723dec446816508da102436082cd05e502361b984b7067e0ce40518f7b088a06a40b685791e7a3d64060854b0a9202340478265079a3c7c48383db074d01ae1b980a300d609ac05d80bd019e1dc44cf8986819f02f4035826b067e0dcc0518f7b035205b47838f590182152c04780cf0776267c13581c703a1033e19f80a31e7a3d640d480bd05ca261a05ec0bb00d609ac19f837301463dec1e0839509ce3d643b8816d0a960a4c30b81d08177028c05d806b04d613b41d2892b1e620cfc19c8f3d079a266c75089930ea102ee05d806b04d60e7c06340bb80d609ac05d839f0b5902ee035833f06720dcc05183a104d6177c0e88617073e248c05d814902c102ee13581d11e7a266c0f482cd10023c9422780bb02a6070c26f822881772f1c1cb8ecd02860472035c06b001e05aa035c33f0672028c050800515de37845d4801b015a0e840278e010652050c03585971dba18e41ca835f1be9026e00a810903210256022809a80eb00ec1d08e21074a3a1403a8239015901d61d28e2100ba002c1d280050a6a11dc02b897b0e810176477830a807701741d281c90742)))) (q (q (q (ReplayFast.packedGroup 6 0x10411380410c2e008423b808106720bd4156804d008202b47378b291cb6045c02780a701f617fc1e18f0b0b2d02060268081165e276c00d80a706720e7c73a85e11d5902060208065009a02045768339072a0e841cf8ddf011e0212040c1170a7e0ce41ca83a105ea0f1c07d80811ad202bc473408180ca029c2218081162101360208e05001611dc29f8d91166a3a9419c833f072a0e7c755811717d60f1c78180a701f501061ac8215008201340e78b34809b0104026804f039e07245678b2f156202ec59b851910fe0dd433c83c50ce22c84365839b157e2a940f485c700ad02ee1d28399154a020608a8b20809b002c23b8339162101060e48477067201341cf800f074a0e640408cb11ad2010473a40818102029c6c58c27015f04546be4081803626542cb8edd13523c02026c04d08ee0ce40e48081196202bc662404d88ee0bd419c8d91009a39e47558eb1014e07a402780570bfe051c28e859d0126194c29d83dd07420e6c4d4408188ee0ce400d80811cea362c11a8eac810311dc19c80af1ad2010605380410b7a020468440af88ee0bd419c853f003602bc1e3808f087627ec09d8c2c811f006c20c8caf1d36029c04740af872a0e6c04284191d4d021600d843b13f6029c27b408183d2015a026cbeb1b22348400581c9009a2cd466485ff014e07cc13a8598803f002c001caef00062b9405780b106520204571801f15ce0454575401f80ca007c578808515d9007e0408ae301620ca400f84190b8e031c5758a6b028613540f240b1874202b2057c33f14fd0206001833915c9000e00181e90101000e5778ab706ca02bc194867514fe2b0c07280410b9a0d0455681f115da281418b868115c2167c4b380390006131409d85a907b502be57580af15c602c4340859f01760cf453f40bb8286007c83a40b195de281457640af81020d9419081ed0681020604080b1015e0ca2040c08106ca0d0405d81eb156d02ee5778aeb018e02045718aed082a147c14685d506f62b541458ae701ce428a058c365010219d41a040af818e08f45784081818e2bac5778365067a020453f408783d2031a042caeb14fe0e741948143003e105421d816915c62adc19c81e9015e020607285bc805300a40638b991a6602e46de833912a1018e098836d0fbd0036006811b03ce09ac3ce82a90162034482287a4801b264c0408063008a0b2c0d2879d055202ec006827905c60462040c0b100c6062c3ce808100c60114042816d000a03c412e876d00760ca40e78a9c810b3fe43ce408180c60b2c05d84a11005018e3ce82a9094e0db404080632089020616580ff0f3a0aa402284a70aea020408c85b11e2a090c29681070a7e224a040c4a700c5003608d8575024e0034165816b017603c402281e704d6164c0428087104617b4040823f039a2a5a006c0bb01e21e7415482c510c6003414281e6801b21143b6800c824f07dc770889682370bd43c54107894e213a07fc0b10fc102ee25380bb0a7e170a05dc2cb0fc203fc3ce82a90176058c165879d0552041a05dc2cb0f3a0aa4096827901764112083c36d208a09ac13c81070ea903fe165879d05521f7c0938753008a03fc10788030bda1ed207fc753023603fc1df87f48163129c058426195a608f454b40bb86ca0b2c2ba812f06ce11e405d416f85fe02640d48211032222cc7bb40ed92f203b204fc09f0b5500ce0c1803281b3005406c406f835a01ba00bc01702dd05de0bb82dc806700cc19240b3808a02ca12fc005067e0ce40ab836284bb0a140484237846e200a124c1ab0936061a11bc36d025d08be1ad81d48027004c00b8228844f002c0e842258bce0a6a111ca3707c5085e19c85370009053e14c8b2e828b051424c814e8303063c0ea81ab079e061a060c7c9101606043e9408181020302109c08108c50846040821081bf020406f40ab810202aa068c08101a10836040834c817b020405e404b8102012a07dc08101f507e604082b283ef020411741d781023d2a0eac081042d071e04085e8804b020401241a38102068a0ddc0810db506e6040897c8363020476441ab81021072034c08100d106a60408ff2834b02042574193810245f20c8c0811f59063e0408b7283170204445418781023cda0b6c0810e4d05ae04081aa82c3020436c415381021c420a7c0810dfd053604086f68293020437d414581021caa0a0c0810e2d04f6040871e826b02043a1413181021b92097c0810dd904b604086c8824f0204375411d81021cfa087c0810e090426040874081f3020437e40ed81021c7205dc0810dcd024e04086f080ef020439e404981021c8a017c0810e3500ae2bd8690801702040e7802b074a024c1cc839f00160ce403b8021009200bc4be8eef03960d3402584710a9a15543968939078e1dc42528d831d660daa015c0bb01020124017802b01da03e42ad829281f302040e7800b00420124017897d009503b604081cf0042002c024802f12fa16b402540bb801601dc04081cf00420124017897d09da03b40058081039e01dc0108049005e00ac4be8eef069a012c2ad90bd017503b61a6804b0a9a24e448d8eb30c0203b203bc00b0102073c01081cb056602040e780211dde072c07c810905aa1cb408782b506ee0cb403b410f804a02b2084c081007e01244be81cf004200bc02540f98102) (ReplayFast.packedGroup 6 0xb40f58535094a44cc19f8073067a017c1cf810502da32d47408e83084e3432039c1cb067a129402f839f085e0eba002c0070009017e27f87aa80bb001c3d6818d11a5013e003804f035500b600381eb03da19d407a802d004201741cf833f072a020c19e838101ba017c1098261063a362a02fccd31a92355c6a68d5108320dea02ec007005a0cfc1c0805d0106084a02ec02d1b05014e00380d0809b001c106402d800e03d40f581ed0cea01341cc839f00a63ba40b68005005a128c763869b0e5e070442483ae805b00b448380ef071a07240de85ef0ee21c246df405381ea01341cf839903da014c416803f09523d8c24380c9067a0cfc2a083ae80a7001c33a8052809b01340f68675067e020c003805f00ba01ec039880a80f7001c3d64073800e03c40ac80550472233c084877d20b10176003805d01a20d6c11b405f800e20b40d5822f031d014e0d5818f06b6020c0ea404f85620842026c1ed03d619d4026838d0392080a026c00703d603640f6802d01ea0cfc03d8083003215c4071894701be1b040e086a48083207c12084ed0f5d00f60058a96800328fc10c841f000100c6003833d067e0e6405f820c805b20840e48718804f05ac11f402180420e846c34021804e003c6ca800b15a230a40e48c951b0e008c00e83951afe0bf4069823d1aaa07b40f48b9100421d3c670402b863a0e02013cd871a860e7c065402180a62e4419c8d6b1b1a00f40e8800f1b2a008431c8d87072a0e846bf86671851008600d859711b6050c6c383a118510056702831b1ba9001e23b833f002a008423b8339002a009c0208007022e000c05687f906360e7c1d08030800f00540038f930bda3e6c1ff8041000e3e6c7af85ed002a009c23b8339044e07040df896f00560e7c1d0802d00060c6c018cdd5010a2e6a016c015000e3e6c2f68f94805727643fc81a704f61ffa013c0c308ed0056015800708ee15c419c80271ebe3e6c82e853f0082072453a8ed1200e052c0f48447072a0e841cf817d002a4594236807d0d82106c0db80c7006210540168d49170213f421d40319c7a38745dc81151c5d00b60168b5700622eb45dd8f1b176100b605380b901f63862015c0070bda3e6c82e81c90d5629d4768846103be104c14482210401009e0038465005a033a003c027009e001c5c88d6b1b0e36341ca8d7f074204546144007809e017c013800b0082001c211802b03922d4a015c04100560724039402b8082108c20a8477086607245558c8d06e20bd4015801b13f610ec649804502761002003c0810016009c02f804f000e013417f80890036074c02084150a7e11dc0f7837105ea3bdc0b48679027619c479c828b059a15fc175829b0d220e2409c4089887e010420a847706ca237c56382fb1df206bc33c867b08fe07243388edd0b0e1a445558f2d13aa0d1421b856703f613ec24c84ad06dd01360e98041082a417429f808905f20132044c1d30082105482e853f1ab20bec026c1af08fe07242308520800f02040208415009e009c0058007055a013418d801b1ab20e841ca808d0245013656383a1072a3c740468ac8800f02040208415009e017c013800b08ee0d9417f808f158e2ad40e48aab03d23be40638acd0cf2147c2de81470b9624c4044843b009a001a047c0810082105402780270036023c66d8d6503d2201421d408f8102010420a804f004e0e541d0839f011e358c6108d7b028610ea047c08d19aa30746b681e9047a3522046c43d1df210ec33c84fd1dba07a446b8cdc8103013c013800b008229f45c2831b17162e0c0628b53072a0e7c0d68b890d3e2e4a039c4230745017e00581d1004e11dc02f87790559017e00581d108ee1de4027800b004e14fc02087f9011a0e7c1ca81171e0627641e387ff0996306a027c33908ed00d60f48a0a80632d845eb8be917ce23b45e540278016417429f8477004e07441b8833905ea02340398031015a045c3b8858103262264085820f1dc611b43b540318c2e0ce41cf839507420f04149832302f605cc0c180351a4e00c420781e900be080a013c26b08ee0d9401382ff06e20bd401580730dea02040d18475063e159c02783fb0cb2189c04780af008a050424c814c815f1e0c24c875c811f1bd423a856708ee0d9417f826b06e2020418f80730346023a027c1d7008a013a047c3fb208a196415b8627038e01140a2404f834603b403b83e102922bcc836402b8056128c02740818c32197c30d861108ee0d9403986f5034611d42b383fb0102208c836883a8103186c30886150c4e1264440819f07c1013e29f857b0449009e00584770082072419c8081011e009c1cf8395074202bc264802b08fe02ec1e8804f154e045459840bb882a02ec77c8455162a146458740bb882a19fc33d86850b0e10dc139894d029d02be82e807305260d1c1e04027808206d44c38b0d155e2c1420a82fb087a3be40d680270cf2172c2e48cbd08fe091c01580730511023e19c831b011e261c05c8e46811f0c6c19c839f072a0e8404283d1009e399408a8c60810b029c05c8e4918ba393434a8fb710fd020600580410e1a2f1c5e1839f072a1054040831b17922ef45df8b590a32120417d843d035a2502040ca8315222a1c53c8a85084223b2027ce4b1625013622e84990a4a07f2020c54508ee010419f82148083)) (q (ReplayFast.packedGroup 6 0x21404b8036807700ec07b8105110a069c40340bf9d0a0c7459640538272014a059cf09074d02263868987064e0ef2042c04b034a063203fc365043e29da036c14b0111019e06880cf0196019c07f400d801a03e404280c300da144c069807f016612f4142810a8167030c036807f105a030c036856b001a05343ae8fdb101d01b6061800d016620a43ce806c816720b405980c2810b0af405f400d85be03240628085001a0314042806d0185031606180f50ada031406440d3810a032405f811d017e03e407a80c587d6412a05fc0f5017e034c41d80bf01a60644062883902ce0b2440882cb0302086c3da81d3093a0abc773811e8323205c41d40d3817e02cc40b8084816702cc03680d2817f031406480c300fe0a1c39480bf06da3d72069c07f108101b6036858102ce09c2036c1910192034c2b780b30eba0b2c03690588323064416f81090eca15cc0648581033106461658191038208b43a241c18ae6429c13f8665059618448a980be83230db406440b380fe02cc04240b781e209f40df40b381ea0b2c0b382710ade032489b80be80ff0324069807f01ea09f4059407f8382064439480f50502126c03f80b68323144c07c836d03221dd20e0c0bf01a610a407a41bf815a0e8419441b783e226020dacd7900de308a0d8c005020a0d048528181057a0b0c05a8131022a05041eb8e8a835f040c3a88258835b056c134413981e204e20d5c117026204540128851028102f6029826f017906a60988119022a054c01290f30235069e7b48036834b012c4034191810a0adc07c40918f9a3ff2040c00b010209f403d86b5032204da040c0810d6a02420cfcdd70636381a0c9c3a505963d3429a82c903921012046c365073e02320c8c26b0ee206f40e8408b8116011418f86150c32190c32f88b9023a42720c7c0af06da03420b2c15502c906360828074812b0254748418b830a062a085c1850216062e0bf8180830f076c0c0c03103dd04d640081330599024608480910ee1030608380ac816b0b1415e816e812b31ac11d8dea811b272412a851906050196165818300ca04d40c0826b0f420b2c06040658596060c0c380810d5e04740468095016a03ac03281ff055205720c3c2cb03062344357889b04f206020c1c0cb06da02220c0c2cb030201dc29386af0091060616580890d5e04740cc40c184f20122043c021049a03040c08083806229f41d081c9073e2b340418a9715a6050c02a823d010d0606126817d873e007a060c24d07020c74054c39f008302a40204007800e03020bdc00704bd05be003824882db001c0b74163800e06020b0c007042d0026003800882a7001c10840df800e037a0a7c0070539052e003870e817b001c05e404b800e012a0a4c0070edd051e00383d8828b001c0fc4141800e075209ec00706d5009600380248273001c11b4137800e06c2098c007035504be00387bc80d3001c034412d800e2962093c0070e0d047600384f48237001c0d44119800e064208bc007031d0456003818a821f001c7e64109800e061a083c0071f050416003816c8207001c0b040ff800e054a07dc00710ed03e6003882481eb001c3b140ef800e200a076c00702790396003812e81c7001c3aa40d9800e224a069c00710790346003811c819f001c08740cb800e0422064c00701f10316003881c8187001c41b40bf800e1eda05dc0070f9102de0038812815f001c46640a7800e1fda04fc0071015023e0038808811b001c44f4089800e233a042c007107d020600388d280df001c010806f171a2e14040839f1726199c31d861f21560d0c1064081971601be040801d004201bc08a8089073e0212044c1431ada106428c823d09aa35240f48cd480df020406982fd0042359c6c1839f1b1e12046c5801f00de07246494085822a3592040c00b159a29f408a8ac680c7294c705405580163c740328041082e008426a8ab517fe018c18e838100aa3622031c01b0042018c0f4808119ba324c12b88fb084619e47768103072a02da040c01b02860d2426a838119b60ce466a8395022a3362031c0eb004213f41a4806b0702354419c8d49120a04541ca8d4c808300c40108caf1b262e3c567801b0082309c6c5814309aa337c0f4823d00ad01061d08d84803f020402083810016007c18e8ad2803f002c0208381010204dc0058041070202041d0831d003e08ec54b40418102021402083a1067e0e540318b9304762cfa031c3a101120ce4010808d00ab0e840318054811b146411d8c1d184210f424088d70d123aea044cd8f04763092020c4ed0482002c19f8b8b1b1200840398d8310320e6c020881f18460b2c0a18756810b34fc05683a1067e0ce41ca832916fe34dc08a8d3a81072b4c28c8acc810335046c283a1144d01ce6c185191af212040058acb063a0e0419c80731aca3aec21e837c80e710640568d831af20ce40e484811aca0d5c648406b80420aa401584190a3608f459f8c270016098427e8f1d063a0e0403584570d020ce42cf8a3280d710f419c8c1c8057364c02a800b15a600c45c98d890056018e19c83951b1e35b408a8d8080bf3ba40264031800e01cc0f6802d0f3a0b2c0f586750a6a129489980f5067a0cfc018839f009a094c1cc805f0702398404f8d6109860744140821d0c160344035800722da018a039c00703da) (ReplayFast.packedGroup 6 0x309428c8054802701bc00e8b891ac6323c66c82fb00460622006c2c50586058a001c031001600040e8817d072a000c1a080130302080c29a844d002a00340bc905b007e06c434781a106c1005601880030682004c0c0815d001607440db80c9002a0ca40299062802b00040834013800605f400581d1000207a401282bd00260b0c16282bd002900960f4803100060d0400581d100020f04012809d020e08c2012c1c511060cb419789f4802703240b387710461000e1ca817d0016074401880010672000c0c082030a6a088c009800d03c605e401f81b10d1e0fa2009c3390006080c111817d001600c40ae8535035e0d940128013065208f4014400382fa000c15e82c5058600540d28004802b00040b1400383d20ce41ca817d001607440018059035a0012001c365001600c40008223002a1ca416481af004a004c194800301e20114049849b037500961b2800106d2020413e806c802b07a400080150596001407f816f026e0da200ac1e90002001407f8109028202dc08a40138002020424d806c801f046c12880f880130d440134001802600041d280eb002a0a1c142826b143e12e4004803b055a00c44c9800f075e00940b0403b83720212004c01300020e9400a84b9143e03ac143828504d61324070839b132600c40e48009001e009408d809901360652012c115023204c408580fd023a3f6c32d80ed056e100a007c1e905d2096c01d880080130e6c0438033004e002406e806500f500260f482e90011000600a8013050e0a140058001075e0ab401881c913260ce400784db07320ed401281e9063205740a68141022a0d6c09840259cb61c341d78365055a053c08c81170b06016c7c880890c3a1a52007c3af0a46287c25c83a71e1205ec09a8c328003002c00a8013050e0a1401881c9132600041cc800f005a00940ae80df0206031c02b88bd06722ecc70b88bb082a27ea016c087067206d2000c0150026264c0e4803100160a1c142826b000200b40ae80df020600d60638057067200be71b8bb30172385a016c015002609ac142828700620724000899303d200b40b38131023204540f481c9006209ac0d1810b023a3f6c8428f9110a2061c1ae8051082a03cc161816901da02840a9402d80260a1400a80b28003264c010802b074e3c246978b7d000214640f480550276050c01a803d00921d42012c4a7092e09ac15481e902ce045408c813101fa009401682c302a613e410d824f10a500b60988115055204940a0803501e209142f985f10b8216d43068121022641b4022802e804b138475f84910572028a00ac013050e0a1483883a109ba1394018800b03920efc00a82e1003200940ae81ab028a040a012c1a3039209ac0f481870586055c07b8119022e04c40d481530d9e116c0fa80a10602036200cc39500620e84010808711ce020c19c806f024500560098287050a41c401883bf074209ac04c801502da119c0d582c302b9005617f8013050e0a14838803100160efc1ca83a100420134054808700d6020c1a1834b069e0c7400a879d02ba037427e808b01250056142828720e2008465783a1005613240f480431a5e2df4241851910b224c466a4013802602c400980ad00260ca4113800b000600c41cf892903ce37442d680150462067c28c809702f6027a009c013208e20b40ba801903d2033c874839f0e590066009882d03d2002c15e822700321a3c08f80bd004a0ad41d7833902a90096823817302e20e841cf839521d22714074804a803316e41cf86a28027004c0d381268027004c3ce802d044e006403e807700e2057200cc00b044e0094347801880fb004c3ce8181044e12f40e180d700fe062c00586c100fa031c02b8111063604546a3407f9fc20cdc49481790dc5004e0f480130296049a009c1e90016089c00982c3059601dc276839900fe04fc01282ac80ff13b40e286e302ca3f8419c83ae80ef002c1d0817d073e24a409885ad011a05ec4d8840d0129004e0f681e90016089c0f382cd0026009404e801982fa0ab2009c4bd038a070c0c28133003225d47b48013000a0cd41a040498306011403b85270091019e4bd806680db023c05780fa80bb0af40d9800700fe019a003c00700da214402e40a7813e029c072819d01dd06ce0a480f1000d061e16681ab0331040e06f8159125e040c07880e4826b002c4008af7026900360c3800c835707c40d541a983e206a20d8c1f1036102d60f880b480bf017c006404f83e2013a009c1f1002505be0f8816e834f0974006416383e2058a0b0c1610019054e0f88152829f053c00641a59fbe00320cac195001906660ec800c828b051400641918366003200bc1f1002d063e0f88228828307c40a0402583e200920c6c493001905de1c6800c826f07c409b41678ae20032098c1f102610406080800c82a307c40bb406983e201a20a6c4690019052e301800c82731044006411f83e241e204cc0990019046e803800c823307c408d403f83e200fa08bc1f1023104560f88116821707c408a410983e2042207fcee9001903e6105800c81ef081400640f5840e0032069c1df001903460ee800c819f082400640c9837a0032014c0570052372201dc151074a12e4004803a818b0b3482d813c8187063c24d8182815f3d7405740978f8e050c18d8b9a80130ce407b80050012))) (q (q (ReplayFast.packedGroup 5 0xb2400e402780060e640068031001600b2012c001000e078400880a701c5004e09782ce801b0e7c001c0310016000c006815d0a6a004c00bc9e112f6039415d80ca8027003429a803102ba005c0e480130006002c19c83a70046037c1408f0910f5008e063802f00ad006e0e48199032204e404c86a90021005e00681810006080c1d386a902f23c22009c00d00062412006c0030062002c0008013002e00341648281057a019a006c1e900060034009800b002e0ebc0b381c90062006c00ec2cb028201446cc81431f21006e00583af02ce00040b78019817e3a9a00bc013039209ac00681e9000600c4005814f002e0a0415e801c802f0d940f482a904d6002c085904500b603b2009c00d03d2000c005800103a2004c1d780391fc2185c04e8167098e397c01f89b68027002c0e88003001a07a4018800106720e9c009801587de0302009c0011e12063435480e7038600fc204818e801b000c00f81c90062008401581e918462e2c40c8d8302860152001c0310016000400181c90026021c0068181072a0d040ae853502060a041e080150332046c3f781050fa900562268001007e06dc82d90a50986043400b89b6801b002c0018031001a0a0415e82c7059209ac00d400d8016000c0098087000200340f482a90016000c0098087039200c41a080150596246c07a814100020424087810b04d6045400c80f10be24164306819b01d90056043826b00020b340ab8047051203dc01f810902de04c408a82550ad20bfc1d6811707621b5c0a382d7049614441a94013800607241358031001600041b280130302005414083c1000a14d40ae84c3021a046c00381e3002e05fa003c0070291005601880030392004c00a800102ba14d40b18144802b01ac0ac8395067201bc6a64013800600040098015057a00360068198802b000c135803100160054140801d858e0b2400dc00100ba052200ac01305520d9400181c900020e5419c800502360424085810f002a0b2c0a081970cba17c400cc26b00020a2408a83c105a21b5a00ac2a904d6411408482cd026230bc0969116802707a4009828b057a0b141618395067200140628e92802707a400181c900160ce400982c905020bb416382eb0002001402f83c102a2130c0868d2f12de04f2009c005068600840f48339052a002c0018083195e00ac0e4803100320d4400982cd0a26115c33c86810b963b742cf801516fa34bc00d85f5068a050c60e4015800a0d44005802101060ce4054839503d207240188001051205ac12382db130a11fc5a98bf1190a323464783df1925004e0058083072a000409d81290782057c0668013167e) (ReplayFast.packedGroup 4 0x411383af0a4609ac1b2816f016a0a041638006802f000c005800d07420ab2006c003074200340f48167073604fa006c00f00060e84000800b001a004e03a80c30031003600180010742003c006800b006207a40b3839b044e0ce40198013084a05bc0084013825200da008cbe31d522cb475380b91ce5003e1d28002801b000c1d08021001600c41cd8005808236240398b8a8007002c0188003001a009c009815d001e0ebc19c8011094a44cc0b0800500460d8c315817501a90046006800b001e0ebc19c8003073200047b188f50062004c72d815d0279003e018801302ba009c0018399001a005c2528011068200cc031800e802306042268061002202640db82c10045003e00182270062004c0ae80270732003400083650066003c01182810706023c07180ef108602ea011c3830281007601a89e0802f0034009803102ba002c00b8003001a0e6400981810002420c00a822704d600c40ae802700160d9419c80330046003c03482810706009200ac13f1fc20344008401380060e64006800b000208ac00e83af0672004c25280051272056c1b140138002000c11581e9004e00540e48177007e004a00ac003000207a40068031003a002c1d783390456005200ec001000608ac0f4802707320034018800b02ce029401f813f0026)) (q (ReplayFast.packedGroup 3 0xc0558009010d001600183a5000e0604018800b00060e8400681c90736001400e800f075e024419c801101b6287448b817f00f2013c0c8400f801600c400183a1000e0e6c002801d00260ce4007801080270e840008012802300441198b951b6236bc56c80b91b49003e00183a1006200341cd800500160ce40078010800b002c0028020801f001c00183a10002006c0b7812b1b39003600381810062002c00183a101d6089c00f839b003a003c0068522801f0e8409f80d30029003611c81be800f000c1d0800d000e005c0058e5b074a148c0e48001015a261c28c8080800f003c00b800303d20404005800d0742) (ReplayFast.packedGroup 2 0x60e940028535000a000c0008193000600141d080090736001c16482a90596000400583af06ca0ce40b08e5b135a04240a0810b07a61dd405b87868013001400180010326001416280030742089c7f086e303d20272003c0030742001c05582ac800f001402682c90596))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26292 : (runProg 6 (evenMask 217) (s26292,get4 s26292 0) p26292).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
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
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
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
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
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
  intro h26 h36 h44 h56 h76 h82 h86 h88 h90 h98 h100 h102 h110 h112 h116 h118
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u82 (R u65 Z71 65) 82) 98)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u34 := (R u98 Z1712 98)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u113 (R u98 (R u82 Z2577 82) 98) 113)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u84 := (R (R (R u82 (R (R Z914 u66 66) u81 81) 82) u90 90) u114 114)
  have u20 := (R u84 Z970 84)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u106 := (R (R (R u98 (R (R Z1762 u66 66) u97 97) 98) u100 100) u114 114)
  have u42 := (R u106 Z2136 106)
  have good : Claims4 f s26292 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5186,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1167,(R Z6584 u44 44),Z1167,Z1167⟩,⟨(R u49 Z2511 49),Z7069,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3591,(R (R Z7683 u110 110) u118 118),Z3591,Z3591⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),(R Z5728 u112 112),(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨(R u84 Z1425 84),Z6720,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u49 Z2920 49),(R Z7171 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3816,(R (R Z7824 u44 44) u116 116),Z3816,Z3816⟩⟩,⟨⟨(R u15 Z524 15),Z6031,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u36 Z1770 36),(R Z6837 u118 118),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u127 Z3152 127),(R Z7457 u110 110),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4827⟩,⟨⟨(R u79 Z750 79),(R Z6278 u110 110),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2108 u42 42),(R Z6948 u88 88),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z3316 u112 112),(R Z7556 u88 88),(R Z3316 u112 112),(R Z3316 u112 112)⟩,(R Z5001 u76 76)⟩⟩,⟨⟨⟨Z88,Z5456,Z88,Z88⟩,⟨Z1277,(R Z6623 u118 118),Z1277,Z1277⟩,⟨(R u49 Z2597 49),(R Z7089 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3666,(R Z7713 u44 44),Z3666,Z3666⟩⟩,⟨⟨Z353,Z5752,Z353,Z353⟩,⟨Z1495,(R Z6743 u44 44),Z1495,Z1495⟩,⟨Z2992,(R Z7348 u44 44),Z2992,Z2992⟩,⟨Z3874,(R (R (R Z7844 u44 44) u110 110) u118 118),Z3874,Z3874⟩⟩,⟨⟨(R u15 Z622 15),Z6075,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1871,(R Z6871 u116 116),Z1871,Z1871⟩,⟨Z3198,(R (R Z7486 u116 116) u118 118),Z3198,Z3198⟩,Z4857⟩,⟨⟨(R u15 Z767 15),(R Z6344 u118 118),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u106 (R u98 Z2177 98) 106),Z6976,(R u106 (R u98 Z2177 98) 106),(R u106 (R u98 Z2177 98) 106)⟩,⟨Z3380,(R Z7586 u118 118),Z3380,Z3380⟩,(R Z5049 u76 76)⟩⟩,⟨⟨⟨(R u36 Z150 36),Z5508,(R u36 Z150 36),(R u36 Z150 36)⟩,⟨(R u26 (R Z1310 u18 18) 26),(R Z6663 u116 116),(R u26 (R Z1310 u18 18) 26),(R u26 (R Z1310 u18 18) 26)⟩,⟨(R u49 Z2717 49),(R Z7113 u44 44),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3706,(R (R Z7730 u116 116) u118 118),Z3706,Z3706⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z5863 u56 56) u112 112),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1530,(R Z6791 u118 118),Z1530,Z1530⟩,⟨(R u127 Z3057 127),(R (R Z7390 u44 44) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4175 u112 112)⟩,⟨⟨Z688,Z6108,Z688,Z688⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),Z6889,(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,⟨(R u63 Z3239 63),(R (R Z7509 u88 88) u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩,(R Z4902 u56 56)⟩,⟨⟨(R u84 Z950 84),(R Z6399 u88 88),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R Z7004 u44 44),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨Z3456,Z7637,Z3456,Z3456⟩,Z5119⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5652,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1388,(R (R Z6691 u110 110) u116 116),Z1388,Z1388⟩,⟨(R u127 Z2837 127),(R Z7143 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3762,(R Z7790 u44 44),Z3762,Z3762⟩⟩,⟨⟨(R u65 Z447 65),(R Z5974 u88 88),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1617,Z6820,Z1617,Z1617⟩,⟨Z3110,(R (R Z7409 u88 88) u118 118),Z3110,Z3110⟩,Z4755⟩,⟨⟨(R u15 Z727 15),(R Z6164 u118 118),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2028,(R Z6928 u110 110),Z2028,Z2028⟩,⟨(R u127 Z3260 127),(R Z7538 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩,(R (R Z4962 u76 76) u112 112)⟩,⟨⟨(R u86 Z1057 86),(R Z6479 u110 110),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2401,(R (R Z7029 u44 44) u118 118),Z2401,Z2401⟩,⟨Z3542,(R Z7665 u118 118),Z3542,Z3542⟩,(R Z5145 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z5190 u56 56),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1179 u88 88),(R Z6594 u118 118),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u49 Z2518 49),Z7076,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3614,(R Z7687 u118 118),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z309 15),(R Z5739 u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z6726 u44 44),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u113 Z2943 113),(R Z7309 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3842,(R (R Z7828 u110 110) u118 118),Z3842,Z3842⟩⟩,⟨⟨(R u79 Z551 79),Z6042,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1810,(R Z6854 u118 118),Z1810,Z1810⟩,⟨(R u127 Z3163 127),(R Z7465 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4837⟩,⟨⟨(R u79 Z754 79),(R Z6288 u118 118),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u106 Z2115 106),(R Z6953 u88 88),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3321,(R (R Z7560 u44 44) u88 88),Z3321,Z3321⟩,(R (R Z5008 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5463,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z6636 u44 44),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u113 Z2633 113),(R (R Z7093 u88 88) u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3682,Z7717,Z3682,Z3682⟩⟩,⟨⟨Z366,(R (R Z5832 u56 56) u112 112),Z366,Z366⟩,⟨Z1500,Z6747,Z1500,Z1500⟩,⟨(R (R Z3013 u90 90) u114 114),Z7352,(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩,⟨Z3881,(R (R Z7848 u44 44) u118 118),Z3881,Z3881⟩⟩,⟨⟨(R u79 Z646 79),(R Z6083 u44 44),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1896 u38 38),(R (R Z6875 u44 44) u116 116),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z3210,(R Z7490 u88 88),Z3210,Z3210⟩,Z4881⟩,⟨⟨(R u79 Z792 79),(R Z6360 u88 88),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2189,(R Z6980 u118 118),Z2189,Z2189⟩,⟨Z3412,Z7617,Z3412,Z3412⟩,(R (R Z5053 u76 76) u112 112)⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u76 76) u100 100),Z5606,(R (R (R Z189 u66 66) u76 76) u100 100),(R (R (R Z189 u66 66) u76 76) u100 100)⟩,⟨Z1343,(R (R Z6674 u44 44) u110 110),Z1343,Z1343⟩,⟨(R u113 Z2743 113),Z7117,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3722,(R Z7772 u110 110),Z3722,Z3722⟩⟩,⟨⟨(R Z404 u88 88),(R Z5867 u56 56),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u86 Z1541 86),(R Z6800 u88 88),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z3071,(R (R Z7395 u116 116) u118 118),Z3071,Z3071⟩,(R Z4733 u76 76)⟩,⟨⟨Z692,Z6128,Z692,Z692⟩,⟨Z2002,(R Z6897 u110 110),Z2002,Z2002⟩,⟨(R u127 Z3248 127),(R Z7514 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R Z4909 u76 76)⟩,⟨⟨(R u84 (R u82 Z998 82) 84),(R Z6432 u44 44),(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨(R Z2343 u110 110),Z7008,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3465,(R Z7641 u118 118),Z3465,Z3465⟩,(R Z5124 u56 56)⟩⟩,⟨⟨⟨Z258,(R Z5684 u56 56),Z258,Z258⟩,⟨Z1393,(R Z6699 u110 110),Z1393,Z1393⟩,⟨(R u127 Z2847 127),(R Z7153 u44 44),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3769,(R Z7795 u116 116),Z3769,Z3769⟩⟩,⟨⟨Z455,Z5998,Z455,Z455⟩,⟨Z1631,(R Z6824 u44 44),Z1631,Z1631⟩,⟨(R Z3119 u116 116),Z7423,(R Z3119 u116 116),(R Z3119 u116 116)⟩,Z4763⟩,⟨⟨(R u15 Z734 15),Z6236,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u36 Z2037 36),(R Z6932 u88 88),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u63 Z3265 63),(R (R Z7543 u88 88) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩,(R Z4979 u76 76)⟩,⟨⟨(R u86 (R u82 Z1107 82) 86),(R Z6488 u118 118),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7033 u110 110),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3550,(R Z7670 u116 116),Z3550,Z3550⟩,Z5167⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5439 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1203 u20 20) u22 22),Z6607,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u113 Z2534 113),(R Z7080 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3619,(R Z7701 u110 110),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z334 79),(R Z5743 u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1469,Z6730,Z1469,Z1469⟩,⟨(R u113 Z2956 113),(R (R Z7315 u44 44) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3859,(R Z7832 u118 118),Z3859,Z3859⟩⟩,⟨⟨Z579,Z6052,Z579,Z579⟩,⟨(R (R Z1814 u97 97) u100 100),(R Z6860 u116 116),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨Z3175,(R Z7472 u118 118),Z3175,Z3175⟩,(R Z4846 u56 56)⟩,⟨⟨(R u15 Z759 15),Z6302,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2125,(R (R Z6957 u88 88) u118 118),Z2125,Z2125⟩,⟨Z3326,(R (R (R Z7564 u88 88) u116 116) u118 118),Z3326,Z3326⟩,(R Z5031 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5496 u56 56),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 Z1294 26),(R Z6644 u116 116),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R Z2645 u116 116),Z7100,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3688,Z7722,Z3688,Z3688⟩⟩,⟨⟨Z375,(R Z5836 u56 56),Z375,Z375⟩,⟨(R u26 Z1507 26),(R Z6776 u116 116),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u63 Z3024 63),(R Z7374 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3886,(R (R Z7852 u116 116) u118 118),Z3886,Z3886⟩⟩,⟨⟨(R u79 Z657 79),(R Z6090 u116 116),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u102 Z1905 102),(R (R Z6879 u110 110) u118 118),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z3226 u110 110),(R Z7500 u88 88),(R Z3226 u110 110),(R Z3226 u110 110)⟩,Z4893⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z6382 u44 44) u88 88),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2223,Z6986,Z2223,Z2223⟩,⟨Z3433,(R (R Z7625 u44 44) u118 118),Z3433,Z3433⟩,Z5091⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z5639 u112 112),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1364,(R (R Z6679 u44 44) u116 116),Z1364,Z1364⟩,⟨(R (R Z2775 u22 22) u56 56),Z7122,(R (R Z2775 u22 22) u56 56),(R (R Z2775 u22 22) u56 56)⟩,⟨Z3745,(R Z7778 u110 110),Z3745,Z3745⟩⟩,⟨⟨(R u1 Z414 1),(R Z5871 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6804 u88 88) u118 118),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z3094 u44 44),(R Z7399 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R Z4740 u76 76)⟩,⟨⟨Z703,Z6148,Z703,Z703⟩,⟨Z2010,Z6917,Z2010,Z2010⟩,⟨(R u127 Z3252 127),(R (R Z7518 u88 88) u110 110),(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R Z4916 u76 76)⟩,⟨⟨(R (R (R u84 Z1021 84) u88 88) u116 116),Z6447,(R (R (R u84 Z1021 84) u88 88) u116 116),(R (R (R u84 Z1021 84) u88 88) u116 116)⟩,⟨Z2351,(R Z7017 u44 44),Z2351,Z2351⟩,⟨Z3505,(R Z7656 u110 110),Z3505,Z3505⟩,(R Z5134 u112 112)⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z5702 u56 56) u112 112),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u26 Z1398 26),(R Z6708 u116 116),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2855,(R (R Z7163 u44 44) u110 110),Z2855,Z2855⟩,⟨Z3794,(R (R Z7810 u44 44) u118 118),Z3794,Z3794⟩⟩,⟨⟨(R u26 Z471 26),(R Z6012 u44 44),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R Z1654 u88 88),Z6828,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z3123 u116 116),(R Z7429 u44 44),(R Z3123 u116 116),(R Z3123 u116 116)⟩,Z4767⟩,⟨⟨(R u79 Z742 79),Z6246,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z2059 102),Z6940,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u63 Z3271 63),(R (R Z7548 u88 88) u110 110),(R u63 Z3271 63),(R u63 Z3271 63)⟩,(R Z4989 u76 76)⟩,⟨⟨Z1129,(R Z6516 u44 44),Z1129,Z1129⟩,⟨Z2468,(R Z7054 u88 88),Z2468,Z2468⟩,⟨Z3566,(R Z7674 u110 110),Z3566,Z3566⟩,Z5171⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z5449,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z1235,(R Z6615 u110 110),Z1235,Z1235⟩,⟨(R u49 Z2546 49),(R Z7084 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3656,(R Z7708 u110 110),Z3656,Z3656⟩⟩,⟨⟨(R u79 Z343 79),(R Z5748 u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1480,Z6736,Z1480,Z1480⟩,⟨(R u26 Z2969 26),Z7337,(R u26 Z2969 26),(R u26 Z2969 26)⟩,⟨Z3864,(R (R Z7840 u116 116) u118 118),Z3864,Z3864⟩⟩,⟨⟨(R Z589 u44 44),Z6066,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u36 Z1825 36),(R Z6865 u110 110),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z3194,(R (R Z7480 u44 44) u116 116),Z3194,Z3194⟩,Z4853⟩,⟨⟨(R u15 Z763 15),(R Z6330 u44 44),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u106 (R u98 Z2170 98) 106),Z6971,(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,⟨Z3373,(R Z7573 u44 44),Z3373,Z3373⟩,(R Z5035 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5504 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1301 26),Z6651,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2700,Z7109,Z2700,Z2700⟩,⟨Z3697,(R Z7726 u44 44),Z3697,Z3697⟩⟩,⟨⟨Z386,(R Z5859 u112 112),Z386,Z386⟩,⟨Z1516,Z6785,Z1516,Z1516⟩,⟨(R u127 Z3049 127),(R Z7381 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4117 u76 76)⟩,⟨⟨Z669,(R Z6096 u118 118),Z669,Z669⟩,⟨(R u102 (R u98 Z1951 98) 102),(R Z6883 u118 118),(R u102 (R u98 Z1951 98) 102),(R u102 (R u98 Z1951 98) 102)⟩,⟨(R u63 Z3233 63),(R Z7505 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩,(R (R Z4898 u56 56) u112 112)⟩,⟨⟨(R Z940 u20 20),(R (R Z6390 u88 88) u116 116),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2238,(R Z6990 u118 118),Z2238,Z2238⟩,⟨Z3445,(R Z7631 u116 116),Z3445,Z3445⟩,Z5100⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5648 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1371,(R (R Z6684 u44 44) u118 118),Z1371,Z1371⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R Z7126 u118 118),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,⟨Z3758,(R Z7785 u118 118),Z3758,Z3758⟩⟩,⟨⟨(R u65 Z437 65),Z5956,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6813 u44 44),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z3100,(R Z7405 u88 88),Z3100,Z3100⟩,(R (R Z4748 u56 56) u76 76)⟩,⟨⟨(R Z720 u110 110),(R Z6155 u110 110),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z2022,Z6923,Z2022,Z2022⟩,⟨(R u127 Z3256 127),(R Z7531 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩,(R Z4920 u76 76)⟩,⟨⟨(R Z1048 u22 22),Z6468,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z7024 u116 116),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3521,Z7661,Z3521,Z3521⟩,Z5140⟩⟩,⟨⟨⟨(R u86 Z281 86),(R Z5706 u56 56),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u26 Z1406 26),Z6715,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R (R Z2909 u88 88) u118 118),(R (R Z7167 u110 110) u116 116),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,⟨Z3810,(R (R Z7815 u116 116) u118 118),Z3810,Z3810⟩⟩,⟨⟨(R (R (R Z506 u66 66) u76 76) u90 90),(R Z6020 u116 116),(R (R (R Z506 u66 66) u76 76) u90 90),(R (R (R Z506 u66 66) u76 76) u90 90)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6833,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z3128 63),(R Z7442 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4808⟩,⟨⟨(R u79 Z746 79),Z6260,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2083,(R Z6944 u118 118),Z2083,Z2083⟩,⟨(R u127 Z3294 127),(R (R Z7552 u44 44) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩,(R Z4997 u76 76)⟩,⟨⟨Z1136,Z6532,Z1136,Z1136⟩,⟨Z2478,(R Z7065 u116 116),Z2478,Z2478⟩,⟨Z3575,(R (R Z7679 u44 44) u116 116),Z3575,Z3575⟩,Z5181⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5187 u56 56) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1168,(R Z6588 u110 110),Z1168,Z1168⟩,⟨(R u49 Z2514 49),Z7070,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3593,(R Z7684 u110 110),Z3593,Z3593⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R Z5729 u56 56),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1427,Z6722,Z1427,Z1427⟩,⟨(R u49 Z2921 49),(R Z7172 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3817,(R (R Z7825 u44 44) u118 118),Z3817,Z3817⟩⟩,⟨⟨(R u15 Z525 15),Z6032,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u36 Z1772 36),Z6838,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u127 Z3153 127),Z7461,(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4834 u112 112)⟩,⟨⟨(R u79 Z751 79),(R Z6280 u110 110),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u106 Z2110 106),(R Z6950 u88 88),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3317,(R (R (R Z7557 u44 44) u88 88) u110 110),Z3317,Z3317⟩,(R Z5004 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5460 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1280,Z6627,Z1280,Z1280⟩,⟨(R u49 Z2598 49),(R (R Z7090 u44 44) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3668,(R Z7714 u110 110),Z3668,Z3668⟩⟩,⟨⟨Z356,(R Z5824 u112 112),Z356,Z356⟩,⟨Z1496,(R Z6744 u110 110),Z1496,Z1496⟩,⟨(R u106 Z2994 106),(R Z7349 u110 110),(R u106 Z2994 106),(R u106 Z2994 106)⟩,⟨Z3875,(R (R Z7845 u44 44) u110 110),Z3875,Z3875⟩⟩,⟨⟨(R u15 Z634 15),Z6076,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1892 u38 38),(R Z6872 u118 118),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z3199,(R Z7487 u116 116),Z3199,Z3199⟩,Z4858⟩,⟨⟨(R u15 Z768 15),(R Z6350 u88 88),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u106 Z2178 106),(R Z6977 u44 44),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3394,Z7587,Z3394,Z3394⟩,(R Z5050 u76 76)⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z5595 u56 56),(R u36 Z156 36),(R u36 Z156 36)⟩,⟨(R u26 Z1311 26),(R Z6664 u116 116),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u49 Z2719 49),(R Z7114 u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3716,(R Z7731 u116 116),Z3716,Z3716⟩⟩,⟨⟨Z401,(R Z5864 u112 112),Z401,Z401⟩,⟨(R u86 Z1534 86),(R Z6794 u88 88),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u127 Z3061 127),(R Z7391 u44 44),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4325⟩,⟨⟨Z689,Z6112,Z689,Z689⟩,⟨Z1977,Z6890,Z1977,Z1977⟩,⟨(R u63 Z3241 63),(R (R Z7510 u88 88) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩,Z4903⟩,⟨⟨(R u84 Z951 84),Z6402,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2295,(R Z7005 u110 110),Z2295,Z2295⟩,⟨Z3458,(R Z7638 u44 44),Z3458,Z3458⟩,Z5121⟩⟩,⟨⟨⟨Z244,(R Z5659 u112 112),Z244,Z244⟩,⟨Z1389,(R (R Z6692 u110 110) u116 116),Z1389,Z1389⟩,⟨(R u127 Z2840 127),Z7144,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3763,(R (R Z7791 u110 110) u116 116),Z3763,Z3763⟩⟩,⟨⟨(R u65 Z449 65),Z5982,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1627,Z6821,Z1627,Z1627⟩,⟨Z3113,(R Z7410 u88 88),Z3113,Z3113⟩,Z4756⟩,⟨⟨(R u15 Z728 15),Z6167,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2029,(R Z6929 u116 116),Z2029,Z2029⟩,⟨(R u127 Z3261 127),(R Z7540 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩,(R (R Z4963 u56 56) u76 76)⟩,⟨⟨(R u86 Z1058 86),(R Z6480 u110 110),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7030 u44 44),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3545,Z7666,Z3545,Z3545⟩,Z5146⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5191 u56 56),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1180 u88 88),Z6600,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u49 Z2524 49),(R Z7077 u44 44),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3615,Z7697,Z3615,Z3615⟩⟩,⟨⟨(R u15 Z320 15),(R Z5740 u56 56),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1447,(R Z6727 u110 110),Z1447,Z1447⟩,⟨(R u113 Z2946 113),(R Z7311 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3847,(R Z7829 u110 110),Z3847,Z3847⟩⟩,⟨⟨(R u79 Z555 79),Z6044,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1811,Z6855,Z1811,Z1811⟩,⟨(R u127 Z3164 127),(R Z7466 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4838⟩,⟨⟨(R u79 Z755 79),Z6290,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u106 Z2116 106),(R (R Z6954 u44 44) u88 88),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3323,(R (R (R Z7561 u88 88) u110 110) u116 116),Z3323,Z3323⟩,(R (R Z5009 u56 56) u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5484 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z6639 u110 110),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u113 Z2634 113),(R Z7094 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3683,(R Z7719 u110 110),Z3683,Z3683⟩⟩,⟨⟨Z368,(R Z5833 u112 112),Z368,Z368⟩,⟨(R u26 Z1501 26),(R Z6765 u88 88),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z3018,(R Z7365 u44 44),Z3018,Z3018⟩,⟨Z3882,(R (R (R Z7849 u110 110) u116 116) u118 118),Z3882,Z3882⟩⟩,⟨⟨(R u79 Z647 79),(R Z6084 u44 44),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u102 Z1899 102),(R (R Z6876 u44 44) u118 118),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z3216,(R Z7495 u88 88),Z3216,Z3216⟩,Z4882⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z6366 u88 88),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R Z2212 u44 44),Z6981,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3417,Z7622,Z3417,Z3417⟩,(R (R Z5054 u56 56) u76 76)⟩⟩,⟨⟨⟨Z194,Z5607,Z194,Z194⟩,⟨Z1349,(R (R Z6675 u44 44) u110 110),Z1349,Z1349⟩,⟨(R u113 Z2744 113),Z7119,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3724,(R Z7774 u118 118),Z3724,Z3724⟩⟩,⟨⟨(R Z405 u88 88),Z5868,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u86 Z1546 86),(R (R Z6801 u44 44) u88 88),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z3086,(R Z7396 u116 116),Z3086,Z3086⟩,(R Z4736 u76 76)⟩,⟨⟨Z694,Z6136,Z694,Z694⟩,⟨Z2004,(R Z6898 u116 116),Z2004,Z2004⟩,⟨(R u127 Z3249 127),(R Z7515 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R Z4910 u76 76)⟩,⟨⟨(R u84 (R u82 Z999 82) 84),(R Z6436 u110 110),(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨(R Z2344 u110 110),(R Z7012 u110 110),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3498,Z7642,Z3498,Z3498⟩,Z5125⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z5694 u112 112),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1394,(R Z6700 u110 110),Z1394,Z1394⟩,⟨(R u127 Z2849 127),(R Z7156 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3771,(R Z7796 u118 118),Z3771,Z3771⟩⟩,⟨⟨Z459,Z6002,Z459,Z459⟩,⟨Z1644,(R Z6825 u110 110),Z1644,Z1644⟩,⟨Z3120,Z7426,Z3120,Z3120⟩,(R Z4764 u112 112)⟩,⟨⟨(R u15 Z735 15),(R Z6238 u88 88),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2039,Z6934,Z2039,Z2039⟩,⟨(R u63 Z3267 63),(R (R Z7544 u88 88) u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩,(R Z4980 u76 76)⟩,⟨⟨(R u86 (R u82 Z1108 82) 86),Z6492,(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7034 u116 116) u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3551,(R Z7671 u118 118),Z3551,Z3551⟩,(R Z5168 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5440 u56 56),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z1204 u20 20) u22 22) u56 56),(R Z6610 u44 44),(R (R (R Z1204 u20 20) u22 22) u56 56),(R (R (R Z1204 u20 20) u22 22) u56 56)⟩,⟨(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114),Z7081,(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114)⟩,⟨Z3620,(R Z7702 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z335 79),(R Z5744 u56 56),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1470,Z6732,Z1470,Z1470⟩,⟨(R u113 Z2958 113),(R (R Z7316 u88 88) u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3860,(R (R Z7834 u44 44) u116 116),Z3860,Z3860⟩⟩,⟨⟨Z586,Z6054,Z586,Z586⟩,⟨(R (R Z1815 u97 97) u100 100),(R Z6861 u118 118),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨Z3177,(R Z7474 u44 44),Z3177,Z3177⟩,Z4847⟩,⟨⟨(R u15 Z760 15),Z6308,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2135 u97 97),(R Z6958 u88 88),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3327,(R (R Z7565 u88 88) u116 116),Z3327,Z3327⟩,(R (R Z5032 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5499 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u26 Z1295 26),(R Z6646 u118 118),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u36 Z2655 36),(R Z7102 u44 44),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3690,(R (R Z7723 u44 44) u110 110),Z3690,Z3690⟩⟩,⟨⟨Z378,Z5837,Z378,Z378⟩,⟨Z1510,(R Z6777 u118 118),Z1510,Z1510⟩,⟨(R u63 Z3025 63),(R Z7375 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3991⟩,⟨⟨(R u79 Z658 79),(R Z6092 u116 116),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u102 Z1906 102),(R Z6880 u110 110),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R (R Z3227 u110 110) u118 118),(R Z7501 u88 88),(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩,(R Z4894 u112 112)⟩,⟨⟨Z917,(R (R Z6383 u44 44) u88 88),Z917,Z917⟩,⟨Z2224,(R Z6987 u44 44),Z2224,Z2224⟩,⟨Z3434,(R Z7626 u44 44),Z3434,Z3434⟩,Z5096⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5640 u56 56),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1366,(R (R Z6680 u44 44) u116 116),Z1366,Z1366⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),(R Z7123 u44 44),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,⟨Z3746,(R Z7780 u118 118),Z3746,Z3746⟩⟩,⟨⟨(R u1 Z415 1),(R Z5872 u56 56),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6805 u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z3095 u44 44),(R Z7400 u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩,(R Z4743 u76 76)⟩,⟨⟨Z709,(R Z6150 u44 44),Z709,Z709⟩,⟨Z2013,(R Z6918 u88 88),Z2013,Z2013⟩,⟨(R u127 Z3253 127),(R (R Z7519 u88 88) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R (R Z4917 u76 76) u112 112)⟩,⟨⟨Z1023,Z6450,Z1023,Z1023⟩,⟨Z2352,(R Z7019 u116 116),Z2352,Z2352⟩,⟨Z3506,(R Z7657 u116 116),Z3506,Z3506⟩,(R Z5135 u56 56)⟩⟩,⟨⟨⟨(R (R Z273 u22 22) u38 38),(R Z5703 u112 112),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1400,(R Z6711 u118 118),Z1400,Z1400⟩,⟨(R (R Z2906 u116 116) u118 118),(R (R Z7164 u44 44) u116 116),(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩,⟨Z3795,(R Z7811 u44 44),Z3795,Z3795⟩⟩,⟨⟨(R u26 Z473 26),(R Z6015 u110 110),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1655,Z6830,Z1655,Z1655⟩,⟨Z3124,(R Z7430 u110 110),Z3124,Z3124⟩,Z4800⟩,⟨⟨(R u79 Z743 79),Z6248,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z2060 102),(R Z6941 u44 44),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u63 Z3274 63),(R (R Z7549 u88 88) u116 116),(R u63 Z3274 63),(R u63 Z3274 63)⟩,(R Z4990 u76 76)⟩,⟨⟨Z1130,(R Z6518 u110 110),Z1130,Z1130⟩,⟨(R Z2475 u44 44),Z7057,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3569,(R Z7675 u116 116),Z3569,Z3569⟩,Z5178⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5450 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u26 Z1236 26),(R Z6616 u110 110),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2594,(R Z7086 u88 88),Z2594,Z2594⟩,⟨Z3660,(R Z7709 u116 116),Z3660,Z3660⟩⟩,⟨⟨(R u79 Z344 79),(R Z5749 u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1490,Z6737,Z1490,Z1490⟩,⟨(R u26 Z2978 26),(R Z7338 u44 44),(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨Z3866,(R Z7841 u116 116),Z3866,Z3866⟩⟩,⟨⟨(R Z590 u44 44),Z6068,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u36 Z1828 36),(R Z6867 u118 118),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z3195,(R (R Z7481 u44 44) u118 118),Z3195,Z3195⟩,Z4854⟩,⟨⟨(R u15 Z764 15),(R Z6332 u44 44),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u106 (R u98 Z2171 98) 106),Z6973,(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨Z3375,Z7577,Z3375,Z3375⟩,(R (R Z5043 u76 76) u112 112)⟩⟩,⟨⟨⟨Z139,(R Z5505 u112 112),Z139,Z139⟩,⟨(R u26 Z1304 26),Z6652,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u49 Z2705 49),Z7110,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3701,(R (R Z7727 u110 110) u116 116),Z3701,Z3701⟩⟩,⟨⟨Z392,(R Z5860 u56 56),Z392,Z392⟩,⟨(R u26 Z1519 26),(R Z6788 u44 44),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u127 Z3050 127),(R Z7386 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4119 u76 76)⟩,⟨⟨Z671,Z6099,Z671,Z671⟩,⟨(R u102 Z1954 102),Z6885,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u63 Z3234 63),(R Z7506 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩,(R Z4899 u112 112)⟩,⟨⟨(R Z941 u20 20),(R (R Z6394 u88 88) u118 118),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2240,Z6991,Z2240,Z2240⟩,⟨Z3451,(R Z7632 u118 118),Z3451,Z3451⟩,Z5101⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5649 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1381,(R Z6686 u44 44),Z1381,Z1381⟩,⟨Z2806,Z7127,Z2806,Z2806⟩,⟨Z3759,(R (R Z7787 u44 44) u110 110),Z3759,Z3759⟩⟩,⟨⟨(R u65 Z440 65),Z5966,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6816 u118 118),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z3101,(R (R Z7406 u44 44) u88 88),Z3101,Z3101⟩,(R Z4749 u76 76)⟩,⟨⟨(R Z721 u110 110),(R Z6156 u110 110),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z2024,Z6924,Z2024,Z2024⟩,⟨(R u127 Z3257 127),(R Z7533 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R Z4953 u76 76)⟩,⟨⟨(R u86 Z1051 86),(R Z6474 u44 44),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z7025 u118 118),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3524,(R Z7662 u44 44),Z3524,Z3524⟩,Z5142⟩⟩,⟨⟨⟨(R u102 (R u86 Z283 86) 102),Z5707,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R u26 Z1407 26),Z6716,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R (R Z2910 u88 88) u116 116),(R (R Z7168 u110 110) u118 118),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,⟨Z3811,(R Z7818 u44 44),Z3811,Z3811⟩⟩,⟨⟨Z512,(R Z6022 u118 118),Z512,Z512⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6834 u44 44),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z3137 63),Z7443,(R u63 Z3137 63),(R u63 Z3137 63)⟩,(R Z4809 u112 112)⟩,⟨⟨(R u79 Z747 79),Z6264,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2104 u42 42),Z6945,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3295 127),(R (R Z7553 u88 88) u110 110),(R u127 Z3295 127),(R u127 Z3295 127)⟩,(R (R Z4998 u76 76) u112 112)⟩,⟨⟨Z1142,Z6570,Z1142,Z1142⟩,⟨(R Z2479 u44 44),(R Z7066 u118 118),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3578,(R (R Z7680 u44 44) u118 118),Z3578,Z3578⟩,Z5182⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5188 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1176 u88 88),(R Z6590 u116 116),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u49 Z2515 49),Z7073,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3595,(R (R Z7685 u116 116) u118 118),Z3595,Z3595⟩⟩,⟨⟨Z300,Z5730,Z300,Z300⟩,⟨(R u84 Z1429 84),Z6723,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2932 49),(R Z7293 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3823,(R Z7826 u44 44),Z3823,Z3823⟩⟩,⟨⟨(R u15 Z531 15),Z6038,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1808,(R Z6851 u44 44),Z1808,Z1808⟩,⟨(R u127 Z3154 127),(R Z7463 u44 44),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4835 u56 56)⟩,⟨⟨(R u79 Z752 79),(R Z6282 u116 116),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u106 Z2112 106),(R Z6951 u88 88),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3319,(R (R (R Z7558 u44 44) u88 88) u116 116),Z3319,Z3319⟩,(R Z5006 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5461 u56 56),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6631,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u49 Z2610 49),(R (R Z7091 u88 88) u110 110),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3670,(R Z7715 u116 116),Z3670,Z3670⟩⟩,⟨⟨Z359,(R Z5825 u56 56),Z359,Z359⟩,⟨Z1497,(R Z6745 u116 116),Z1497,Z1497⟩,⟨(R u106 Z2997 106),(R Z7350 u116 116),(R u106 Z2997 106),(R u106 Z2997 106)⟩,⟨Z3879,(R (R (R Z7846 u44 44) u116 116) u118 118),Z3879,Z3879⟩⟩,⟨⟨Z643,Z6079,Z643,Z643⟩,⟨(R Z1893 u38 38),Z6873,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z3200,(R Z7488 u118 118),Z3200,Z3200⟩,(R Z4879 u112 112)⟩,⟨⟨(R u79 Z786 79),(R Z6354 u88 88),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u106 (R u98 Z2182 98) 106),(R Z6978 u110 110),(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,⟨Z3395,(R Z7607 u44 44),Z3395,Z3395⟩,(R (R (R Z5051 u56 56) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z5604 u112 112),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u26 (R Z1314 u18 18) 26),(R Z6667 u118 118),(R u26 (R Z1314 u18 18) 26),(R u26 (R Z1314 u18 18) 26)⟩,⟨(R u113 Z2738 113),(R Z7115 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3719,(R Z7732 u118 118),Z3719,Z3719⟩⟩,⟨⟨(R Z402 u88 88),(R Z5865 u112 112),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u86 Z1535 86),(R Z6795 u88 88),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u127 Z3062 127),(R (R Z7392 u110 110) u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4355 u112 112)⟩,⟨⟨Z690,(R Z6114 u88 88),Z690,Z690⟩,⟨Z1978,Z6894,Z1978,Z1978⟩,⟨(R u63 Z3242 63),(R Z7511 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩,(R Z4906 u76 76)⟩,⟨⟨(R u84 Z952 84),Z6416,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2300,(R Z7006 u116 116),Z2300,Z2300⟩,⟨Z3460,(R Z7639 u110 110),Z3460,Z3460⟩,Z5122⟩⟩,⟨⟨⟨Z247,(R Z5660 u56 56),Z247,Z247⟩,⟨Z1390,(R (R Z6695 u110 110) u118 118),Z1390,Z1390⟩,⟨(R u127 Z2841 127),(R Z7147 u44 44),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3764,(R (R Z7792 u110 110) u118 118),Z3764,Z3764⟩⟩,⟨⟨(R u65 Z450 65),Z5994,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1629,Z6822,Z1629,Z1629⟩,⟨Z3116,(R Z7418 u44 44),Z3116,Z3116⟩,Z4757⟩,⟨⟨(R u15 Z730 15),Z6168,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2030,(R Z6930 u118 118),Z2030,Z2030⟩,⟨(R u127 Z3263 127),(R (R Z7541 u44 44) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩,(R Z4964 u76 76)⟩,⟨⟨Z1069,(R Z6486 u118 118),Z1069,Z1069⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7031 u110 110) u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3546,(R Z7668 u44 44),Z3546,Z3546⟩,Z5147⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5192,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1181,Z6602,Z1181,Z1181⟩,⟨(R u113 Z2530 113),(R Z7078 u110 110),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3616,Z7698,Z3616,Z3616⟩⟩,⟨⟨(R u79 Z328 79),Z5741,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1452,(R Z6728 u116 116),Z1452,Z1452⟩,⟨(R u113 Z2947 113),(R Z7312 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3854,(R (R Z7830 u116 116) u118 118),Z3854,Z3854⟩⟩,⟨⟨(R u79 Z556 79),(R Z6046 u88 88),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1812 u97 97) u100 100),(R Z6858 u44 44),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R u127 Z3165 127),(R Z7469 u44 44),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4843⟩,⟨⟨(R u79 Z757 79),Z6292,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u106 Z2119 106),(R (R Z6955 u88 88) u110 110),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3324,(R (R (R Z7562 u88 88) u110 110) u118 118),Z3324,Z3324⟩,(R Z5010 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5486,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u26 Z1291 26),(R Z6640 u110 110),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u113 Z2635 113),Z7095,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3684,(R Z7720 u116 116),Z3684,Z3684⟩⟩,⟨⟨Z369,(R Z5834 u112 112),Z369,Z369⟩,⟨Z1503,Z6767,Z1503,Z1503⟩,⟨(R u63 Z3019 63),Z7369,(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3883,(R (R Z7850 u110 110) u116 116),Z3883,Z3883⟩⟩,⟨⟨(R u79 Z648 79),(R Z6087 u110 110),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u102 Z1900 102),(R Z6877 u44 44),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z3224 u110 110) u118 118),(R (R Z7496 u44 44) u88 88),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩,(R Z4890 u112 112)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6370 u88 88),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2214 u44 44),Z6984,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3418,(R (R Z7623 u44 44) u110 110),Z3418,Z3418⟩,(R (R Z5055 u56 56) u76 76)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5628 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1350,(R (R Z6676 u44 44) u110 110),Z1350,Z1350⟩,⟨(R u113 Z2745 113),Z7120,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3742,Z7775,Z3742,Z3742⟩⟩,⟨⟨Z406,(R (R Z5869 u56 56) u112 112),Z406,Z406⟩,⟨(R Z1549 u90 90),(R (R Z6802 u88 88) u110 110),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z3089,(R Z7397 u118 118),Z3089,Z3089⟩,(R Z4738 u76 76)⟩,⟨⟨Z695,Z6140,Z695,Z695⟩,⟨Z2006,(R Z6899 u118 118),Z2006,Z2006⟩,⟨(R u127 Z3250 127),(R Z7516 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R Z4913 u76 76)⟩,⟨⟨(R u84 Z1004 84),(R Z6444 u118 118),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z2345 u110 110),(R Z7013 u116 116),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3500,Z7653,Z3500,Z3500⟩,Z5126⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R Z5695 u56 56),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u26 Z1395 26),(R (R Z6703 u116 116) u118 118),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u127 Z2850 127),Z7157,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3773,(R Z7801 u118 118),Z3773,Z3773⟩⟩,⟨⟨(R u26 Z462 26),Z6004,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1645,(R Z6826 u116 116),Z1645,Z1645⟩,⟨(R Z3121 u116 116),Z7427,(R Z3121 u116 116),(R Z3121 u116 116)⟩,(R Z4765 u56 56)⟩,⟨⟨(R u15 Z737 15),Z6242,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u36 Z2048 36),Z6937,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u63 Z3268 63),(R Z7545 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩,(R (R Z4987 u76 76) u112 112)⟩,⟨⟨(R u86 (R u82 Z1119 82) 86),Z6500,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7035 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3563,Z7672,Z3563,Z3563⟩,(R Z5169 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5441,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1205 u20 20) u22 22) u56 56),(R Z6611 u44 44),(R (R (R Z1205 u20 20) u22 22) u56 56),(R (R (R Z1205 u20 20) u22 22) u56 56)⟩,⟨(R u49 Z2542 49),(R Z7082 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3652,(R Z7703 u118 118),Z3652,Z3652⟩⟩,⟨⟨(R u79 Z340 79),Z5746,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1471,Z6733,Z1471,Z1471⟩,⟨Z2961,(R (R Z7318 u88 88) u118 118),Z2961,Z2961⟩,⟨Z3861,(R (R Z7835 u44 44) u118 118),Z3861,Z3861⟩⟩,⟨⟨(R Z587 u44 44),Z6056,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1817 u97 97),Z6862,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z3183,(R Z7477 u118 118),Z3183,Z3183⟩,Z4848⟩,⟨⟨(R u15 Z761 15),Z6314,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u106 (R u98 Z2164 98) 106),(R Z6966 u44 44),(R u106 (R u98 Z2164 98) 106),(R u106 (R u98 Z2164 98) 106)⟩,⟨Z3328,(R (R Z7566 u88 88) u118 118),Z3328,Z3328⟩,(R (R Z5033 u56 56) u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5500 u56 56),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1298 26),(R Z6647 u118 118),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u36 Z2661 36),Z7106,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3692,(R (R Z7724 u44 44) u116 116),Z3692,Z3692⟩⟩,⟨⟨Z379,(R (R Z5857 u56 56) u112 112),Z379,Z379⟩,⟨(R u26 Z1512 26),(R Z6779 u88 88),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u63 Z3037 63),(R Z7378 u44 44),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4077 u76 76)⟩,⟨⟨(R u79 Z659 79),(R Z6094 u118 118),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u102 Z1907 102),(R (R Z6881 u116 116) u118 118),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R (R Z3228 u110 110) u118 118),(R Z7503 u88 88),(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩,(R Z4895 u56 56)⟩,⟨⟨(R Z938 u20 20),(R (R Z6386 u88 88) u110 110),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2236,(R Z6988 u110 110),Z2236,Z2236⟩,⟨Z3437,(R (R Z7628 u110 110) u118 118),Z3437,Z3437⟩,(R Z5098 u112 112)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5643 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1369,(R (R Z6682 u44 44) u118 118),Z1369,Z1369⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),(R Z7124 u110 110),(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,⟨Z3747,Z7781,Z3747,Z3747⟩⟩,⟨⟨(R u1 Z426 1),(R Z5934 u44 44),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6806,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z3096 u44 44),(R Z7403 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R Z4746 u76 76)⟩,⟨⟨Z718,(R Z6151 u44 44),Z718,Z718⟩,⟨Z2015,Z6920,Z2015,Z2015⟩,⟨(R u127 Z3254 127),(R (R Z7520 u88 88) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R (R Z4918 u56 56) u76 76)⟩,⟨⟨(R Z1044 u22 22),Z6452,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2358,(R Z7020 u118 118),Z2358,Z2358⟩,⟨Z3517,(R Z7658 u118 118),Z3517,Z3517⟩,Z5136⟩⟩,⟨⟨⟨Z275,(R Z5704 u112 112),Z275,Z275⟩,⟨Z1401,(R Z6712 u118 118),Z1401,Z1401⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R Z7165 u44 44) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩,⟨Z3797,(R (R Z7812 u110 110) u116 116),Z3797,Z3797⟩⟩,⟨⟨(R Z481 u42 42),(R Z6016 u110 110),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R Z1656 u88 88),Z6831,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u63 Z3125 63),Z7433,(R u63 Z3125 63),(R u63 Z3125 63)⟩,Z4801⟩,⟨⟨(R u79 Z744 79),Z6250,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z2072 102),(R Z6942 u110 110),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u127 Z3291 127),(R (R Z7550 u88 88) u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩,(R Z4991 u76 76)⟩,⟨⟨Z1133,(R Z6520 u110 110),Z1133,Z1133⟩,⟨(R Z2476 u44 44),(R Z7063 u44 44),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3572,(R Z7676 u118 118),Z3572,Z3572⟩,(R Z5179 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5451 u56 56),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1273,(R Z6618 u116 116),Z1273,Z1273⟩,⟨(R u49 Z2595 49),(R Z7087 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3661,(R Z7710 u118 118),Z3661,Z3661⟩⟩,⟨⟨(R u79 Z346 79),(R Z5750 u56 56),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1491,Z6741,Z1491,Z1491⟩,⟨(R u26 Z2980 26),(R Z7339 u110 110),(R u26 Z2980 26),(R u26 Z2980 26)⟩,⟨Z3868,(R Z7842 u118 118),Z3868,Z3868⟩⟩,⟨⟨(R Z591 u44 44),Z6070,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u36 Z1837 36),Z6868,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z3196,(R Z7482 u44 44),Z3196,Z3196⟩,(R Z4855 u112 112)⟩,⟨⟨(R u15 Z765 15),(R Z6336 u110 110),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u106 Z2172 106),Z6974,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3376,Z7581,Z3376,Z3376⟩,(R (R Z5047 u76 76) u112 112)⟩⟩,⟨⟨⟨Z141,(R Z5506 u56 56),Z141,Z141⟩,⟨(R u26 Z1307 26),(R Z6656 u44 44),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u49 Z2706 49),Z7111,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3703,(R (R Z7728 u110 110) u118 118),Z3703,Z3703⟩⟩,⟨⟨Z394,(R Z5861 u56 56),Z394,Z394⟩,⟨(R u86 Z1528 86),(R Z6789 u110 110),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u127 Z3051 127),(R (R Z7388 u44 44) u110 110),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4169⟩,⟨⟨Z679,Z6100,Z679,Z679⟩,⟨(R u102 (R u98 Z1957 98) 102),Z6886,(R u102 (R u98 Z1957 98) 102),(R u102 (R u98 Z1957 98) 102)⟩,⟨(R u63 Z3235 63),(R (R Z7507 u44 44) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩,(R Z4900 u112 112)⟩,⟨⟨(R u84 Z948 84),(R (R Z6396 u88 88) u118 118),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2241,Z7001,Z2241,Z2241⟩,⟨Z3452,Z7635,Z3452,Z3452⟩,Z5115⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5650 u56 56),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1382,(R Z6687 u44 44),Z1382,Z1382⟩,⟨(R u63 Z2826 63),Z7137,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3760,(R (R Z7788 u44 44) u116 116),Z3760,Z3760⟩⟩,⟨⟨(R u65 Z441 65),Z5968,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6817,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z3107,(R (R Z7407 u88 88) u110 110),Z3107,Z3107⟩,(R Z4750 u76 76)⟩,⟨⟨(R Z722 u110 110),(R Z6160 u116 116),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z2025,Z6926,Z2025,Z2025⟩,⟨(R u127 Z3258 127),(R (R Z7534 u44 44) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩,(R Z4955 u76 76)⟩,⟨⟨(R u86 Z1052 86),(R Z6476 u44 44),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R (R Z2373 u38 38) u42 42),(R (R Z7027 u44 44) u110 110),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3525,(R Z7663 u110 110),Z3525,Z3525⟩,Z5143⟩⟩,⟨⟨⟨(R u86 Z287 86),Z5726,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u26 Z1410 26),(R Z6717 u88 88),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),(R Z7169 u110 110),(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩,⟨Z3813,(R Z7821 u118 118),Z3813,Z3813⟩⟩,⟨⟨(R u15 Z518 15),(R Z6023 u118 118),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6835 u110 110),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z3140 63),Z7453,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4810 u56 56)⟩,⟨⟨(R u79 Z748 79),Z6272,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2105 u42 42),(R Z6946 u88 88),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3297 127),(R (R Z7554 u88 88) u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩,(R (R Z4999 u56 56) u76 76)⟩,⟨⟨Z1153,Z6574,Z1153,Z1153⟩,⟨(R u49 Z2509 49),Z7067,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3579,(R Z7681 u44 44),Z3579,Z3579⟩,(R Z5184 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5189 u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1177 u88 88),(R Z6592 u116 116),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u49 Z2516 49),Z7074,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3613,(R Z7686 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z308 15),Z5731,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u84 Z1438 84),Z6725,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u113 Z2940 113),(R Z7305 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3830,(R (R Z7827 u110 110) u116 116),Z3830,Z3830⟩⟩,⟨⟨(R u79 Z550 79),Z6040,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1809,(R Z6852 u110 110),Z1809,Z1809⟩,⟨(R u127 Z3162 127),(R Z7464 u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4836⟩,⟨⟨(R u79 Z753 79),(R Z6286 u118 118),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u106 Z2113 106),(R Z6952 u88 88),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3320,(R (R (R Z7559 u44 44) u88 88) u118 118),Z3320,Z3320⟩,(R Z5007 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5462,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z6635 u44 44),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u113 Z2632 113),(R (R Z7092 u88 88) u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3680,(R Z7716 u118 118),Z3680,Z3680⟩⟩,⟨⟨Z365,(R Z5828 u112 112),Z365,Z365⟩,⟨Z1499,(R Z6746 u118 118),Z1499,Z1499⟩,⟨(R u106 Z3003 106),(R Z7351 u118 118),(R u106 Z3003 106),(R u106 Z3003 106)⟩,⟨Z3880,(R (R Z7847 u44 44) u116 116),Z3880,Z3880⟩⟩,⟨⟨(R u79 Z645 79),(R Z6082 u44 44),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1894 u38 38),(R (R Z6874 u44 44) u110 110),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z3203,(R Z7489 u88 88),Z3203,Z3203⟩,(R Z4880 u56 56)⟩,⟨⟨(R u79 Z787 79),(R Z6358 u88 88),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R u106 Z2185 106) u110 110),(R Z6979 u116 116),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨Z3397,Z7611,Z3397,Z3397⟩,(R (R Z5052 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u84 Z173 84),(R Z5605 u56 56),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1341,Z6671,Z1341,Z1341⟩,⟨(R u113 Z2739 113),(R Z7116 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3721,(R Z7771 u44 44),Z3721,Z3721⟩⟩,⟨⟨(R Z403 u88 88),(R Z5866 u56 56),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u86 Z1540 86),(R Z6798 u88 88),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u127 Z3063 127),(R (R Z7393 u110 110) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4701⟩,⟨⟨Z691,(R Z6116 u88 88),Z691,Z691⟩,⟨Z2001,(R Z6896 u44 44),Z2001,Z2001⟩,⟨(R u63 Z3247 63),(R Z7513 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R Z4908 u76 76)⟩,⟨⟨(R Z969 u81 81),(R Z6430 u44 44),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R Z2342 u110 110),(R Z7007 u118 118),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3463,(R Z7640 u116 116),Z3463,Z3463⟩,(R Z5123 u112 112)⟩⟩,⟨⟨⟨Z249,Z5662,Z249,Z249⟩,⟨Z1392,(R (R Z6696 u110 110) u118 118),Z1392,Z1392⟩,⟨(R u127 Z2846 127),Z7151,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3765,(R (R Z7794 u116 116) u118 118),Z3765,Z3765⟩⟩,⟨⟨(R u65 Z452 65),Z5996,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1630,Z6823,Z1630,Z1630⟩,⟨(R Z3118 u116 116),Z7422,(R Z3118 u116 116),(R Z3118 u116 116)⟩,Z4760⟩,⟨⟨(R u15 Z731 15),Z6234,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z2035 36),Z6931,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z3264,(R (R Z7542 u88 88) u110 110),Z3264,Z3264⟩,(R Z4965 u76 76)⟩,⟨⟨(R Z1075 u81 81),(R Z6487 u118 118),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7032 u110 110) u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3547,(R Z7669 u110 110),Z3547,Z3547⟩,Z5166⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5432,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1190,Z6603,Z1190,Z1190⟩,⟨(R u113 Z2531 113),(R Z7079 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3618,(R Z7700 u44 44),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z331 79),Z5742,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1468,(R Z6729 u118 118),Z1468,Z1468⟩,⟨(R u113 Z2953 113),(R Z7314 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3858,(R Z7831 u116 116),Z3858,Z3858⟩⟩,⟨⟨(R u79 Z557 79),(R Z6048 u88 88),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1813 u97 97) u100 100),(R Z6859 u110 110),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u127 Z3166 127),(R Z7470 u110 110),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4845 u112 112)⟩,⟨⟨Z758,(R Z6294 u88 88),Z758,Z758⟩,⟨Z2121,(R (R Z6956 u88 88) u116 116),Z2121,Z2121⟩,⟨Z3325,(R (R Z7563 u88 88) u110 110),Z3325,Z3325⟩,(R Z5011 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5495 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u26 Z1292 26),(R Z6642 u116 116),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u113 Z2636 113),Z7096,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3686,(R Z7721 u118 118),Z3686,Z3686⟩⟩,⟨⟨Z372,(R Z5835 u56 56),Z372,Z372⟩,⟨(R u26 Z1506 26),(R Z6774 u44 44),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u63 Z3023 63),(R Z7373 u110 110),(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z3885,(R (R Z7851 u110 110) u118 118),Z3885,Z3885⟩⟩,⟨⟨(R u79 Z656 79),(R Z6088 u110 110),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u102 Z1901 102),(R (R Z6878 u110 110) u116 116),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z3225 u118 118),(R (R Z7497 u88 88) u110 110),(R Z3225 u118 118),(R Z3225 u118 118)⟩,(R Z4891 u56 56)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6376 u88 88),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2217,Z6985,Z2217,Z2217⟩,⟨Z3432,(R (R Z7624 u44 44) u116 116),Z3432,Z3432⟩,(R Z5056 u76 76)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5629 u56 56),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1362,(R (R Z6678 u44 44) u116 116),Z1362,Z1362⟩,⟨(R Z2750 u118 118),Z7121,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3743,(R Z7777 u44 44),Z3743,Z3743⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z5870 u56 56) u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6803 u88 88) u116 116),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z3092 u44 44),(R Z7398 u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩,(R Z4739 u76 76)⟩,⟨⟨Z697,Z6143,Z697,Z697⟩,⟨Z2009,Z6900,Z2009,Z2009⟩,⟨(R u127 Z3251 127),(R (R Z7517 u44 44) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩,(R Z4915 u76 76)⟩,⟨⟨(R u84 (R u82 Z1010 82) 84),Z6445,(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨Z2347,(R Z7014 u118 118),Z2347,Z2347⟩,⟨Z3501,(R Z7655 u44 44),Z3501,Z3501⟩,Z5127⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),(R Z5699 u56 56),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u26 Z1397 26),(R (R Z6704 u116 116) u118 118),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u127 Z2852 127),Z7162,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3774,(R (R Z7809 u44 44) u116 116),Z3774,Z3774⟩⟩,⟨⟨(R u26 Z465 26),(R Z6010 u44 44),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R Z1653 u88 88),(R Z6827 u118 118),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z3122 u116 116),Z7428,(R Z3122 u116 116),(R Z3122 u116 116)⟩,Z4766⟩,⟨⟨(R u15 Z741 15),Z6244,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z2054 u38 38) u56 56),Z6938,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u63 Z3270 63),(R (R Z7547 u44 44) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩,(R (R Z4988 u56 56) u76 76)⟩,⟨⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z6514 u44 44),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7036 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3564,(R Z7673 u44 44),Z3564,Z3564⟩,Z5170⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5442,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1208 u20 20) u22 22) u56 56),(R Z6612 u44 44),(R (R (R Z1208 u20 20) u22 22) u56 56),(R (R (R Z1208 u20 20) u22 22) u56 56)⟩,⟨(R u49 Z2543 49),(R Z7083 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3654,(R Z7707 u44 44),Z3654,Z3654⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z5747 u56 56) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1479,(R Z6734 u88 88),Z1479,Z1479⟩,⟨Z2965,Z7331,Z2965,Z2965⟩,⟨Z3863,(R (R Z7838 u110 110) u118 118),Z3863,Z3863⟩⟩,⟨⟨(R Z588 u44 44),Z6060,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u36 Z1824 36),(R Z6864 u44 44),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z3189,(R (R Z7479 u44 44) u110 110),Z3189,Z3189⟩,Z4851⟩,⟨⟨(R u15 Z762 15),Z6318,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u106 Z2165 106),Z6970,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z3372,Z7567,Z3372,Z3372⟩,(R Z5034 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5503 u56 56) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u26 Z1300 26),(R Z6648 u118 118),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R (R Z2669 u20 20) u56 56),Z7107,(R (R Z2669 u20 20) u56 56),(R (R Z2669 u20 20) u56 56)⟩,⟨Z3694,(R (R Z7725 u44 44) u118 118),Z3694,Z3694⟩⟩,⟨⟨Z383,(R Z5858 u112 112),Z383,Z383⟩,⟨(R u26 Z1513 26),Z6781,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u127 Z3045 127),(R Z7379 u110 110),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4079 u76 76)⟩,⟨⟨(R u79 Z660 79),(R Z6095 u118 118),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1923 u97 97),(R Z6882 u116 116),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R (R Z3229 u110 110) u118 118),(R Z7504 u88 88),(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩,Z4897⟩,⟨⟨(R Z939 u20 20),(R (R Z6388 u88 88) u110 110),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2237,(R Z6989 u116 116),Z2237,Z2237⟩,⟨Z3439,(R Z7629 u110 110),Z3439,Z3439⟩,(R Z5099 u56 56)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5647 u56 56) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1370,(R (R Z6683 u44 44) u118 118),Z1370,Z1370⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7125 u116 116),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3756,(R Z7782 u44 44),Z3756,Z3756⟩⟩,⟨⟨(R u65 Z434 65),Z5954,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6812,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z3097 u44 44),(R Z7404 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩,(R (R Z4747 u76 76) u112 112)⟩,⟨⟨(R Z719 u110 110),(R Z6152 u44 44),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z2016,Z6921,Z2016,Z2016⟩,⟨(R u127 Z3255 127),(R Z7521 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩,(R Z4919 u76 76)⟩,⟨⟨(R Z1046 u22 22),Z6460,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2364,(R Z7023 u110 110),Z2364,Z2364⟩,⟨Z3519,Z7659,Z3519,Z3519⟩,Z5137⟩⟩,⟨⟨⟨(R u86 Z276 86),(R Z5705 u56 56),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1404,Z6713,Z1404,Z1404⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),(R Z7166 u44 44),(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩,⟨Z3800,(R Z7814 u110 110),Z3800,Z3800⟩⟩,⟨⟨(R u106 Z492 106),(R Z6018 u116 116),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R Z1657 u88 88),Z6832,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u63 Z3127 63),(R Z7441 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4802⟩,⟨⟨(R u79 Z745 79),Z6252,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z6943 u116 116),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u127 Z3292 127),(R Z7551 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩,(R Z4994 u76 76)⟩,⟨⟨Z1135,(R Z6528 u118 118),Z1135,Z1135⟩,⟨(R Z2477 u44 44),(R Z7064 u110 110),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3574,(R (R Z7678 u44 44) u110 110),Z3574,Z3574⟩,(R Z5180 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5453,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1274,(R Z6620 u116 116),Z1274,Z1274⟩,⟨(R u49 Z2596 49),(R Z7088 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3665,Z7711,Z3665,Z3665⟩⟩,⟨⟨Z349,(R Z5751 u56 56),Z349,Z349⟩,⟨Z1494,Z6742,Z1494,Z1494⟩,⟨(R Z2986 u42 42),Z7342,(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3873,(R (R (R Z7843 u44 44) u110 110) u116 116),Z3873,Z3873⟩⟩,⟨⟨(R u15 Z621 15),Z6071,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R u36 (R Z1840 u34 34) 36) u44 44),(R Z6869 u44 44),(R (R u36 (R Z1840 u34 34) 36) u44 44),(R (R u36 (R Z1840 u34 34) 36) u44 44)⟩,⟨Z3197,(R (R Z7484 u110 110) u118 118),Z3197,Z3197⟩,(R Z4856 u56 56)⟩,⟨⟨(R u15 Z766 15),(R Z6340 u116 116),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u106 (R u98 Z2176 98) 106),Z6975,(R u106 (R u98 Z2176 98) 106),(R u106 (R u98 Z2176 98) 106)⟩,⟨Z3378,(R Z7583 u44 44),Z3378,Z3378⟩,(R (R Z5048 u56 56) u76 76)⟩⟩,⟨⟨⟨Z146,(R Z5507 u56 56),Z146,Z146⟩,⟨(R u26 (R Z1309 u18 18) 26),(R Z6660 u110 110),(R u26 (R Z1309 u18 18) 26),(R u26 (R Z1309 u18 18) 26)⟩,⟨(R u49 Z2707 49),Z7112,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3704,(R Z7729 u110 110),Z3704,Z3704⟩⟩,⟨⟨Z397,Z5862,Z397,Z397⟩,⟨Z1529,(R Z6790 u116 116),Z1529,Z1529⟩,⟨(R u127 Z3056 127),(R (R Z7389 u44 44) u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4173 u112 112)⟩,⟨⟨Z685,Z6106,Z685,Z685⟩,⟨(R u102 (R u98 Z1963 98) 102),(R Z6887 u88 88),(R u102 (R u98 Z1963 98) 102),(R u102 (R u98 Z1963 98) 102)⟩,⟨(R u63 Z3237 63),(R (R Z7508 u88 88) u110 110),(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R Z4901 u56 56)⟩,⟨⟨(R u84 Z949 84),(R Z6398 u88 88),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u106 Z2271 106),Z7003,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3454,Z7636,Z3454,Z3454⟩,Z5116⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5651 u56 56),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1383,(R Z6688 u44 44),Z1383,Z1383⟩,⟨(R u127 Z2834 127),(R Z7141 u110 110),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3761,(R (R Z7789 u44 44) u118 118),Z3761,Z3761⟩⟩,⟨⟨(R u65 Z446 65),(R Z5973 u88 88),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1606,Z6818,Z1606,Z1606⟩,⟨Z3109,(R (R Z7408 u88 88) u116 116),Z3109,Z3109⟩,Z4753⟩,⟨⟨(R Z723 u110 110),(R Z6163 u118 118),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z2027,(R Z6927 u44 44),Z2027,Z2027⟩,⟨(R u127 Z3259 127),(R (R Z7535 u88 88) u110 110),(R u127 Z3259 127),(R u127 Z3259 127)⟩,(R Z4958 u76 76)⟩,⟨⟨(R u86 Z1053 86),(R Z6478 u110 110),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R (R Z2374 u38 38) u42 42),(R (R Z7028 u44 44) u116 116),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3536,(R Z7664 u116 116),Z3536,Z3536⟩,(R Z5144 u112 112)⟩⟩,⟨⟨⟨(R u102 Z288 102),Z5727,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1413,Z6719,Z1413,Z1413⟩,⟨Z2912,(R (R Z7170 u116 116) u118 118),Z2912,Z2912⟩,⟨Z3814,(R (R Z7823 u44 44) u110 110),Z3814,Z3814⟩⟩,⟨⟨(R u15 Z519 15),Z6026,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1765,(R Z6836 u116 116),Z1765,Z1765⟩,⟨(R u127 Z3151 127),(R Z7456 u44 44),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4812⟩,⟨⟨(R u79 Z749 79),(R Z6276 u44 44),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2107 u42 42),(R Z6947 u88 88),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3299 127),(R (R Z7555 u88 88) u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩,(R Z5000 u76 76)⟩,⟨⟨Z1155,Z6580,Z1155,Z1155⟩,⟨(R u49 Z2510 49),(R Z7068 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3589,(R (R Z7682 u110 110) u116 116),Z3589,Z3589⟩,Z5185⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26292 ok26292)
