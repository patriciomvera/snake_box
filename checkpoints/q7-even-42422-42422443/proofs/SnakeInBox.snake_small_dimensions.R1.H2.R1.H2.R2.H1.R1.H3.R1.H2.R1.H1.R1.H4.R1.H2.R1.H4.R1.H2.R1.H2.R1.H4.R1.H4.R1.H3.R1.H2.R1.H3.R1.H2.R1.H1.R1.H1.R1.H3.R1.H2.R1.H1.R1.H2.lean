import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s26619 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131948912074776) (lf 57349) (lf 57349)) (node (lf 1466419) (lf 102261024309272) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961242) (lf 1062924286098661384) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792886373586534460) (lf 108863999754296) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 2885787659) (lf 963877534855512118) (lf 2885787659) (lf 2885787659)) (node (lf 16711622837) (lf 8855256905078282829868) (lf 16711622837) (lf 16711622837)) (node (lf 7852564549) (lf 118760409915460) (lf 7852564549) (lf 7852564549)) (node (lf 3490065) (lf 118760409694268) (lf 3490065) (lf 3490065))) (node (node (lf 3691175955) (lf 1135026965952036954) (lf 3691175955) (lf 3691175955)) (node (lf 8486430125394151096454) (lf 981880382318870574) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960495) (lf 972878683709046792) (lf 7449960495) (lf 7449960495)) (lf 3293515)) (node (node (lf 3691372583) (lf 102260219002896) (lf 3691372583) (lf 3691372583)) (node (lf 16107815112) (lf 981886979791339578) (lf 16107815112) (lf 16107815112)) (node (lf 1135043461982863540) (lf 9932603412) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 3416479))) (node (node (node (lf 1335435) (lf 963864889196724268) (lf 1335435) (lf 1335435)) (node (lf 1482805) (lf 1080977167783411736) (lf 1482805) (lf 1482805)) (node (lf 53332555817045) (lf 118757188689940) (lf 53332555817045) (lf 53332555817045)) (node (lf 1056863) (lf 111063828348996) (lf 1056863) (lf 1056863))) (node (node (lf 42334217707533) (lf 107214866743354) (lf 42334217707533) (lf 42334217707533)) (node (lf 68723570860077) (lf 963864884029259820) (lf 68723570860077) (lf 68723570860077)) (node (lf 66527500755017) (lf 990902975072010314) (lf 66527500755017) (lf 66527500755017)) (node (lf 3522857) (lf 9002920942854914785348) (lf 3522857) (lf 3522857))) (node (node (lf 1269787) (lf 102258473893904) (lf 1269787) (lf 1269787)) (node (lf 14564270217) (lf 819754094670823476) (lf 14564270217) (lf 14564270217)) (node (lf 13577380161132323242088) (lf 118756383457288) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3424599)) (node (node (lf 90068884478223274941366282) (lf 1080981565829988368) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1089990970954113218) (lf 6443139148) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577781975) (lf 7453367392674450538516) (lf 16577781975) (lf 16577781975)) (lf 107214463729680))) (node (node (node (lf 13221601413) (lf 107214061273134) (lf 13221601413) (lf 13221601413)) (node (lf 134152768102578) (lf 131948912312344) (lf 134152768102578) (lf 134152768102578)) (node (lf 778319) (lf 14966931530) (lf 778319) (lf 778319)) (node (lf 2023647) (lf 14497235026) (lf 2023647) (lf 2023647))) (node (node (lf 11745222791) (lf 10939531340) (lf 11745222791) (lf 11745222791)) (node (lf 1663171) (lf 981879283209945132) (lf 1663171) (lf 1663171)) (node (lf 15906726091) (lf 129749620686943) (lf 15906726091) (lf 15906726091)) (node (lf 3326259) (lf 1062958370959196230) (lf 3326259) (lf 3326259))) (node (node (lf 14832279693) (lf 927836086473162768) (lf 14832279693) (lf 14832279693)) (node (lf 1053955576127045770) (lf 927840485727911988) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 111830139851395719213236274) (lf 115458116829196) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3195235)) (node (node (lf 33538124898317) (lf 94564442800152) (lf 33538124898317) (lf 33538124898317)) (node (lf 12544308438262509879316) (lf 963883576398102606) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 141303956283577) (lf 101166210285606) (lf 141303956283577) (lf 141303956283577)) (lf 131948912074768))) (node (node (node (lf 7305658333200028598407) (lf 819754099167117364) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1107986675685179542) (lf 6862999537914772619308) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1925351) (lf 118758665084970) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 118758396362790) (lf 3162371) (lf 3162371))) (node (node (lf 12013723795) (lf 13087014996) (lf 12013723795) (lf 12013723795)) (node (lf 1630279) (lf 819750796135940142) (lf 1630279) (lf 1630279)) (node (lf 139104396091627) (lf 9127297032) (lf 139104396091627) (lf 139104396091627)) (node (lf 3227973) (lf 1062970472834891868) (lf 3227973) (lf 3227973))) (node (node (lf 1269911) (lf 1116988373152940048) (lf 1269911) (lf 1269911)) (node (lf 1695823) (lf 100061195894838) (lf 1695823) (lf 1695823)) (node (lf 68727597867093) (lf 972888579582279692) (lf 68727597867093) (lf 68727597867093)) (lf 3539313)) (node (node (lf 11142328850567594819598) (lf 1135002771930857496) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8191327264458147414166) (lf 1080983764853325914) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980598971) (lf 11409358890) (lf 16980598971) (lf 16980598971)) (lf 102258473984024)))) (node (node (node (node (lf 286739) (lf 783720904101576748) (lf 286739) (lf 286739)) (node (lf 92487031301390908245950482) (lf 963880277192015896) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510733439131) (lf 1004410478438940684) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224719085) (lf 12348883000) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10403029131) (lf 1080963977066709046) (lf 10403029131) (lf 10403029131)) (node (lf 94905178124558541550665754) (lf 837764093791649836) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 134156258156740) (lf 1062957271447494724) (lf 134156258156740) (lf 134156258156740)) (node (lf 3326229) (lf 990902974870536252) (lf 3326229) (lf 3326229))) (node (node (lf 14429642899) (lf 136352529055840) (lf 14429642899) (lf 14429642899)) (node (lf 57729259987013) (lf 1135002771931168814) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175194343) (lf 972885280778911752) (lf 16175194343) (lf 16175194343)) (lf 3408207)) (node (node (lf 1035927981531652258) (lf 5637767184) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 47834460741651) (lf 109957605916744) (lf 47834460741651) (lf 47834460741651)) (node (lf 2023543) (lf 115458653700116) (lf 2023543) (lf 2023543)) (lf 3383707))) (node (node (node (lf 7158066364012550996100) (lf 94568939520044) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538661834773) (lf 6443139096) (lf 33538661834773) (lf 33538661834773)) (node (lf 68725718605909) (lf 11140849702) (lf 68725718605909) (lf 68725718605909)) (node (lf 974959) (lf 13154189380) (lf 974959) (lf 974959))) (node (node (lf 11610988683) (lf 1135009371618508858) (lf 11610988683) (lf 11610988683)) (node (lf 516155) (lf 1116987273641558060) (lf 516155) (lf 516155)) (node (lf 8121032805) (lf 118761349439570) (lf 8121032805) (lf 8121032805)) (node (lf 3326251) (lf 9002956971651933814852) (lf 3326251) (lf 3326251))) (node (node (lf 1269907) (lf 5637341200) (lf 1269907) (lf 1269907)) (node (lf 58829979639883) (lf 900818886621462580) (lf 58829979639883) (lf 58829979639883)) (node (lf 1657395039200706664) (lf 9003074032256896827400) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3178845)) (node (node (lf 96218878664843) (lf 1117024657037197328) (lf 96218878664843) (lf 96218878664843)) (node (lf 8929206034056095482002) (lf 981902372551442508) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2039929) (lf 9002893894868871446548) (lf 2039929) (lf 2039929)) (lf 107214866432016))) (node (node (node (lf 2617319431) (lf 963877534318641198) (lf 2617319431) (lf 2617319431)) (node (lf 93694038668630720082395158) (lf 1135039055815114776) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1585337444088922204) (lf 1827032) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 8658067577) (lf 134154512400466) (lf 8658067577) (lf 8658067577))) (node (node (lf 1224988445433233416) (lf 138551552344140) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 55531042086981) (lf 1116987273641721900) (lf 55531042086981) (lf 55531042086981)) (node (lf 16846250187) (lf 7453115184498247565320) (lf 16846250187) (lf 16846250187)) (node (lf 3506487) (lf 990910678834053194) (lf 3506487) (lf 3506487))) (node (node (lf 14765211788) (lf 94564442800144) (lf 14765211788) (lf 14765211788)) (node (lf 59928551710789) (lf 1116991671688134708) (lf 59928551710789) (lf 59928551710789)) (node (lf 16443662515) (lf 134149814779916) (lf 16443662515) (lf 16443662515)) (lf 3178861)) (node (node (lf 1351112876580225036) (lf 810743593928343576) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 12618104422856248573974) (lf 1080981565829988436) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1153058410315284664) (lf 115459861659686) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 138549404860432))) (node (node (node (lf 40133852209159) (lf 107214463991860) (lf 40133852209159) (lf 40133852209159)) (node (lf 31339772813337) (lf 810742496564248620) (lf 31339772813337) (lf 31339772813337)) (node (lf 1990891) (lf 990889780932476978) (lf 1990891) (lf 1990891)) (node (lf 3285391) (lf 9002956955159259398182) (lf 3285391) (lf 3285391))) (node (node (lf 14161436819) (lf 981902377450422358) (lf 14161436819) (lf 14161436819)) (node (lf 98531217821732469624815622) (lf 900815588623450158) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104127590573) (lf 14496628744) (lf 139104127590573) (lf 139104127590573)) (node (lf 3162439) (lf 9003074078436385194076) (lf 3162439) (lf 3162439))) (node (node (lf 1826967) (lf 900818886352863248) (lf 1826967) (lf 1826967)) (node (lf 16040714443) (lf 1135007169977614390) (lf 16040714443) (lf 16040714443)) (node (lf 112434676557187077582389332) (lf 8117513225325939146764) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3309941)) (node (node (lf 11745419407) (lf 98961684070424) (lf 11745419407) (lf 11745419407)) (node (lf 136903762043081) (lf 630578720997998600) (lf 136903762043081) (lf 136903762043081)) (node (lf 16846250171) (lf 11945869362) (lf 16846250171) (lf 16846250171)) (lf 13086851096)))) (node (node (node (node (lf 1204357) (lf 878301994438541356) (lf 1204357) (lf 1204357)) (node (lf 133602945179827) (lf 117653516156952) (lf 133602945179827) (lf 133602945179827)) (node (lf 138003407855771) (lf 118756651819020) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445872513900345131228) (lf 13556596796) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 13624270987) (lf 1135014320695902262) (lf 13624270987) (lf 13624270987)) (node (lf 138001260109979) (lf 900814489111822380) (lf 138001260109979) (lf 138001260109979)) (node (lf 16040911047) (lf 118760544133190) (lf 16040911047) (lf 16040911047)) (node (lf 3490073) (lf 7453376426261984362564) (lf 3490073) (lf 3490073))) (node (node (lf 963870385950048390) (lf 1117024662070427760) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1477237857281687560) (lf 1080959575597514798) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16040943791) (lf 8707754990291166740488) (lf 16040943791) (lf 16040943791)) (lf 3195219)) (node (node (lf 3825524745) (lf 138546787221520) (lf 3825524745) (lf 3825524745)) (node (lf 63228026183699) (lf 981894676372734024) (lf 63228026183699) (lf 63228026183699)) (node (lf 8121147447) (lf 129752305074196) (lf 8121147447) (lf 8121147447)) (lf 3506559))) (node (node (node (lf 4630585349) (lf 1135001675037114412) (lf 4630585349) (lf 4630585349)) (node (lf 64325524332597) (lf 981902372551442456) (lf 64325524332597) (lf 64325524332597)) (node (lf 68725987057741) (lf 12348809272) (lf 68725987057741) (lf 68725987057741)) (node (lf 2105595) (lf 129755660517446) (lf 2105595) (lf 2105595))) (node (node (lf 1140973579) (lf 109964249792584) (lf 1140973579) (lf 1140973579)) (node (lf 2097336) (lf 9150512896649229615148) (lf 2097336) (lf 2097336)) (node (lf 8121032777) (lf 1062964968028889170) (lf 8121032777) (lf 8121032777)) (node (lf 3506477) (lf 1098997069488488516) (lf 3506477) (lf 3506477))) (node (node (lf 12550627475) (lf 131948911722512) (lf 12550627475) (lf 12550627475)) (node (lf 99740291179273090748661770) (lf 98961684267060) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17248952557) (lf 91268860657676) (lf 17248952557) (lf 17248952557)) (lf 3375457)) (node (node (lf 102816082649227) (lf 819749693805658136) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327135158341) (lf 131948912312396) (lf 64327135158341) (lf 64327135158341)) (node (lf 13872528070710259515448) (lf 972892978165727252) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 117658683621392))) (node (node (node (lf 10134560903) (lf 1080959579020197934) (lf 10134560903) (lf 10134560903)) (node (lf 101717107957927) (lf 7379481350381815316524) (lf 101717107957927) (lf 101717107957927)) (node (lf 1585337444088922144) (lf 1826920) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8658034785) (lf 16376332404) (lf 8658034785) (lf 8658034785))) (node (node (lf 3422724115) (lf 113256140750883) (lf 3422724115) (lf 3422724115)) (node (lf 97926681115941660810297348) (lf 9298276000423524368428) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1941613) (lf 7231790284410349322248) (lf 1941613) (lf 1941613)) (node (lf 3440955) (lf 9003002010946742485066) (lf 3440955) (lf 3440955))) (node (node (lf 778273) (lf 810743593928343568) (lf 778273) (lf 778273)) (node (lf 59928551710733) (lf 981883681256456244) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846315699) (lf 945832893065166860) (lf 16846315699) (lf 16846315699)) (lf 3342701)) (node (node (lf 11611234445) (lf 95662612267032) (lf 11611234445) (lf 11611234445)) (node (lf 119311441748119) (lf 131948912312404) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056315) (lf 129753513033766) (lf 2056315) (lf 2056315)) (lf 107213926793240))) (node (node (node (lf 40133852274697) (lf 1080962877555081268) (lf 40133852274697) (lf 40133852274697)) (node (lf 66524279136281) (lf 8855247897879028072492) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990819) (lf 108858027065404) (lf 1990819) (lf 1990819)) (node (lf 3482023) (lf 9003001993354556440618) (lf 3482023) (lf 3482023))) (node (node (lf 83418980840614172431630340) (lf 1080981569252753494) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 113812943986823) (lf 95663954690094) (lf 113812943986823) (lf 113812943986823)) (node (lf 1135039063399415980) (lf 134149546344456) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3293511)) (node (node (lf 6509830161) (lf 98962489376784) (lf 6509830161) (lf 6509830161)) (node (lf 16040714383) (lf 981884780768084022) (lf 16040714383) (lf 16040714383)) (node (lf 139104933028083) (lf 1098997065730392076) (lf 139104933028083) (lf 139104933028083)) (lf 3424633)) (node (node (lf 131403384971407) (lf 100061195714584) (lf 131403384971407) (lf 131403384971407)) (node (lf 136354006221000) (lf 828737104602660872) (lf 136354006221000) (lf 136354006221000)) (node (lf 68727329366109) (lf 115460666966066) (lf 68727329366109) (lf 68727329366109)) (lf 117653515821080)))) (node (node (node (node (lf 1204359) (lf 900827139401121836) (lf 1204359) (lf 1204359)) (node (lf 8929061901273753084066) (lf 136347495530520) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9224371956933029675162) (lf 14966489108) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1139548161054703836) (lf 852028) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 7453250302387237781643) (lf 963872585778118714) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 137451504287898) (lf 8855337969871575646252) (lf 137451504287898) (lf 137451504287898)) (node (lf 15503777959) (lf 945866978798223434) (lf 15503777959) (lf 15503777959)) (node (lf 3522847) (lf 972888583340376132) (lf 3522847) (lf 3522847))) (node (node (lf 10330428900450345598996) (lf 94560952975376) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 13490512009) (lf 9298239972726016966702) (lf 13490512009) (lf 13490512009)) (node (lf 8855513644349823500462) (lf 945830695518486536) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3342675)) (node (node (lf 162734700691494) (lf 119852807913488) (lf 162734700691494) (lf 162734700691494)) (node (lf 102158438020455122562727954) (lf 113256140750924) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130775) (lf 9002758786880050085908) (lf 16712130775) (lf 16712130775)) (lf 107213926793232))) (node (node (node (lf 9463472261) (lf 819750800632234030) (lf 9463472261) (lf 9463472261)) (node (lf 134702591025331) (lf 1135024762163740696) (lf 134702591025331) (lf 134702591025331)) (node (lf 16913244378) (lf 14966882372) (lf 16913244378) (lf 16913244378)) (node (lf 2056439) (lf 120959835799626) (lf 2056439) (lf 2056439))) (node (node (lf 3154239499) (lf 5637767203) (lf 3154239499) (lf 3154239499)) (node (lf 614467) (lf 1116987273641623596) (lf 614467) (lf 614467)) (node (lf 7315742763) (lf 129757339123820) (lf 7315742763) (lf 7315742763)) (node (lf 3457327) (lf 9003074065242245660740) (lf 3457327) (lf 3457327))) (node (node (lf 14698373275) (lf 810742494416699408) (lf 14698373275) (lf 14698373275)) (node (lf 120410416439435) (lf 1080962874132234292) (lf 120410416439435) (lf 120410416439435)) (node (lf 1990771) (lf 9395732492) (lf 1990771) (lf 1990771)) (lf 3490145)) (node (node (lf 8633859947400709554314) (lf 927836086473162776) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 51132995510293) (lf 1135039055815114828) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905775554777) (lf 9003001981259928535060) (lf 136905775554777) (lf 136905775554777)) (lf 10939531280))) (node (node (node (lf 13355835527) (lf 1116988373153112110) (lf 13355835527) (lf 13355835527)) (node (lf 135802102669479) (lf 783720899605282860) (lf 135802102669479) (lf 135802102669479)) (node (lf 1925349) (lf 16376389748) (lf 1925349) (lf 1925349)) (node (lf 2105597) (lf 15838576744) (lf 2105597) (lf 2105597))) (node (node (lf 10134659219) (lf 1135020368882270286) (lf 10134659219) (lf 10134659219)) (node (lf 109964384813188) (lf 8855247898978539700270) (lf 109964384813188) (lf 109964384813188)) (node (lf 62129722466349) (lf 91268592222216) (lf 62129722466349) (lf 62129722466349)) (node (lf 3326269) (lf 1098997070428012626) (lf 3326269) (lf 3326269))) (node (node (lf 778263) (lf 927837185984806928) (lf 778263) (lf 778263)) (node (lf 59929625468941) (lf 1135006070466150452) (lf 59929625468941) (lf 59929625468941)) (node (lf 68727597867123) (lf 8117450174931155845132) (lf 68727597867123) (lf 68727597867123)) (lf 3441009)) (node (node (lf 129753983303820) (lf 981880382318559256) (lf 129753983303820) (lf 129753983303820)) (node (lf 118211661586583) (lf 1135043453861691476) (lf 118211661586583) (lf 118211661586583)) (node (lf 8255135803) (lf 107763548586026) (lf 8255135803) (lf 8255135803)) (lf 98966985670680))) (node (node (node (lf 109960357789828) (lf 878304194132918326) (lf 109960357789828) (lf 109960357789828)) (node (lf 8120639513) (lf 819749695282135084) (lf 8120639513) (lf 8120639513)) (node (lf 7852597349) (lf 120952655151164) (lf 7852597349) (lf 7852597349)) (node (lf 3326221) (lf 8117477220718175928376) (lf 3326221) (lf 3326221))) (node (node (lf 98966046916740) (lf 119859854442586) (lf 98966046916740) (lf 98966046916740)) (node (lf 118211393151111) (lf 927837187193028654) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584211051) (lf 8707610875103090622472) (lf 7584211051) (lf 7584211051)) (lf 3162443)) (node (node (lf 1368227) (lf 100061195714576) (lf 1368227) (lf 1368227)) (node (lf 16107815112) (lf 102260219150394) (lf 16107815112) (lf 16107815112)) (node (lf 136905641205941) (lf 91269397528596) (lf 136905641205941) (lf 136905641205941)) (lf 3539321)) (node (node (lf 16174669997) (lf 1135007169977434136) (lf 16174669997) (lf 16174669997)) (node (lf 51133398278219) (lf 945830694914506760) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658419804) (lf 129754318340146) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 10939531288))))) (node (node (node (node (node (lf 90117) (lf 131954482479128) (lf 90117) (lf 90117)) (node (lf 32439284441139) (lf 1080966172666970136) (lf 32439284441139) (lf 32439284441139)) (node (lf 104576584825608357357895706) (lf 9396019212) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245805) (lf 111063023042616) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 5033271307) (lf 981891933365026870) (lf 5033271307) (lf 5033271307)) (node (lf 136351858475188) (lf 9150404810258172526636) (lf 136351858475188) (lf 136351858475188)) (node (lf 16443613413) (lf 122610043617348) (lf 16443613413) (lf 16443613413)) (node (lf 3522833) (lf 990899676335603772) (lf 3522833) (lf 3522833))) (node (node (lf 5838659603) (lf 131952334995552) (lf 5838659603) (lf 5838659603)) (node (lf 8486466154191170060422) (lf 95663954755630) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927727) (lf 118756383096840) (lf 7449927727) (lf 7449927727)) (lf 3342667)) (node (node (lf 100617059360903) (lf 109956263641104) (lf 100617059360903) (lf 100617059360903)) (node (lf 1966280) (lf 109956800544840) (lf 1966280) (lf 1966280)) (node (lf 1117027414004498612) (lf 107762072190996) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 3473789))) (node (node (node (lf 1597579) (lf 963877534184423468) (lf 1597579) (lf 1597579)) (node (lf 33538930286643) (lf 1135020364117164056) (lf 33538930286643) (lf 33538930286643)) (node (lf 53332555817037) (lf 990873288258060308) (lf 53332555817037) (lf 53332555817037)) (node (lf 1007735) (lf 115461874925636) (lf 1007735) (lf 1007735))) (node (node (lf 9887797121270329483274) (lf 1080966176089964602) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 68723570810925) (lf 981879282807177260) (lf 68723570810925) (lf 68723570810925)) (node (lf 8121032807) (lf 1062960569982378058) (lf 8121032807) (lf 8121032807)) (node (lf 3162411) (lf 972892981386952772) (lf 3162411) (lf 3162411))) (node (node (lf 3959644179) (lf 109955994812432) (lf 3959644179) (lf 3959644179)) (node (lf 972888033719779464) (lf 837768491838160948) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1657386792662171752) (lf 1062968268442927112) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3490135)) (node (node (lf 90068884532266470469812234) (lf 119853210615824) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 981902380672499858) (lf 131948912214092) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577781943) (lf 7748515297854340235284) (lf 16577781943) (lf 16577781943)) (lf 100066497314832))) (node (node (node (lf 13221666949) (lf 927848737299611694) (lf 13221666949) (lf 13221666949)) (node (lf 134152566751380) (lf 136347495694360) (lf 134152566751380) (lf 134152566751380)) (node (lf 1827035) (lf 14093639762) (lf 1827035) (lf 1827035)) (node (lf 1958111) (lf 120960372670546) (lf 1958111) (lf 1958111))) (node (node (lf 13892706439) (lf 13087014988) (lf 13892706439) (lf 13892706439)) (node (lf 1728707) (lf 8855419034664868462636) (lf 1728707) (lf 1728707)) (node (lf 15906726059) (lf 76974940848136) (lf 15906726059) (lf 15906726059)) (node (lf 3359031) (lf 8117513259410799607882) (lf 3359031) (lf 3359031))) (node (node (lf 10335977612) (lf 94563637493776) (lf 10335977612) (lf 10335977612)) (node (lf 1053962173196812426) (lf 981883680853753908) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577896691) (lf 14496661516) (lf 16577896691) (lf 16577896691)) (lf 3228003)) (node (node (lf 59927477723179) (lf 1080958476085461016) (lf 59927477723179) (lf 59927477723179)) (node (lf 1761367) (lf 981897974907617358) (lf 1761367) (lf 1761367)) (node (lf 136905641107641) (lf 11140562982) (lf 136905641107641) (lf 136905641107641)) (lf 131954482479120))) (node (node (node (lf 1122313) (lf 878301994975412276) (lf 1122313) (lf 1122313)) (node (lf 1107986125593821334) (lf 7379508371979579588652) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1990887) (lf 1062942977796333610) (lf 1990887) (lf 1990887)) (node (lf 3187075) (lf 7748515307749944885286) (lf 3187075) (lf 3187075))) (node (node (lf 14161207443) (lf 131954482479188) (lf 14161207443) (lf 14161207443)) (node (lf 98531217821735768226848834) (lf 9297978763947629002798) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 139104127639725) (lf 107761266884616) (lf 139104127639725) (lf 139104127639725)) (node (lf 3260741) (lf 1098999269853921372) (lf 3260741) (lf 3260741))) (node (node (lf 1269903) (lf 1135002771930857488) (lf 1269903) (lf 1269903)) (node (lf 12322920488879339945998) (lf 100062001201206) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 68727597867061) (lf 8117477196528920117260) (lf 68727597867061) (lf 68727597867061)) (lf 3424627)) (node (node (lf 11745452199) (lf 819754091852234776) (lf 11745452199) (lf 11745452199)) (node (lf 9076798002144061571222) (lf 1117012562409160794) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846315739) (lf 129753781469226) (lf 16846315739) (lf 16846315739)) (lf 102265520603160)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878297596391964716) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 92487031319405306755432466) (lf 1135017065582231576) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 138003542139083) (lf 891789698409218060) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224719069) (lf 129754720993336) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 11476770955) (lf 1080971125167358006) (lf 11476770955) (lf 11476770955)) (node (lf 94905178124558541550600218) (lf 8855274919476792344620) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047274567) (lf 1062972120760156228) (lf 7047274567) (lf 7047274567)) (node (lf 3375385) (lf 1098993765584617532) (lf 3375385) (lf 3375385))) (node (node (lf 12282159239) (lf 138549404860512) (lf 12282159239) (lf 12282159239)) (node (lf 40136939708425) (lf 8855401021365870575662) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194319) (lf 8707745983091911983112) (lf 16175194319) (lf 16175194319)) (lf 3457359)) (node (node (lf 1035923583015338118) (lf 6443073552) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 63228026200147) (lf 1080973869248577608) (lf 63228026200147) (lf 63228026200147)) (node (lf 8121147507) (lf 14496727060) (lf 8121147507) (lf 8121147507)) (lf 3408255))) (node (node (node (lf 1089541) (lf 107213927219244) (lf 1089541) (lf 1089541)) (node (lf 64325524299827) (lf 131948912214040) (lf 64325524299827) (lf 64325524299827)) (node (lf 68725718605901) (lf 14966636582) (lf 68725718605901) (lf 68725718605901)) (node (lf 974943) (lf 129755526299716) (lf 974943) (lf 974943))) (node (node (lf 11610988677) (lf 1135014320964337722) (lf 11610988677) (lf 11610988677)) (node (lf 516151) (lf 1135001672419475500) (lf 516151) (lf 516151)) (node (lf 66528037642313) (lf 122610043732050) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375405) (lf 990910678431400004) (lf 3375405) (lf 3375405))) (node (node (lf 1269899) (lf 117653515730960) (lf 1269899) (lf 1269899)) (node (lf 50033081278475) (lf 900818887963639860) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175194349) (lf 81373255860236) (lf 16175194349) (lf 16175194349)) (lf 3244381)) (node (node (lf 102815948431499) (lf 1135039055815114768) (lf 102815948431499) (lf 102815948431499)) (node (lf 51132995625029) (lf 117654187327564) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528306077753) (lf 7748542319452104507412) (lf 66528306077753) (lf 66528306077753)) (lf 10939367440))) (node (node (node (lf 4764803079) (lf 981891932828155950) (lf 4764803079) (lf 4764803079)) (node (lf 93696104730989123407855654) (lf 1135043453861691416) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1585320401457348640) (lf 14764728412) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 8658067569) (lf 14765719644) (lf 8658067569) (lf 8658067569))) (node (node (lf 1224996691971784716) (lf 113262784577614) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 46734412128261) (lf 1135001672419639340) (lf 46734412128261) (lf 46734412128261)) (node (lf 16846250155) (lf 630578721601978376) (lf 16846250155) (lf 16846250155)) (node (lf 3522871) (lf 1062968272872112202) (lf 3522871) (lf 3522871))) (node (node (lf 14765162636) (lf 1080958476085461008) (lf 14765162636) (lf 14765162636)) (node (lf 42336231399437) (lf 1135006070466052148) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577880275) (lf 7231889365801174908940) (lf 16577880275) (lf 16577880275)) (lf 3244397)) (node (node (lf 1351139265865949226) (lf 819750793317302296) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 103367511432038389123694614) (lf 119853210615892) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1121531563521802424) (lf 14496874534) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 94560953065496))) (node (node (node (lf 1140924421) (lf 963869287243235380) (lf 1140924421) (lf 1140924421)) (node (lf 66524279136309) (lf 7896017206044386557996) (lf 66524279136309) (lf 66524279136309)) (node (lf 1925315) (lf 1062947375842844722) (lf 1925315) (lf 1925315)) (node (lf 3293443) (lf 1062968270456193062) (lf 3293443) (lf 3293443))) (node (node (lf 7748434236364146507923) (lf 981902379597906006) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 98531217821735768159698950) (lf 900815589428756526) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1135039063399416036) (lf 120955406614536) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3211591) (lf 1099008059235991656) (lf 3211591) (lf 3211591))) (node (node (lf 122056126677134) (lf 98961147199504) (lf 122056126677134) (lf 122056126677134)) (node (lf 13893197967) (lf 100062001266742) (lf 13893197967) (lf 13893197967)) (node (lf 112434528969722038816768052) (lf 9002956940865608237068) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3342709)) (node (node (lf 16040452263) (lf 98962489376792) (lf 16040452263) (lf 16040452263)) (node (lf 136354006221000) (lf 666607518017028104) (lf 136354006221000) (lf 136354006221000)) (node (lf 16846119099) (lf 107764085456946) (lf 16846119099) (lf 16846119099)) (lf 113262784528408)))) (node (node (node (node (lf 1335429) (lf 837764099630121004) (lf 1335429) (lf 1335429)) (node (lf 102816485367955) (lf 119852807847960) (lf 102816485367955) (lf 102816485367955)) (node (lf 138003407790235) (lf 76972794044428) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153060609606975724) (lf 14093533244) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 11476885643) (lf 107214866579514) (lf 11476885643) (lf 11476885643)) (node (lf 138001260044443) (lf 7896107278036934131756) (lf 138001260044443) (lf 138001260044443)) (node (lf 16040911015) (lf 990900776048754758) (lf 16040911015) (lf 16040911015)) (node (lf 3359007) (lf 972886384317087812) (lf 3359007) (lf 3359007))) (node (node (lf 31337759285257) (lf 1135039058432458864) (lf 31337759285257) (lf 31337759285257)) (node (lf 13490512069) (lf 1116988373153349678) (lf 13490512069) (lf 13490512069)) (node (lf 16040911055) (lf 972888579313844232) (lf 16040911055) (lf 16040911055)) (lf 3227987)) (node (node (lf 7046897703) (lf 113256140750864) (lf 7046897703) (lf 7046897703)) (node (lf 102158438020456222141603906) (lf 1135017065582428232) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7986667575) (lf 134150351650836) (lf 7986667575) (lf 7986667575)) (lf 3539327))) (node (node (node (lf 1409392645) (lf 1135014320024813612) (lf 1409392645) (lf 1409392645)) (node (lf 64325255864341) (lf 117654187327512) (lf 64325255864341) (lf 64325255864341)) (node (lf 68725718556749) (lf 14966784056) (lf 68725718556749) (lf 68725718556749)) (node (lf 2105591) (lf 134153707094086) (lf 2105591) (lf 2105591))) (node (node (lf 1140973575) (lf 1117002671837872200) (lf 1140973575) (lf 1140973575)) (node (lf 1597507) (lf 981879282807242796) (lf 1597507) (lf 1597507)) (node (lf 1925227) (lf 120960775348316) (lf 1925227) (lf 1925227)) (node (lf 3359023) (lf 8707854102468317904964) (lf 3359023) (lf 3359023))) (node (node (lf 14698111123) (lf 136347495104528) (lf 14698111123) (lf 14698111123)) (node (lf 99740291233316286277107722) (lf 963869282075770932) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 17248952557) (lf 93467883945996) (lf 17248952557) (lf 17248952557)) (lf 3408225)) (node (node (lf 129205167055019) (lf 837764092583575576) (lf 129205167055019) (lf 129205167055019)) (node (lf 46734814781461) (lf 136347495694412) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872496543863466164280) (lf 8117513229723985657876) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 117660831105040))) (node (node (node (lf 11208302727) (lf 1080971124630487086) (lf 11208302727) (lf 11208302727)) (node (lf 101717107957911) (lf 783720898263105580) (lf 101717107957911) (lf 101717107957911)) (node (lf 942181) (lf 15838576735) (lf 942181) (lf 942181)) (node (lf 8657969249) (lf 14764802140) (lf 8657969249) (lf 8657969249))) (node (node (lf 5570207763) (lf 113262784675918) (lf 5570207763) (lf 5570207763)) (node (lf 97926681115943859833552900) (lf 810743595539005486) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 68726792478797) (lf 7748299118475156291592) (lf 68726792478797) (lf 68726792478797)) (node (lf 3178813) (lf 1062960569982451786) (lf 3178813) (lf 3178813))) (node (node (lf 221207) (lf 819750793317302288) (lf 221207) (lf 221207)) (node (lf 59929625468997) (lf 9150566944242804670516) (lf 59929625468997) (lf 59929625468997)) (node (lf 16309182643) (lf 990868890009960460) (lf 16309182643) (lf 16309182643)) (lf 3285391)) (node (node (lf 15906218155) (lf 927837185984806936) (lf 15906218155) (lf 15906218155)) (node (lf 135804250415303) (lf 138546787385428) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389615707) (lf 134151559610406) (lf 8389615707) (lf 8389615707)) (lf 95660598911000))) (node (node (node (lf 4899086345) (lf 1135006073083625524) (lf 4899086345) (lf 4899086345)) (node (lf 3825639449) (lf 9150395803058917769260) (lf 3825639449) (lf 3825639449)) (node (lf 8929278100447367282850) (lf 111057050353724) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3383707) (lf 1062947375842558002) (lf 3383707) (lf 3383707))) (node (node (lf 10182981059645083369476) (lf 1080981571400237142) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 127008023060679) (lf 1116988373153185838) (lf 127008023060679) (lf 127008023060679)) (node (lf 1135037413930598572) (lf 6272640657369000624136) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3342663)) (node (node (lf 319523) (lf 1080962874132037648) (lf 319523) (lf 319523)) (node (lf 113813078204559) (lf 9150666024534118629430) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104664576181) (lf 8707854071681992327180) (lf 139104664576181) (lf 139104664576181)) (lf 3449251)) (node (node (lf 131403384938639) (lf 100062001020952) (lf 131403384938639) (lf 131403384938639)) (node (lf 136354006221000) (lf 882780300131205128) (lf 136354006221000) (lf 136354006221000)) (node (lf 68727329366077) (lf 14496972850) (lf 68727329366077) (lf 68727329366077)) (lf 117658683621400)))) (node (node (node (node (lf 1335431) (lf 107213927055404) (lf 1335431) (lf 1335431)) (node (lf 8929043885775664726162) (lf 138546787221528) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9224371956933029609626) (lf 891794096455729172) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609204256988) (lf 15838576700) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1155085) (lf 963877535123947578) (lf 1155085) (lf 1155085)) (node (lf 137451504222362) (lf 9150485875051465343020) (lf 137451504222362) (lf 137451504222362)) (node (lf 1108016365720617126) (lf 1004418179181199434) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3375401) (lf 8117477227315245695044) (lf 3375401) (lf 3375401))) (node (node (lf 10330428896601853558792) (lf 95660598820880) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 14564270277) (lf 9298276001523035996206) (lf 14564270277) (lf 14564270277)) (node (lf 1974385) (lf 8707809033486695284744) (lf 1974385) (lf 1974385)) (lf 3424597)) (node (node (lf 1333122668064718856) (lf 6443139088) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 102158438020456222074355730) (lf 1135020364117164108) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130743) (lf 7748434233061047418900) (lf 16712130743) (lf 16712130743)) (lf 95668450738192))) (node (node (node (lf 10000343173) (lf 878301994572759086) (lf 10000343173) (lf 10000343173)) (node (lf 134702322573461) (lf 119853210615832) (lf 134702322573461) (lf 134702322573461)) (node (lf 794719) (lf 13288333382) (lf 794719) (lf 794719)) (node (lf 2056431) (lf 13556842570) (lf 2056431) (lf 2056431))) (node (node (lf 5301985295) (lf 13086916684) (lf 5301985295) (lf 5301985295)) (node (lf 680003) (lf 1135001672419541036) (lf 680003) (lf 680003)) (node (lf 7181262891) (lf 134155385634932) (lf 7181262891) (lf 7181262891)) (node (lf 3506479) (lf 118760544206918) (lf 3506479) (lf 3506479))) (node (node (lf 10403094669) (lf 819749693805658128) (lf 10403094669) (lf 10403094669)) (node (lf 129206509461643) (lf 1116991671688069172) (lf 129206509461643) (lf 129206509461643)) (node (lf 7852679251) (lf 107761535320076) (lf 7852679251) (lf 7852679251)) (lf 3514795)) (node (node (lf 8633913990596238000266) (lf 94563637493784) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 64327672045589) (lf 1135043453861691468) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905775554745) (lf 9003074038853966594068) (lf 136905775554745) (lf 136905775554745)) (lf 13087014928))) (node (node (node (lf 11208417415) (lf 1116999921649516590) (lf 11208417415) (lf 11208417415)) (node (lf 135802102669463) (lf 9150368781461153497132) (lf 135802102669463) (lf 135802102669463)) (node (lf 1990885) (lf 91266445205542) (lf 1990885) (lf 1990885)) (node (lf 17249018097) (lf 16375513192) (lf 17249018097) (lf 17249018097))) (node (node (lf 10403094675) (lf 117660831105108) (lf 10403094675) (lf 10403094675)) (node (lf 1026930679425286276) (lf 9150395804158429397038) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 68726792233005) (lf 93467615510536) (lf 68726792233005) (lf 68726792233005)) (node (lf 3350935) (lf 8707854110164899299410) (lf 3350935) (lf 3350935))) (node (node (lf 516111) (lf 95663149137936) (lf 516111) (lf 516111)) (node (lf 12249124504285601153092) (lf 9150666023434607001652) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 66528306159701) (lf 8707745985290935238668) (lf 66528306159701) (lf 66528306159701)) (lf 3457393)) (node (node (lf 1433647) (lf 95663954444312) (lf 1433647) (lf 1433647)) (node (lf 135804116164759) (lf 981902372954128470) (lf 135804116164759) (lf 135804116164759)) (node (lf 16980599027) (lf 115460130095146) (lf 16980599027) (lf 16980599027)) (lf 107214463729688))) (node (node (node (lf 109960357789828) (lf 107214598144054) (lf 109960357789828) (lf 109960357789828)) (node (lf 12416639157) (lf 819749695819005996) (lf 12416639157) (lf 12416639157)) (node (lf 7047258181) (lf 129749620613180) (lf 7047258181) (lf 7047258181)) (node (lf 3375377) (lf 1062950674377801784) (lf 3375377) (lf 3375377))) (node (node (lf 1237015) (lf 1080983768276009050) (lf 1237015) (lf 1237015)) (node (lf 127008023044231) (lf 8855364992568851546158) (lf 127008023044231) (lf 127008023044231)) (node (lf 7584211047) (lf 765686710423339016) (lf 7584211047) (lf 7584211047)) (lf 3195211)) (node (node (lf 1400995) (lf 1080963973643681808) (lf 1400995) (lf 1400995)) (node (lf 1687752) (lf 102261024456762) (lf 1687752) (lf 1687752)) (node (lf 139104664461493) (lf 93468420816916) (lf 139104664461493) (lf 139104664461493)) (lf 3187075)) (node (node (lf 1974447) (lf 900822184887795736) (lf 1974447) (lf 1974447)) (node (lf 67626072694859) (lf 118756383383560) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792889672658419772) (lf 134152364916786) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 13087014936))))) (node (node (node (node (node (lf 155653) (lf 136350381572120) (lf 155653) (lf 155653)) (node (lf 30240126951443) (lf 109956263641112) (lf 30240126951443) (lf 30240126951443)) (node (lf 121510733439179) (lf 14966423564) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067245789) (lf 14497022008) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 5033517067) (lf 100066497658934) (lf 5033517067) (lf 5033517067)) (node (lf 1531963) (lf 9297978762848117375020) (lf 1531963) (lf 1531963)) (node (lf 15906676933) (lf 990899676537126980) (lf 15906676933) (lf 15906676933)) (node (lf 3522835) (lf 1098986069003108412) (lf 3522835) (lf 3522835))) (node (node (lf 5838921751) (lf 131954482479200) (lf 5838921751) (lf 5838921751)) (node (lf 8486466157489704943750) (lf 1080959575597416494) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449731119) (lf 7453367386077380771848) (lf 7449731119) (lf 7449731119)) (lf 3391821)) (node (node (lf 127005875364007) (lf 109956800512016) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728595) (lf 109957605851208) (lf 1728595) (lf 1728595)) (node (lf 1135041812513980596) (lf 108861583835156) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 3506557))) (node (node (node (lf 1335443) (lf 981879287706239020) (lf 1335443) (lf 1335443)) (node (lf 31339638579221) (lf 117653516222488) (lf 31339638579221) (lf 31339638579221)) (node (lf 68725987057755) (lf 81370840555540) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007727) (lf 14497120324) (lf 1007727) (lf 1007727))) (node (node (lf 9887797121270128132100) (lf 1080971125435793466) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1423171021246464044) (lf 94564443062316) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 66528037642341) (lf 1062972121162809418) (lf 66528037642341) (lf 66528037642341)) (node (lf 3244331) (lf 8117513256112264724548) (lf 3244331) (lf 3244331))) (node (node (lf 6107127827) (lf 5100470288) (lf 6107127827) (lf 6107127827)) (node (lf 1663051) (lf 837768492375031860) (lf 1663051) (lf 1663051)) (node (lf 1657395039200723052) (lf 990866691792273416) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3359067)) (node (node (lf 90068884532267569981440010) (lf 1135026961187029008) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1089988771729391762) (lf 136347495596108) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577650871) (lf 972885281584218132) (lf 16577650871) (lf 16577650871)) (lf 107214597963792))) (node (node (node (lf 882786900221427845) (lf 107214061338670) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 134152768102548) (lf 138546787385368) (lf 134152768102548) (lf 134152768102548)) (node (lf 1827031) (lf 14966997074) (lf 1827031) (lf 1827031)) (node (lf 1153058960071049438) (lf 14093713490) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 13892968591) (lf 131954482479180) (lf 13892968591) (lf 13892968591)) (node (lf 1613893) (lf 9298140892434703007788) (lf 1613893) (lf 1613893)) (node (lf 16040943819) (lf 6567671468958578475016) (lf 16040943819) (lf 16040943819)) (node (lf 3424567) (lf 8707809069770579001418) (lf 3424567) (lf 3424567))) (node (node (lf 120956615032972) (lf 963864884028997648) (lf 120956615032972) (lf 120956615032972)) (node (lf 8634058124478159274122) (lf 98962489638964) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846332147) (lf 9396092940) (lf 16846332147) (lf 16846332147)) (lf 3309923)) (node (node (lf 59926403964941) (lf 1116987273641295896) (lf 59926403964941) (lf 59926403964941)) (node (lf 12618104422856248672326) (lf 1117005965339394126) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 141303956054201) (lf 107763280150566) (lf 141303956054201) (lf 141303956054201)) (lf 136350381572112))) (node (node (node (lf 1140924423) (lf 837768497676632116) (lf 1140924423) (lf 1140924423)) (node (lf 1515577) (lf 810742496027377708) (lf 1515577) (lf 1515577)) (node (lf 1892547) (lf 909824987639660594) (lf 1892547) (lf 1892547)) (node (lf 3195139) (lf 972885282792177702) (lf 3195139) (lf 3195139))) (node (node (lf 12013756563) (lf 136352529055828) (lf 12013756563) (lf 12013756563)) (node (lf 98530627489893313900199942) (lf 837765193840148526) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 139104396091621) (lf 111059801817096) (lf 139104396091621) (lf 139104396091621)) (node (lf 3293509) (lf 129756868477032) (lf 3293509) (lf 3293509))) (node (node (lf 1826971) (lf 819754091852234768) (lf 1826971) (lf 1826971)) (node (lf 12322920488879339913230) (lf 1080963973643862070) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 66528305913909) (lf 8707773006888699510796) (lf 66528305913909) (lf 66528305913909)) (lf 3178869)) (node (node (lf 11745452175) (lf 900818886352863256) (lf 11745452175) (lf 11745452175)) (node (lf 9076798002144061472918) (lf 1135039055815114848) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846315707) (lf 134151828045866) (lf 16846315707) (lf 16846315707)) (lf 107214866432024)))) (node (node (node (node (lf 1106053) (lf 810742501865848876) (lf 1106053) (lf 1106053)) (node (lf 102816619602099) (lf 113254932774936) (lf 102816619602099) (lf 102816619602099)) (node (lf 121510733373595) (lf 1004413776973873164) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304224653533) (lf 134152767569976) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 13624254603) (lf 1116992774085738550) (lf 13624254603) (lf 13624254603)) (node (lf 102816351084699) (lf 9150422824656682041388) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047274535) (lf 909835982755938374) (lf 7047274535) (lf 7047274535)) (node (lf 3424537) (lf 14496366652) (lf 3424537) (lf 3424537))) (node (node (lf 14429642887) (lf 138551552344160) (lf 14429642887) (lf 14429642887)) (node (lf 57729259986953) (lf 9150548926545760272430) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175194287) (lf 9002893888271801679880) (lf 16175194287) (lf 16175194287)) (lf 3490127)) (node (node (lf 1035927981061849222) (lf 131948912148496) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 50033483997203) (lf 8043744296414825070664) (lf 50033483997203) (lf 50033483997203)) (node (lf 8121147495) (lf 120956211920916) (lf 8121147495) (lf 8121147495)) (lf 3441023))) (node (node (node (lf 872488965) (lf 1116987276527599660) (lf 872488965) (lf 872488965)) (node (lf 64324987412501) (lf 136347495596056) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332555767885) (lf 14966669354) (lf 53332555767885) (lf 53332555767885)) (node (lf 909407) (lf 134153572876356) (lf 909407) (lf 909407))) (node (node (lf 94567463469188) (lf 109956263641123) (lf 94567463469188) (lf 94567463469188)) (node (lf 516143) (lf 927836087681400876) (lf 516143) (lf 516143)) (node (lf 8121098345) (lf 990907373118521426) (lf 8121098345) (lf 8121098345)) (node (lf 3391789) (lf 118760409989188) (lf 3391789) (lf 3391789))) (node (node (lf 1532059) (lf 119852807421968) (lf 1532059) (lf 1532059)) (node (lf 99740291233317385855918146) (lf 9298059832039456702516) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175194349) (lf 666609714691473420) (lf 16175194349) (lf 16175194349)) (lf 3277149)) (node (node (lf 129205167038635) (lf 783720896249823256) (lf 129205167038635) (lf 129205167038635)) (node (lf 64327672045651) (lf 119853210615884) (lf 64327672045651) (lf 64327672045651)) (node (lf 13872528070710259515496) (lf 972888580119150612) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 13086851088))) (node (node (node (lf 4765048839) (lf 95668451147822) (lf 4765048839) (lf 4765048839)) (node (lf 93696104730989123407855638) (lf 6641611587432091074604) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12987084341976450695200) (lf 14967079004) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067553) (lf 1769576) (lf 8658067553) (lf 8658067553))) (node (node (lf 1224996691971784712) (lf 963883583041880142) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 97926090784102505085681668) (lf 9150666019036560490540) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15772246187) (lf 8707493781512778776584) (lf 15772246187) (lf 15772246187)) (node (lf 3359035) (lf 1098997069891141706) (lf 3359035) (lf 3359035))) (node (node (lf 270359) (lf 1116987273641295888) (lf 270359) (lf 270359)) (node (lf 59929625469003) (lf 963869282746941492) (lf 59929625469003) (lf 59929625469003)) (node (lf 16577880243) (lf 8707628891700623392780) (lf 16577880243) (lf 16577880243)) (lf 3260781)) (node (node (lf 1351139264859291660) (lf 837765192095219736) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 119311441748167) (lf 1080983764853276756) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153058410315055288) (lf 120957419880486) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 94568939094040))) (node (node (node (lf 1677795333) (lf 981883685752750132) (lf 1677795333) (lf 1677795333)) (node (lf 3825655833) (lf 8043591158634331406380) (lf 3825655833) (lf 3825655833)) (node (lf 1925283) (lf 891813887665029176) (lf 1925283) (lf 1925283)) (node (lf 3318163) (lf 9003001991155533185062) (lf 3318163) (lf 3318163))) (node (node (lf 1220629) (lf 117658683703382) (lf 1220629) (lf 1220629)) (node (lf 118211393167559) (lf 9150485876150976970798) (lf 118211393167559) (lf 118211393167559)) (node (lf 9298240007368016167084) (lf 9127657480) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3227975)) (node (node (lf 2214797329) (lf 927840484519739408) (lf 2214797329) (lf 2214797329)) (node (lf 16040714439) (lf 1080963973643927606) (lf 16040714439) (lf 16040714439)) (node (lf 112434676543674628493180980) (lf 990910674673303564) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 3252619)) (node (node (lf 16040452239) (lf 1080962874132037656) (lf 16040452239) (lf 16040452239)) (node (lf 14564376776) (lf 9127583752) (lf 14564376776) (lf 14564376776)) (node (lf 9298289549712696230074) (lf 108863597101106) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 10939432984)))) (node (node (node (node (lf 1597573) (lf 878304193461829676) (lf 1597573) (lf 1597573)) (node (lf 133603213631667) (lf 6443073560) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956933029675210) (lf 1062972117002059788) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609606975708) (lf 1769532) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 13624369291) (lf 927848738104918074) (lf 13624369291) (lf 13624369291)) (node (lf 102816283967642) (lf 8043681230626878980140) (lf 102816283967642) (lf 102816283967642)) (node (lf 16577781959) (lf 108858631249990) (lf 16577781959) (lf 16577781959)) (node (lf 3440927) (lf 8707755023276515573828) (lf 3440927) (lf 3440927))) (node (node (lf 84626873552489231146975240) (lf 1135039060579942512) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 119310502125765) (lf 1135002771931267118) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911023) (lf 909801898499457032) (lf 16040911023) (lf 16040911023)) (lf 3277139)) (node (node (lf 7046750217) (lf 1080977167783411728) (lf 7046750217) (lf 7046750217)) (node (lf 102157552558725185994768402) (lf 9298276015816687157320) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130803) (lf 7231871355800711905300) (lf 16712130803) (lf 16712130803)) (lf 10938941456))) (node (node (node (lf 4630618117) (lf 810743601377476654) (lf 4630618117) (lf 4630618117)) (node (lf 64325524299797) (lf 1080981565829988376) (lf 64325524299797) (lf 64325524299797)) (node (lf 105181121531399715726983244) (lf 1826876) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2105583) (lf 115462277578826) (lf 2105583) (lf 2105583))) (node (node (lf 3154255887) (lf 1135017070347386952) (lf 3154255887) (lf 3154255887)) (node (lf 565315) (lf 94564443127852) (lf 565315) (lf 565315)) (node (lf 7449976939) (lf 14496366687) (lf 7449976939) (lf 7449976939)) (node (lf 3408175) (lf 9003002007648207601732) (lf 3408175) (lf 3408175))) (node (node (lf 12550627467) (lf 138546786795536) (lf 12550627467) (lf 12550627467)) (node (lf 99740291233317385788735498) (lf 981883680853688372) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974509) (lf 97865930522636) (lf 1974509) (lf 1974509)) (lf 3440993)) (node (node (lf 6862972516324592599178) (lf 900814488306286616) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 64327135158293) (lf 138546787385420) (lf 64327135158293) (lf 64327135158293)) (node (lf 13872528070710259417144) (lf 9002956945263654748180) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 119857706909712))) (node (node (node (lf 13355786375) (lf 1116988373152940067) (lf 13355786375) (lf 13355786375)) (node (lf 135802102669491) (lf 7600842279266732589100) (lf 135802102669491) (lf 135802102669491)) (node (lf 106994141370981130044981282) (lf 15839518828) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050873) (lf 129757136912476) (lf 17249050873) (lf 17249050873))) (node (node (lf 5570453523) (lf 1080977173353726030) (lf 5570453523) (lf 5570453523)) (node (lf 125907571875973) (lf 810743596075876398) (lf 125907571875973) (lf 125907571875973)) (node (lf 68727060930637) (lf 972858892499451912) (lf 68727060930637) (lf 68727060930637)) (node (lf 3277117) (lf 9003074068540780544074) (lf 3277117) (lf 3277117))) (node (node (lf 221199) (lf 900815587817930768) (lf 221199) (lf 221199)) (node (lf 51132458639373) (lf 1080962874132398132) (lf 51132458639373) (lf 51132458639373)) (node (lf 9224480056519836713138) (lf 7453367388276404027404) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3375473)) (node (node (lf 130303739125901) (lf 95663149137944) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311441649815) (lf 1117024657037197396) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389615675) (lf 101166478721066) (lf 8389615675) (lf 8389615675)) (lf 95668450738200))) (node (node (node (lf 4899151881) (lf 1135014320561684532) (lf 4899151881) (lf 4899151881)) (node (lf 8120639541) (lf 9297969755648862617644) (lf 8120639541) (lf 8120639541)) (node (lf 1876069) (lf 115455096930364) (lf 1876069) (lf 1876069)) (node (lf 3178765) (lf 9002956961756329164850) (lf 3178765) (lf 3178765))) (node (node (lf 12147925139) (lf 1117010366271782998) (lf 12147925139) (lf 12147925139)) (node (lf 118210990497927) (lf 1135002771931103278) (lf 118210990497927) (lf 118210990497927)) (node (lf 1135039063399366828) (lf 6567788562548890320904) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3424585)) (node (node (lf 352291) (lf 1116991671687872528) (lf 352291) (lf 352291)) (node (lf 8781650092016033906830) (lf 9298239977124063477814) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104933028069) (lf 9003001976861882023948) (lf 139104933028069) (lf 139104933028069)) (lf 3473785)) (node (node (lf 1071952929991475342) (lf 1080963973643681816) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16644776136) (lf 891787499385962504) (lf 16644776136) (lf 16644776136)) (node (lf 68727329235005) (lf 120958225186866) (lf 68727329235005) (lf 68727329235005)) (lf 119857706909720)))) (node (node (node (node (lf 1597575) (lf 927848737165393964) (lf 1597575) (lf 1597575)) (node (lf 8929061900174174208146) (lf 113255335444504) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9224371956382669815962) (lf 909808494965243924) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056887) (lf 16375513148) (lf 1056887) (lf 1056887))) (node (node (lf 42332338626571) (lf 981891933633462330) (lf 42332338626571) (lf 42332338626571)) (node (lf 33539064504365) (lf 927836086473424940) (lf 33539064504365) (lf 33539064504365)) (node (lf 66528037642343) (lf 118760812568650) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424553) (lf 909834883848290372) (lf 3424553) (lf 3424553))) (node (node (lf 10330428900450345598984) (lf 98959536357392) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 13490495625) (lf 819754093328646196) (lf 13490495625) (lf 13490495625)) (node (lf 70926084186217) (lf 9002956938666584981512) (lf 70926084186217) (lf 70926084186217)) (lf 3359063)) (node (node (lf 1400875) (lf 131948912214032) (lf 1400875) (lf 1400875)) (node (lf 133605361377491) (lf 117653516222540) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880279) (lf 9002812830075578630164) (lf 16577880279) (lf 16577880279)) (lf 107214061027344))) (node (node (node (lf 13221568645) (lf 837765199141748782) (lf 13221568645) (lf 13221568645)) (node (lf 134702591025301) (lf 1080983764853276696) (lf 134702591025301) (lf 134702591025301)) (node (lf 778331) (lf 14966898758) (lf 778331) (lf 778331)) (node (lf 2056415) (lf 129755928952906) (lf 2056415) (lf 2056415))) (node (node (lf 11745222795) (lf 117660831105100) (lf 11745222795) (lf 11745222795)) (node (lf 1614019) (lf 963864884700430380) (lf 1614019) (lf 1614019)) (node (lf 16040960235) (lf 120953259155548) (lf 16040960235) (lf 16040960235)) (node (lf 3162419) (lf 1062968272603676742) (lf 3162419) (lf 3162419))) (node (node (lf 14832328853) (lf 900814488306286608) (lf 14832328853) (lf 14832328853)) (node (lf 1053962173398212802) (lf 1135006070465986612) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7852679219) (lf 108861046964236) (lf 7852679219) (lf 7852679219)) (lf 3539297)) (node (node (lf 8633913991695749628042) (lf 963864884028997656) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327135043605) (lf 113256140800078) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775325369) (lf 93469628776486) (lf 136905775325369) (lf 136905775325369)) (lf 131948911812624))) (node (node (node (lf 13355901063) (lf 1135002774548742190) (lf 13355901063) (lf 13355901063)) (node (lf 1107986675685277862) (lf 9297942734051098345516) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1876163) (lf 1062940778773078054) (lf 1876163) (lf 1876163)) (node (lf 2105593) (lf 134156257230956) (lf 2105593) (lf 2105593))) (node (node (lf 12013707411) (lf 119859854393428) (lf 12013707411) (lf 12013707411)) (node (lf 1026930679425286276) (lf 819750794793762862) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 110016382146554406048989228) (lf 97865662087176) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3547567) (lf 9003002015344788996178) (lf 3547567) (lf 3547567))) (node (node (lf 778255) (lf 95663954444304) (lf 778255) (lf 778255)) (node (lf 12249124504285601153036) (lf 9298239976024551850036) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 68727329415253) (lf 9002893890470824935436) (lf 68727329415253) (lf 68727329415253)) (lf 3482023)) (node (node (lf 11142112669538808283150) (lf 1080959575597105176) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 135804116066455) (lf 9150666042126304673878) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980599019) (lf 14496907306) (lf 16980599019) (lf 16980599019)) (lf 100066497314840))) (node (node (node (lf 13422895238) (lf 927848737836482614) (lf 13422895238) (lf 13422895238)) (node (lf 136901614297269) (lf 7896026213243641315372) (lf 136901614297269) (lf 136901614297269)) (node (lf 7852630117) (lf 909834883244310596) (lf 7852630117) (lf 7852630117)) (node (lf 3440913) (lf 909834881834975292) (lf 3440913) (lf 3440913))) (node (node (lf 3691192343) (lf 1080983770423492698) (lf 3691192343) (lf 3691192343)) (node (lf 8486466157489772093634) (lf 9150512897748741242926) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584211023) (lf 801715507442368520) (lf 7584211023) (lf 7584211023)) (lf 3244363)) (node (node (lf 1466531) (lf 1116992771199516688) (lf 1466531) (lf 1466531)) (node (lf 16107815112) (lf 927843784262795322) (lf 16107815112) (lf 16107815112)) (node (lf 1135043461982863588) (lf 97866467393556) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3375485)) (node (node (lf 1974445) (lf 102259682131992) (lf 1974445) (lf 1974445)) (node (lf 50033349713947) (lf 990866691188293640) (lf 50033349713947) (lf 50033349713947)) (node (lf 114852675792889672658288700) (lf 12348522552) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 131948911812632))))) (node (node (node (node (node (lf 90119) (lf 138549404860440) (lf 90119) (lf 90119)) (node (lf 63225878437907) (lf 109956800512024) (lf 63225878437907) (lf 63225878437907)) (node (lf 138003542139091) (lf 828739303625916428) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067180253) (lf 120958627840056) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 9597722763) (lf 107214598307894) (lf 9597722763) (lf 9597722763)) (node (lf 33539064487979) (lf 7379535393577343860780) (lf 33539064487979) (lf 33539064487979)) (node (lf 16443547845) (lf 107759119622212) (lf 16443547845) (lf 16443547845)) (node (lf 3293461) (lf 118760812396604) (lf 3293461) (lf 3293461))) (node (node (lf 12282159251) (lf 136350381572192) (lf 12282159251) (lf 12282159251)) (node (lf 1646665) (lf 1116988373153251374) (lf 1646665) (lf 1646665)) (node (lf 16175194347) (lf 7748515291257270468616) (lf 16175194347) (lf 16175194347)) (lf 3359055)) (node (node (lf 819750800901554310) (lf 1135017065582231568) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 50033618231379) (lf 1135017065582264392) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135043461982748852) (lf 111060607123476) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 3359103))) (node (node (node (lf 1597587) (lf 981891932693938220) (lf 1597587) (lf 1597587)) (node (lf 64325255864371) (lf 119852807913496) (lf 64325255864371) (lf 64325255864371)) (node (lf 51133398294605) (lf 1062930883168428052) (lf 51133398294605) (lf 51133398294605)) (node (lf 1007711) (lf 120959433146436) (lf 1007711) (lf 1007711))) (node (node (lf 9887797121270329483268) (lf 1116994973108994106) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1423205656064065580) (lf 1080958476085723180) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 7584161893) (lf 1099000918181838922) (lf 7584161893) (lf 7584161893)) (node (lf 3309867) (lf 945863680867319876) (lf 3309867) (lf 3309867))) (node (node (lf 6107389979) (lf 113254932348944) (lf 6107389979) (lf 6107389979)) (node (lf 50033081294923) (lf 9150422829054728552500) (lf 50033081294923) (lf 50033081294923)) (node (lf 1657395039200723048) (lf 1062924286098735112) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3391835)) (node (node (lf 102816082665643) (lf 138546787385360) (lf 102816082665643) (lf 102816082665643)) (node (lf 1089990970752647314) (lf 138546787287116) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 9150697582724241866934) (lf 8117450179329202356244) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 102265520603152))) (node (node (node (lf 1105927) (lf 963865988708352046) (lf 1105927) (lf 1105927)) (node (lf 1499191) (lf 1117024657037197336) (lf 1499191) (lf 1499191)) (node (lf 1827023) (lf 1769567) (lf 1827023) (lf 1827023)) (node (lf 2105473) (lf 129756465823826) (lf 2105473) (lf 2105473))) (node (node (lf 927837190347636870) (lf 136352529055820) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 46734412161093) (lf 1080958476085887020) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040943787) (lf 7231754255613330292744) (lf 16040943787) (lf 16040943787)) (node (lf 3473719) (lf 9002956974950468698186) (lf 3473719) (lf 3473719))) (node (node (lf 14765211796) (lf 981879282806915088) (lf 14765211796) (lf 14765211796)) (node (lf 51132458688581) (lf 1080962874132299828) (lf 51132458688581) (lf 51132458688581)) (node (lf 16443662547) (lf 129751768203276) (lf 16443662547) (lf 16443662547)) (lf 3342691)) (node (node (lf 59927477723149) (lf 1135001672419213336) (lf 59927477723149) (lf 59927477723149)) (node (lf 12618104422856248672278) (lf 117654187327572) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153058410315284696) (lf 111061815083046) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 136352529055760))) (node (node (node (lf 1677795335) (lf 98961147322420) (lf 1677795335) (lf 1677795335)) (node (lf 3825655861) (lf 7600869300864496861228) (lf 3825655861) (lf 3825655861)) (node (lf 1892515) (lf 118759201955890) (lf 1892515) (lf 1892515)) (node (lf 3219847) (lf 9002893904764476096550) (lf 3219847) (lf 3219847))) (node (node (lf 14161240211) (lf 138551552344148) (lf 14161240211) (lf 14161240211)) (node (lf 98531217785703672605851654) (lf 837765194645454894) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 139104396091565) (lf 115457848393736) (lf 139104396091565) (lf 139104396091565)) (node (lf 3342661) (lf 1099008065946943596) (lf 3342661) (lf 3342661))) (node (node (lf 1237135) (lf 837768490630152208) (lf 1237135) (lf 1237135)) (node (lf 13893198023) (lf 1116992771199696950) (lf 13893198023) (lf 13893198023)) (node (lf 68727329169461) (lf 9002920912068589207564) (lf 68727329169461) (lf 68727329169461)) (lf 3277173)) (node (node (lf 16040452267) (lf 98961147199512) (lf 16040452267) (lf 16040452267)) (node (lf 9076798001593970114710) (lf 9298276037806919712880) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250203) (lf 101167015591986) (lf 16846250203) (lf 16846250203)) (lf 10939367448)))) (node (node (node (node (lf 1138821) (lf 819749701120606252) (lf 1138821) (lf 1138821)) (node (lf 100617462112403) (lf 5637767192) (lf 100617462112403) (lf 100617462112403)) (node (lf 138003407855819) (lf 945832893937762316) (lf 138003407855819) (lf 138003407855819)) (node (lf 139104664527069) (lf 13153894460) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 11476787339) (lf 1135007172595253302) (lf 11476787339) (lf 11476787339)) (node (lf 138001260109995) (lf 900814488574951468) (lf 138001260109995) (lf 138001260109995)) (node (lf 6912794663) (lf 945864779774967878) (lf 6912794663) (lf 6912794663)) (node (lf 3473689) (lf 129756868476988) (lf 3473689) (lf 3473689))) (node (node (lf 14429905047) (lf 1117024659922944112) (lf 14429905047) (lf 14429905047)) (node (lf 57729259970569) (lf 9150566940944269787182) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943823) (lf 972886380290555912) (lf 16040943823) (lf 16040943823)) (lf 3162451)) (node (node (lf 8486322024707295297670) (lf 136347495530512) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 63227623530515) (lf 963880277863219272) (lf 63227623530515) (lf 63227623530515)) (node (lf 8121147479) (lf 9932963860) (lf 8121147479) (lf 8121147479)) (lf 3473791))) (node (node (node (lf 1409359877) (lf 1116999921515298860) (lf 1409359877) (lf 1409359877)) (node (lf 33538930286613) (lf 138546787287064) (lf 33538930286613) (lf 33538930286613)) (node (lf 68725987057749) (lf 14966734898) (lf 68725987057749) (lf 68725987057749)) (node (lf 115457138689183988937637950) (lf 14497136710) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1171471) (lf 109956800512035) (lf 1171471) (lf 1171471)) (node (lf 2105529) (lf 8855364991469339918380) (lf 2105529) (lf 2105529)) (node (lf 7584161865) (lf 115455701016658) (lf 7584161865) (lf 7584161865)) (node (lf 3457325) (lf 1062968272469459012) (lf 3457325) (lf 3457325))) (node (node (lf 1794203) (lf 6442647568) (lf 1794203) (lf 1794203)) (node (lf 99739700883462732043010058) (lf 927840484519936052) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974511) (lf 972858892767887372) (lf 1974511) (lf 1974511)) (lf 3318163)) (node (node (lf 129204227498123) (lf 810742494416699416) (lf 129204227498123) (lf 129204227498123)) (node (lf 51132995624981) (lf 1135026961187029068) (lf 51132995624981) (lf 51132995624981)) (node (lf 113643749955258445950943288) (lf 9002920916466635718676) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 13086916624))) (node (node (node (lf 9597689991) (lf 107214061436974) (lf 9597689991) (lf 9597689991)) (node (lf 93696104730989123407757334) (lf 6715398563727063498796) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12987084341976450695200) (lf 852063) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658034801) (lf 15839461484) (lf 8658034801) (lf 8658034801))) (node (node (lf 1224996691971768328) (lf 981897981551394894) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 97926681079912863791333380) (lf 9298239971626505338924) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9224444023324234301610) (lf 81372987424776) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3391803) (lf 8707854105766852788298) (lf 3391803) (lf 3391803))) (node (node (lf 270351) (lf 1135001672419213328) (lf 270351) (lf 270351)) (node (lf 51132458688525) (lf 9150548929844295155764) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846315731) (lf 882782497342455820) (lf 16846315731) (lf 16846315731)) (lf 3309933)) (node (node (lf 1351139265865949196) (lf 900815587817930776) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 135804250415315) (lf 1135026961187029076) (lf 135804250415315) (lf 135804250415315)) (node (lf 1153058410180837560) (lf 11140923430) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 94562496643096))) (node (node (node (lf 1677860873) (lf 98966986031156) (lf 1677860873) (lf 1677860873)) (node (lf 8120639543) (lf 810742497369554988) (lf 8120639543) (lf 8120639543)) (node (lf 1990851) (lf 990893079467360312) (lf 1990851) (lf 1990851)) (node (lf 3326211) (lf 7453367404769078444074) (lf 3326211) (lf 3326211))) (node (node (lf 46732801155093) (lf 117660831187030) (lf 46732801155093) (lf 46732801155093)) (node (lf 127007486189767) (lf 95663149383726) (lf 127007486189767) (lf 127007486189767)) (node (lf 1080994218402152620) (lf 129751499767816) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3260743)) (node (node (lf 6509830169) (lf 98961684070416) (lf 6509830169) (lf 6509830169)) (node (lf 13893165199) (lf 8855401025763917086774) (lf 13893165199) (lf 13893165199)) (node (lf 112434676557187076642734132) (lf 1062968268711362572) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 3375481)) (node (node (lf 96218744414351) (lf 100060658843672) (lf 96218744414351) (lf 96218744414351)) (node (lf 16644776150) (lf 14966390792) (lf 16644776150) (lf 16644776150)) (node (lf 2072701) (lf 111062620389426) (lf 2072701) (lf 2072701)) (lf 13086916632)))) (node (node (node (node (lf 1138823) (lf 900814494413422636) (lf 1138823) (lf 1138823)) (node (lf 6863008549520194945170) (lf 131948912148504) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8191345281055680184474) (lf 9932890132) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609606910172) (lf 14764703804) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 13624500363) (lf 107214866645050) (lf 13624500363) (lf 13624500363)) (node (lf 137451504287914) (lf 900814489917128748) (lf 137451504287914) (lf 137451504287914)) (node (lf 16577781927) (lf 1062958370959122502) (lf 16577781927) (lf 16577781927)) (node (lf 3473695) (lf 7748542345840383574084) (lf 3473695) (lf 3473695))) (node (node (lf 10330320810210796666888) (lf 1135043458626453624) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 14564270279) (lf 9150666020136072118318) (lf 14564270279) (lf 14564270279)) (node (lf 16040714415) (lf 8707773004689676255240) (lf 16040714415) (lf 16040714415)) (lf 3293523)) (node (node (lf 7046897673) (lf 117653516222480) (lf 7046897673) (lf 7046897673)) (node (lf 102158438002440724053245970) (lf 981897974504865868) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130791) (lf 7748380189865518874644) (lf 16712130791) (lf 16712130791)) (lf 94568939094032))) (node (node (node (lf 4630683653) (lf 878300895061114926) (lf 4630683653) (lf 4630683653)) (node (lf 101716973740181) (lf 1117010363385823256) (lf 101716973740181) (lf 101716973740181)) (node (lf 16980353243) (lf 13154115652) (lf 16980353243) (lf 16980353243)) (node (lf 2105567) (lf 14497169482) (lf 2105567) (lf 2105567))) (node (node (lf 5301739535) (lf 113262784528460) (lf 5301739535) (lf 5301739535)) (node (lf 581699) (lf 1080958476085788716) (lf 581699) (lf 581699)) (node (lf 7315742795) (lf 129756868477023) (lf 7315742795) (lf 7315742795)) (node (lf 3440943) (lf 1062957271447568452) (lf 3440943) (lf 3440943))) (node (node (lf 14698111115) (lf 783720896249823248) (lf 14698111115) (lf 14698111115)) (node (lf 129207314800843) (lf 98962489573428) (lf 129207314800843) (lf 129207314800843)) (node (lf 2105585) (lf 101164465455116) (lf 2105585) (lf 2105585)) (lf 3473761)) (node (node (lf 8633913991695816810658) (lf 94563100622872) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 64327672045637) (lf 1117024657037197388) (lf 64327672045637) (lf 64327672045637)) (node (lf 13872528070710125199416) (lf 1098997066267262996) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 119859854393360))) (node (node (node (lf 11208351879) (lf 1116988376039227438) (lf 11208351879) (lf 11208351879)) (node (lf 101717107859607) (lf 783720898799976492) (lf 101717107859607) (lf 101717107859607)) (node (lf 1892581) (lf 16375513183) (lf 1892581) (lf 1892581)) (node (lf 17249050865) (lf 134155183489116) (lf 17249050865) (lf 17249050865))) (node (node (lf 82814444134824463330082835) (lf 1117005970372755534) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 125357748953282) (lf 810743596881182766) (lf 125357748953282) (lf 125357748953282)) (node (lf 68727060930605) (lf 9002677715489687502856) (lf 68727060930605) (lf 68727060930605)) (node (lf 3309885) (lf 990910679370924114) (lf 3309885) (lf 3309885))) (node (node (lf 188431) (lf 95662612267024) (lf 188431) (lf 188431)) (node (lf 59928551661581) (lf 1116991671688233012) (lf 59928551661581) (lf 59928551661581)) (node (lf 2007157) (lf 972885281047347212) (lf 2007157) (lf 2007157)) (lf 3408241)) (node (node (lf 15906218125) (lf 963865983540641816) (lf 15906218125) (lf 15906218125)) (node (lf 135804250415255) (lf 1135039055815114836) (lf 135804250415255) (lf 135804250415255)) (node (lf 8255332411) (lf 11408998442) (lf 8255332411) (lf 8255332411)) (lf 107214061027352))) (node (node (node (lf 9195012228) (lf 837769597188259894) (lf 9195012228) (lf 9195012228)) (node (lf 66524279119897) (lf 7379517379178834346028) (lf 66524279119897) (lf 66524279119897)) (node (lf 7315726437) (lf 14496292924) (lf 7315726437) (lf 7315726437)) (node (lf 3293453) (lf 9003001997752602951730) (lf 3293453) (lf 3293453))) (node (node (lf 12147925125) (lf 1135024766928781398) (lf 12147925125) (lf 12147925125)) (node (lf 127008023109831) (lf 927837186387722286) (lf 127008023109831) (lf 127008023109831)) (node (lf 1957999) (lf 747672311913824264) (lf 1957999) (lf 1957999)) (lf 3457353)) (node (node (lf 417827) (lf 1135006070465789968) (lf 417827) (lf 417827)) (node (lf 16174932169) (lf 9298276005921082507318) (lf 16174932169) (lf 16174932169)) (node (lf 139104933028021) (lf 9003074034455920082956) (lf 139104933028021) (lf 139104933028021)) (lf 3506553)) (node (node (lf 1433773) (lf 1116992771199516696) (lf 1433773) (lf 1433773)) (node (lf 1794139) (lf 1004411577682149384) (lf 1794139) (lf 1794139)) (node (lf 68726792364093) (lf 11946229810) (lf 68726792364093) (lf 68726792364093)) (lf 119859854393368)))) (node (node (node (node (lf 1204363) (lf 107213927120940) (lf 1204363) (lf 1204363)) (node (lf 8929061901273685835922) (lf 113256140750872) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1810525) (lf 945837291984273428) (lf 1810525) (lf 1810525)) (node (lf 1056879) (lf 108864805060676) (lf 1056879) (lf 1056879))) (node (node (lf 42332338626565) (lf 102265520914490) (lf 42332338626565) (lf 42332338626565)) (node (lf 68723570860085) (lf 94563637755948) (lf 68723570860085) (lf 68723570860085)) (node (lf 7584161895) (lf 122610043666506) (lf 7584161895) (lf 7584161895)) (node (lf 3457321) (lf 8707773037675025088580) (lf 3457321) (lf 3457321))) (node (node (lf 10330428900450345582600) (lf 100059182202896) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 119310502109321) (lf 819754093865517108) (lf 119310502109321) (lf 119310502109321)) (node (lf 13577380161132323242088) (lf 990910674404868104) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3408215)) (node (node (lf 32438747504683) (lf 138546787287056) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410953375891) (lf 119852807913548) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880247) (lf 1098959680723976212) (lf 16577880247) (lf 16577880247)) (lf 98966985670672))) (node (node (node (lf 10000375941) (lf 878304193596047406) (lf 10000375941) (lf 10000375941)) (node (lf 101167217918100) (lf 1135026961187029016) (lf 101167217918100) (lf 101167217918100)) (node (lf 778327) (lf 13556768842) (lf 778327) (lf 778327)) (node (lf 2023663) (lf 134153975529546) (lf 2023663) (lf 2023663))) (node (node (lf 13892706443) (lf 119859854393420) (lf 13892706443) (lf 13892706443)) (node (lf 1630403) (lf 8855401020266358947884) (lf 1630403) (lf 1630403)) (node (lf 16846266603) (lf 1062970465587028060) (lf 16846266603) (lf 16846266603)) (node (lf 3227955) (lf 9003002008747719229510) (lf 3227955) (lf 3227955))) (node (node (lf 14832328845) (lf 94563100622864) (lf 14832328845) (lf 14832328845)) (node (lf 981897982089117834) (lf 927840484922605620) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7718199347) (lf 111060070252556) (lf 7718199347) (lf 7718199347)) (lf 3162467)) (node (node (lf 1417261) (lf 981879282806915096) (lf 1417261) (lf 1417261)) (node (lf 12544308438262509879364) (lf 1080977167783460942) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 141303956283609) (lf 97867675353126) (lf 141303956283609) (lf 141303956283609)) (lf 131952334995472))) (node (node (node (lf 13356032135) (lf 1135014320159031342) (lf 13356032135) (lf 13356032135)) (node (lf 1107986675685277846) (lf 6715425585324827770924) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1876131) (lf 909820589593149482) (lf 1876131) (lf 1876131)) (node (lf 2105585) (lf 765703200144965670) (lf 2105585) (lf 2105585))) (node (node (lf 14161191059) (lf 10939531348) (lf 14161191059) (lf 14161191059)) (node (lf 125357547602052) (lf 819750795330633774) (lf 125357547602052) (lf 125357547602052)) (node (lf 110016824868412175078228012) (lf 101164197019656) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3178821) (lf 9003074072938827055186) (lf 3178821) (lf 3178821))) (node (node (lf 86441664369572614215221262) (lf 1080959575597105168) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12249124504285601103884) (lf 9298276004821570879540) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 68727329415221) (lf 7748542315054057996300) (lf 68727329415221) (lf 68727329415221)) (lf 3506545)) (node (node (lf 11142328850567594852366) (lf 1116988373152940056) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9076798002144061571270) (lf 9298239994716249522262) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980599003) (lf 120957688315946) (lf 16980599003) (lf 16980599003)) (lf 107214597963800))) (node (node (node (lf 13422895236) (lf 107214598209590) (lf 13422895236) (lf 13422895236)) (node (lf 16711622839) (lf 819749696624312364) (lf 16711622839) (lf 16711622839)) (node (lf 7315693637) (lf 1004413780731969604) (lf 7315693637) (lf 7315693637)) (node (lf 3457297) (lf 945863679390810172) (lf 3457297) (lf 3457297))) (node (node (lf 5838675991) (lf 1117012565295038554) (lf 5838675991) (lf 5838675991)) (node (lf 7896134315035445444742) (lf 963865983540953134) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584210991) (lf 8707664918298619166728) (lf 7584210991) (lf 7584210991)) (lf 3260747)) (node (node (lf 1368103) (lf 900822184887795728) (lf 1368103) (lf 1368103)) (node (lf 1966286) (lf 102261024522298) (lf 1966286) (lf 1966286)) (node (lf 9298276040563618513076) (lf 101165002326036) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3391869)) (node (node (lf 16107552940) (lf 102260219002904) (lf 16107552940) (lf 16107552940)) (node (lf 104576584825608357357961290) (lf 74773770788872) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 114852675792889672121417788) (lf 107764488110136) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 131952334995480))))))
set_option maxRecDepth 524288 in
private def p26619 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3ef278ac2bd1e2901fe221807e85bb0af416e4eed857a3bb27d0c17b1f413e7e1618f9e9fa305c42274f8589763e127b3c2c11ecd3da61608f688753154c1d44f5585823d527a7c2a91e9d3d761608f5c85bf010416f42db857a0b6a794c2bd1e513c0e21b8f029f9f010c16c4375888e0dd20dac17b036906e60bd81b8836f05ec0db44158886105216bc2bd05ad0d161608344867f0b0419f433d85820cf22c3c17d0b0d0e8616183a0831b05e40c6418982f206220c7c179031d06ee0bd81ba9dff05ec77f421782fa085a10dc17d04350e8e16183a2830f05e40c34303857e0c0a1f3c44507cd0f9622283e487c711141f1421f82fa087a10cc17d043108760be821c837b05ec0de4305857e0c12180c2bf06010bf615f82fc85ff0afc17f434185820d021a1c2c106850e9e16183a687bf11141ef43e1888a0f8220ec443083910662218418882f110c20b441b8886106a77ac2c11de9030615f80c09f2f0b0c7cb4d7382f635ca796c4451e593d1e0be8f469f9b010c3804fcb82323f2639a868d8ee61a327e3c6730645062e24c818a9f8b00dc1684fc381e63e04168457f88c615fa34ec7730d391c8e39d87228d8b1dcc36241a7834e0a527e0c12d02853efe16886e50ed136660688e849b2b36546cc4fbd83ca023c0dc469b9eca1a6a7ddc0a11e153ee60a18fb7825e10e27dac057017a3d7a7d9c4e109ca11ca03fc13700fd398e029805f064507ce32281f302d5030602f8499060902f606080bd00510b4615a82d09b63119400e8f5e9b4b36c41da83b11b4936c66d883bd1d45365e2ef84370c290e9616183a49b2b36546cb83bd1cc536561da83b11b293ec61da8ea49d4f0ef41da8ea69f5f194421f8fad070e1c9439387890f021cc438f844d029a0f1a7d6c1270bb20e1c2004fab8bc20a5a228c43b08a10b7601e82dc8a13142428384729f531cd43b8c7730ee13e9e0298f389f4b078c0db4fa386920d5c6b34e8b9b723ad41d98edc9d0b0ad401b80f11f020b421d2c5530749399e09580a90285367e32b84e70c2536666cc8e690766399a6a8cd9f1d160ecc74243a581d20e926a7c32306ce0c12696cd511a5a0ecc6a74fa18582133423946a98db61aa27cfc0df074d3e7600a801d00ed3e6e00c80769f3311141f74f97888611141d04f95892e124c322420982ee08227c9c2c301be0e927c8c5e105313d2e32b8f4a9f1f19641584f1b85860e92359cf1b0d653e3605a81e09d77178414d4ead825a05226b9c4cd012e06ea6b2c5150a2211ca166c2b50599358e191836d0609356e6ad8ead061a3a4a6adc30f06163aea6accd631ab635641a48d729ab7358c6b283471ab53e2e187847b05a135961a68d639aca358c1a98d549f13192c2fe4f87869e0d2c7594f8582ea02140d14f8388fe0b4a372c72f0dc91a1e39786869f031b9c344c6db0d113dfe23084630bd919ce24c86729efb196430b4f7b89fe0ab405a81de9ef31dfc3c087569eef13fc26b8524889f10ec329844e8c3702a430d805700513dd623e85f309bd3dce7b086550c893dc604281a08d7b1dec35e4f6f9ede135c26c8bb49edf2a9426a8aca9edb38ac23e8e2c875303a41d4424d855609327b5c031059d062e0bc805f03d6062a7b4c08d067d3d9e097812b067d3d963c486b29ec73c6c3834f618bba176c2394f5f82f2062a7aec08d068119ce0bc86729eb7177c21b86169eb313fc2934f5789fe06040f04f55811a0d0a7a9c4370c311ce639d87389ea300fc06c80289e9f176409382889e9b17a47a5c5070c893d2622185eb0c890b6e02182da9e8f154c074821a9e8b150c23985970b05173e2f086448b97173c31985ca9e871c743c4868a9e83198c36f4f3f807202b279ec13b02d51d2e16784df0dc21db43a54f3b8be615b279cc03b00ed3cde01d80789e6b00e403c46698cd21d9c2b64f338b4a043c12f46f98df21dec36f4f31802e003c03c42df88de116c16f4f2f876a034c0794f2d8b4a043c1f14f2b8df21dec33a4f2980820b6a793c0ff0b1e04742da8f258d221cec3bb407f8bbe106203ec07f001a01f2791c2c1099a025c1a04f218bd20a5a78fc08b03c606e206cc0db01b205aa777c4470a2e0dd26efc1c31bbd186e09d80a902d6036477746198c3218c430d4eef82f200a409d8eee9dfb05f411d8efc8de31cbc37842d9857a0b6278ec62f0a4e1e1c78dc7890ea91ba63bd86f88cc7198c3744f1981ba03e2351c77b0d453c5e0e18e0e9e2b121416f42d986360b6238ac6690e291bae24582e68ccf199c3754f13857a0b62788c2bd05b93c3e15e82de9e1b137c37c877b0e911c0615e848705bd19b633687008d7f1afc352c76d0d493c2e0b7843b00de113c784c0cf1e0f1cdc33fc75d0cfd13d6084810d005113c627a845909e13c16085810700513c0e2ef812f08313c0626d80a106b919ce02f818c82b7056c0aa85d5051617fc36687890ef919c627f8653087a02d40b8844f0e621cdc33986710e4a19fc3ad840301960d442924eff811e07940de4587846e037410d45818b0e116c2c04efd81ba152410d4efb82c2052277ac12b025e0d0a779c1630291343e184830f1a1d089e7798ef5044e3872779cef30462088c6fd4ef98c623bde0968298844f089c6f44ef59bfa3bce706822b1bcd3bc602b8eef80b605aa776c04105bd) (q (ReplayFast.packedGroup 6 0x422a84cc12902853b3e6ac877f1d360d5c76740e381ce038c0b550979d9635bc1a58eaea12b136426a8ad0a1273f2408a509182923ab4847c12b0375423618e904ea1171944805c16f20153e262e984291f114226096816aa10f04b414d4b4f80e22d3a82ec10520b9421602180f8a107022c840c4c3037141fe2ec8ff6a0fb04b47c8507b8a92160a83cc1631f7a0a6a539c74114e541de3258171085e40d283acf07019540f63298171207941ce56d80caa0e305c480180cca0df054c145470b8d221b221b1c3630e161cda7a7c2031e9d41b6217816f20c9418e0829062a0d7037410b5069821e0f92833c42f0ef941967e98fa59f4a17f2831c43f0552164c101824d0ec71b2c3b1415b833e056a7d7c64d1f5d418616182c1082d417e0968146a0bb164c1265059a0b2047282dc0630199416634686848efb135c3be469d8d3a066a091c1230511415e33c86e6a0ab010478a4f7780763ddc0145053807641467bb8076a09f00f4789504d88b211a42c1504b8e421cd2824c5dd0375411e783901aa08b1c9c399504382da410603780cca07f02dc065503d89fa02dc7a5500f89aa407275dc71d0e6211425afc4ff1eae2d5e359852496a704a40958028969f03f408e4b49825e052259dcd97028e2c9e2a38f9295b719fc0af47098e4e1c22539c7550a4925d64ba8b57169214dc29a8b4f14e62cec0508b53164e07ec56d4b2782e202d4065867b0cfe3d9439b8fd30c3e19340ef8b5f033a067c5938b5b825a3aea5a9c43108462d7c7ad8b52969f07f45a4cb57201e0dfc1c181ff018a145c59d8a7316b62d2426c89750142194c0b88fd10e6a1ccc39b87210e0a19fc3ad835d0196149419281570c520dd417082ed07922d3a813c4ff016a1cc439b8f650cfe1d6c7bd90270195403e0fb900e8ce3049c2ec8670a07718cc31c8616a07319e43a8500f95b62d5c5ad865312ea05c480a900f1fa140de0de81d8a06b40547e8503381be03e2818c59d0c8940be193902d8a0a0d8a815c5e5053215362a68644a05314140ef5027838a1492812cef506e9408e01a80a4a043132c0de501f8bd20a6a80ec0b509fe3d2a80dc0b50195406631f81f4a02f19347e950158e6e1d6c33f87311eca02d427f8f590eba06540665013898606da37bc6f70e6d404603880cca01f2d2459d500d82e201c4805c45120133f2408e500780823c4a802c68d0cf9400e7838450a0033d9433d4fff8bb20c9c2014ffd9e0a09827fdc0bb06c93fe62f5841c9fd713f47f54ff7824e100a7fac0531ebd3fce24282d69fe303fc08e4fe5825e106a3c3c49906051df63258ff11fa114a62ea878709fe067c3aa8f650d9a3f940ef415b8baa17fc0ad877d1eca077a291c5290c3e148a7f8c7330e6e1d9c3ad85ff0c4a14925a4c42d16913fbe39c84509fdb1ce435d4feb816e0d8a7f4c67f01993f9e7f084509fcb05541454fe389fa149a7f0c7390ebd3f7e383867a9fbb12bc7ac4fdb8a0a07827ecc0cd0d06149a7ebc7150dc53ed62e984009f5f3f4c7d6c5ff1f4b1d9c3994f8d9fa23c1c0664f8b8e723f4a7c3c6e50d293e0e33787309e1305c40508f091fa53dde027805102d53dc633586949ed73c247e84f4b81961494341c6830ec13c7e00b80769a9f0bb41f24793816e03323c8cccf076a33c23c7c0e90aa6087230dc03f0c351e361608d4e8e970ad43a54671884619c23c5c58f1f5d1e260bc8fb4889b194422647878c963dda3c0c43d1f591dfe1a88f868ef700c47c547738bba3d2a3b6c1791f491d761568f8c8e770ad47c1472f856a3daa386c4bb1ee11bae15b86ea8dbb05ec78f41df855a077a0d1c175034506960ba81a4834305d40d0433585720cd2171c2b705c50ba615b82e8849f0aac12741e1855a07820eec2ad03b90cc615c833084970aac125424985560922105c17704150b3e15a82ce85a70ad4169439785760e5a172c2b705c90b9e15b82e685d70adc175439385760e4a1cdc2bb07350e5615d8394880710f4201436388820d8a1ffc43d07fd1a4e36e869281af1b7406b46cb8dba1b2a350c6dd0d411a0e36e86828db71cec38646818e761a02348c73b0d21002e36d800a8db31b6c36c46798db619e2360c6db0d8119ae397866a8cef1cbc33b47178e5e1c5a3adc75d0eb51c2e3ae870a8def1d7437b46b98eba1ae2357c75d0d5d1a7e3ae869e8a831dcc2a0471b8ee61c6a390c7730e411bd63b986f48ecf1e043bf47278f021c9a382c7810e091b3e3c086ce8d5b1e0435647418f121d02337c7890cdd1c963c487248e3b1e2438e47078f121c1a366c7890d991b0e3c486c28ea71d4c3b3472d8ea61cb236ac7530da91cae3b6872a8dfb1db437e46998ef61a62330c77b0cc11c3e3bd870e8c5f1e3c31747638f2618ba3a3c78b0c5d1d163c8862e8e871e3431747418f0e18ba2a0c7630a8111563a184548e7f1d0422a46998e7e115234bc74708a91a563a2845482bf1a5c0af46938d32057a342c69502bd19be349815e81af1a1406b400b8cde002a335c66b00151996332800a8cc319840054fd580863c3a144c2a905110a2e154828a880310f420043c5887e0f121e3c43f078d0f2e21f83ca879310fc1e4436588820d92197c2b9065d0cce15c8332865b0ae4196439985760e627e9c43b0899112621d8448889710ec2254fbd82f6) (ReplayFast.packedGroup 6 0x10e2695c443088e0cfc19e800f08b23c3a45cc44508860ea2457c4450886111c17e82ff08c2005c1a248ad86aa0b4a3c8c5490b091e1e05d90288ed3111451247518e323f4a3a4c0d30a763dc238ccfe10a4d1c5e22284430e191c4e2a38f968e1b037c1d146c18b860fba1d4c2c307511a5e22184470d13130419e46878bd604e414d467580be1e1a2e7c43b085e158422684dd9f5216c2269c65b0b99128632b85ce88eb33741168cce87ef177c20a43f187f22e7a1bec4c309dd0b5629a84ee848f13041a0406988c23d7a024c4cd06850026020803d0086121c24282d500921e44006800f005600241da8d49001a003c0158009075e0ed472d8e5d1cae394403481c71c3901a662c845908ea115c0348e3f0686102c0cb81951c1a0df46e94069896e0d4412386750cf21ba43a88068848f0d448714069848e01a2004cd8f199e116423a84571a5600246c9845908ae0eb46c38d8b1b1a0d0c2058c19032e06546bf8d7906fb06347af81eb04b219142e283f4866704bc20e43318a6e1914174c3f50b320fb2004cd91057612dc1a88d930a760eb46c682e90e061bfc374866d0dfa19e438a83311b0a0c0c1e1874906a212dc04182bb00121a542468d79014a06fc0e28d7b03c606e2004c00907360fdc21c85ef1b02071c26f433189160c34456845485d30d4425b8083057601a41998361070e0e341808d8509160c3402582e9115a1992123c37d09b90126007800d227201246678d2b1b22116423a84570576364c29d82471b0a0c04181912d06c20f0c6c384b706a201a45c188b90dfe19b43a987150d2a0e4c25083f707f215a46c685ef0871091e29d82bb09160c344578b8306a2361c1a1834107ee0d841cb86ef0cce1d4c38a873f0726134c1e18569226a362a034c083096e44f2024c4750056003c006804900d233bc34b8ce080d311d422b80690d1214ec069845908ea115c3608247045a1a1c1f8424788b2115c12387110e26199c37e833106a237bc1a0836706c237b41cbc48b061a012c173433188ae2e0c1868ded060244b41b08def010612dc1984247872e0e641e183f706060d0c6f682471bdd0fc63b4853b07e11b0629d8df9045a1b043b483f18ad616a438c83f08d8314ec0698717072e44dc727468988ae065c0ca86891c1608246e84689832a065c29d80d308b211d422b86970d821a246e182511ebe38040ed81e3060644b46ea83c31c0605d40e2870d072e1c5c35346c188ae06346e14697846a3cec3b486878d0e3cba344c30d00962e0c1a8868906860d041fb8361073243b437546899c0609446e343f18a76034c1cb839907860fdc181834307e2393c71b8e2f048f0d441868b8280d301a40cb81951a6e34c4104c251031903c62f0861280d301a41168d3480d314ec06982bb032a34c469a8d47031a3d7c0bb824703c6082469986bd0d8212e43b28697094615aa024cd491cba33c472880d308b6116422b802b0022003c006804906a238fc1a18341225a0fdc1b08e3309160c3402582e70dde1c5489b83948093034c15d8b8311720c34719830106060d9c1b083c31c7e020c25b83310e061bfc344800b0e2a012403483971ba603c429f8dfb0442086c1288e0d045e387289ec351066144ee128821aa273363c72d8e4d005644e411a8e18a27314ec0699137072e1c6638c86891e5d44de1e183eca26b16a41f8513386ae0b3a898c6390c6644be2bd8612a1431694850512d88b2115c1b383012257005c1a04f0d810612dc1a88f0d066106ae0d58135052941ee11d907aa253151c2028f9ea24f007c05651258c1e120c2c25123869212dc26f50cf8906433a890c5c30b01447e10586c10d2d447622c911b88d215f288cc32100f9445e0eb80aca22b075c2775113802e02b279dc3b50a763cea888c1d709e5443e02a90fea21b00e486f510b80a643fa884c5471e351bc637886948cd319a4377510788c213ca342c6c50d09441623084eaa207120c2be846909d5440606e821ea1ff00ec03cc32100f143f67928118a1f74304359875ca1f3120c307857ca1ef003407c4d99877a366287ac00d21e7006407c50f1899a025c0de50ef88c20d027f7cfef0d9143b638a86ee8ccb199c332437d86c2146c1be50eb89823d52874c57707e90b8e24582e2a1cf10147aa50e586360b5a871c0830149438624382dd863a0b7286fc05500f143762438eeca1b7151c2be50d981d2154c10f50d7898213aa86ac5912152193c3b150d38a920862868c60f0b01433e2a3860f0b09433604581b4a1970c34245804b05d143261e68f92817302e40f050c78a8e3e7a862cf072169430e0298186a18313fc292454d8aa215322ffc5d50bfd416e82d8322a05b02ec816436382e202dc1b18450a17f05bc85ec1190d1a1cd422850bb827217ac20c50658c9a419285cc5a304c542de32684251fa540fe0b8903ea16b05c422850b38b26041412750b181fe163c1e346d18d8a1b42857c2010aae090a856c7350e6e1dc43ad85b50c52147a855c6cb0e79083e7828029041e097a853c4fd0a493d46045817b1ea13dbe8538f6f158d426e138909aa15309c407e8591049d429e7b78be509b62ec273dc4ad1cf542962c7909d0eee1ce43918451214705341e34fe3895a3f8a850c10f07cd427e0b7811ca13b163c2d84a7d81fa03fc53e509b81fa))) (q (q (ReplayFast.packedGroup 6 0x1cd47e952218ac643ca90fc31707cd3e5e0b780ef085e3e5a90ecfc91fa5486e17683dea43305bc2e75217825a083414c521582f205f412e52139f5216ca908c63b0c6a184a907c4bd09dd143e289850ea41b19242b085b0a41703bc2b290fca4130b0c15f83de8fa31f343e88472905f20b44178472905720a441584728423084412f5207846a3942902c5d9024e100208dc0ef0235480e07784ad0c9e046e2b2811a8b6f13d41f245b38b6e18742d95201825e0e9a8ffc64d23f547f6063816a89bb19442b2842d09b947ee2188448a3f310b42178aaaa3a70f948e983dea3ef023c0dc51f59776159459e51f382de10b41de8fca8e133ffc384902ea3e310740b083e6a3df15842b189e8a3db159c4ba46018866159c30051eb81fa47a6326900a89bb1374224506d82de173c2b0862320d9479e21b8fe4a1fb43f42d851e58ca20a8c26d8563086218028f1c65108a1478600f8019018d3f2e7e5844aa3bf043c1314105820a0f1a8eec6c32151476e037909aa3b309fc2e451d78ca647423b1c2ab0b261d8c85951d58c9a10bc7e9451f82de147a68ac0fd04e234548c451d382120e9a8e8c0fd2015473e07e9168a39b19446ad51cb8b1e0f226adc16f1ab547263298450a38f194c22451c582de44da8e1d1b10d153fbe362824e9ab73fbc8544d0f9ab6343a8e0c0d9022146fe2c882710b69147e329851f08a146f655d8431153d46ee17685189a2b3c9408e4ccb9a4e34541a88cca85d7123c17551b986921cea8dbc13902620e9a8dac6512367047479285b09d83043c1304eb79a4e3adc1858ec0a3631b0c127512f81c60e9a08fc63b0c6a44ba08dc5b70eee1a4408f814d023525f64be91b1123a09ac48f51b184e209dc4b2497d92fa25d41348932a35f016c0c651ad8f1e098a8d5ce2b1a8e0d2c71e51a980a20f9a8d3cba309ae2e9a8d2c65121d9468e1c38eba814f029c71e8e2b068e39528d0c05f1ebd464e02d919288eb11d46784b6f81fe03f45b7519f8ac642728cec5910b9d343e6908d0f1a11466e32485630b6146662e18488a32f19448cac16f08a1464e12b818c8def1bdc228402f805e338a8c8c0ef0231463e06e821a9d2b0c341878e94a31b29a455d8563157143b68768450a317170c1fa51898b2216d2053c0a71c4e0d3471040a786920d4c71c40a3814e000c0515187846e050a8c2cfa908a11d0e3a185b48a3f1cdc3ad851ea307460c71083511a75460e1ab83491a7d460604580aca2ff159c2b28ad09aef3ae476a834b1aed45f6555917b853e2a228bcc3691eb945de07f900aa2eb005c0dc5173812606e28abc019043d186e0bc861a8e9711fc3a55137884244da79dc2351e75173e32485cea1f713fc87d506d8c9a41b25a7c16d169d14a61508528a24705c48ab4e3f88f638fa456c0351159420e23f9122a05f02ec8174fff824e3ffa226c43b08993d5e1568f568ef70ad43bd46dd83a21b720eac1d521053c0e2218f02a2e3374c6bc83bd1b891b9e23d86e6a2df10141a1516d807603e2834c5a520d145ae2a482390b0545a62c8824ca2cf04bc20c516589220c028b1c05902d545866c582291be5457e11b8146a2bb153410e515b82f20afc24c8f60a2b3133404b84370685143e2878472a2af02d483a8fd0a2ab135c3258524a2a702dc27e8364a2a302542068342a29f022c0dd514d8caa171a8a2c4231fa144de3c09045089543ce328909c9d7719440b78ebb21613dae1168c2e9c7f0c247e24e2f884a286a6f6c63d02ca0a62615c239043501e662480790cf3030460240798cf230ac619819717de00e402980789a6b022c0f181b49977437471f4ca780a6326e01c8076987b08dc78c4bf781ba22be01f80f88e9f022c0dc46798b863e621f8c3ab068e0fc233bc251043115a60b88f6a8183030434b8c55018231441a28c2d1a5630e46248357006a11dc2b482cf22820c1c184830f115e2fda2b4c1c501020d5c01a8678818303042b48c5518820d4461e8083096e314423b8c9b0bde137c3a786770149326e69a91368ad700ec2b546e7861e1cba33cc6e70cf2029261ec02d006a30e48468bee8ad743cc79c4569818231540e38c34891b16443a040c1a29a44dc70180c1187a329c38b8c4518a2380c64d8c351c5e123462c86e3076214ec3a98cbb0ad60a8c2b44cbb8b523e646244ca79c0630e264dc47b187130f601a8c38818344dc8a68c511c5e380c38b80c103a6451234cc4c303751236246869919360ec465346998c6e1114320834b19760b3c89e85c6891b111c168830706f503062228447187231646228c41185a0ad423d80350a760ec46f6817509761b7c34c848d091630ac0608c3ca28b30e462c8c4518820ec41a58a9ea24b152411d912499770d2c16791451906327c65d8cab076237b2330d057059d0e4633083910d3145360b2809b0285452e8838c9ea29302dc838514781ba08728a2c445060e0fca8a1c6532272112a8a0c44506420fb289fc3f9188944f618383eca2733f842925137813605940a451358a92037411d821c8e871dc43a14e3f80823c5471f5107888a0c6c1f650ed9f5216d2814c0ff02de19347cbcfcb1fa53cbe13c8f269c7f18f431b84430c2610e2719c457220d38be3078d349c0712147ea4ded86960b4a1a2c443088e025c26683449b0b152410e4d358886) (ReplayFast.packedGroup 6 0x39d61de83b31ce904ce09980ea851309ac10185910baa0a243b7919a85131b0c366828897ef41f40968ead17ee051a974c59907bd1c7e393871e8a2b14543224137826e4ba297dc31525d54be624184eaa5ef09fc15852f38272179c1d292f2a5eb04e4979c5eb05314bc665883b319114bbe2cc83e91a9d4bb622f84710af94bae24382d6a5bf0b0424192dea5d304cc0144ff982ce0f9a2f3c1391ff1178e2f185e708e54b9e1e68c1a9faf12047eb52e5888210ec5de4003888210f400152e3876e32ca970c3bb18414b7e2608472a5bb075c60152db806a4b2437c82cea5b314b432252d7888210f404284bb06694b5623084eea5a703a463352d18cc60b8c6485117879a3262197c08d007e445a001c6ed0cc61bf436f832f00060b3a964c441087a4b22967c3b7086b10f421d84349faf0ec41688fd7259b10f421f853b07251cee21e843f076214ec966873a886b17c421a52cd9fae0e4a965c66305c90cb6220843d096e0cb2171c441087e0b8a964c083065d0b3601b83b3059a3f5c963c43d087e034c1ca52c580960b92825d1c920960f22949c0bb25254b0e2b885750a1d4afe2cd86449e5f05b40378f2e8093025c024405f80be4afa893c011224d0086009802101593bc6778818ea58327940378968a57f126418052bd80ea01cc48e52bb9b0608b46f549fb8a9a086248bc06f13f521d695d88e7122e159443a52bba3da23942b18868a3db15848f652b98a9e152c32252b7875a388a721c3b11c8535ae5d38b310ac62e926b3cd671aea35741f88d6a9307281403789828a8b15142a18644a56b174c21485f8a56703d407b80bc9f4b193421785670baa3e942244fdb81763f6a958c63705614abe28281810eb94ab62cb859508e549462719250a557197414082b09f67196c7d985950ae21722102c2050499472e07f91caa5533f9c7ac52a78bbe176c31c83e9229a15d48e982f31ec14a9632c82811f214a8e32990b4a5430ce41ba46b3895a193c05a8f590d663d5a86fc31921bd4a7e32790b50e6a1cdc3b8875b0b5a18a4293529d8ae2453294dc59907c94a6624a8644a52f05e40fa52959ae607d280cd01904c54a4e282902d2512078288dc483223613b240cc5470741205e40b881900514a460b18146a51f010c789528d89920cf2945c5b30eee1ce48cb4db38c9e36ca8d6c10f20d23cb48bc91aca5131b6c35d407980f23142943c1d306f949be1f384f502c2059c04c5259895e148a79dc47d1e751e2e210878aa3cf14ac93742118b3e08428e7c271239d3fee2828ffaa343177c8f34ec18b4a3b028bcc4992341447e262917887230aec1c8417782ee447a5afc2ad16bd358e92c8d62a35301548d45261a4c247228b2c36d22c94a1672681931b9535b67558d6d06963b226e6c1931b994a0e69c8e1aa50348240ec527391e623f41c388e29a7334e40e381c31a6534e69398d38a4ff0bb48344f15807a3c52934c05319ad1cae21a86e18e561b82698cd31038236f27dfcfbf24d2364a7dfc3b1077a36222b7c481006e0ef47df856ea273194c89c91c69b9f373c675527d8926062293dc3f51a1d49e685083eea4ef0c6c02252758302356a67cd2751a4e064c67c527583223742939c1c5038e375a3a5c3570e9549c666181c519b537066e08cee8a3312441b685189f9712b492e4de582de3f2a6edcde51bb20ec46ed526da4da49c203fc07f048d49c666181c119b549be242920ea4db154c0e08e84a4d701347b84e859a8a06546984dcf9ca606546e64dc79c7606546e34dc19ba2065472c4d1d81a60ecc7424d0d9a1a33b466c819319bd343668681970322373a686cdc1032a3822683c47f08f6396266bc4931ebd334e0268173010a3dc2668cd0719a2334c1d88cd69a0f341c1de83b31a39341e68683b51a0d49a61d98e489b8b38a46e2819519c515b629d856ca4cf338470c81951b853a9e6ca81951cb63a9c6c74de19c46360c1da8e2c823f18ec31a8613023e15cc28447518ca61d422a9cde1032a36f2074c55301d149962bd8488a4c718ec31a8616a4c3194c38c4d4b833e352a912c2712449497e07183a29b67472425587189b4f36cc1d88da6a4bb471c92dcfe10a453e462bb85c8826b3eac09a8f90878b163c1e25259857e0af419151bb86ba1c143995185892246ea832c651230a43ca767c4c506d20cf2144d16902a60a226acc561085e41923bfcd591d9e1dfc1ac83551d3d17fe26a85fea4af0bb41f35255897a13aa929c3ef064549462748472a49f1d9c2fc52398ca2163c87640e981d20e9a106c20d24720a62175c04d05d549360b891a4a4970be4030524985e20182923c0f5028547c631d863f23e1461e096918705311bde37b8310849303f4124524589aa3ba2921c49106093ebe26a8faea483152410d5209898e06f22dbd2090b6d358e6b1849106450226044808702d548fe006800f018d48f626381b8a477024c0b5523982c2097a91bc649246b10c47e952338862109459a5231858642ec480522f898e06da905c277241548b626b84d9167948ae8b486c90d861ce4348876f089a04641dd85b09367080c4d95229830242ca7cbc64d1f2d0e761ce855494ab02d452a522788c611a428c522581fa164487e482385860afc85088228217097c12e810b1ebd45ce14b9173053104d609a81b8a447)) (q (ReplayFast.packedGroup 6 0xb042128d531d063a241a588ba91b721fc85088daa633232c7778844a62f0884013801501f2051a98ac12901ea051a1d0c54f074146ae26a9142a307460c8d55311890613ba97bd2f71b2608ac6be52f7845208d46fd52bb8c8a103c6f752b18c1a181c322424786ce091a954c4ef0efd43b62c890ec8def12c437b528d880e17b2937d2bb1c5912f625e84bf0c89496e07e8271213d47f604491fca477151c2c251fb8af212228f7ce251c820ecc6c5512f821244ba683c547074d11de6838e2b08ee38a28f1ce4d0b5639428efc65d2621461e2cc85a5050545d632c80f0892b12542cc8304a25f16641f1512d9b1e08a46fb50ef83b645e2859c60f25f140c632a86130c724532004cf1300120b5a817d04508913e2e257865325513d3e0b891e28a4317e47bc85208e7f1cfc039807512311cfe49e806f13691b462d291de891710140744389853e080c7a786d120b90aee025848b057600b423b8175010212e439f86950cce19ac1c490ca9ed70d9c1bd4a1d943a0d5c6f54f118992102c1a14defa5720e9a6a7c09106d60cfa6a6c40b25192fde89683671e22003400790ef060128b60408f70944f0d9c1804a1d944e004450e8f12944f289c1a88359145a37cc872831b1e2600246f84a2d9bde27c46fa4a2788b6287416b43978cc60e5a50ec31b1be527fe2a389f1880a0e9a342c0fd0d0a473a4f4c45908d21612456d0dd02851fb61db88ac8f0f111481847698a9a087a3b0c45b09d51b760f48f5e819f41f414c85e50b0901a60f180690db90326064814f019d1b6e15580fd0d251b3e211832708073f4c82284028d9719fc39b844a8d8f0c5c1ba4191832206542da46b58bc23df22ffc64b0bfd146e60c8f6b18b10a2e22b84630b0907260e486c7145507860c4818708c245d20e4c28b145a4aac4f481c9145e146c50781e109aa07dc4dd84f10546386a355c2a30ef917a632e82b08517072451785e913761aac4ff82a1051624a40fd8a2b14521df42188a0e8d570a2c2f489bb039228bc35586b50562197c51584d70c62485c4f88ef90402421c95881e5211209bc25680fb0a4645a436587608d6b1ad4363c1fb05151ae692d8fd08d6b1aac2f489bb145612b40e48a2f09ae09ec4f882650c92148c3ac877123111aae2f489bb039228bc4f482a323de16a42c08e1c85130a7c14445e983ee0a2e50781e193aa072451781e1137607f4515864b09aa43043af873923f628a2125c65d25ed07860e48a2f09b607841588a290cba197c2188a2d1f9628aa0f0c1c9145e06fc4ea826503c227a413d92ab13e228b40c08591049627fc096828b0bd21b1c35c81dd033a1a1c14a843922bd17a685987690bd10a2e05a892884970a842ea819f0d6a05540ab828b0da2093a0f0c1c9145e0a8c26d81bf1c36075629a84f0839324a40ea89e91f1e19641978a2703c207f40fd89bb13aa283c05a80a104961fb435886bb0392077c0ee8787053a13dc0c08a1d13fe27c4223907d04aa1282125c0b50d021b6c064902f00e61b3c50e41e18cb20cbc5138f8f14561aac4ea81e109fe27c413f824b145a287432784ad141e149c7b1902e8d57283c0ea89e903ee26ec32c832f144e3e3c05084d90d5627fc5ad8bf7033a107c0e68a290d6205c4512c6531f151aae14e81cf0d561ab436687571e9e148c4f884ad04fe28b2197c12f234210dc7ad8147065e05220f0ca2b0cb227540ff8181016a13fc0f08a0f0d761ce45128a27025e10dc7ad81d702912896515914514511fb60ce819f16b627fa125ca2902e228ac7c782650cb209fc51684ad247228942d2810f0496353c503807d00e63482125ca2d1452111c1fa929f261e0bb42ab89d52142365c28b80c5257244ba0eacf8f04ca09ec95589f1145a16440ea81f703f626ec515864f095a16d43ba875b0a46136450741d5a55628b47c7827b13e227540ea81fd12521acc51541d59a9a19647c7827b13e24aac516892913aa07544ff89bb033e06042c88265016a07fc0ee86b70d761b1439c86812166092c1278a25040203ec0a6844520de1fb420f844d14511fb677987ec9a9b275432c8f8f03aa27fc4dd819f04f627c40c092ab145a1644132809b125202d40ee86b70d761b14340824f029a032a3f6c929088a26ec0b587ed0136032a3f6c12f025604a43f687ef1a72353412180f7027a00a430c8615097e139431c85db1ec20d0c1d382fb24dd353611e814b0c1e283c0508d4ca0df06d4047923a83ab17845ad907d230e08e40ea86128d9f0ddc50345e9825a092c127820101f60a6414a90890bd23ef235ac2a1033e17540ee86b70d6a1b14367906f049d40060c080b509fe1d7480080cca62709ec760531184fe166c2e6530f89fe1c66329871925454c3620383a0a3eb09cc13c89749ad735ac8f691f4a61703a4850431f863e413a8bdc2a322f51fa63f487e700514c26256819aa60f13041a151c1a38205aa982c63907cd4c0e0e38d369dd711fc23d84811dd54c0626c84db17ad425684a8acd09b62f9a97fc46d08be13aa97ec46b08ba13aa94bc17b252d49ae83491791d8102965a98142806700cc05251b18dca0c1c168519b81b245b2876c651096209bc0c0918921da1dbc0a691b09ceb023479f417382e649aa6cec91f1242080c48e439981a60ed429d83989b3739d46ce83b11b35) (ReplayFast.packedGroup 6 0x1c9e246843883bf032c3e382bf058622ec46187272142077c013801d0046005415f82c3214221ec3f487b384e248623d2c2bf05861e76850872787de4cca1f5c41f1aa6236a065c48d121a12343e388e707d6240439388d9119210e40658ed706ee22d2393c4210f321e7439843eb8f8e194421d848d0e4e4c9c1548d5307d6107c46c84490e621d0428288ef10bd0fae2468d530f8e2434328843b083e0b0416183330e4e4c9c15490612642217c22493330e620fac3a0837709fe24523cec7251ffe23223ccc65108911c9e16082c30ba217641998900891b1234367c2c31e0519c641b818110c512363e3848d0ce223e436781fd104d1b3e45f87b70e8e23bc42546718ce21f1c24688ef0e4e1e2c01181fd024e176400a80ad0f3a1944013801d0046005440d880b0f32208c0b888110d9e43b440e8377102d1e766d88023050a11ac0de82bf05861e7442088bd033e42843d9887a8f3b36c4011828508d606f43d288490f3a476c3eb47a5833e1d1c3d287b3830234c472f474782e23d3c05090468e4f008c142846b037a07f400a88bb108a207c0cf87af015a0284699462f86ee18ba338c48d11c223bc4278023050a11ac0de88c3084e11bc22e82bd08ca005438488d306ee1eec45881fd058e20ac05680a11a9518be1fa9332820b0e1c082448da62e0aa43e382bf0586032c45d88c3118a22dc45f87ad0f1610ec21085d91fa2123445e41df8b2221ea065c7c7057e0b0c459884320c2032c471890511fa214c3e1878b0876049c05a817111e63d3c850873d11161b6c40140cb9166210c830931705521f1c0ef843d0bb219c43d988e1109e4d043dd862f0e8e109c05a867f0eb61c9c2928ff706a21fec0654671824e176421e9061262e0aa43e382bf0582108c224873d0e7219c43a284f709fe0dd4422879d015e1e2c0b888490db61f5a338c58f0b22212433887a483bf0aa43e382bd057e0b0416188dd11f2212c42d87b7085a10ec22480b5261e13fc0b891230e621cdc8a18f650e8219fc1a8835703be175c0668e9105763a5a459c36106fd216e15f82c30b1e1644475448da1421cc4246887a90874c5c15487c71196234c46a88cf08761e2c21085d910fa11242c887390e8a13fc47788428f8f231c3e3885b116611ac22e846f08ca20bc484817111ca10b40fe8911265e450a42dc909118e2394216817108961cdc33f80a12036216c830903f11ad22ce3e3934f122211bc22e846b08ca20bc45981f910b522ce9a789111212231c472842d02e2112c39b867f0e621c1c15e82bf058202d406680cb06ae0d44748902d11ae3a741bb830d1165105616082c3083a3edc20a534f9212194c99788c711ca10b40b8844b0e6e19fc81a885b20c2235c1b18351207d40d6329817120694d360b890149d0704b47414eb39db63acc1d88ee8a49b12c4137924ca6430afc16082c30c7218ec990534b9f921132334c4790cd21baa993c2bf0586163c993523782de48da466c65f05611ece15f82c30b1e16443d947e585820b0c3f2487d857e0b0c43e90a111991e9615f82c30f494d2632882bf058616c487993278b224c9a424c2bf058620ec850884891d723ac8508882a49f493c399534784ce48a29a2c5e10c292896512875e8d7f14fc35f5343833a07629a0c4fd09fe234c830884e9d8b05b403790009abf357c1ab85351d894cfe10d92f6a67b009c00e8023002a1fa299dc26505614ce60b286449f0b166c12e46bf81aa0a1c10586bf1f094cd60968294873710fc21e839aa663002c3818334a12f14d42754d6d857a0b049988eb09aaf425c99a8e9906a2355a6b0cd6d1ac23a641a78d56a66b0d2499a53339f3a4cca99bce370696350a6b0c34706aa358299ac3571ac1372e6e58ce8a66733a44778db11b97372c0ca8e4c9a27342468983491a454cc66b8834b1d9922de27f84fd1082418445b532f89fe13f446b906110b51fee0b687faa65b008c00a80ac9b6f0af41618da59b4a3ac46db83b31db14cae31c8612a653028406453279122428447b532585560ab441d532388461c22990cff906e94c7e0b880caa63b05c483ad0751fa5056e150815aa0e741cc0a14fd98c9e02dc27e84ad1fb14c6e12c818ca63305c48a148efa0c2221e0fd837e8fef0a8c67047e58fee179c3f247b3910e428447747a58f4a42843d950a98d8a42a298bd3171212194c48853178c9e194448252a99b8242f66e785f724cd41ce096821e9e5f193c2568f2e87ef0b0416183f6a0c3145c15f82c1018a0dd27c1c161028d1e8603787a09ddf0af41618e169daf3bbc183846f08ba0af4161857d07ea385e76b8eab07623b8a6efce171bbe3952777cd531dde23e421388c29ddf354c2168421117d354e097906091b710cc2138900912f23848398eef025e237421e812d112e0aa40b181210f5e05c485e92a911ce10946a982a1103e07f43f788e311b63e0c7e852a9a62e4c6498b853525514c6627381f71176238c3388844a62f0af4160877f11754aa622e846b057a0b0495488baa0e71ebc7778163217a026c09788dd087a04b444b82a902424c5c839816d03914c5e46d81c8a17b0afc16080b5016e4c62777c8e1262e21a43f7816f11b64aac0a388e501da09e432890bc91b70afc16180fd01fe236a744c0c51ddd3a0e14d82950c62457c1584d53857a)))) (q (q (ReplayFast.packedGroup 6 0x4942f08023242e21ea159c16f0ca2164407e922a8197008c06588928557063c13c87c6831f008c99e4125824a05ce01188c2824b1e943e382ab07d610bc3cc87350ee2032c09282bb10f104963e382ab07d610bc3cc87350ee20aec16182c10bce220c477846f08ba15f416587c70ca20fac155842f0f321ccc3b392b50ba61cc438387350e361ce439e82c9088200741598465057e0b0c992818f1076141405d902d1ff61d1419583290b12163c2c5858d11020f9c3ef80fb02de1a4c1fe8125077e0f04734847f006e05ca1f5c2cb0f8e0aac16182c1019622ac2f3890108421e6439a8771269211bc22e857d057e09bc44890a111ee0e1c1f78ed885971f1c155856105950b2601188c305920b2e01188c885931f1c155842f0f321944164906100464ccc1fa8377108223149a687ac85930aac06587c705820b0c46c889511a6179c2178799119e1cd439887210ee21c9415d887d0b1e0e1c1e381531f690aee2c8826f24190aae01188ba83bf16443d94023891a0b2c0ef848d01961f1c237845d057a0b0416180230afa0fdc21c85e7115615843938ec71d423e8c1d981411b5d008e0ef8023091a032c1f583f707f60aac16488148557032c01181df07d61f1c15d88a105561e6444a87310e0e07e4816883e87f70af416082c307f63a5c75083b51b4205046aa8e7d057a0b040e385351d3d0fee16082c307f63b1c1de8dab0282357a1fdc2bd05820ec41d98daf028214d425d43f7857a0b041618e9b1d860ec476843eb83be0b0471c81df057a0b0471083eb05820b0c0ef8e3487d712340ef82c10766361c30781df058238f41ab81df0582050469f41df891a077c165c41f0f5e0fdc1f541df83be1b3c3e380cb05860b040ef85e71142194422487370cfe1ccc3b38023091a11bc22e857d082a22ac2e88561059617e41fa835106ee225481f87a8857717846cf42ab8046418406587c70f5220fc3a381fd1029077e01180cb0c5e077c3f583270fc9077e3e380230c5e0aac24681df05760c9c8d1887c85770afc161879d11050aae47c832711a5077e3e385910ca2112484d8d5b0e6a1dc40c84023891a032c3e382bf05820b0c01188a50bce23f421e8427262e24140ef92732142222c155859108921cc439e82bb07f60ff4193874111aa13dc1ba87c3015e200c0b886da85771f1c2468023262e241416182c1019622942f381df24e623f421384490e6a1dc415d86c5057e428444582bd08d63a6a0efc023057e0b0c0ef88f32142222c4829317091a0b0406588a50bce23f421387c7057a112439a86c50ee20aec752846b887241f410091cf10050aee15f82c32142222c2c8880301fa09c48f985b083bf008c48287c71d76200a011c67105820af43eb8d57091e077c20f848d0196008c23582bf058646843aa837f20c21eec0de88a1113a20fc1c187a922464c3c190835106ae3a5c7378d051d220e2c15d47bb891e19c422e907d0bc219647c7916b0c251d56160848f234219c40ef841f0f8e1d547e582c111a623e419384ad1da51d563e3864f019641843f491390a4a2284427875516b63d940ce8f7b0f751fa63e38fcb268119c624781df083e032c22e84d1250e2d6c450913909fe13f433847d7891e077c06587d68ce319c444a47d78136107c99681d116b622841bf87a9224619c6830883e891f077c24687c708de117415e82c1058615f497e848f0ac2135425d8eb91dbe0ecc0a08dba891f077c06582c1058622ac2f3843883bf12343e3846f08ba0af416081df0afa4bf43bf83eb091e19c426c883303a20afc161848d07d61fa406588ab24620e1c47b90a108de009c160812d210e0a54318932104362364193933b22be39e20efc45d03be17843eb92871f5619647c7916b0c291f5e35a81df87ee032c44e81df0fad1fa615e82c105863b0c75283491db51f5e15e82c1014d077e246842708ba11ac26884ef03ae077c15e82c105863b0c752834b1ad1077e24684270f8e193c06582c1070e1f5c15585911c7210f41fd8327112a41840ef883e8faf0afc161889b214221e23dbc6390c291ebe216842711f119c615e82c31d65123e2b09244891b1f1c24688e30c9e123c4778844891f225c470841f08924d343d7448d8f8e23bc42287af03fa207c3a388e0859323bc011846b16b607f40dc41df89fe29ca065c2c903be1f1c065864908de1174246857d11c2123c43a88ef108a225c21c84150c620ac413d87ef24ea21fa247c8e1057a19c43db848f1d7119c62ea86710e4e1ede26a84db11c607f440f47278582123c76a467188620d2492791fe8593077c065846f08ba12342be82850f8e009c00e802308d60acc15e8465057e0b04161856108661c9c10f88ef037a063c16487c70196077c39388ef050a009c237821f0ac21174246857d0ce20af4160848f09760504121467183be123439380cb0f8e1584237845d0afa0af41608671091e12ee6bb8fa31d420d446ae448f88ba11ac84b42cb8f6e3bba164ced11dba3ad475f8e771ce239b429f80d505920b2c24784bb19a519c600e8465031e0af416181411aa2365414f86708e4f1c9c6a982bf058642840ef80cb0f8e1584237845d091a15f41f787b79ada05046db47278586077c06584330f8e1584237845d091a15f423582bd05821c9c7688eb506960d246b391111dd1) (q (ReplayFast.packedGroup 6 0x1f32342c29d08ca067c00d817b002601dc34283fb0e3e1f72342c465016a0994156817d02f20a0c43687d90da210f4093816d00de21ac07f90588bcf09240fe81250036004c955824b00ee179c407829d10c1179e232817d02f206042f3880d0f9a080c0378cf48bcf11940cf829d0bce1f62092c24902fa05ec1958fab0036004c0fe80210a6a01dc092441584ca3e3a124c2490829141605084d91e951056232817d02f60cac7d587a7016a228c20a88771eae1aec34090430fc510560be817b06563eac0bc86d1049622644538f2f0fc509261958659065e006c009824907f64aac03b8685082a1e8c3ee85051119105623284ff055a060420a87b50f2a1f1421e85d921a91056232818109fe02d43ae86bb0d02105482188048d0b006c009807708ca0ab43df88fb0ffe222448780b5087a049c236c16d0d0a0a1c2f3424986563e3c1328659065e1194156817d02f2092423687bf11f602d421e81270d9e222436888f10ffe11be07f816d00de4162236c32b0cb20cbc124846502fa05e423687b50bb211bc3d182030d2511be1958659065e1ed421e846509fe3e3c13282ad02fa05e4368824b0f621f142c7864f095a1d0a236c32b1f1e1964197824908de16a4141801b002601dc282817d02f21b44236864f08ca13fc15687f50fe612b42ec858f1e3911be367846f02da201412587dc88df0cac32c832f0d9e006c0bd80130db6092c23780770fba0a1c38fc06f19b51b6e23280b5055a05f40bc88ff111a10f409386d111ea201407f8adb208511be367817d0036004c125807708de1f72367c20308ca05f40bc8693830236fa20ac6b308c90926232879f016a21c41958f8f04ca10544308f570d6e1b1423281810036004c03b87d90bce0a1c124441590e2006c009841500ee1f644ba850580de12b428245e788ca05e40bd818100de33ca288c5df1ef912ee27f865316ae3dea236c43f087a23a220ac17d02f21a4a195c4650d9e10540fe832b0f92244c233c17108bf194c80a92a28657144420a81fd0d9e05e422f87bf02e2119c47d84bb065617dc20f8dc103ae2d22233c171084a0cae326817d02f205ec25d8d0d065621c414f933511450cae13292ab04f6243c3ff88890656488a22fc6cf082a144422f846708ca13fc3ca816f23561eaa233c4310f55117e232864d02f205c480a8fd1216e107c22f809b217a407222fc465016a13fc0bd81d909a214943af868120862d243fa441588ca076c0ff86cf08ca05f400d817902f6004c36d841510621e5c38f817100ee12ec22f880f030233d46798287266a204a22fc47102fa117c236817908ce1b4441085e7105e1a4e13f8f848bcf03fc32682790b1e46d484f85f52439105600d80130d261b6c32f84650036004c20a85e700ee0fec3938181111e0a8443b472782f2336236dc17d02f61c9c3cb87c90e820a8436d472780de1c7c3a08727100d1d0603184ba8e4f0a840be817b266a1f8a38fc47108be11b423387d08d37193422841258f4e204c3f1806f0249066e0c08f570d36066a36dd3350f4d14160be817b0a091b3e48587b908d61fe436d806f105207f436746db82fa05ec15086da8d9f242c235871f10de4aac48387b90036004c481864b00ee1fe40b686ce8e3f05f40bd829f0db74cd444f46cf82f23434132846502fa12b47938cf711da060436888848d2701dc25d467183f20dfa317d2851c0917ee25685268bcf179c4068865054221ca2f3c5e7053e0a8c40945e790620a7445444bb82f2499a232c4650976221a092c17b0249164e7428cc28b1b059c0fa45118036004c03b44bb818a145c94b44758e3e1e02232c17908ea006c232425d87ee0972246c64b09ae17ea23ac7d5082a20f42888835053a20240fe88510f3612ec132848d02fa05e40b6806f08ea20e4368827f108e215c2c780ff0c9e46ca23ac415107a144441a820308e9144625d827b10721f5407e828110ae1644132848d0f3605b403791b51099141667d828719f912ee0be84bb106a09047c792ab25d912ee20a883d053e3e3c42e448d82fa155c2468227048220d2246c26508d6155c20a883d02fa123441a8243050209ec076885710721f5407e801b02f6004c3cd807700de123c34586c3239e0a1c66d448f82da01bc08a448d88d608ac23ac79b02fa006c00987d500ee11be0378cdc88d7006c0bc84658026117603b9266882b05f40bd933487fb14440fa43fb84f60ac21fbc63305610fae32891888657164407e868d0d8a1dc408c91cf0b620ca607690ae85970a6414a82c989961d3a161c5b90b7e1912160c52b0a62151215dc63f0c6a171a155c597093505ce0ca8dc880470fd48344015804600540b992ab0fb505ce01182ab050205ca155c0230cba4ccc00a87a105760ac2013c48105a100763299070802b4ccc00e8063002a008c013822101f211bc4778db11a1a09fc2e1933f24cd0076999822111de36c415d801d0642343200ec01d002a0aaa15dc02308de009c13f85c304363e7415d42bf831a343215ec65b0b8d0aee01382bd002a0b0c07c8cd108ea21a2082c59302090ace0578374855701ec686418f8caa3e420b9c5e9004504969388cee819718ec30a40238556008c45d80cb024a41f4100818f02e61f1c15982bb08de009c22e8015057e0b0c2c180f9043649e46db42bb8196) (ReplayFast.packedGroup 6 0x121c91d4837813200a241ac2331ca120ce07081109063153410d441188224ce2417c293037520b62f1841a90570a4c0de4829826200a2413c0950685209634380e88def19440b880730ded1eee3dd8d8090470fc403c9164904302f40fa481f83c61f1202dc05b00ae05aa31ec051009e18f240ec5c308ae160a40dc4811f89206600f80f8902f205c40c8db5076e368a40cc3ab075a36a240bcda71b71205632891bf1e4a496a409c09302d520462cd91d8901f0d0419f84c9083120362cc83e90b991f2618c832107c901e603c87c8901701e482847dd80f21f723d2c0790f4914ce03c8532858301e416042c380f20b0a404c07913f5201e03c91fc897b01e425e480580f24aea401c0791bdd1ffe03c92b08ff701e48e047ed80f241ba3b4c0790ed1145603c85148f1301e48cd477380f2497a3b1c07922b9022603c80888e8f01e495c454580f2151238bc0791de11c4e03c92be894301e4250433180f20cc22a6c0790a991b0603c90888d2f01e43c440e380f2038a33cc0790ec5191603c90528c8301e481541f380f207ca31ec0791e7918de03c87728c3701e47ca461180f2186a222c0790e8d110e03c8f4c81b301e406c43f180f219120b5c07902d505a603c87c9060101e603c8c48828b06049494079a28231245f7807902d2044c88383f118a101e633c8bef186631246288145189a32ec3088c1918720c3c03c8145189a111422183ef087216a42e185ef0ade3162308c145028231321f8c079187211ec1878d1d188a1c4c45c8c5907e230ba105c53f04150fc624083f08a3701bc4b740c188c6160a03cc0c100f211143608c488183316461a8145189a08d4060407980f230ca1d4c01f037505a60a28c4d018330640608141180901e6308807904ca0ea4132864102d205fc130851b0c2331641188c348a373bf461782231869111e731818c87e308b46cc43a9986630641178c34869f078c0e881fe868b2aec2128ab2838b10bc2108ac482cb266421789a4828b107c31e8637088e05143fd861709ce0dfa0a2c145069e071459b81650ff507161d4841f0c7a18dc0e286110ff50716221844510320ea4221834f028a2eb455283f1180a146c1a28c55038a30b21f8c443069e05145d684471ed2146a1d4c34f028a0fc41d48ded0e2e1a5c5b1471782d21904131817f00f11a5e5bd8203185d0ea622184470d120d3c0a28bad088a0ea428dd13f18810fc640187fa82cb107c0b283f0828b107c0b281450ff60fc63ff8146828b110c1a788050fe6111c0a28c390a360fc46228697068a3da41d58c55185a30140e28a9e8a37111422187171172206428d4145869e107c31e8637088634ac0a28c410c221c4c7e68c450fda30620a2c16520aa380c0a24805966a108459847fb869e110c3f987fb17590fc62218c4518720fc46204803883e18f431b86148fff107c31e86370886111c30b86150e2e1a2470185771f32320c65583f1193d1fee5da842917411fce3f9842f08422eba3fcc0ff217d1fd67178a128fe72e9c2128b9e8fdf1f5459e47ed87f20ebc5cf47eb88d2116c277434f869e111c1bf47e9890a13ba1a7c443088e0d3c19e87e90a6a32948a587ec8fd314d41a683471916441c65c434f8a6a0d3a321c00d22250d3e321863d0fd2133c1a787eb0fda32941a38c8a8fdb0d4c1a68c7e8fd701040e89180869f1fac60a834f19491fae1ac834d18191fa622184471ed234ac3f48c8b06b230223f4c35306aa30523f2c3a70a8e176c30a47e38c9a40321fbcfff0e4a1cc48ff420d84f60fdc1068631056114ce29992d88fbf003c78f47dd807241423edd17920d11f6606e823b01f11f5e343821e8f5b1eb408483e08fab48cc59b842b16a11f4632584d52181149e32985268f9b1cc495147c980ba458a3e3c431089d1f1604b84cd03711f0e87583430992185a3dfc2590b4d1eee70e822d1bd11ee632c812f1e0610dc59d47b5818600a23d9c1711ab11ec605580a908e51ebe0b88f8c8f5b0f7c834859d04351bc637882e68f57177c30947a9886246aa3d3c04320651e962489298870f163c21083872146113223ac4750209005600a92508bc700542f14137802a04da052c01501491e8e00a8b528f430054953479f802a3eca3cec01525591e6e00a92b28f2f00547fe4795802a4b0a08fc015023d143e00a850e841f00541074789802a3d423c0c0151ac91d8e00a8f768eab00543c44509802a142230dc0150c351d1e00a8f728e8b00547a245fd802a3d8227ac0151e0911ce00a84f4805300540144025802a11ca009c025002603e229ec567085e17f20bbc0d10a7a05da2a9c55319b51d0e325900e8e831644926472782de3e2a38fc34b25b5081608082048bcf05bc2f346db8a9e4c32367c4810fd91a4e2ca929c8d0b0c4c5fb40bd802a076c23280bc823709dc08d45e7885a112a237c43f0ec511b613c920288d71944852432b84e22d3a124c129248d049606192488037006c23540218296052477a877f1f9a186200dc1250656092432b846502f205ec0fe801b0f2e067c14e879f07f61e8c0c08dbc80370cac1248657065e3e3c0fe812508ca05e40bd85e708de060400d80211a61006e4168825087a049c23280b5055a006c009807708da1f32237c465016a0994156817d02f21a14412880f087a049c368882108de))) (q (q (ReplayFast.packedGroup 6 0xc0a6eac4af1599372613789ee9b8f186c48243db87b6168a17ac0e50435018617a80609b87145c74480c5252936f65528a9d232e3f8459d4dbb99ea05aa68dcd1b138a09bc4d84db9a10207026dbc37d241e07d26dac5171b5d36c61a48ec8915322a47024d659aca393a6d7c0c503e936ae80f80249b5309b45b34da780de262a0f0c1e303c1368e1f887a50b4d36860e18dd49b0f361c7054d9f81ca087a6ccc06f02da3f626cac26f13e5361e9818dfc9aef40142474d7183f645e20a7c14f0f5135b68a382269ad3022c6b3c1e72479289651285229acb37740e18e149abf26bc03789389abb3cb433983df07c2125c8d74d5b8b32134a246c2a322aa18942464d59a3ea271413a89ae9aaf09cc13389b08a3f13fc28f4d5581ca08724fbd1f504ea27da6a9c535120d352e12c92691fea0fc4230857f0bc2180c81b4d479f72052a69fce4b18663892483ce4f120e350a69ccfbf1bc11dd601d813d10151a7e98484ad0d3e1dd42da4907838e385245dcd391175124663f8491120d31662718c58889f05bc849844e8f774bdc3dd4d338c12180c4424d3182c2050a695c0390fbe02b22bfc4570afd278e4f189749a534c2c1f74d1d843a489c3b14d1b84f209b45414d17806e3f0a5bbcc2f09e121e61368b7690e721cc2fe481781b203e21d7c879102e0eec1d74cfd8b36171a4f1c27913c533ee54d84ad15310cf6262833c99ef33dc0e449f1a2de11a44f84cf7968a2c7c8eb8b4699eb10444874cf389ea04a40b54cdba482039607280e102d53366262834293ef099c4fb45c98caa172247cc4830ae2006c28789068993196447c44c5898a13221d1c405074514564f492f883e714548c981f299a718146244ccd8e262202664c6930f02241a65dc4cb098e21b265cc2730391278e13789e29957115c8824ca589e2195461785c690af195442b4c9f8caa1852645c3191081320e97a804898ff1a4c00a4c5989d2241a62ac6551121314621b814a89170fbc799848b214131360968910989318e431885c6988b012497a90f098830f941ef810913fd30e631f863b0aaa143a61ad2df1d120dfa619c3b71ca1241e32a8906985f120c30484bd09dd30b67bf861a98572e942568ba29833115c96a476188d21d8260ac0111f353036256898e9667226c59980ff13cd14f6326853c981305bc8c840a58036029244bc64f112d30162a48c2a97ef19649a248d98aa223625f7c40508b20d0c00f845b074d2f9600d8024975f125c1f84b9f85724cc25abc64b0a412d4e32790ac819f04b40674b3b8c9e3f8a56dc29f1f492ace2d291ac841f4854107411f8036047a539c0c702d5097e12f921509e921ee36f82d0875f0ebc43d8ea88f2f48543cb421384260a524fdce871d1e0d2474049a5a2c238524cccd4306a238da2d7c6490ac616ba48ac47307c52436218890c9227244c66483491999244e1ab834b1a2d244604981bc90f33a2c43c8fb1102d243e0718802921b19347d691fe921719349278fd28f0f1e1c1f849098cae185a483c79d1122180c1f8433f812a0cfa221c443043d241602d8f5e9207151c121490191d22ad22f6c12f0bd923fe203843891fb29fc0c08a5891f7178445048f98bbe0fc247bc9c7086226da47ac0f501ee00a22f6d339025a17b2479cdfd1c32065c67048f19bfa370c0c98e1891df0ef41da8e7e91d71b448bc90a08fb71f6c36848e9a3f246f2473c4291581239600d8149029600ec3d148e382c2026427a48e18f461fea46ed26d24cd236e1d28da491b30a44072821e85370a6c0988831052d235e241857c838338546a181c11bb92356432816a91a7120c46348cfa0e6090a465cf65119306047ed48c78a8a15f2462c5a1093521ce2d088728047008c1f948c399b6070c67048bf8442160245ecdc719c922ee9418d470382378a45cc45708c615f245bcd0b1a520ec468d48b587ae096c08848b3899606da458c4cb07e1223e146888e9157005c0c348a99c9a065c67448a7a4ce37040e38592914b186c0c448a380c21e8a450c6570c25227e2a2854d048522762cc8110913725d44f3908b166d226620d82628b6b193c2da48978ca219245f248959b4a0722449c08d06e917961a38eca88870fc422185e491231e742e344ed897a13b2447c16b01c220c22f6c4bd0bd9223624182c10b09219600b886491171d1c78d48118cba2042444c05b030d1c5e30d8716910b106c1f848838caa1c4a440c61b031921fe12c83f090fb0ef46c747ad9e8e1eb243dc3b9102d21e640b83bd1d1503ae07580288bcb179401247878f0e1684012487788d206ea43ac3bd1ae121ce179849a8f6705c43d986230b9d05960b28421084a267a1fbc43107ed0e762f1839c90e31d1c2d1c0e31e35106e2d1859f004904de09b841a899313241f8486f88d2169a436c5bb0b820fc2435cce91c9a0c3c712486989860092432c01f0221218e7128d8b0772392a430c54d0b0d217e1eb811090bb16f42e283f090b73adc74a8d0b0612344242bc79d0b9121461eb8322831f214431c818e8597022c16581b490a7125c98d48518aee213e32a8612909b06343d184f502d5212e31c86310b91212609f816a908f263c4c48561132121160209180908718242a2484186ea0dfa119c2331c3920fe04480ac907b134c2e584830f3920ee06e80289073) (ReplayFast.packedGroup 6 0x5fc20f81d309a20fbc15790a1097a0a5c2a783f10c3613dc2fa89751a9627b45aa8ad912e605bc2258fed0eb9352e89c864f15ae43ec4b8454f8c0e153c946433985e6013415781f704f60ce46e585ed831249f42f684970ffd2d466a3837f1f6e0bc4176836f0ff50ce6140827b03ee0abc179804d0036074c0eb83ef16a2352c7db83391a8d352e0fb827b055e0a0417983ef16a201341bf8d2f0036074c0eb84e909c6181c3c384371d9e0dc46a580450149352e09e80f71a9605aa19cc0f501ee0ce26a5c09908e51afe7108ddb1c461afc6f54825848620946d24cd19d4e334244dc89b1c2920de1bf82f106de0d9c41b418b8ce6062c442433988720dfc69783388aa31544843429182d60a446aa44758bbe0e82213c42708e930b66168f5e9867352c6198ddc9c2f085c404821901ca0dc49134df38e8e3e4a6eed2b71c59352e72b8e431c4d350e5a58425168534fe5a1842316611fbe3f78b3508422cda503ca0700de261214bc68701d20a5c14a854f236d33d62568522985712b47ac4bd9825e105a5a9c4ad16a528ce481837e90e7178440446b39b6a0dfa2fac2511ebe43d43dd42f3809a074c15781f705e609ec14085f50d662f6412188730c2a176c2ef8f9f075922ae30a86391ac228cc04a81488d6707dc0eb86b310e6185431c8dcb115628ca439cdcb0bdb0624444927d092e118c2f645f585e60a0413d81f7055e01341f78b5110e617d25ecc237104a0eba439cdcf18fe0edc6e245f5855e07dc179827b05020fbc5a883f5009a006c2fa84e90c2a18ec4394b51a2f20624444927d092e05840b18cf507cd1fbe216842716a10bce0fb8c2b0fde25d4157804d03ae0bcc6ee8b45168e194c5ec42f38fde0a0c0fb82af0036075c1f783f51a7e13a430a863b0bfa0bcc779882e9a7f0a0c1f785a5021e0abc3b08dd30da245e41f38d43029530ae3f781f7055e01340e981d7050630ac69f828307de0fd42d28d4b0da212f46d683af214203748c28ead0ec536b66d680e89ba7052c756914698571fbc141804d185634fe6e98dca985707dc3f78283055e013400d81d707de0fd408785a51a96098c2fa84e90c2a17f42ef82f31a511fbe0fb82af009a006c13f87ef185613a4448c4e3112130ae65581891b951fbe0eb827f09a207dc6158cf7055e013400d87ef09d2185431d85fd1be622240c3814b025243da3f7ccab0312373c0a4812f0fab1fbc3ea842d16b133de58f8b4515aa2d1c4b781810ca643ea615c27f03ee01340e981d7185633dc3dd8149025203e4006818719ee34fa615c27f055e074c61585c718920aec2ca829b0432209a615c27f03ee0abc026801b03ae30ac274861517ee18ec2ed85fd04321eec0a4812901f200340c38df38556397c1bf4ddd9b96052c6a183ad875a385a5ecc1c9168a2b545a38bd912dd374e12888269b5b1a1c3c74bd9a69a465a2fac5f517b1352e8bc825121421eec6a1c0df01f205240978ef3001a335c48745f59b9e499c2fa8c7e97b32f4c4cf8b0917b22f5c256930e985707240a58ead029204bc835812901f200340c38c2a91b3062444488d90c3533de41283af1d5a41aa28dccf70a36072269fcdcf24ce31fc11583b71bd531fe6788e5b032a374a619c3b707563922615cdcf24ce38bc0378cf104563372599c96b167a2ce45698b1d0c9602d45af48db9b1e08d472d489b9c82377471b86bf1be521d6913889e904f3854728822b1be50136026830700f9167e31c863f0f0d147e2608826809b01f4026827b06420c6483480630036074c0eb84d104ca0abc0fb827f0ad61f7c1bf851f21a2120c2c0858322d6352c2718d330b3e098c1b480fb1ac2269444d451f86fe09fc3ef8c1504f615ac03182650a3e25d459988db1b4a222c1b488751c49236e72684ad168d147e13f87bb11b609540e4851f18560da466c86870ec530ae6a18e25069638da519cd610c2a177c66c451f95de2e845d18c2b0a3d0136026807c920736d43398e88809b0c840eb81f7009a19143ef856b027a4aac097823d260e358469f86b2875b30cc75883ad1d4501360fb90c306320c840eb8903050230543ef804d0a73440c307814a809b0dfc1b08281044207dc0e981d7048620946d286b3028604bc4678d47260e14e42f793371c9a01347324825904a4362026ce93009a3ac2481c903050521d643a834b1b5a0ef476648db91b61eea359caef13122d845d286b31745240e15783210036075c1bf89030b8e165c63f8d46920716ec28a84bd11f119a60748903074d0136026866893e70aec41887ba871327cc5198a4514020e2451d4dab9986065c6a2482f821e16946dd90a08c8304fc40343a9812620ba147c4cb051e0ea43b4441d8bc610720d6c641035a36aa738c5fd0c2505a603c816b02d202fc0144813811e204a6d5c6411b550bfe06e876285fb0bf417f8461225539be1e788049cdb0dac0b54e6981fa1f8a72fc2ef05ee0fb271ed2f5087129563c98a550199230e4618cee9c7313147aa4d2f821a38e2449c087112521d643a8d2e9c73030c92548b19162453a048c09106850ce601480bf06720262471c16711c538be0b2899a9bdf02440b549f78c72126a4f1c9f713c5243626d85d5121936867058da11bf937b605580a90f2d06b60d680248483090488082449bc703d43084de1801a)) (q (ReplayFast.packedGroup 6 0xa6c7e681d70a710a6e14085bb0a2a12f447c837e83a720ec0fe8015090a0abc426801b021622440fe810b10760abc42685c70b321d840e98281002a121492a84eb053636fc86b81bf1c063c3c008888b0f76226a426c83b03fa37aa41dc5350bd220ec7c79102907717a441bc53502151fbe3ca837e8fab440c97c85bf0b7212f220dc7d508351f5e2118431179d1f0e6b682328de3006c62c45558ca63f720f7c05703dd144e289855483e3131c0f8417d82fa20ea0bdc17b10d115460bc884c856f0adc3784429811a1f0a0bbc22d02ed106e6a18b4485e310a422d8f92848303748c78551042d06c63398dca8217006c08584f1183206c432c824107f6365c0ff841b06fe1e6c74482ed05e2238220dc04908351d56261813520250f761ee816a836309043f7810b0fae09ec278865906fa121412188370fd607fc0f381e5051e0a5c3aa81b1051a3cfc0a148a386fe225e74481fe906f0904121810b0fde30643f584f1062e0dfc3eb84c304f619640ff81e71d120a3c41b86150b4e0f5c17947d786fe0904121810b0fde09ec60c87eb03fe240c06280e50fae106a43ad12716b6087a41bc28f07e11fbe12282408eab0c8c1bf836d05da368a34cd1e31c091a2618b8e888c1b2ad453d91cd157107c60f891f68a3f147c6f79306875b1fbc69f8b448483042c12083ad0bdb00fc89380f8875b042c12091270fd613c40ff8f8f0cb241541418d97074e0eb43dd8975013618341d78b4516622d0c21185ec8c1b25d47c782830cb2026c20f813f0c0e17b46d283ef0da216940f945ed83922d144b786511e150eb632c8f8f043a094c6dd85e117ee41e44244241821613c432c832f04821fac2f68ef3019601346e98149097a147c27784851f3e183436383ad11562cc2306c6c7104d17b62788f8f050619640ff87eb0c0e352c2a785ed20fa1a6435945eda28e36ec12990791031109e5308a6b14ca29a4536842714bd09062f68283048117b669887b70296042c3f584f104823f040a18d5503fe04ac34c901904b207ac3ff424182163e3c278410b83ae090444b810b0296005413d801b048609243b086591e2a07dc43a85ed0c1915b67798efb11460522271c3b10ad909067c7824088371a24983851709c5090620d810b1c0603d407b801b19561d8415881f70c6618c431a81d303ae421c120883711c609847af87550d8e398a41bc4c11dea0524405883707de122c8bc931289c734746d7441b848a042e20d810b112e138a628c33906fd042e628841b0ec232ac0e981d7056207dc31986310c6a421c8a3810b0312343464587751691322e21c8ef30292147c6454d1d802e063251fc423147d2d4e5a9844884673474118c23104663602118c231045e364a68ecdfd1c1a08d46bf4c518836138e0eb8d46883713a47c78015112e3c3c006865903ae052c30380151e2a426469881d316b607dc27484e300360a0c20d888519ae098c68e860d8c1a372a2cfc6330b3d183627484e302963144698860d07de03a42cf92569be3145c1bf4837803620dc1914deb863600526eece15240e362a6edc12b013136fe6dd8218853712fc790829b1b77095425e48979c060052420c8410705124e3398e8909251c36189831b20d1124600d831309220dfa214c70d025e225a0f7c1ef030d05960b2842890830c4c4204209a276118c1044dad87a20f3c6dd40db81b6052a699c059018d33de07b8473103131663cd87b697cf18948a144299336269c21489a291c303dc47045b18ca216c2373d0570dcd036e07c80db02912d460188037199d29ce2a787ba919f1d84655848325be49541ba4029815202ac01448979f261c34231882c9087016c12b8a728f7f01bc4ed46c78d8e0dfa3dbc16302851ed61b783228ee7153c07c84f501ba098a148c25304aa0a4499c816a8a3335743df4493a2f2061c93e805706e9124619c8374849309244674379912e19343298be6867302fc3da40cb8c6a032a14bc0e50ed1013631987b6802b0a5c00a8339009a14542e1801b06f21e5462c404d86720a5c00a85c3009a145419184830036138c2484339802a0a5c2bb85bb0b8212f497c407f80fe1a2200ac339052e120c00a85830b02138c02681f7108614641c1433987ea0a5c00a8317090645ac00d8339050500562498297009a440c00d86030ae6182400a86bf8c36372a2aac2f71189124e14b801b055e0fbc881848309c6180c2b9837f0a1e1e1a19cc3ef09061b44850854721b6005427184931a650bce8a88e6c852f0e0c0fb82f31b5a0ce414b804d0036075c19182bb18b22d4219ccdad0b8a16f414b833907d20bcc02681d303ae06fc268837f0aaa351c21c8cab0ec2161c2a78f9303121dcc78886bf19ee33769338c7f04562cce6fb8dbf032a337235fc6bf24ce31fc1158deb076237c235fcb3324ce164c35f834b11791dce42e83690665155600d81d309d2181c21b87ff16b60dc42878e170ee615526d6c29706720a0a14bc2970705352e0f48257103304f40b5478d84fe0fd22fac06f22ed0a5e0fb829706720bcc02681d303ae17d43b08cab08721a1c7db81bf064601e46a38ab30f1a451c7c98827113517d6026801b09d2138c303860d08360fc428cc51906450a5e13f82968a9f003c40c4297852e0ce40e9831707de1b446d690a0852f0ce4179825922f2) (ReplayFast.packedGroup 6 0x17d64ba8a6f0bea29aa6f5c42d2271056e27f84d702b5375631f86390c6600340088712986718e4319861b18652cee319825510610c9e1938feb1ec62cea320c6430c81206e1de881a89bf0d4c26f4dcd8626401a53ac0531e69298e52f8a6314ea29bc49c8e69135d1d161f882c3209a1d126dec1fd070536e604190832072408a6d8c31707e91b1e1b383228d7f1b1c1c146719bda3bec13044e79b623b820d4cfed1ef5024e00d87b11a610056273803d002a3e3a01ec03d03a63fca01ec093007a121c6dc403d8126121c87280930352052c0ec84871e1e003c00d87b725d645646de803d001a0c4c0a5860b03b237548ac801b1bc21afc33881bd08c2373235fc14b0c0a182c00d812d0d7e06b26f0c50906fd37562a4854520fa079c9044dbd890e0c4c1ba8e890a1e48242a4907c83533f34049c6191b7a07648ac80931faa4a3c22b84591f9e42341899175035219c40de41a9802e06a46e6cf5f1b9536fe40c8618812748446dd8dbd03b219640fb8093028536f67a98db908b23d548038619027e0c4c18d908d0ce2115c4828dca8ce33a243384dbb8c664caa6dcc0ab1e1d36de4218888985f0b5c78984571bc12ea621f843d1751208641081fe8b47168c0b546e18dc20b4a596c1e31a1915b600d856c965706ec23084c70889032e31f80cb185e498a30ac4370bbe196430a45f58b52356449c89af0ca217d24f2c48513ca05ec64549e593ca33121edc3db02d52bf67038dcd1ca5279629a84830b96042a17ac4fd09fe2bf2124c3fb04910a4614882f492d32cac5968a63165227944b48daf8c9a10c47dd48d38c1e234a6cbc319070529863608a60913b058444e87dd028522760b086448e271c4c44e490f880e243a6a5c4ad253d1f8e3268d4b0fc535de39b81571fd109a607e8269181135d63288d6da116352e0ab90709a8f0fa46a1c27f24d534fe3298fe71675348e328864d15a1347626093109a1705bc9a581189a0b1fb41498093098e45ca67fcdb9120d23762c9926711ba071c8408dc099f709fc673c1871b95335e5548aa71b7a26da0d1c4b9034505164dc89b1028a26b2330c0350cc2408a664c273213d331e78380c8998b01f44544cab81c627fa64fc5612426475226fc5f709bd2b161ea8ac4986b05ec03e4c19809e031a462c3cd1189075660c8c35090607543048603191605ec8f38f0f07e20034429853503fe0dfc0628db683ab30640ea4c8b8a6a0e0a60ccc351832074c97547179d120dd40b18167260a1c5a62cc5130bc530d629a83830502042a619c2590311306629a801497ef016c4294bcf87ea487c1f7444794f2111c0c08a52837306e40da84cb1ded2f0626581b8975f3bec75687ec969718a48d2434d869a3a62439c655242221cc4274b1f87aa0fb2562c05d02212a8e98091a69543094417a4a899a621fb469886c090ef094c43b4a7b8da2043c43bc87702d5299e84a8bbb09ae2eda530cd5504c5168e1e885a2943b331450e8cfe949b48443ff4913a0fa38f2480c41b1b9d1e2e5508a8915522a8c552878b153d17062e089008f4b1e9418148ab812605aa3d6c9130f59104e7d485b4812b02542099338905717142de837510ba0254455409381264ce4265882a93ef4c2c79949bb8636401a470c8e1156926ce0608f5e922347b48bf8a7491f30ecc67348e98c16181499c42db890e0b6a471c1c719c1104e209834291c3295c53d90ed1571030622b80c09157104c66c47699aea3ba41ab8eb4851b0394146876890ff07ac43f487781260a3443b8d548b3f167c1f348a79dd63db22f2c3530bc9226e67d84b11ba910368968e18867f103419f48959d1a340c0ca8e609123071c6a2486991760784453480f90a636da2c6cf4904aa4bd20c2c461030a42e40dd858c901337042a981c324cd1ffe30989f71ce11fae6918e6b032a3b923d6cd0b1a0a0d446634709a0d21eb2359c9b313611a4e5558acb08462b12223c447136d18365338a65149a29b43848a608b8323a42198aca8adf18344dd451b807e20fa223caa914f2473455243a1901e105a0bdc3a1088e05ec0e985c30d26180c2dd85c10906006c25e886d199213b628481fe888f074c0bd83a10b7617042418281111a13b21d0c17b10d20e848a6865519fa1fac2cc86930bde074c2d48265060e111c03187df182a15ac79f8f1b13e622546d286b316622c7c4b780fd0142352469d80c90ade35da223c3a102f621a48a685970caa33f42238dca874305ec43481d30fd614d41f483210b7a1954132827f03fe1ffc5fb8c9f0196177c1d0880903fe30cc28d8cdd0f7607a406c80f9001a30640c647ff9be21ffa434c535106f074c27847eb850205ea0b9ce4502e6339a359cd3914d1077e4db8aa5155629e455481df153d0df604380c682f721a441b81d30a6a07fc0bd828309060dfc1be8c2f04b236d20bdc7eb10d220dc0e98535090607fc13d85731122111c0bd86b29123074c60c486983a614d488d88368fd7074c29a81ff02160c5c0e9801b18321fac61a484d887610fc2208bc08a1b143466b483b8c9217e2075c7a301d520a645c90db083906ae14a81ab10511d860c4927d1efe2eba29cc1bd1222023c46a451587e2126c2f1429b85362d145ac8433166d0a6e14d8b31085e2cf214dc42d08622d2a0e9c83b109a07f4157801503a6))))) (q (q (q (ReplayFast.packedGroup 6 0x322c0258c3705ba121427885ef0d9e130427789e5064205ec2828405197a2ff40cb8c6e890b110421d8ac106ee2e64050899285bb315c0258c370902322c183871f187d012e645831b090a322c341804b05aa3272025c313060e324424282dd088210fc58282e305ca012c5ff4b058dda1bf496b8c610a6a390a3a3c7471be63e7c1e7840707e12c0e643830d17e52c06295920e8e5710fc21d8fd7222e2e3a367c43d08761b3c1aa83b70e5517963c38c590816178c20384990bc92bfe184802715fb3d041714af797da065c62749a383ae14d457b809b09a213c4316843d02a20574310843b23422f847a589a295ef14d4875861509e12ba61db83bd18452b9618482e29583110421d837703a62ab2282c62d087a05440ae862108762eb456089a30a0a2f8256fc03515ab11fc8994717888210fc025830b05c90cb61a4832c8bcb428438b41f983f2201a1a6c5e5069a3aba273c4e71d55295e0388d7d200a045a35bc6b70eb9064e0c985f784ca2332130ca5704f237220c9c1ff0326099415886330fbe17dc3cb82611bda35222fbcc1504ca23c42f48f8f13c6175c2fb8afd0eea08fc1228549043e3f0409687dc94af36a450c49d59986338c1ab8cee92b71b046aa486f9bfe0d5c70541f390a607ca37bcf5508c23d544378e38882f105c1b583a08a23144432e933b1606256c4ea816d0a221bdc57480710fc62c24577844b2546107c582807d15be34040fe85350502295c35a8ad51a060a745724adf8dee14445748b0312b6275403887e316122bbc9518b05232a18740b683ed05d22bfc56f80fd169e1a2c34786c30cfe09343c98af70a16128457292a504062b5257fc27f1d8245e429784c913ed2bbe038816d0e6a1cdc346867f023a055c6be46f795de2c0c288865d13aa256c9558ad50dee2c247c7827f065e2b7c580806f01fa108c57f8b0503fa295c0508f090192187433e86c5049a0804101907d15c92bfe58185110cba1bdc584832f1602108c4ea8f8f04fe2b7c07e895b00de194c3d78569089e45dc05b809b01da2bfc57b8d3125dd1bde581895b13aa05b4288864d08623f4c39a87370d1a19fc0378f0b22ee1e4c066809b15fe2bdc0ab92ef022a03b4698451192b614440b88b028a2339b437b8b0712b607f45818a570ca20ddc29a8aef15ee028481f867f0e6e3f4c20f842308622c042888b089cdf3bb41914e6d960a2c1c4ea82791606256c95187370eb61cd43b88b071cd712b42fd8e698c5216d237bcae9160e2c0c4ad86f705c21d0456f84b100e605c432889d507ea09e4793906915fd37461f885df067912f626b9142893740ec24d84bc910b221441841939cb2064c6e84179a2b605e272ec13b00f223d26d9d2270e8d35f60b69010969743d4063881689e708a41158d928987130c0e984f2895736cc2558b4a82670e7c09940258ae615ec0124d49807634c253cc307136e1cfc5528a7904da47aa536ca6914de10847818a6c85fb0d9c17e48ad8f4622b2117cd491c3a071c72e4223844608bc6be427784ee467a732c60f0fa938860408e2091d316442d843d3862e0fb418b837b06de0db41ea83d302d623a47db4e618c0a182c30d483d890620f428482c29af70f3488441c39b22070c6bd4dd984fe061a6a8cdd91c55260e4c1807300ea2492019c3510065320e6418d7281e70d4c07941a386ce3d72041c27b14f100ce0e384b701063dd481c8032810b070c1438085034523be4778d509cb71b6c6d24c0d981a263272bc0d11a2d0b5626082d492ff076c0c44917922e25fa726c25711112a263db8a889bb33c5c6ec46b79fde1ada722c2791cf538ee8cb87350fe71dc432891cd0b22064484d447188e21fca471ccc311c633ba5f7d2ab07e9185e6ee85f48bf7193c2fd44bd804a17f425e861693e32fbc787800f002227c259dce3b06922cec7144cf3886e03a259dcb3b1c75086e8978f2d04352cee1a88d45137639324f9c52f07050cc619883828faf0c847034471885a1f5a1cec47107390a3e318828e8ee710bc72246dd8c7e2cea02bc0570db9084e05f92a0826304c41094519844227ca0c5c01119e505e60bc818a8027004c3b94497892e1462486ce6f1115233e97f88ce835b006c0d6439d88c60e7234bc2a112190a3e31d828e848304b40a38697048139160b790169aef35dc8454e4393ca4a1a341c1d31915056e325815a8a4f03343418526903b118c40e4e4183a23ef271ed0c5263d038e873840508d2353c07183a69c6f0c5c7b54e2d83ae38b2717c03921bd38b629a84f120aa389e1c18e2382f63e3a289c51306f53886025866521950cc628583309c2f47c419983750c723fe262ccc590f0d381e79a804f00a221221cec59d073928fe61c83748feb1fd42188a3e94972f3c473c7b5070521e60a086188baf175c43c8a4a8baf09e413789f885a741540bd4077807601dc169863d0bad0b4e169807d03a60764410c13b0fb90b4e3ba87df05a6074475681f70379175e01d87df182a3e9c3ba85d71d5a0b4c0dd45d78562233431a882085a711a422c8f8f0bd215f20e2c1c511ce2b2a091c5d7040e048a079c3b9006e03cc7c082d289bf11fc26f47098e120e92701d14f211e050a120c12d04820a521eec3dd07e137c629d82b69bdf166438085c68523153414847e989821fa2535cd850465) (q (ReplayFast.packedGroup 6 0xd9c850843f0876062c5c74247a16632da0c5c00122520d9c850836b06d203042788c03087a10fc21d837711da2eac09e8bdb0a0a0d5c1098c97196231ac1cd8711031619e43338002818313c46018001087a10fc21d8efd047644d40609129224a3c640078f11048e0da41b390a117562f6c1ab8437196e0bf61618580848f0cfc1a08f23203d03060008efd226a030421e843f048e0bf485d86e10d9e2e3217ec3e50001091e0008efd226a1f64007823b05fa15247c985bf0dc61c241238331088210ec5cc46e38c5611040a881590c4210ec1f48bc5143e4b949058b408b7f000477e8549226a08ec17e8f93021e169406e836925de201432c8580866313c4601835706aa32fa17ec43d087e10ec85d86e106ce1b8a060c2fd000213c416291350476152477e87d9001a003c01d80c10b360cc42c285e10caa220c262836906810cc6000848306610306183823b20f603042418a2710b50bf6183800109e20b1417e8c0306ae16fa371d0a117b51b86220843d08762f0a2dfc001226a3bf437083e58a92037477e8f930b4a043c1bd836906ce20141f285bf07e91b86220843d21762ea45cb86cf86ce428217ec30704763bf48948f1900761b3c1e98f2d05f91b3e18390a107da343a29fc00725950e8e60184f1006a0c241d1452b8c1e0b0c46b45058c1e20da278c3b7186d10d69648f2b21c50ede37192eb00010b6e18982da85c7000424184c1090a074c277400385c6000c5ff439b8a7e03541cd43b1800210f421d8b9107ea102c16143998002120c29a90d6861b00042418441087e10ec732860f0a5614c446f8439177a17945e342d58002120c96e82d485d3151c30787d521f223fc29582c285bb0c24025cafd1c7d00060258c03000226ec6234003888210fc9624001986e00040018c57076e312a000c003186e0b74018800118ae312c1748c5285bb30dc0018c5705ba0c341db8ae925c62ff431e90fe861b000c625800118ae0c3401b82e91802446465b430d8002315c6298c47182e2fb418690ff22161ca402a8c290cc60bac61d42e989020ba2186c35308690ba61a986e10869000e61b82dd0282311c16e8003061a0ba471b839917d60c2c60d439987620e641ddc30b17d90e6671b800118ae10f464b83bb07321c3c3b28f3b18e10ba616e8c47061a315c2788c3f076210fc21d8349065a0ba439d8bab0df60ef43338beb183e1c5c97344f1861a000c000833198020c3c660430d8662000e3eb800118ae10fc21d83b11fae000c1dd83171c6e2e145c7872b079a0d24658400398ae0ec47eb8003061a038c60f430d877a206c18685050dbd000e62b83b10902000400183bd09e11416331871717f1000e5f58c27183a1c5c1a4800289e3000462b843b15fe2e8459d8cc08777000462b8c1b191e325c1de830d05d232321d8c031006e2faa198c3071c0d0c3621e843b080a2f2a174c32d0df246e216ecc0300970b74025899306ae0ec2025c2e9186e012c1c2850505ba264c21d83591741012e1748c3f186e0ba416e89930096315c342830d087e413c0048caf15822fe2186c6ef0e2a1cb496686cf0a090ba616e899306a20ec216ec2dd188d071e0e38c7685bb0c3461b804b05d20b7462b899308fa110401a83570e760ef41da83bb134613c41988c1d1e1a071c6c049a386ae323c21d8b85061232ba1ddc4411c6e0f3464c8f0d038e31d21dac43f08762eaa175c441087e0baa198cc57077a264c1ab804b05d20b741bd83ed079a13c4000833106ea484421d8bb486630fd40a8815902ba10ec1b887470caa2e4c5228a57134d0b7618683bb18ae264c23e8c85006a0d5c39d8cad05ba44645fe42dd86ae0cc401a871f059e328436f82dd0cc61c5c64942e98776315c4c985f305d231e2198c30f19790ba62f7804b06f610e4198836908160fd4174865d07e10cc62f7843900960dec1868993087e10ec1da89a31756385c47f833093470d441ab8c7c876b012c1bd836f0bde3edc18fc3ed07aa05aa186c04b0776264c1da838521ca3c4c18f845b00223c6c1e6843b0a0a313c61d8bed06a20c345c243b58096315c7e789a3076a310a560d0cb191d268e0048c1e8777315c02583b70776268c1db92e1251e32024d1cc371f9e305a4c9c00118a50b761e683671099012e00082dd1326322465b804b1981264e000831b196d0b7616e86e38636311a367c35908690b7618386cf190e00d416e8ad5192a1b7c331871717fe0c8465a46cf860e30dc01a82dd15aa012c96886de8a0b30fc62589f118850e8e57e8ad480970b74025830718ae120438f8035000214146518c9715fe0ef41db8c27197e037c20283a31a9e10e41e88dbe8a0b120438f803506ae2b5436f86e30cc61cb41718c8d09e24b3c64944f1887a10ec2028bac876310ec5d042dd80960c1c62b84810e3e0c5c16e800118ae110421e92e3196e3274202835706ce2e5a16ecc5709021c7c01a8001088210f401386e3196e32743968357086a0d9c6598405172d012e1838c57006a3f5c0008cb115aa1b7c331804b191e0c5c654404b860e0b8c657400198ae268c6458307009630dc16e8001006a3f5c6214001860e110421f8c0f07623f5c966800100621c445f4866706320b9460542dd9346322c02582dd02f6301c60883211826065c5f444098812168a16ecc570d06) (ReplayFast.packedGroup 6 0x44641dd83b71605000e0018c43076e30dc627911917da2b9433186df0dda1bf400080070ef6001460b83b91896038c1748c3f065a314a002c005000e026c0a08c4b06a60d1c62982d5187d0016627847b15ca10ec33186df0e5e2fb41908b848007001c00090dd186e001c00283b30756000c61081411965000e00283ab076601dc1cd87110cce000a03bcc17000e000401f81410fb231a2002c0050dbe198c3878ae5258e0262002c43d087e01fc963839b072a0e4c002845305a20c1c184830b017e2ffc6128001231601da05fc00718422fec633803f1e6218f40be407f8e22199c03f8ae5013332d4001cae505d6000c612910b18b5000e38b8bff0612000a03fc7110cce1c5c16e8cb517fe0b74388866705d6001c1908a7518b5012e2028d4f1955001e03f814b01320004003860f017e0004003860f087200040038483013213c412383830a620b04285804b0036179425f852a8097183c24185310a16223446381d51ab5001e04c8c0309e200d4000843b000e0b0c12380c117422e14025815118760f4c1b38c9d038e10d20a8c099000e0b0c2788247087603045d08b8500960e8c65a84f1048e01fc61283b3195e27cc1c18407079e14dc1f8404b80fe13c41628001184e4bc41cf8cb71af6012c64b40c180fe13c41628c0308760d2c1ab8ca3184e0d9c2028c9725e22e24025c3091981001e04c807f09e20b146018001087a10fc21d8377000e2f6c5d683570182309c1b4804918c610e45ad86050c162f2c5c083f118f64bc41e7828725a5001e04c8377060e107c2788c030002155c3168627087e10ec21b800701822eac5d88bb505da012c6518b5708f61c7a025cc0309e200d4220843f08fe2b5426b871f0dbe198429f8c8c800f10dc04c8377060e107c03f8c0309e200d4220843f08760d9c202804b08fe0d5c56a8f6f0dbe06fc3318661000e0b9460d82cd191d012e03f84f1058a00042ab862d0c4e188421d8c27192e4bc40258bd10a422f4a04cc07f09e20b146018441087a10ec5e1809917320dec1ab8151080a10dc5de815925e2309a0accc03068200020a8c37b088210ec5cc8c03066212141bf4099887611042788c0300022e641bd834b06ae062c65184851cca327203fc4f118060004220843b00fe05441a583570316328c89284830c1e31944898c7301320dec5be84c3050e317a04cc07f02a2062c0008c0309e20d2c1ab8ca30c1e3edc1638099048e02fe1bb88368133006c2418099083a0bdc70b40998c1e120c00d88290b32151c20390cf05d2143c05f823d19ee0fc42698ca5013206bc19f4151858e01fc8d08001061a151c0ad843b118211045cc8f93058e01fc076815102b205747f286310c76285417e83750426030c1d888f5131644842c08a57101a2e1217ec001061a151c7c9844108762e6427882c521920be41768b851e6e21aa0adc43b118211045cc8001061a151c7c982c700fe101c1aa80bf1032056c1ec8483119e14241ba40bf818602fc1b883b111ea0bf20adc001061a151c7c9844108762e6446082c706aa2ed420f807f01da20641ec810f1d120dd477e8b6315e2143c28592f507322ec45bd857902b6153c9408aa48763059c06180bf06de23d494d858086ab0b1c03f91a0861b01fc163843b17b211045cc83b50002385c1e98c46858f0b0c21e843b08822f0c03f837701822eb2161c43d08762f2c2788b91058e2eb20c5c4f118060d2c1aa8ca0818313c4601800106960d5c1aa8ca30a0a328203fc18b00fe0cc4220843b1732062c03f8331076a0304000843d08760da41b3830d0586431c8508b7085870ed407680010aae18ac0a881590c4210ec5b190a120d23ccc20782c304ca2ecc87e8a14861b0d9c1b4818b00fe0cc41da80ed09e20b14000843b061a431c207821311820ec41cc85990b6e00ec3638d0f17090e6621d8bb30002155c0a8862107310ec607680010aae0544310843b05860ec2186c36706190ec65d98399a44a2852186c18b00fe0cc421d80ed076a0c34000855702a205640ae8621142a48945d983e9170a295c4c5430d8002155c21e81510c4210ec1ef92e907c218e40b0841917c6489451d407f8002130419f848300fe151c7c990c7081e006c3c38509241e005492a407f8002130419f818b00fe0c341bb81d31a390cfe24186090a6213aa186c4f10002062c03f8369048e130424183990c060b8e00d8786848f10fc21d833f171d01fe260848300fe425a0c5c3e5000213c4601843d087e10ec171818b17562f6c19f8357066e2e3c1bb824683170b8c1f2836706d2062c000912901da13c4601855702a2188421d8c4125d218cc4698cb706ae28545b1922517650b8e1f28369031603b42788c03081616fc17184c1061a0b1c1d8440b8002155c21e81510c4210ec5d68a1516c6102c91282c3176516fe00083e506ce44a406084f118060d5c64b8cb118d60e6c38886670e2e0bac6008fa718b90f9600091290182300c2788035056a110421f843b1e4621341f2837b11a22e641ab85bf05c60c8464b8cb118d6318c6608c0101aa38822dfc00118824ba42a190f9196d0f9600083d309e2300c220843b06f62e641ab8cb70c1e0d06260848525f1062e0009129031621347968e372141062e000912909e20d9c850818b067f10fc21d8bab058e2f1a0c5c0012252))) (q (q (ReplayFast.packedGroup 6 0x115c789800d06060f349478009200e4bec6a08e491b12384c34280331c690d061bc8450867f074c18987e91145042e0e9837f0a0a042c4f284ef160213042e5817b108203140ff410b8a0a042a0e2c1c5068a2ad2198c431086628a2196c889025e1d8218fc1710a4d0c3605a80cd1fbe40b2185c5671b2500d60c0875d0c52093a018c0350062330a03bc01b0b9201dc6dd404d81b6186200ad03b002a0132184c6050c160fc217ec2ed018a145c41742f7885e283a175c2790b22496c07e8181238501de3cf84e109ca118c03b885685b701bc8e842d583a6076215ec2e11d110aee0278051103107e64f389af09b227b20d8c7f5071102666638f4e810f4ba42a391d2800b07f404c8643000a021c79a81591151021e3218f351b95001632d81b10132449c3218005003634ac19181a30082171c62480ad0f46021c389816a8363026400282bb13e634ac0d1c323090e39ba04cd2ab013200144dd8d2b0a5e17b429a91990b7a170c0fd85350cb6449c321801b1bb2204428a8a4d106210e43dd829b1b9d05660fd8dd8813334ac3218d0d0a1a34ac68692ab0c86056404c81fb05163d7a0acc6430cb605646958d0c82b726ec6e540c18ca238f202ec1fb00b9017e13d8ab280bb45e418b83191b9500160028377062e06c401f813b03e601e415e84d3047a01740b3881680bb07e428d40058362001402e813b0182343433a805f07aa056a060c1fd0bda449c28d827d1589017632d81b100ba068c16a801b0b8e134c11e81410276208c03c837b06de036401480c080bb006c2cb805c85ab006c7e783131e520b6c22b85c700bb017416a41b1836207f489341b185d60c640d882e885d706c488682e99ae2372a0d8c31703620dec09f836f063d06c60d882f7062e459432d82d51b9a0ba42e185350346204441887bb25220bac6d683af014e2cc2174ce2f05d106c671781b105d335c468641b18a6a196c17b81b122ca0bf416a8dcd04fa170c33991fb113e090c174851307d90bf617b865b03620b54269827d0ce644346e541b185ee0c6418b8377092a134c13e81b085ef07f432142eb862e0fb2174c01b0a12110a16ec52f07e1068e26281a285ab18e42cc87a4859b013c1ba42c99b160ef472842c787e2178c66c42c59332393a071c94d1276038c4a442c3921a222c401882d079e1042160c7a3100d041e0bc8763003e041c072425f8ca201bc13c8d6c848f370c0ff4241847221dc66d421d9dda07620ebc61b1ebd041e0f281b4818f075c2bd84870482152410c821d020e04a400c801f00221e3c89a80db0cb20ac40a181471aaa0954405860507e2449c0f681fd1496031a120cf8f04823bf45ad81d7090e15ec22c80db0a92094c3608fbd1c8207946e98cf31dfa095412980dd22da03e491f81fd149509062f08b5b03ae15ec22c80db1f1e0a0c7be8fc104a63904424421b9e0e4a8a0ebc0db0a92160c11c8f8e838318243018483002a0fc4299821a802b00542418535250e2d6c30781d702963f3412390c71de618fc06d8d1d09de070412086bf1df60f8471182f906f507067e68d1d0c1e0fbc0e08d610f15075e0eb8fcd0a6a389a0ebc5350906183c948860903ae190c158880f03fd091e29a85430036120c30791a11e064b7c26085a1164e44540a542419de6376c0a5801b11ea413206dc57501b6180c00d824109c21e74299424181b6180c120886d1f1d090606d85750437005490741f380f212520c2c1db08ca1e020bcc1e7245d036e06d85c31f1d036e06d8b5b0bc205e40e8808b1e7e359c43688a882f319547ad80db20fa03a42bb85710436178400d857502f23bf478c90f51faa220c01d87951ac60dea0bccfc101b73e3c2dd8655003615c42ba81f301b602640bc878107e222c430286551eb610a41258a3282f3036c04c81f303fd036e2ba81f30b8619547ad801b0ae2241c06d84ed0aee170c2dd865507e218140a58ef321ea1e2467d40db8b8616ec00d85710aea15dc32a878107e2111430285dd02963bec77991350a9e431c1f18b2b030a07d40bc8fa701b6010c7e38d0f136a2a4c5488a87152e471454a41f383ee07cc2bb82410a9e076465d81bc848307cc00d85710aea052c302886d0f2a37820f9c099003607cc3f7886c83e719547ad803d0aee02a404c80ab0b8618140fb824b21a6392c1d689a50ad6205c4738b4a82bf07cc6e340018002057a0e3c0010cdd06be72a83b91b2106362b9857b0a1d062e0be825e82d3037436e415d80b606320adc36f02d505664258ccc81c724640b782710fe61cd422680e3129e196419789470842250a071c59101c505460c8824e81c7173c4a140c186f60dbc29a86431c5e02640fd85e9049635c416485c3048203044b49267014e45ec5c340c1814e359453c8aaa813315dc0fe85ed0aea006c2b885091f1e16ec0fe857710da170c00d85090cb614d42228099094222c406084991b9503062ef8cd30936474c33b84751c9626946b28a6c817f0d342734099994e38bc155407f807e02b203bc6031079001e6848d1f07723352001c2910f7500060018c3b0002001c627819718610006623807f0001001e0018001000e01dc5fd8bf500ff0c5c8c540078006001c03f8bf11c5e31b203fcaf700ef000c61d8e2f000d017602e8019007e04ec0b440058c7a3cda001cc470006) (ReplayFast.packedGroup 6 0x21920e2c53505a60e0a084c01b007e114c239808d07aa04247448886821300fc220814108a630f400d847301164cd41e8808d17b20424457823d021a3ce45f782d310f20abc6168809038a373a229c4410a35110e0f49178888336f401f813b00361ec40b581fd088200fc61e83e90276006c3d8816b03fa07dc475828301ea3142220c0df18a110fe1bf927f070510f684e8fa9089910ee32c8f5a886b0bc45ec441d99ba240220cc86d20990eb61d6904c80c30434030441182c23932207c5970b990d563188354851b058c1464095898a02520e0c1c1018d0e7622d839c881708f489081c10b860fbc8c38283021e19647ad90c7179d10166dd92110c321d1c1f783e70c2612248ad43f9837e23721f2c01b0ffd0f7e248838287b733f428c43b9803629321dbc1bf19fd0ebe0b1882a852f223c14b4349869236e21aac63b121d06ae00d81aa869736b443842f78a960f6a149cd9f0485087e5338aa8837710c47d7419f8c9a48d20cdd2bd2581057e79285b28197285401b8a1b033e285c06589b7124a057c4fe82a120ce283a0afca15006e286c17b80cb136e285401b8a1b033e285c492819b25ea08040af89d102e2135c7e886ab0d7212f439a89e70c4a13f436292ab041a242c5068a1913de03142d5916901f61b020cdc0cb136e285401b8a1b033e285c492817109ae284c3fa85d30d56242c4f392ab075e28620afc0cb136e285401b8a1b033e285c49284d709fe12ec2949319033a27f434387f4819700dc50d8a15033e249450b81f713a241dc5074037833e285c01b84ad095e28640658a04806f3e3c132819f142e057c50c80cb255609fc4c1803713de24940fb89d1016a066a0afc15f006e07dc4e88f8f04ca06ec3ac877113ce283c2b285b28377067c50b81698c9e30aa0afcf8f04f627bc2c882650cb2067c50b8925065e28545098a0f02e21084209844c82174a8c39a87370ee21d6c73540cb8216032c4fe410b8bc2036c4278107843e388a065d2ab006e249432a86830fce3d6c06d8a151426213c0b887a1141e44dc50840378196057c14981071f1e19644db819f1d5a00540a483f1025617740dd80370705041e14980cb0cb2279c4db8f8f020e0a744fe85e120fa3f040b483f0820f26dc4f38f8f0526032c32c834b0216178430388bb036a041c539410b936e19641a5819f142e0fc43098e19095a12bc50c8a050b7a042a1a5c19f142e183c302886d143212b41a54293819619644f3819f142e3e3c1498355028218141f8886d14320a0c256825508190d5614980cb0cb2279c7169175224e05043b187ba85270a4c71686188527057c065865913ce26dc0e0903b0d6a0a4c4fe88b1007e0a746a88ddf1b020ee45074293819619644f389b720761ad426489fd1162284c214829d1bbe38441fc8e1320663e0c41f415f819619644f3821f02be010414987010c310a4e0208701107e059c0a0800282bf087c065865913ce26dc3f388bb02be45d430981b513fa17740078017053a1db422e415f843e3f340af814a836b19648ba90490c25057e32c85450c0a121c87085830e8a477c43440cb936e032c10f921121ba1c0445d800f1acd032e14983b7033e032c31d8659136e3e3c0da83ab21ea04f46b3815f11760d5493343b78c76279c4db829d13fa421c1d58d66852718ec4f389b705260a744fe8d69210d0a4e7c786591c5a18ec4db8d2b24ce07ac16588a4836b18fc50789e7136e067c1d58fc11ace27f414e8d811c1e4a0c1de8b771c39067e29a83b707be07f44db81fb13a20a4c1ec89fd033e375c86683ab03690ede0fe89b703f60a4c1ef89e70cbe1f9c14e89fd0bc2421c1ec852d09ca13841db429387be279c50d840507ca07f44db82a3119a07f40fd80630cbe499c14986431ebe061c71982ca8527018c9338c3306ee14bc29a83f110d222ec45982931086095c40943e5880a286c1ef89e707ca1f7c0fd81fd1e7e26dc151908d119a05ec9418a890eea2eba203c4b10b6510164c1807d07cb286c1ef89e703fa1fdc4db43df87be4aac50c43df942a2494466827b13de1d045028f4f0e623d940fd837713a24abc50643d991f6031c83e43d3843e05ea1e6c31b07e90eee449837e876f404c84087550bc2007c44243b583021ada1d9c1db1fe90ec6170915314450ebe2b08a0e8063147c02481d8805b00c4671802d1a750eb606d89e88757003c00b854f014902468a88cd901222352180c30107d20c121d1cdb3074d0e6e326827307360e640b783a304fe25342588c9f12850e8e183873f0c9a0e64702913d1d8205fc466894b232a12bc34e8734873709cc3268399127603f47cb894287332bbc85a439588c6116c7af8898872724448c642cb8726058c8bc8ca7055e095c12c8251059609fc0ff852f072a20bc41f804124a50e563c68d64872745e4157825704b20944165808904fe36dc0ff837700463592165c1e31a0a0b2a1c4cf23099a0bca1aad08d186a23c215dc28104f6169a03dc32100760aec03d434d9b0237f41128de8869738644488e58859b015416643479cc222e21a2c1f7037a0b52181c85d07dd0b5e02e8322843f14d419f8ff2806f05ec45d402f806e00ba073c0e72401000e110800304650396122824301ca094c10f4033862a0b5c01980091fe6391a16bc315079a30ba019c31505ae)) (q (ReplayFast.packedGroup 6 0x1f8a116c1a717ae025c5c5899d145601c413c87e2834f025c5c5899d00ea2f445ea86511f1e09941cc8a2a812f28ac5e88097177e26740b6806f0f2619fc39b919717aa4aac5a3867d0d1a33248a480fd045a09fc5b64097933a05b40d38ab7012e4aac5ea827d232d025e5a381a7156e074c011899d02da006c0fb8511016a01bc65c80cd0cfa19fc3628737033e465c5eb8bd50496025c5b69229179109f639b867f03ee144413bc0b5208109c607e803484d302bc98e425588623c22116c64d1f1e2f5a10fc64d086241d20d3c023034e3e3c0ac899d17a205c432c80a11eb62f342118a2b00de1b2c06441a7843e2d1c4ce802301422f5c55182a3039e1ac4340899d034e28aa10fc21f25562f5432c83fb17a228ac71d8b6c843f2f5c0118bd125562f54324899d014210c47858a2a842b1c2c9a341f383b207fa0eac07307e905ee12888d882c7464c42441598a6a0e0c19f817a812f19542cc87a107e21e54908407781b640c203ac38300e7036c29a86190036036c1bd807300ea115c2308c550a5e01dc24c83af00b6056203bc01b01b6115c2308c551cbe0aaa03ac01b01b6195429a837b00e610dc002852f00ea18dc2e383f1088a01f42ed92ab04fe0eac03b8f11012e4a3c2444097a132050c1d381630066334401180970f5901de24991af05e501d606d8dba80e7036c03b4023819626240da8b8300ea01f40118c8b01360752011c1b5170601d406486810ebe07cc33e807d03aa0e0c03986430dea1a340da807d170601d454f800511862e9403484b106560c446e58b6105c2008a0f9c1b51706134429a92591745075603988e3153d01ce4c481f70a2202d40da8b8303fa2e8c257807309fe0c7c5d041b58196075465c8ba102de262403781b503fa07dc5d185110ca6097c8009177174a2d846a38b9c836b07541108a9f03e60f4c10a856b1a561f7c0a5814311763f047db81ab211e359c20c81b4842b07cc1e981d5153e032c4c4806f19c2238c46182a3053a022c5d38b79036a070483e41f383aa32e454f8f8f174e0a8c6fe41d59662032c5d0898904be4aac5d24097940e01d40398928811f023c04b837482c7058c8124183816e13f418f4017801a005c0c18796838f261c12f8b928003033433f8000818302d406041ad88d208540de41ab89960ea209bcccf077a33c2082c9c3026e2afc0d58acd255629c40d68acf082a036c30a8f8f158e2b0c13f8a81156e03fc6048f43020906b60d58acd255629c44e18273138606ac56692ab14e22adc07781ad026e2afc8148ac6835b2a9c2198ab683572b1c09b8abf0b1e270c07f816f0ca206ac56781ad150219641fd8a7124162ada0d6c1ab159e105432889c302de2a9c09b8abf01fe1ee456184231a1610f40d680ed0aae0804116824314e106ae32889c302de04dc55f8aa701fe48dc21887350ee209dc53881ab150209c40d68d0b065210f20d5c9c3154e48dc09b8abf0ca21cd43b8827714e21c848e582e10e621c94218816f01fe08341fd8a8b0c6a0aa40d58ac307ee41fc0938aaf064a0acc0e341ab826e2afc4e18651154e48dc39a877104ee29c41fd863104f61c848e582e121620e142d491670666122c13c8e04826f270c4a58137159a097c5634137958e06ac54c816f12964aac538839b026e2b3c57780db0c2a112c5618421156d06ae55b865d158e0fa42cc816f0b8e036c56781ab1f921a6a0d8cead0026417a0d6d05d215611320d5d2ab14e209a41258a8082cb166490d413784e6270a08cc197032a093a056caa30159042684a821e815b2adc5518abb09aa2a7a044c12f1692004c0a3407f8b0237ea03cc01b0581004e00981fd011201fa009c08902761f74084801b007e0dfc1c1801306461ed472e881680270e0c1bf8089007e01e409d87dd0212006c1898119015a0a0c27a816b018a39bc0098457120902b601f8089021202b409d87dd1bc6372a08cc089007e02b401e8fcd06fe01e409d87dd0036050431986390c7e2fdc08c828310c203d447a813705ee0f7c69791670ded046609d8bf70c72022401f80ad007a3f341bf801b09ea095409b816a80f304ec3ee8109028200fc04d80ed04ca001403c837f03560c8c0b28fcd0c6618e400a85950b362fdc2c38299026e05ac07d92ab0f4e459c6e78def023104de09d87dd0036050401f833901860dac07a813708390596084813b0fba01e41918fcd0cba171a03cc0890212006c09d803f1cba01e4457881720660dbc897830503e619742e380db0515046620d8165036205b408c868f0cfe069e03780c88113069c044813b0fba04240d6805d1cde115c8c98dca838b209c2fa41ad86fe022c04680a90a9e09ec48181fe834f02a4045813b0fba04242a781d5034d06ae0028382834f359439f8ce8821304240d3800507dd069e08483ef027619142e181c504fa26ec24480a910f2171401f8c3d0212006c0a083ed0356397403c9033102e06b492183a106022d2c18181a71efd06b600d82ef06e630e406281ad086a0b4a0d5c1090b86071413e89bb091202a42de85c5007e30f400d814106fe06ac07a8de306720b1c6f9836905e10b1e61c8a3f05560b1a0d5c27d027619141bf80a9038a170c43c85c5007e30f40a09033102e43d420b80c505a607440d542d3985a107213ec109007e17b4056851b04fa) (ReplayFast.packedGroup 6 0x4d68bc89f6823f0ad47c38ade81cb05640f980c183c630cc13d82af03de49f41e8405fa2ae061a01bcf8f03fa017c003853503f600dc060823d151222ea060c535000e22ec060865707fa3ef40db829102690306283817903e2090409a4037806e1cfc03e80c107ea33a2060c0db00bd00de02f80db00be0394141811f138a246429a82650aae001c4e0803702e241944de91870e1a03048c1411f81ca0a0c02f853506ee07ec1328557000e047c4a689371282252449f919702de41949458731128a3d948c3870d021e3f6c3e4819513a9047e132816d00de295433e868d023e106c7f88a59155a2a9455e830d230e1c3408783250f921eb208fc67f0e6e2b2455485e71571039602f81fb04ca15dc13d80e506ee03c607880e3021b05b4223806f021a0f8c5588a5b1506232c33d410d82da01bc20d83e314fe23f4854867c81e324644d689c5136226e44e08181077a3f6a072c05f04f615dc132855700fa1cfc20c80e5138a12c467640e583f6038c0728a5b149e12c40af8b4e81cb05b405a80cd0cfa1a343b88b4f080e2a0a060c52f0cae0ddc6e8405f80be14d432b811f0182090c2a68007049101ce037841a80bf3e3c03980e50a6a017c06083ef102221cc3dd40e58a6a228402f86570f56186407280c122ea01cc0fd86db07da34e41bb8511168a2c945a181b526462cfa039c0f100be0fa403940f18a6a017c6dd92110cae1eac0fd828307de043c1fa8bcf06ee200c8f082c880bf039406081fd03f614d48ba80f1083e2284624810d0506017c72d8535114222cc00388bb1bba29a2086c535114222cc2ed86570f56001c3e18cc511760ddc30640f18a6a1862072c0e506360752072c535000e07f48ba81fb114222cc45d908d01823124454828300be185a060c0e50182010c0fd854f16960ddc78940e58182010c16c80e4818307ec32b8535018206e408f86191b761d1c9528bcf07de0434087831f030e03c20dcc0c103fa07ec32b85350a9e3e3c20481a70c3248441bb80f1027a36da060c1fd03f614d48ba80070cae14bc07282ff0ad6153c6dd81b90b8e0302072c1fb0a6a1864466877504f604f44448dca818307f40fd853511520a0c45d805f0389001e003813f0fba07f4002852f1f1e07ec003864301820c2442980e507ea372a072d1270c860ddc02e81a3116a1902060cf8f000e195c29a8f5b07b207ec86686430282107c45085db01820ddc32083a10822000c07288090c19030600385351142177489386571eb6200c0a0809b200e10246d2827d0a22250c55c80c1156903c624483e4800f3e3c0fe80131f0614d430c81c1000a24242ef80f10bc240ec32b8643224e453c69581fb045a098c00387e5179e0b5a131c1fb0c860a0c4d98262800f15dc874807d0a6a099413d823d1aca07f439f8419000e23820e3c149028e4c543088670833717dc0fe841d119a10640cd83f51e5a197c0fd852f00be1f6c2c680e88337233403e865f07f614d41f98ce903360b2c151829d038e0f6448b41c7972a071c50542cb8a6a07ec44a82cb120d106620c8a96883b09fc466441b9aee465a20cc93d136a2a6c39f8d74882f028410f440980ea0fd21feccbb209901a602d806887f3078c619830487ef29ac11143e3a65229521eac3211c090f4e0b7817112450f4620888aa877b1aec39c8f4e875f153c5a543a9886246ec0cf43a186fa1eda1a6c3ef1c09088e1a682231afe08a46f343818a6a05646f38c8b082a20da1a5c34b09e6366c937434b91de3602164c2af069504de1649119026e065471482c9223205fc63f82c9223204dc0ca887c85930b247124137826e338a1b9c5611f110dbe5f3890a84a7094c66d436d979e0f8a1acc0cb15560e6c552433f8c0228a2199c4e924c90cae26c8a2486531354065431f862e2c7a051c6e701450c460df8868810f1664043430b88120e9a105c3d702d5069e18b83ed07ea0f54105830b03fe0e043c6836d06de0d9c48181a710b90c2e105840b0026099418b83f50cba01d4887852f03f635c43c692ab10c2153c1fc8cdd14c5082e18b85e907e9035606a820a860b022c0e88d6917820abc1f8425184a20abc46c40099376332c69383591a4a27c418d80091a310c066d58d3685ef03bc18542f3a306260a178cce1199e08d467842d383ee201a163c4cd07f90b064378d368567135421886b8855708846ac42a989fe02d418f4293948a01bc4d34273819609cc1368b1c84fb35943a78906845b006c02088ac8407182c2c041c3838636020d3c1ab02d500be0178d8281e340ec31b407784f60a4a026c1c90cba025c955804d133625bc32981a703ee17a41258511197205644bc84ff0e4e2614101807701b603c442783e9130217448318996840701344cd80970392069c0fb851109fe05bc13e899e834f013404b92ab12de250c32e85e904960564101899f0546135c0d3420392f225bc06d80f110e6080c4c0404d8392025c11685e904ca0564154841f0112013423842a980de194c14cc7af02ae402a101c023053a080c26c8e7284fb1ea4011422d8392025c11681f7049614447628b6a845b4aac5a2865d012e2ad411680db1f1e05640788b7f00460a7426c81a6845b4aac5a28ab5012e2f4c26b82a30bd2069e0ac8e1a812f2f44515822d17aa19740d38bd7012e2e2c4ce80712676)))) (q (q (q (ReplayFast.packedGroup 6 0x14d401988bb011e2f02041c0370012001429a82c480e32a741518b2e806f032c4668265006e0b2c0418071021a369c037898f20da008a086c0cb006e0b2c041807119c2446403e830703fa1f7c16581fb000a066c1db8304810723341328bb517762644328806f22920e640864071859607f40fd88cd0196001429a807101060514031821105f1051646681fd03f60b2c0388083028a001429a88e3051a01f2041c0cb155229940c38aa514a60bac041407183fa032c11082a3030e2a94038893e859707f446680cb04fe0a0416582d705d20bfc1868071166e0a8c552430d83fa00dc002853506222aaa038c8cd04ca01c43269149060a0a8c597837716510c16547837715390bfe46681fb03fa09fc14082cb05d200dc002853500fa1f7c88c889d06ee306448386c122fa2992174cce12232385216bc1fd006e264449f896b028a0a8c88c8ce0859707f4002853500c60c440c3428d800a14d419088e2842309ec188419b806e07f40a28aa5127e348c0c39148828b00146a9410d970e0ddc5cd4049800a14d41088cee801323340048281021a142c004836b0cb609941bb807d0092001429a81fd04fe00dc0fd873f14c61f14148819b06b22874165828d1292296453f816d02890a361cd828d129d0b2e99a86b2851b01c41cc8a5d150a187430f80fd0769066e54b893d14ee26d452883d3028b03f405a81c5019900260fe819b021a09941bb807d0092051439f8037051a002416584b115910b2e69184b1129a0e644e24009800a14d469080091a890516086837700920512146caa9154a24fc0658aef1e9d066e0868377009207f41b3807d24f605161328418821b0014791853503b223340cd826500920c94140827b03f6038c0868144833723340fd852f1ece066c00282cb247e0a32165c00502d6096c1418dd5051b0ebc0a1419b8cbe001419e83f11a9a2d22024c0050a6a22ec7918377037e35cc02485eb103e06dc0cd828d00fa372a146c5bd07e9066e03e8d0c82b708842bf40f18166033203bc24304f60a32002c0050fbe07f479f405d913e01da003c2cb03e9001600381fb000a07f43218ce6800f056c00282d703360ba46874005919a0bfc02e8377000a099432f81fb03fa190c1be852f000e04bc0b5841107de20bc1eb83050a6a2024078400783fa2334009864303f6197c003853508723e0c0d887ed185a0c3495488090d250c3600381fd0c86197c0fd88cd087206c46168dce85ff00141fa415b919a07f4020883f03f610440ad42fb8aca13cc6fd42b5a5e610e2108ccc306a23392107ccdf01cf0f5403e40ab85f6043c13d82111e664c4c2d288cd25560ac41bf843f179e18d417680e901ce084c2d1805b056a083c0f48143015607fa17dc27b119a0e0a15ac0e70483016c12041f3895a193c68a41c58cfa19ec3628f65006906d608b8749078d063e38c91c90c52104a048c58f2096055c0da404d809a063c140804d81b601d40838dbb229a0c6c03a80db020e213c40881c51b76177430c86550f56024401b8075009a036c083884f038a11d40f982b51a7107ce0f980db00ea041c01b884f038a36ec8a685dd0bc2484430c86550f560bec3db86be85f7204408390f5027a1fec77f88bb075620441a2842685f301bc4b541f381b601d4083884f0bba17844088619038a11d44398037009a0d2c09e90f50ff63bfc15a837f018a07ca16ec4c70a710b66328843c85a71efc4ae42c98902138a12ac64d04a90b0e0838dbe831f041c0c742b5820e21e213ec1071ef9098e1c08df88493041c35a422d83a235a210dc1070875080e083840483db11a413e407180e21f8a0dbc53705b906d610d931e820f14d41c18535020e20da0c6c0df0e8e098a0c3c0cb00de24fa0c2c5c3047a080c2c083ad0a9e3d6c1a1414784ea12b42fd86290b5d02a67bc8cf480f310e415a8f54803700e42bb801b07dd016613d81f7030d00e62b9857b00b200e4003815906fe365c0db8ca710160abc09f824880b3006c86e85730af608f4003838306fe1b1c19181b705de06d402c802310c615dc2b9860b0612368c12c8dca80b305642bb8573017e182c13d8da280370b6406390dd0ae615ec003801b03fe19640c282c30592031409f8605061221241c183dd10a1006e06382390ae615ec11e8159012602ac05481d100f23c0c00d8019028e016417c82fb10923da40da8be524c6133a0a3cf03045a0f9c2ee863f002a133c42481ef1ed101e60638573047a039c0a380ab018e08f40498573086e21241d3801905a60f3c18481ed031a01e2169c0c70ae610dc1d3801901ce08f40498849000e0b6486e88e705a50b6606382390ae608f469580390fbe024c16c80e710150b6601c801b2352013c4248014859721fc440402f96a200ba063c2cb03ee036c1418159018e1b443ed88eb0876207468380191ebd0b2e00382cb086e0ad47aa837f07060bb444b42cb85860b260ac926300264a4400382c906ea0bb41c142c9855e022421442c3800e0dfa15ac0db20990a761a98d8c81d72cec772401b803603aa012c01b004909f600d839484c7006c1614029803600a2124c01b0935063600d818c8483006c47a422d8036167a0f8c01b19ed07be00d833883ab006c48a41c580361e820dcc01b0f3506de00d850e836b006c2fe4179803611ca0afcef90561) (ReplayFast.packedGroup 6 0x3c420f842d084205dc0fcc27d0bbe2cd20bbc29b01e301cc078897503c2471c39b81698eb605a2078c07309fe078402680f112ee24740b787a912d503c6039903503c102fe1bd80be80cb0194078410da0121dca039c1e1021a25d403982f2821b0bcc0388105021a02d40fb833c821b078402682110c9a0bac1798171208219fc39b919481af03f40e2407180e20bcc0f0810d01ae25d402682111b5e0baa06bc07105e607842d4807385d605c48fa807280e3035c03884d912d5035e06b804d12ea01c40f0825f037e07e206bd22d00e3035c14d807081af05dc29187590ee2041c038841f0c32155c02680d712e905de02684ad12e9035e20a85b280e307840bb8fd10e6e1d6c06b8071167a013467a897482ef0784038817681af078403880d702ef25dc0268fcb12e9048e04a91a081af194c0b88fd126321ae40508f090e6a1cc4399873d204e18a431284fd09f613e498e86cd0e4a1ab4382815502ae02c4059806b06ba0d7c15c830f08f605d40d28401066a2e7c381866d02ee1a54103812301ae15020d2c2b9034a0cd45cf86e90cda1b7c34a838f05a105d60ba81cc834b0e4436f82d1071a0e2c7b840d788f60c3c15c81a502ee07340ba82870016093c19a86ff0dd21d4c36f82c91036035a127c40107221d9416441a58e061dac19a82c9080105de35481a5039901c60f08653037e135c127817105d23f443be93190d720dbc39a87330e6e409c150862909fa13ec27c84790d1a1b1435687050eb601c40508255082e3c041af80b100d60ae418781cd02ea069435386a50dca11542ae82d080e3219c5698b2300e203143608cf501f625d42f4824b0196099458e848f02ee0932174c5ef0535093e0f0896b0862135c8ff86972272497439a873712ce18a427e84ff0d8a1d6c4b68951018a1b0407d8cf512ea17a4125891d04ca259408c91e883c3078413285e923ea27aa0f0c9eb049e0ba44b881e1020e01bc47188c3069e2cdc26c8dc0849f0ba44b883a314de27ac0fb824e83c30e8c174897113d60784127cad7016a3b148218b210d0209fc3af816912e907864f583a3055e018c01b82e912e207dc53783a7168207844ba82831e5e0bf45a641e187460abc03189eb03ee29bc1d38b410a2e0314148803705d225c4083827f009a2c845ac80fd049e1a44340848f019203b404d88bb1f82078418c8246849f1b243af91550c52093c0bf8db50632320c74443a792e205b417484fd1b321e4c4ba8681009a1d7c8aa8b588747039c66f897100de27aa0f9c1db003105160f58dca8093008c423816d00de01242b08b67028a3b145794049977601240f98b6887430bcc2b282c684a7059c12941878196061c5328aa908da0412118c0e704620c8434c85cb048a25d2154c2d7123e0aa44e5436784f209bc16b891f202a272a19bc2791b2905260d0826d0619045e19b8032812b02540068148812b01347c78265043619641d18b5b020e18646dd92110742107c019809519b2353c0a1836702d603b42a780fb11760fec12380e302fe042c037816d022e37943458a7f23ba2b22085c105138a042c4e04149820e40ec931821b0cb210a404a8148874745641248d728743041c32c821b1b7638e21cdc93509ae0d2a1ccc0db01de025a072c1bf0031001600280e4812f001404b40ad800a02b2084c00502110e5600283ba870700141d14381800a10fa082c00502090d060028340848f001412341f9800a07e21bfc00519ad0df60028c0c86f7001435f4379800a226a1bbc00510810dae00283de86b300141bc434f800a0d3a1abc00516dd0d460028f6e869700144984343800a280a19ec00515b10cee00289dc86730014510431f800a2bea188c00513290c360028a46860b001452042ff800a2c2a17cc00513410bce002897285d700144f642e9800a2d52172c00514690b5e00289f48597001458b42c7800a26a2162c00512f50a3600289aa84b700144af4259800a2632120c00516c908460028b5c841700145ee41ff800a2c420fec005147907ee00287fc836f001440041a1800a2dca0cdc0050f81058600287bc828b00145db410d800a2ce207cc0051761036e0028a4880f300145ef4049800a2ee2023c00516e9003e0028b18801b0014023800d021a183c21b915903b2006c03c400d800a003c1bf836b06ce0034024830901f205ac12d80db000a08e41238c831f55036e06d828281f303e4086c00d0c5d03e60028047801e0dfc1b580490612036c10583ee801f001400781610712183c1bf9151001a0dac163802583b2006600281fe801f00140b0837f06d62122006c0050c16181430d800f004a12cc02485450c1e0c248988fa1044205fc2c480db0bde07041c1830706fe0d841b3833b010608fc132825910a6006c0c485a7001a011c00c81d91176076c1e1870113fe0414071856f01f2043455481870d3d043604e810d05ca1bcc35486d903420a9c6eb410d9c620d5c70f40f99a5a0a9c369866305ca34f2041c13d0481003e305832f01b641348a880790686003c00f80f902850126002836906fd00de0028382806700141bf40099b8217cc63f40058a6a00cc0028009006d00ce04183cd010600cc18d80370a6a0014004c009230500ce0418037119a16f40db852f06f601f4004804903fa002400285350e7e0bcc0fe81fb000a)) (q (ReplayFast.packedGroup 6 0x64019808709b201fc0b88075006e0bb47448325012a0ea403f80b101223f42058c7330e0a0d74048c42d145d01d6043807f02e2024405d8a39082a02c403a8a09095628da058c7f1010e136403f903d02e2194c18381231462108c8a2832b1e124c7498c87310e66055405880b300d6189427d84f90e4a1c14201840106be11ec0d240bb89b201fc0b8819f08621aac39b80710eb64aac67a8a36812301fc01b80910e3a1f32048c07f010e0c1c048841f086210b405d8095145d02ee0628517020e0ddc05f409189b240f40b886531fa20cac784931d26321ccc0ab80b1016601ac31484fb09f21ab4382817506be0d7423d81a5064a0af41e5408780fe05c43e58087138e23dc26a819f0e861cd439989ad0e421c141af835d064a00dc183809106c23a2417082ed137a087c1b787a902ae02c405984810c5213ec27c83cb0ad201ac0d2409180fe05c404389c7033e1cdc3ad84d50ca6429c4dc408780fe05c40198037024602544df8423224626b4744804d05c20bb44e28091137901fe03f80c7009a24d41a5892f0ca607dc125891b0196247c27f84d5029e2d7a03fc0c7009a24d4497807f0e6647fc065407f8ece1ab40638087009a24641cd893500fe01c4151892f0396067434389210baa14f44944087818e021c0268934810f24b407085ef073624642e980c701860d2c49786530cba07dc2f4824b1236099448f84ff030211bc495859907d2171c04382e105da249c46480bb25120d92070c92d00fe01c407085671251038649784250ba60d2c32985f90f0a1ce422440c780fe01c4063892e818724bc03f8071018624d403a80c79266007c49440c381861d7c39c834b125e194c224842f1251030e2f789230696030c48c839b24b1030e491892f069607dc2aa891a80ff0d2c065807f125e194c0618935009a24cc494842d089207dc39b81691235030e1a580cb125e194c26a8431255624cc061892880ff0d2c065892f0ca6246426c8929085a01fc49a92ab1266030e2b08deb089218943998767107501fe1a58653009a10545a98932803f15942d48147003e030c1c283a500fe031c07082e525461cd43b880e881c3159400f80c3070a16a40a383a500fe11aa063c46b125501fe1108225082a01fa061c6510186031c0b8817725463f4c781842103f9031e00f892b0696030c2d483ef020e19442b2822104ea42743bb8723070e08442c082d91269030e39a87710186007c2b282e504ea43ca061c01f028e15942d4814d07de08847c7834d0b0220d200fc11f0b5207842d48221028e03b4061811f0402007c07080f10b120db469880c71f1d03c620a84dd019503862b282211bf6367420a8f4f0e6a1cdc3b8875b01e207e42d8401f83c2086410b859d0022007c0708bcf03a908060618127820e41f40e09174823f030c08f824919e641f208fc0c3070a086c0938171023e07f41a18421240a411422641278ca224844968127084217648178400823f1054328856502e24a7c95184ab094a127439a87310e6e1c6c3b887250eb616c410886230c52162c210840107fe14941df920502aa12dc3f0811f2639053613280e9895a16ca061c0330b5215940a382210402030c0bb87350ee203c40a68207049e1e3c08780ed0ca20bb407480cb085a04bc7e0816b013609a2127c565018605dc39a87710b5208842c0814701da37ec17d8225049d03a62b280c302ee1cd43b880f1029a08042d482210b02051c07680e913ee0bec132824f8f6616cc2568398840f0fd41c040c3840216a41108581028e03b42b28935040e1cd439987710ece03c40a6810f049e04bc1cf816b0066051c07680c30196479456d8919124200a47e0424f869603a449682fb06e5081e49a842f0f3108062d486510aca07840a6826b11d21ddc39c8177126a10bc224417782e24a8c8ea80da829b247c16b89f9085e1aac0bb4147844215942d482070b02041c0a3834b126a05341f782d8829b081c0a38935049e08842b285a90b02364c328829b123e25f4144859111d24674490876f029a1b0c12682010506057a14dc34b0442153c087844915b61cd4399873712421c6c3b3875b0d820f04246838512323cb485081f707ea0bb469941478aca093c0b8844d0e6a1dc4078814705ae081c38d83c1070a08842d485811b26153c14d82c91e5a428415c81f7034d0b260a38171049e159416482e485733cb42d2810f21420fd440c92571a6505de4d8846702ed051e12782b902e2113439a87370eb61dc40a342d986523b9a15cc565049e05c422687350e360f041c2877101e21cc438385a9040e27e415c8a39059309d416c42b99e5a169408790a107ea495c1d8429b9dc607841f7424f8aca081c21789351a96036a103c207085a032a108c21b125a352c0fe42078ca215942d484490e6a1cdc38d87710eb60f040788385082a16c484e862903f207842fd82e483f318a42fd82d683c33cb46d890a082ef07dc4e540f184d623a2039c561012d01c6078896f00e203c428881e102e2117c039407183ee03c40388a6881e301c407881e1127205dc4ba825f135d05de03880f103c201cc32985e9049626bc6af826523a2297a078c1f702ee03c403981e112a227247e887370cfe0784039865304be01bc821897502ae17a4132900a82ef078420f842d084207e414d40f183c2) (ReplayFast.packedGroup 6 0x98468d85d703ee22240248083829209e413782d68093135467c402d80223ccc08780dd01ee20640f78032804b00440168237047a00dc083807b010609ec157808b000a00946228c7f06360c5c244918307720124065408b802208f401b81070116484400881f7012a06e41bd408b87de004411b823d020e016c03d841f01da10e407a81b9073a206418580fb021e07dc082809900ea038c0ef8de500de13540458ab481070044140802d8bd200dc03d80111a1a00b40f58f8f08720c5c0198213010500b60088f8f1f6e0d340558888801300249334011816e02fc0fb803706360044009854f017e00dc0e98025018600b41f4824b21ea02840d8812d0ff6059c1c482b48143408416e8302805b02fc00882830026153c157803703a6009487a83ef021e42842d2802d0da207b40eb8f9f0bd64082016c0df21ea0044009854f055e02fc01b81d3004a102c10481ad091202ec53083710065004603880c3006e02fc00885e90b02089c06e81d3018e229c158864706420c1c0df88f31a1a18440ec802d060206740508cdf1bfe38341608e0b1c02382416785f30e960d2405186df052612d41b18396814301c48fa827500fe277c18680a11485004601b80c3064203842c085b90516153c87a80d90022062c15f40d9817e0c8406c40e180e200dc05f8321044e037406ccb2d1a1a184416a40c7863600da061cf8f017e102c01e8615009a0a0c1f782af1a52043c10186d0817f3f3c03a80bf02b2099401b805b064203b406183e90b86031c4a4804d06a201bc67740c7820a194c85f881114f9030e02d80c3018b061c01140c3817e0564009918301860fbc2a780bf02b23c440c2809509120abc21c811700660da417140c3817e004c0ac805b0efe02541c985810b821da205fcf8f00b617a41c985811ab2383205dc18d118a37ca05bc317006d02c618380368133271c04c894e815b02b468883211d7902b637582b70cc6157443d40a183524a8a047c2af0521022e18d88b680b7022c08381bf1176016c0458107117600dc05692ab014206fc047911d016200fc70140b1811606fc08388bb015a4aac01b808f0142447484880070476036411e881904ba057c56282470065023e0458107117606fc00c81e7016202b495583ef0642022c0df80ad034e001c07b856d020e22ec00c81e703e2023c01940b1807e0172056c08b020e22ec07281e703ca00dc03880a1037e02b4157829122421eec87a80b104960fa442e81ab0ff502c60458107117603940f2807103ce02b41578291014244843dd80d9210a08bc0df8d6b1906460a056c08b020e22ec07281e5000e06fc6c385e913c629ec1f7408b81ca06fc015808b006502860df8409012a023600c86890065022e01b8007037e36d46b98688807f00ac7e04007800e00fc08388ba807f06fc0f18018800f00fc0ac83f91aca06fc00c81e903d6001c1bd408984722a8201fc1bf005634d401f4069847e088c038403f994e06fc083803f0386368404488c280bb02a41578003800601740384007837e041c40f801903d607a404582af117602343218853000e01a466c408b837e207c0df81071176368473a803f1186070c044c11300e901a67888088808312b4084403f8bda004c2f482b101ea18d400c813b002600fc05e882102d622a41f781a7072a05e2015c02b008200fc00985e902be05041f7801901ba3c6474180bd011605e4360404180d2417c00c81270056449c3218041087101a6096802b006e0c8409385e901520ac42c086311172485c0ae8d0c80830abc050402b825a00ac3ee88a880570104038802b002602c4141805b10ee269202dc1e500310106015801903ca00ac00c81b300d206c442487dd0026049c0839127108a010497a82431a0e47bc0568dc08083449c13d86430222211411682af020e0a3c11c848905c500ae00981b10162041c1429335210e407c31d8019016e09ec09882390fba00ac0fa805b06aa02ea015cd650442031405e8f5d005601041bf88a7104a38944fd8d13054a1cfc8d886d6817721240fa8d5d106502de8438631003218ec99a8291018a00ca058c65d0bd209fc1408013036202dc89380b0816f006411681e5052e244a058c28100e209fc32e8295180a0f6a054c233048a01c2050c6870bd604e411681e507e2163442f816a81332b4412f8aca810f08340384075819601d4082808701b601fc1828097085a028404b807f060a05c420a8659009a0c34328844d003e026498e873500e2055c362877107f60b5c2c88150810f01fc03a830502e2041c08280a1033e10c412a84db043e1ccc03180af016a02dc382833b06720d7428b83251d120dec01b82ef11521fac6b781631dc101d600c8075010e291410d8a3b020e02c403f84ad064e287c28b80c5012a0dec07540878162021c26c807f014201d40548cf50eae1ab43b380bb14020a8419885fe81771a1c0ce81cc815302c404384d9017610ac2e981c90ac202a441d40bb80ea28ea058c075148601d404380910c96136403f80a1255601c415181cf0d5e1e0c19f4091948601345224087938201d603f807501421f2c3e7809f013a05c404389c711ee13540cf836f0f521ae439a873708f218a427d84f90d8a19fc2568065138a4aac12580711362355c2af82051ee1021e20a807f00ea0284026810a80eb))) (q (q (ReplayFast.packedGroup 6 0x1e4200ec2b10c6617a400c802507de071c097801c800305b415680b5000100f66c289a4806b1614140857c803f003c03f801f01960324182868109fe1d7c2fd87d10121007e00f807f08ce003a00fc035003e003c032826500ce013414085c304fe01c4008803d06ae025c17b8c0900f208540234067806a007c1f74065806a007c2f483ee806b002c01a830d00ca002c01a830d00ce01c41408e0480cf00d4005830d003e003c2f4803d809a036c172827f05ae4d1c36487390092475404b4035803e002c01e82c705f2013403280ff051a3814140803500e100f6007804900de00f40268065041e09fc03940658cba099420791df03124a1201ec00f009200f41328f8f06b2400c13b403d803e002c10580ff001e01bc024811d0d1e19fc13b401f80d6019c00f800f009201346a1806d00ca0a04038803d00e709dc33f873701ae011c0cf824080db0994032406b80ce0fa401b4067803e002c007810700920b1c13b867d0cf619fc3628f650e6e019c22883410896187c20f875d0c3205fc0e086d080cf0b1c0418271034100f6146803d058901962cc865d0b9900f607e80359f2e025a00fc0370066002c1868599001e0fa497782ed02ca49fc07d82d700fe02d4024804d0cba0ac42e382650502071441c905a8017003c02485a90ca201ec01e84510e6a1cc439b86c50ee23d9433f8037001601fc0db81fb016a019498f80cd00d6019c04b801f00e202ac04182d7030200d41f588e90eba077408084a90946156c2808a2c80cf01fc024865108a21cdc33f80b5019a01ac98f806503f606dc18387311eca1cd43b88721020e0b942c781911fb61d740ee86250a02140c040806d032e16b42ab80730a76019c18d88a680e7163c1e283c705ce040c332406d8b1e07ec0db80490ca2114439887250e6a1c8408390652472155c23c80670ab214ec06d83c70cb218643d58153083e10040fe40678d2a0adc33581030791002e03d8037060e012432884510e6e19fc3988f650e6a1dc4390800f04f209dc0cd816100e60be42c78ebb20ca45dc91c87f92396034c29d847900da019c0c884a31fb60b9c15b86f30a0202e400540739c7601ec00780490ca2114439b867f04ee0b1439887070e6a1c6c2d480730156428404b838500e20e84077809d078101ce1708ffb006e0bb4188403d80f60064007804900e609e471d91971c0a1cdc33f8277058a09ec038809f062200f417c927f006d00f68cb87350ee21c8432891772442472c01b8063051a0b8401e8322813f38ec16291970e621c1c7b287350ee209e43288fdb1ff60b8483482f90b1e06448bb4073813e01fc00780b500f619440248f4f1c0a1cd439b83670ee219fc93580cd05ca065c2c785ad1f1e01cc06d409f80fe01ec328800f0092099404f83391e9e45243988f650e0e3f6c4648ffb032a0b5c170923920d20b9204fc26500f601fc00780b5006e006408380491e9e1cc439b8f650cfe4c7c066809b013e4d0c0ee409f809206040ca82d7247249fc172409d84b210b404b407b895a003c27f804924c1007613d801c805b07dc007401d826a4c4a007c01d009a00b4007807b162a278432985e904ca09fc8e88ae2805b00b400e809d067613544ed804908620dbc2ab88110f5218940dd81070bd24aac03880a1053e273204ec01d020e02dc0378037013a135404f85e9255609fc03880a115ce0a7c70d40a1825a06c44448dc10fba028204fc0b7003a01bc01b809d09aa05b43d484310f5e18941b78157037617a4955826500e208d4227409d82da00640ff864d033e1cd439b85e90d1a19fc13290410f2645dc0ab831f05fe045497780ed0125007600e8b13005a007404e8b1b0cb202dc165865313be01bc1978415161e108c14c409d820e02dc00e82cb13be05b4037885910aa00b415987a90f8e10c426a80b1006e127c253862909ee13f427c82f50e6a1ccc2b487af06de1a343908705013e02740578157016606d458682ed06ea0c94056835a816f01fc4ae8049016e00b400e8961009a258c4ae825b09aa1ea43e3843106de18a431287350aae06ec362881112a603f4136824d041e08ac1408070816f00744b0804d12ba012403f825b005a01ec26a87a90c521f1c218836f0e6a1cdc2ab86c50eb62044291895301fa0462045d2ab00e10076016801d016e01bc04584ad05a60acc03d804901761d443148fd10e6a1dc420a85b48177107c211827d0bbe276205bc01d011612b403f827905a601248cb873524c21dc4734401d8b52007405880b6803b030c32784ad003a276c13c820f017609ec038846d0a2102ee05d89da803b030c05f825f0fa6012418380d906c212b4951929f0e3200740c787350e6e18a427c84fb02ae02cc13a80c70e421d6c038852308fa02ac4eb904b1be20f1a05fc0c30c9e12b403f8279102a083c05f895281b3030c25680d90092037412f8d3f12b1037603f818313a503664ed895d1b322be2063c33704f209bc15440c384b60cec0ff817104f2106a05fc27b00e2046c28840bb92ba2b840b68d14816f273c576895504be2baa051c1b101431dd47e0408b84b601bc19d407b92c601bc4f0404982e205bc03f402d95e2255c065806f02da097c579804d2556092c57a827315ba03f40868510804b05040128415004a0994083805b00f63edc2f483ef005a) (ReplayFast.packedGroup 6 0x6640bf8d0c8017041c001800b001b041c00185e88017000400d820f00de009a000c001000f056400140018002001602d80070c5d00067c780230002002c4548cc5011600a4002802501ce0074043804904be005c2ea82b10c66003c64d8f3911ca08c420f85570042242a005c0231152002c073826d04f200448ef800c80473e3c0114005803e0054083807f1c8a13540024023804a007c083808b004600ac00a4023a232007c0378ced004633ba015c4ad04f23822000c00103e500a60008098804f00040854025800201d2011c001008100860008108803f0004082401d8002346a00dc00105550066000894e802f0004546401580022532009c001127500460008a7e801b0004564400b80022702004c0011279001649f8001806e002400283210002039c7d39284800b002400280110019001600481d3000200b4006801b1a1a002c002897f03b21184009400d800222a2004c1d3000200b42f4800d01ce08c460a801500320022006c0010bd23e3c00688bf003d00367338001056218d42f48f8f005a02a40348d0d0a9243bc00b8087223a22e41a28057001a068c77a837a802f0014096801680330ecc0ad8e610d6a0062004c02d003a021c004401f800202a200ec7df0766329c23083448003074c000401b80e2076c00e40118442004200cc22107ed005e0ed805e801f005c007401583b6064a009c1db189900360ed89048017378c038400983b6430a002c1db1111000e01b80018002088400183210ad6305400280090fba04b401e400984423f0401e40058002000c110856b06423772001c003000208840088005004644840e0800a800b000411080030022001415780090f76170c40e912100ae464c10d816b109204a400a87e5179d0016000822100060044698800d00660494002400d844200440a5814302563f0400487bb22420eb400683450119000e00082210032006c012801f0042000400c80130006002a012c313034500862a4825312b500666e580010442006c1d6801906460eac0038e630ce6126422191790aa2092c12b816b03ee01142c0813d0042031200dc001004a372a00cc00104420eac157801b075a121c02380cf068a009c2a280191f9a0884023800a803307ac00c40278b0601342c2401b84420eac012801b21ea010c0be8cdc804b0884004882680470884008801a803f1ed4019401ba4ce236c1788c7f032a08d46bc400ba4ce103459982290055002612881e903d6023a001cddd134a1524033400180e2000414083f50002446402d8071050202c400580250006007c4dd80090472446418b803307de006c48982471a5e10e40498133005100260178dc524ce002463f82a70dae1b94013813722e1007e00180012232002c012807105021edc1f78061000b49dc05240038002002c012807104f60a04002813f00060d1c0ae400580e2000488c827b018205fc005802500b60a041328fc10f6e050c84c800503b204bc0f5805d1a0e038c18d810b0ade01bc66788f919c5002e000911900b601c4058800b1b82499c9548dcf054e1b5c372801f1376004c23b8dc5005e01aa00fc14b0b2603dc56f856d062a3712005c00100b601c414080b104f6099400f89bb002611dc00182390046002c01881050a3a12b44e28a83129a0b6c56440318026000c0d880728007000c121401f84f60a040a5823d003d00ae66781951af1008e7158d9104c606bc72b401f8c32016c88c8265018207640718099021601bc00f8cee80070abc0bd81f703d207ac01580028017002c714401f99e217c4675400b9b1e37dc72980d101e50006038800100320a040058c15003e00ec11e8f39104202f402882c31c9e38544838e510be6026200fc001001634ac000800b211a30540a1812f029601c47db80950cd2460c8f78022801701c4000827b0502007c0058dcb003203d413d81eb00863f5422b845902ba3bd41b5400b850209ec005801f9b96001c339832306f21cfc676400b84f6007c005884500720b7c43a82428017372c01f82af003207a40f5800a803f0a0401f82af00321bc40a58143213204bc018889f00ba007c6838309092e372a018c1450031007e157800b913e01742438034800301c4025805300fa0abc18e80010666002c11e8f3900aa0ee2005c00100e2012c03e831d182a0abc44e832f0cd247bc011800b0fba04fc01c8618801700c48c1400180e2012c03e81f7063a30543ef82af0162227400081d1014643c40de92092042118423483f10576002c79c864500aa0b34097838307c1002e03887df037a48241408143223a01da000c071182a0a0413d806303b2026c0098c9b0fba04fc0278121025e04b400f8059047238940008d0723dd000623b80650002002c68b80d104c60d4c6fa400b853a3642000c00f06fa01e4000800b01fa2d9a032ce291bee395c6c74059904a000c011911f014d014e0298058809701c4036804b00260762025c07100da01c413d82af03ee019411c807b08ee38540ec81bf00364cd41968dc51b82154c59982870972020415286d30daa1a8c3a6808509be22f40258dce81033714017886b23de0b4436f86bd01aa05ca03dc065090e0872032c07100ca090a03cc0f9095a2eca039c01b03ee0abc13d832c80db03046e5406b86a60b3a033c25103d20222032c1f704a2372a023d16b009a)) (q (ReplayFast.packedGroup 1 0x22a4006801504ea039a006c8a90002039c8ef82670025002600580091f1e0062004c00b003e000400680b1002a002413a84ad0ac60c842d987790d42) (ReplayFast.packedGroup 0 0x38005020e000c00580010012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26619 : (runProg 6 (evenMask 217) (s26619,get4 s26619 0) p26619).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h44 h72 h76 h78 h82 h84 h88 h94 h96 h102 h104 h106 h112 h116
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s26619 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4111 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1235,(R (R Z4998 u76 76) u112 112),Z1235,Z1235⟩,⟨Z2318,Z6023,Z2318,Z2318⟩,⟨Z3203,(R (R Z7229 u18 18) u82 82),Z3203,Z3203⟩⟩,⟨⟨(R u1 Z200 1),Z4448,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u96 Z1433 96),Z5349,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u49 Z2549 49),(R Z6551 u44 44),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3397,(R (R Z7692 u44 44) u94 94),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z524 15),Z4708,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1814,(R Z5489 u106 106),Z1814,Z1814⟩,⟨(R u63 Z2821 63),(R Z6824 u44 44),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3668⟩,⟨⟨(R u20 Z922 20),(R (R Z4842 u72 72) u106 106),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u112 112),(R Z5698 u112 112),(R (R u104 (R Z2081 u72 72) 104) u112 112),(R (R u104 (R Z2081 u72 72) 104) u112 112)⟩,⟨(R Z3014 u106 106),(R (R (R Z7042 u18 18) u82 82) u94 94),(R Z3014 u106 106),(R Z3014 u106 106)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4290,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1288,(R Z5033 u76 76),Z1288,Z1288⟩,⟨Z2349,(R Z6151 u44 44),Z2349,Z2349⟩,⟨(R u63 Z3235 63),(R (R Z7249 u18 18) u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z263,(R Z4500 u112 112),Z263,Z263⟩,⟨Z1509,(R Z5384 u102 102),Z1509,Z1509⟩,⟨Z2655,Z6615,Z2655,Z2655⟩,⟨Z3515,Z7747,Z3515,Z3515⟩⟩,⟨⟨Z618,(R (R Z4739 u72 72) u76 76),Z618,Z618⟩,⟨(R u104 Z1862 104),(R Z5517 u112 112),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R Z2881 u24 24),(R (R Z6875 u44 44) u116 116),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3719⟩,⟨⟨Z1046,(R Z4891 u72 72),Z1046,Z1046⟩,⟨(R Z2130 u106 106),(R (R (R Z5798 u102 102) u106 106) u112 112),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3061 127),Z7129,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z3996 u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4336 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z5051 u76 76) u112 112),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6204 u18 18) u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3258 127),(R (R (R Z7278 u18 18) u44 44) u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4606 u102 102) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5408 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2732 113),(R Z6703 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3561,(R Z7794 u116 116),Z3561,Z3561⟩⟩,⟨⟨(R u78 Z715 78),(R Z4791 u72 72),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R Z1920 u102 102),(R Z5562 u112 112),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2935,(R (R Z6911 u18 18) u82 82),Z2935,Z2935⟩,Z3767⟩,⟨⟨Z1084,(R (R Z4948 u76 76) u112 112),Z1084,Z1084⟩,⟨(R Z2159 u44 44),(R Z5824 u112 112),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3110,(R (R Z7176 u18 18) u82 82),Z3110,Z3110⟩,(R Z4039 u72 72)⟩⟩,⟨⟨⟨Z139,Z4370,Z139,Z139⟩,⟨(R Z1392 u95 95),Z5328,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u113 Z2530 113),(R Z6331 u44 44),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3317,(R (R Z7348 u44 44) u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4660 u106 106) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1765,(R Z5439 u112 112),Z1765,Z1765⟩,⟨Z2781,(R (R (R Z6753 u18 18) u82 82) u94 94),Z2781,Z2781⟩,⟨Z3635,(R Z7844 u44 44),Z3635,Z3635⟩⟩,⟨⟨(R u79 Z747 79),(R Z4811 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1977,(R (R Z5618 u102 102) u106 106),Z1977,Z1977⟩,⟨Z2977,(R Z7011 u44 44),Z2977,Z2977⟩,Z3832⟩,⟨⟨(R Z1154 u24 24),(R Z4965 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2237,(R Z5863 u112 112),Z2237,Z2237⟩,⟨(R u127 Z3154 127),(R (R (R Z7199 u18 18) u82 82) u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4073 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4254,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1259,(R Z5015 u76 76),Z1259,Z1259⟩,⟨Z2328,Z6064,Z2328,Z2328⟩,⟨Z3214,(R (R (R Z7235 u18 18) u82 82) u116 116),Z3214,Z3214⟩⟩,⟨⟨(R u65 Z225 65),Z4458,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1470,(R Z5354 u102 102),Z1470,Z1470⟩,⟨(R (R Z2593 u82 82) u116 116),Z6563,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3420,(R Z7708 u94 94),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z551 79),(R Z4716 u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1821,(R Z5493 u106 106),Z1821,Z1821⟩,⟨(R u127 Z2837 127),(R Z6843 u44 44),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3682⟩,⟨⟨(R Z965 u84 84),(R (R (R Z4869 u72 72) u102 102) u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2087,(R (R Z5770 u106 106) u112 112),Z2087,Z2087⟩,⟨Z3018,(R (R Z7047 u18 18) u82 82),Z3018,Z3018⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4298 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1294,(R (R (R Z5038 u76 76) u106 106) u112 112),Z1294,Z1294⟩,⟨Z2354,(R (R Z6171 u18 18) u82 82),Z2354,Z2354⟩,⟨(R u63 Z3241 63),(R (R (R Z7254 u18 18) u82 82) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u78 Z281 78),Z4510,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5388 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u20 Z2662 20),(R Z6655 u44 44),(R u20 Z2662 20),(R u20 Z2662 20)⟩,⟨Z3525,Z7758,Z3525,Z3525⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),(R (R (R Z4744 u72 72) u76 76) u106 106),(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨Z1885,(R Z5542 u102 102),Z1885,Z1885⟩,⟨(R (R Z2885 u24 24) u40 40),Z6883,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3742⟩,⟨⟨Z1052,(R Z4901 u72 72),Z1052,Z1052⟩,⟨Z2135,(R Z5802 u102 102),Z2135,Z2135⟩,⟨Z3071,Z7136,Z3071,Z3071⟩,(R Z4004 u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4348,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1362,(R Z5055 u76 76),Z1362,Z1362⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R (R Z6216 u18 18) u44 44) u82 82),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3265 63),(R (R Z7282 u18 18) u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4620 u102 102),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1729,(R Z5413 u112 112),Z1729,Z1729⟩,⟨(R u113 Z2743 113),Z6723,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3578,(R Z7808 u44 44),Z3578,Z3578⟩⟩,⟨⟨(R (R (R u78 Z721 78) u80 80) u94 94),(R (R Z4795 u72 72) u112 112),(R (R (R u78 Z721 78) u80 80) u94 94),(R (R (R u78 Z721 78) u80 80) u94 94)⟩,⟨Z1930,(R Z5570 u106 106),Z1930,Z1930⟩,⟨(R u113 Z2947 113),(R (R Z6916 u18 18) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3810⟩,⟨⟨(R (R Z1097 u18 18) u24 24),(R Z4952 u76 76),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R Z2214 u44 44),(R Z5840 u106 106),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3119 u116 116),(R (R Z7182 u18 18) u82 82),(R Z3119 u116 116),(R Z3119 u116 116)⟩,(R Z4046 u72 72)⟩⟩,⟨⟨⟨Z150,(R Z4396 u106 106),Z150,Z150⟩,⟨Z1397,(R Z5333 u106 106),Z1397,Z1397⟩,⟨(R u113 Z2534 113),Z6435,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3324,Z7387,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z452 65),Z4674,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1789,(R Z5466 u106 106),Z1789,Z1789⟩,⟨Z2797,(R (R (R Z6759 u18 18) u44 44) u82 82),Z2797,Z2797⟩,⟨Z3642,Z7851,Z3642,Z3642⟩⟩,⟨⟨(R u79 Z753 79),(R Z4816 u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 Z2006 104),(R Z5624 u102 102),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2986,Z7023,Z2986,Z2986⟩,Z3848⟩,⟨⟨(R u88 Z1161 88),(R (R Z4972 u76 76) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2276,Z5955,Z2276,Z2276⟩,⟨(R u127 Z3165 127),(R (R (R Z7216 u18 18) u82 82) u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R (R Z4088 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4264,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1265,(R (R Z5023 u76 76) u102 102),Z1265,Z1265⟩,⟨Z2340,(R Z6083 u44 44),Z2340,Z2340⟩,⟨Z3224,(R (R (R Z7240 u18 18) u82 82) u94 94),Z3224,Z3224⟩⟩,⟨⟨(R u65 Z233 65),Z4468,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1492,(R Z5375 u106 106),Z1492,Z1492⟩,⟨(R u113 Z2632 113),(R Z6583 u44 44),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3437,Z7733,Z3437,Z3437⟩⟩,⟨⟨(R Z562 u76 76),Z4724,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5503 u112 112),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u127 Z2847 127),Z6854,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3699⟩,⟨⟨(R u20 Z978 20),(R (R Z4875 u72 72) u102 102),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2102,(R Z5779 u112 112),Z2102,Z2102⟩,⟨(R u63 Z3025 63),(R (R Z7051 u18 18) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4310,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1301,(R Z5042 u76 76),Z1301,Z1301⟩,⟨Z2362,(R (R Z6187 u18 18) u82 82),Z2362,Z2362⟩,⟨(R u127 Z3248 127),(R (R Z7263 u18 18) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4576 u112 112),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96),Z5395,(R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96),(R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96)⟩,⟨(R u20 Z2667 20),Z6667,(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3533,(R Z7762 u44 44),Z3533,Z3533⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4748 u72 72) u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1894,(R (R Z5552 u102 102) u106 106),Z1894,Z1894⟩,⟨(R u104 Z2899 104),(R (R Z6901 u18 18) u82 82),(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3758⟩,⟨⟨Z1063,(R Z4939 u76 76),Z1063,Z1063⟩,⟨Z2144,(R (R Z5811 u102 102) u112 112),Z2144,Z2144⟩,⟨(R Z3094 u44 44),(R Z7158 u44 44),(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R Z4026 u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4358,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1369,Z5317,Z1369,Z1369⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R (R Z6224 u18 18) u82 82) u116 116),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3270 63),(R (R (R Z7286 u18 18) u44 44) u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4633 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1736,Z5417,Z1736,Z1736⟩,⟨Z2753,Z6738,Z2753,Z2753⟩,⟨Z3593,Z7814,Z3593,Z3593⟩⟩,⟨⟨(R u15 Z730 15),(R Z4799 u72 72),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1934,(R Z5577 u112 112),Z1934,Z1934⟩,⟨(R u113 Z2956 113),(R Z6986 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3817⟩,⟨⟨(R u88 Z1105 88),(R (R Z4957 u76 76) u102 102),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2219,(R (R Z5847 u106 106) u112 112),Z2219,Z2219⟩,⟨Z3124,(R (R Z7186 u18 18) u82 82),Z3124,Z3124⟩,(R Z4060 u76 76)⟩⟩,⟨⟨⟨Z159,Z4410,Z159,Z159⟩,⟨Z1404,Z5337,Z1404,Z1404⟩,⟨(R u113 Z2538 113),(R Z6499 u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3335,Z7485,Z3335,Z3335⟩⟩,⟨⟨Z483,Z4682,Z483,Z483⟩,⟨Z1798,(R (R Z5477 u102 102) u112 112),Z1798,Z1798⟩,⟨(R Z2803 u102 102),(R (R Z6763 u18 18) u82 82),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3649⟩,⟨⟨(R u15 Z767 15),(R (R Z4822 u72 72) u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z2013 104),(R Z5643 u112 112),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2992,(R Z7030 u44 44),Z2992,Z2992⟩,Z3860⟩,⟨⟨Z1171,(R (R Z4984 u76 76) u106 106),Z1171,Z1171⟩,⟨(R (R Z2292 u76 76) u106 106),Z5983,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3194,(R (R Z7221 u18 18) u82 82),Z3194,Z3194⟩,(R Z4097 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4276,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1283,(R (R Z5027 u76 76) u102 102),Z1283,Z1283⟩,⟨Z2344,(R (R Z6104 u18 18) u82 82),Z2344,Z2344⟩,⟨(R Z3228 u94 94),(R (R (R (R Z7245 u18 18) u82 82) u94 94) u116 116),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z244,Z4490,Z244,Z244⟩,⟨(R (R Z1496 u94 94) u95 95),Z5379,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u113 Z2636 113),Z6607,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3467,(R Z7743 u44 44),Z3467,Z3467⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4735 u72 72) u76 76),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u104 Z1851 104),Z5507,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2855,(R Z6871 u116 116),Z2855,Z2855⟩,Z3706⟩,⟨⟨(R (R u20 (R Z992 u18 18) 20) u24 24),(R (R Z4884 u72 72) u106 106),(R (R u20 (R Z992 u18 18) 20) u24 24),(R (R u20 (R Z992 u18 18) 20) u24 24)⟩,⟨Z2108,(R (R Z5792 u102 102) u112 112),Z2108,Z2108⟩,⟨(R u127 Z3050 127),Z7067,(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z3988 u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4318,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1318,(R Z5046 u76 76),Z1318,Z1318⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R Z6196 u18 18) u82 82),(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3253 127),(R (R Z7268 u18 18) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4593 u102 102) u106 106),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5401 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2707 49),(R Z6684 u44 44),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3540,Z7768,Z3540,Z3540⟩⟩,⟨⟨(R u79 Z660 79),(R Z4785 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1912,(R Z5556 u102 102),Z1912,Z1912⟩,⟨Z2912,(R (R (R Z6906 u18 18) u82 82) u94 94),Z2912,Z2912⟩,Z3762⟩,⟨⟨Z1072,(R Z4944 u76 76),Z1072,Z1072⟩,⟨Z2154,(R Z5815 u102 102),Z2154,Z2154⟩,⟨Z3100,Z7169,Z3100,Z3100⟩,(R (R Z4034 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4363,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1376,(R Z5323 u112 112),Z1376,Z1376⟩,⟨(R u113 Z2526 113),(R (R Z6232 u18 18) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R (R (R Z7290 u18 18) u82 82) u116 116),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4648,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5428,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2769,(R (R Z6748 u18 18) u82 82),Z2769,Z2769⟩,⟨Z3604,(R Z7836 u44 44),Z3604,Z3604⟩⟩,⟨⟨(R u15 Z737 15),(R Z4805 u72 72),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1944,(R Z5583 u112 112),Z1944,Z1944⟩,⟨Z2966,Z6997,Z2966,Z2966⟩,Z3828⟩,⟨⟨(R (R Z1127 u82 82) u94 94),(R Z4961 u76 76),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2230,(R Z5852 u106 106),Z2230,Z2230⟩,⟨(R u63 Z3140 63),(R (R Z7192 u18 18) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4066 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4424,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u20 Z1414 20),(R Z5343 u102 102),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u49 Z2543 49),(R Z6519 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3380,Z7663,Z3380,Z3380⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4696 u112 112),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1809,(R Z5484 u112 112),Z1809,Z1809⟩,⟨(R u63 Z2808 63),Z6777,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3661⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4831 u72 72) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R Z5673 u102 102) u106 106),(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112)⟩,⟨Z3006,(R (R Z7037 u18 18) u82 82),Z3006,Z3006⟩,Z3864⟩,⟨⟨(R u88 Z1212 88),(R Z4990 u76 76),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2300,Z6007,Z2300,Z2300⟩,⟨Z3198,(R (R Z7225 u18 18) u82 82),Z3198,Z3198⟩,(R (R Z4106 u76 76) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4112 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1236,(R Z4999 u76 76),Z1236,Z1236⟩,⟨Z2319,(R (R Z6035 u18 18) u82 82),Z2319,Z2319⟩,⟨Z3208,(R (R Z7230 u18 18) u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u1 Z201 1),Z4452,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5350,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2572 113),(R Z6552 u44 44),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3399,(R Z7693 u94 94),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z525 15),(R Z4710 u112 112),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1815,(R (R Z5490 u106 106) u112 112),Z1815,Z1815⟩,⟨(R u63 Z2824 63),(R (R Z6834 u44 44) u94 94),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3670⟩,⟨⟨Z960,(R (R Z4859 u72 72) u102 102),Z960,Z960⟩,⟨(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u112 112),(R (R Z5754 u102 102) u106 106),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u112 112),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u112 112)⟩,⟨(R Z3015 u106 106),(R (R Z7043 u18 18) u82 82),(R Z3015 u106 106),(R Z3015 u106 106)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4292,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1289,(R Z5035 u76 76),Z1289,Z1289⟩,⟨Z2350,Z6155,Z2350,Z2350⟩,⟨(R u63 Z3237 63),(R (R Z7251 u18 18) u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z271 u14 14),Z4502,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1518,(R Z5385 u102 102),Z1518,Z1518⟩,⟨(R u20 Z2656 20),Z6623,(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3517,(R Z7754 u44 44),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4741 u72 72) u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1868 u116 116),(R Z5523 u102 102),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6876 u44 44),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3722⟩,⟨⟨Z1048,(R (R Z4894 u72 72) u112 112),Z1048,Z1048⟩,⟨(R Z2131 u106 106),(R (R Z5799 u102 102) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3062 127),Z7131,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z3998 u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4340,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z5052 u76 76) u112 112),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6211 u18 18) u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3260 127),(R (R Z7279 u18 18) u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4608 u102 102) u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5409,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2733 113),(R (R Z6714 u18 18) u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3572,Z7804,Z3572,Z3572⟩⟩,⟨⟨(R (R (R u78 Z718 78) u80 80) u94 94),(R (R Z4792 u72 72) u106 106),(R (R (R u78 Z718 78) u80 80) u94 94),(R (R (R u78 Z718 78) u80 80) u94 94)⟩,⟨(R Z1922 u102 102),(R Z5567 u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2940 113),(R (R (R Z6912 u18 18) u44 44) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3769⟩,⟨⟨Z1085,(R Z4949 u76 76),Z1085,Z1085⟩,⟨Z2189,(R Z5828 u112 112),Z2189,Z2189⟩,⟨Z3113,(R (R (R Z7177 u18 18) u82 82) u94 94),Z3113,Z3113⟩,(R Z4040 u72 72)⟩⟩,⟨⟨⟨Z141,Z4372,Z141,Z141⟩,⟨(R Z1393 u95 95),Z5330,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2531 113),Z6343,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3318,Z7356,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z447 65),(R Z4664 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1786,Z5442,Z1786,Z1786⟩,⟨Z2788,(R (R Z6754 u18 18) u82 82),Z2788,Z2788⟩,⟨Z3637,(R Z7845 u44 44),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z748 79),(R Z4812 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2001 u40 40),(R (R Z5621 u102 102) u112 112),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2978,Z7012,Z2978,Z2978⟩,Z3837⟩,⟨⟨(R u88 Z1156 88),(R Z4966 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2238,(R Z5864 u112 112),Z2238,Z2238⟩,⟨(R u127 Z3162 127),(R (R Z7200 u18 18) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4074 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4256,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1260,(R Z5020 u76 76),Z1260,Z1260⟩,⟨Z2329,Z6067,Z2329,Z2329⟩,⟨Z3215,(R (R Z7236 u18 18) u82 82),Z3215,Z3215⟩⟩,⟨⟨(R u65 Z226 65),Z4460,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1471,Z5360,Z1471,Z1471⟩,⟨(R u49 Z2597 49),Z6564,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3432,(R Z7722 u94 94),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z555 79),(R Z4718 u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1822,Z5496,Z1822,Z1822⟩,⟨(R u127 Z2840 127),Z6846,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3684⟩,⟨⟨(R Z966 u84 84),(R (R (R Z4872 u72 72) u102 102) u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2089,(R Z5771 u106 106),Z2089,Z2089⟩,⟨(R u63 Z3019 63),(R (R (R Z7048 u18 18) u44 44) u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3882⟩⟩,⟨⟨⟨Z35,(R Z4300 u112 112),Z35,Z35⟩,⟨Z1295,(R (R Z5039 u76 76) u106 106),Z1295,Z1295⟩,⟨Z2356,(R (R Z6172 u18 18) u82 82),Z2356,Z2356⟩,⟨(R u63 Z3242 63),(R (R Z7255 u18 18) u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u78 Z290 78),Z4512,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5389 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2664,(R Z6656 u44 44),Z2664,Z2664⟩,⟨Z3527,(R Z7759 u44 44),Z3527,Z3527⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),(R (R Z4745 u72 72) u76 76),(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,⟨Z1886,(R Z5547 u112 112),Z1886,Z1886⟩,⟨(R u104 Z2888 104),(R (R Z6884 u18 18) u82 82),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3745⟩,⟨⟨Z1057,(R Z4902 u72 72),Z1057,Z1057⟩,⟨Z2141,(R (R Z5803 u102 102) u112 112),Z2141,Z2141⟩,⟨Z3086,Z7146,Z3086,Z3086⟩,(R (R Z4014 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4352,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1363,(R Z5056 u76 76),Z1363,Z1363⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z6219 u18 18) u82 82),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3266 63),(R (R (R Z7283 u18 18) u44 44) u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4624 u106 106),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1730,(R Z5414 u112 112),Z1730,Z1730⟩,⟨(R u113 Z2744 113),(R Z6728 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3579,(R Z7810 u44 44),Z3579,Z3579⟩⟩,⟨⟨(R (R (R u78 Z723 78) u80 80) u94 94),(R Z4796 u72 72),(R (R (R u78 Z723 78) u80 80) u94 94),(R (R (R u78 Z723 78) u80 80) u94 94)⟩,⟨Z1931,(R Z5571 u106 106),Z1931,Z1931⟩,⟨(R u113 Z2952 113),Z6936,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3813⟩,⟨⟨(R (R Z1098 u18 18) u24 24),(R Z4953 u76 76),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨Z2215,(R (R Z5843 u106 106) u112 112),Z2215,Z2215⟩,⟨(R Z3121 u116 116),(R (R (R Z7183 u18 18) u44 44) u82 82),(R Z3121 u116 116),(R Z3121 u116 116)⟩,(R Z4057 u76 76)⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4398,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z1398,Z5334,Z1398,Z1398⟩,⟨(R u113 Z2535 113),Z6443,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3325,(R Z7390 u44 44),Z3325,Z3325⟩⟩,⟨⟨Z455,Z4676,Z455,Z455⟩,⟨Z1791,(R Z5469 u112 112),Z1791,Z1791⟩,⟨(R Z2800 u102 102),(R (R Z6760 u18 18) u82 82),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3644,(R Z7852 u116 116),Z3644,Z3644⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R (R Z4817 u72 72) u102 102),(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨(R u104 Z2007 104),(R (R Z5634 u106 106) u112 112),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2989,Z7026,Z2989,Z2989⟩,Z3849⟩,⟨⟨(R u88 Z1162 88),(R (R Z4975 u76 76) u112 112),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R Z2289 u106 106) u112 112),Z5959,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u127 Z3166 127),(R (R Z7217 u18 18) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4092 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4266,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1267,(R (R Z5024 u76 76) u102 102),Z1267,Z1267⟩,⟨Z2341,(R Z6091 u116 116),Z2341,Z2341⟩,⟨(R Z3225 u94 94),(R (R (R Z7242 u18 18) u82 82) u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4480 u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1493,Z5376,Z1493,Z1493⟩,⟨(R u113 Z2633 113),Z6587,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3460,(R Z7736 u44 44),Z3460,Z3460⟩⟩,⟨⟨Z579,Z4726,Z579,Z579⟩,⟨(R u104 Z1845 104),(R Z5504 u112 112),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u127 Z2849 127),(R Z6858 u44 44),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3701⟩,⟨⟨(R u20 Z979 20),(R (R Z4879 u72 72) u112 112),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2104,(R Z5785 u112 112),Z2104,Z2104⟩,⟨(R u63 Z3037 63),(R (R Z7052 u18 18) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4312,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1304,(R (R Z5043 u76 76) u112 112),Z1304,Z1304⟩,⟨Z2365,(R (R Z6188 u18 18) u82 82),Z2365,Z2365⟩,⟨(R u127 Z3249 127),(R (R Z7264 u18 18) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4584,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1659,(R Z5398 u106 106),Z1659,Z1659⟩,⟨Z2700,(R Z6675 u44 44),Z2700,Z2700⟩,⟨Z3536,Z7764,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4749 u72 72) u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1896,(R Z5553 u102 102),Z1896,Z1896⟩,⟨(R u88 Z2900 88),(R (R Z6902 u18 18) u82 82),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3759⟩,⟨⟨Z1064,(R Z4940 u76 76),Z1064,Z1064⟩,⟨Z2145,(R (R Z5812 u102 102) u112 112),Z2145,Z2145⟩,⟨(R Z3095 u44 44),Z7159,(R Z3095 u44 44),(R Z3095 u44 44)⟩,(R Z4028 u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4360,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1370,(R Z5318 u102 102),Z1370,Z1370⟩,⟨(R u49 Z2511 49),(R (R Z6227 u18 18) u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3272 63),(R (R (R Z7287 u18 18) u82 82) u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4636 u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1737,(R Z5422 u102 102),Z1737,Z1737⟩,⟨Z2761,Z6742,Z2761,Z2761⟩,⟨Z3598,(R Z7815 u116 116),Z3598,Z3598⟩⟩,⟨⟨(R u15 Z731 15),(R Z4800 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1941,Z5579,Z1941,Z1941⟩,⟨(R u113 Z2958 113),(R Z6988 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3823⟩,⟨⟨(R u88 Z1106 88),(R Z4958 u76 76),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2223,(R (R Z5849 u106 106) u112 112),Z2223,Z2223⟩,⟨(R u63 Z3127 63),(R (R Z7187 u18 18) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4061 u76 76)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4418,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u20 Z1408 20),Z5338,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u113 Z2540 113),(R Z6503 u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3341,(R Z7586 u94 94),Z3341,Z3341⟩⟩,⟨⟨(R Z484 u14 14),Z4684,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1799,(R Z5479 u102 102),Z1799,Z1799⟩,⟨(R Z2804 u102 102),Z6764,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3651⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4823 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2016,Z5650,Z2016,Z2016⟩,⟨Z2998,Z7032,Z2998,Z2998⟩,Z3861⟩,⟨⟨Z1174,(R (R Z4987 u76 76) u112 112),Z1174,Z1174⟩,⟨(R (R Z2293 u76 76) u112 112),Z5991,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3195,(R (R (R Z7222 u18 18) u44 44) u82 82),Z3195,Z3195⟩,(R Z4098 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4280 u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1285,(R (R Z5028 u76 76) u102 102),Z1285,Z1285⟩,⟨Z2345,Z6135,Z2345,Z2345⟩,⟨(R Z3229 u94 94),(R (R (R Z7246 u18 18) u82 82) u94 94),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z247,Z4492,Z247,Z247⟩,⟨(R (R Z1497 u94 94) u95 95),Z5380,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R Z2645 u116 116),Z6608,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3508,Z7744,Z3508,Z3508⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4736 u72 72) u76 76),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u104 Z1855 104),Z5508,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2859,Z6872,Z2859,Z2859⟩,Z3710⟩,⟨⟨(R (R u20 Z995 20) u24 24),(R (R (R Z4885 u72 72) u106 106) u112 112),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z2109,(R Z5795 u102 102),Z2109,Z2109⟩,⟨(R u127 Z3051 127),Z7101,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z3990 u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4320,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1324,(R (R Z5047 u76 76) u112 112),Z1324,Z1324⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6199 u18 18) u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3254 127),(R (R (R Z7269 u18 18) u82 82) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4596 u102 102) u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5402 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2719 49),(R Z6688 u44 44),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3542,(R (R Z7788 u44 44) u116 116),Z3542,Z3542⟩⟩,⟨⟨(R u78 Z702 78),(R Z4786 u72 72),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1913,(R Z5557 u102 102),Z1913,Z1913⟩,⟨(R u49 Z2920 49),(R (R Z6907 u18 18) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3763⟩,⟨⟨Z1074,(R (R Z4945 u76 76) u106 106),Z1074,Z1074⟩,⟨Z2155,(R Z5816 u102 102),Z2155,Z2155⟩,⟨Z3101,Z7172,Z3101,Z3101⟩,(R (R Z4036 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4364,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1377,Z5325,Z1377,Z1377⟩,⟨(R u113 Z2527 113),(R Z6283 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3295 127),(R (R (R Z7291 u18 18) u82 82) u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4652 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1761 u102 102),Z5429,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2773,(R (R Z6749 u18 18) u82 82),Z2773,Z2773⟩,⟨Z3613,Z7838,Z3613,Z3613⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z4806 u72 72) u106 106),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1945 u40 40),Z5584,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2968,Z6999,Z2968,Z2968⟩,Z3829⟩,⟨⟨Z1129,(R (R Z4962 u76 76) u112 112),Z1129,Z1129⟩,⟨Z2231,(R Z5853 u112 112),Z2231,Z2231⟩,⟨(R u127 Z3151 127),(R (R Z7196 u18 18) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4068 u76 76)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z4436 u102 102),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u96 Z1421 96),(R Z5345 u106 106),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u49 Z2544 49),(R Z6527 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3392,(R Z7685 u116 116),Z3392,Z3392⟩⟩,⟨⟨Z512,Z4698,Z512,Z512⟩,⟨Z1811,Z5485,Z1811,Z1811⟩,⟨(R u63 Z2811 63),(R Z6790 u116 116),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3663⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4835 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R u104 (R (R Z2078 u72 72) u102 102) 104) u112 112),(R (R Z5676 u102 102) u112 112),(R (R u104 (R (R Z2078 u72 72) u102 102) 104) u112 112),(R (R u104 (R (R Z2078 u72 72) u102 102) 104) u112 112)⟩,⟨Z3009,(R (R Z7038 u18 18) u82 82),Z3009,Z3009⟩,Z3866⟩,⟨⟨(R u96 (R u88 Z1217 88) 96),(R Z4992 u76 76),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2312,(R Z6011 u44 44),Z2312,Z2312⟩,⟨Z3199,(R (R Z7226 u18 18) u82 82),Z3199,Z3199⟩,(R (R Z4108 u76 76) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4114 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1238,(R (R Z5012 u76 76) u102 102),Z1238,Z1238⟩,⟨Z2326,(R (R Z6036 u18 18) u82 82),Z2326,Z2326⟩,⟨Z3209,(R (R (R Z7233 u18 18) u44 44) u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u1 Z213 1),(R Z4454 u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1447,Z5351,Z1447,Z1447⟩,⟨(R u113 Z2573 113),Z6555,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3410,(R Z7696 u94 94),Z3410,Z3410⟩⟩,⟨⟨(R u15 Z531 15),(R Z4712 u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1817,(R Z5491 u106 106),Z1817,Z1817⟩,⟨(R u63 Z2826 63),Z6840,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3672⟩,⟨⟨Z961,(R (R Z4861 u72 72) u106 106),Z961,Z961⟩,⟨Z2083,(R (R Z5757 u102 102) u112 112),Z2083,Z2083⟩,⟨(R Z3016 u106 106),(R (R Z7044 u18 18) u82 82),(R Z3016 u106 106),(R Z3016 u106 106)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4294,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1291,(R (R Z5036 u76 76) u106 106),Z1291,Z1291⟩,⟨Z2351,(R Z6159 u116 116),Z2351,Z2351⟩,⟨(R u63 Z3238 63),(R (R (R Z7252 u18 18) u44 44) u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z272 u14 14),Z4504,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z5386 u102 102) u112 112),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2658,Z6624,Z2658,Z2658⟩,⟨Z3521,Z7755,Z3521,Z3521⟩⟩,⟨⟨(R u15 Z631 15),(R (R (R Z4742 u72 72) u76 76) u102 102),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1871,(R Z5525 u106 106),Z1871,Z1871⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6878 u116 116),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3733⟩,⟨⟨Z1049,(R Z4897 u72 72),Z1049,Z1049⟩,⟨(R Z2133 u106 106),(R (R Z5800 u102 102) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3063 127),(R Z7132 u44 44),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4000 u72 72)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4344 u106 106),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R Z5053 u76 76) u112 112),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6212 u18 18) u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R (R Z7280 u18 18) u82 82) u116 116),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4612 u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1712,Z5411,Z1712,Z1712⟩,⟨(R u113 Z2738 113),Z6718,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3575,Z7806,Z3575,Z3575⟩⟩,⟨⟨(R (R u78 Z719 78) u80 80),(R Z4793 u72 72),(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,⟨Z1923,(R (R Z5568 u106 106) u112 112),Z1923,Z1923⟩,⟨(R u113 Z2943 113),(R (R (R Z6914 u18 18) u82 82) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3773⟩,⟨⟨Z1086,(R Z4950 u76 76),Z1086,Z1086⟩,⟨(R Z2210 u44 44),(R Z5833 u112 112),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3116,(R (R Z7178 u18 18) u82 82),Z3116,Z3116⟩,(R Z4042 u72 72)⟩⟩,⟨⟨⟨(R u20 Z147 20),Z4374,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1394,(R Z5331 u102 102),Z1394,Z1394⟩,⟨(R u113 Z2532 113),Z6419,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3319,(R Z7357 u44 44),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z449 65),(R Z4668 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1787,(R Z5447 u106 106),Z1787,Z1787⟩,⟨Z2790,(R (R Z6756 u18 18) u82 82),Z2790,Z2790⟩,⟨Z3639,(R (R Z7846 u44 44) u116 116),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z750 79),(R Z4813 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2002 u40 40),(R Z5622 u102 102),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2981,Z7014,Z2981,Z2981⟩,Z3842⟩,⟨⟨(R u88 Z1158 88),(R Z4969 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2240,(R Z5870 u112 112),Z2240,Z2240⟩,⟨(R u127 Z3163 127),(R (R Z7201 u18 18) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4076 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4258,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1262,(R (R Z5021 u76 76) u102 102),Z1262,Z1262⟩,⟨Z2330,Z6072,Z2330,Z2330⟩,⟨Z3217,(R (R Z7237 u18 18) u82 82),Z3217,Z3217⟩⟩,⟨⟨(R u65 Z227 65),Z4462,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1490,Z5361,Z1490,Z1490⟩,⟨(R u49 Z2598 49),Z6571,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3434,(R (R (R Z7724 u44 44) u94 94) u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z556 79),(R Z4720 u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1828,Z5497,Z1828,Z1828⟩,⟨(R u127 Z2841 127),Z6847,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3686⟩,⟨⟨(R Z967 u84 84),(R (R Z4873 u72 72) u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2090,Z5774,Z2090,Z2090⟩,⟨(R u63 Z3023 63),(R (R Z7049 u18 18) u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4306,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1298,(R (R Z5040 u76 76) u106 106),Z1298,Z1298⟩,⟨Z2359,(R (R Z6176 u18 18) u82 82),Z2359,Z2359⟩,⟨(R u63 Z3244 63),(R (R Z7256 u18 18) u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4553 u102 102),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5393 u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u20 Z2665 20),Z6659,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3528,(R (R Z7760 u44 44) u116 116),Z3528,Z3528⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),(R (R Z4746 u72 72) u76 76),(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨Z1892,Z5550,Z1892,Z1892⟩,⟨(R u88 Z2889 88),(R Z6890 u94 94),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3746⟩,⟨⟨Z1058,(R Z4937 u76 76),Z1058,Z1058⟩,⟨Z2142,(R (R Z5807 u102 102) u112 112),Z2142,Z2142⟩,⟨(R Z3092 u44 44),(R Z7147 u44 44),(R Z3092 u44 44),(R Z3092 u44 44)⟩,(R (R Z4016 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4354 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1364,Z5313,Z1364,Z1364⟩,⟨(R Z2477 u44 44),(R (R Z6220 u18 18) u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3267 63),(R (R (R (R Z7284 u18 18) u44 44) u82 82) u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4628,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1734,Z5415,Z1734,Z1734⟩,⟨(R u113 Z2745 113),Z6729,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3589,(R Z7811 u44 44),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z727 15),(R Z4797 u72 72),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1932,(R Z5573 u112 112),Z1932,Z1932⟩,⟨(R u113 Z2953 113),Z6944,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3814⟩,⟨⟨(R (R Z1099 u18 18) u24 24),(R Z4954 u76 76),(R (R Z1099 u18 18) u24 24),(R (R Z1099 u18 18) u24 24)⟩,⟨Z2217,(R Z5844 u106 106),Z2217,Z2217⟩,⟨(R Z3122 u116 116),(R (R Z7184 u18 18) u82 82),(R Z3122 u116 116),(R Z3122 u116 116)⟩,(R Z4058 u76 76)⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4402,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u20 Z1402 20),Z5335,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u113 Z2536 113),Z6459,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3326,Z7394,Z3326,Z3326⟩⟩,⟨⟨Z459,(R Z4678 u112 112),Z459,Z459⟩,⟨Z1796,Z5471,Z1796,Z1796⟩,⟨Z2801,(R (R (R Z6761 u18 18) u82 82) u116 116),Z2801,Z2801⟩,Z3645⟩,⟨⟨(R u15 Z763 15),(R Z4818 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z2009 104),(R Z5635 u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2990,(R Z7027 u44 44),Z2990,Z2990⟩,Z3854⟩,⟨⟨(R u88 Z1165 88),(R Z4976 u76 76),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R Z5963 u18 18) u82 82),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3175,(R (R Z7218 u18 18) u82 82),Z3175,Z3175⟩,(R (R Z4094 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4268,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1274,(R (R (R Z5025 u76 76) u102 102) u112 112),Z1274,Z1274⟩,⟨Z2342,Z6096,Z2342,Z2342⟩,⟨(R Z3226 u94 94),(R (R (R (R Z7243 u18 18) u44 44) u82 82) u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u65 Z238 65),Z4484,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1494 u94 94) u95 95),Z5377,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u113 Z2634 113),(R Z6591 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3463,Z7739,Z3463,Z3463⟩⟩,⟨⟨Z586,Z4728,Z586,Z586⟩,⟨Z1846,(R Z5505 u112 112),Z1846,Z1846⟩,⟨(R u127 Z2850 127),(R Z6860 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3703⟩,⟨⟨(R u20 Z980 20),(R Z4880 u72 72),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2105,Z5788,Z2105,Z2105⟩,⟨(R u127 Z3045 127),Z7058,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R (R Z3974 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4314,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1307,(R Z5044 u76 76),Z1307,Z1307⟩,⟨Z2369,(R (R (R Z6192 u18 18) u82 82) u94 94),Z2369,Z2369⟩,⟨(R u127 Z3250 127),(R (R Z7266 u18 18) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4588,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5399 u106 106) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2701 49),(R (R Z6679 u44 44) u116 116),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3538,Z7765,Z3538,Z3538⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4750 u72 72) u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1897,(R Z5554 u102 102),Z1897,Z1897⟩,⟨(R u104 (R u88 Z2901 88) 104),(R (R Z6904 u18 18) u82 82),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,Z3760⟩,⟨⟨Z1070,(R Z4942 u76 76),Z1070,Z1070⟩,⟨Z2146,(R (R Z5813 u102 102) u112 112),Z2146,Z2146⟩,⟨(R Z3096 u44 44),Z7162,(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R Z4030 u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4361,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1371,Z5319,Z1371,Z1371⟩,⟨(R u49 Z2524 49),(R (R Z6228 u18 18) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3291 127),(R (R Z7288 u18 18) u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4640,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1754,(R Z5424 u106 106),Z1754,Z1754⟩,⟨Z2767,(R Z6743 u44 44),Z2767,Z2767⟩,⟨Z3602,Z7817,Z3602,Z3602⟩⟩,⟨⟨(R u15 Z732 15),(R Z4803 u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1942,(R Z5581 u112 112),Z1942,Z1942⟩,⟨Z2961,Z6993,Z2961,Z2961⟩,Z3826⟩,⟨⟨Z1112,(R (R Z4959 u76 76) u106 106),Z1112,Z1112⟩,⟨Z2224,(R Z5850 u106 106),Z2224,Z2224⟩,⟨(R u63 Z3128 63),(R (R Z7190 u18 18) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4062 u76 76)⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4420,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u20 Z1409 20),Z5339,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2541,(R Z6511 u94 94),Z2541,Z2541⟩,⟨Z3372,Z7622,Z3372,Z3372⟩⟩,⟨⟨(R u78 Z491 78),Z4686,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1800,(R Z5480 u102 102),Z1800,Z1800⟩,⟨(R Z2805 u102 102),Z6766,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3654⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4824 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2029,Z5651,Z2029,Z2029⟩,⟨Z3002,Z7033,Z3002,Z3002⟩,Z3862⟩,⟨⟨(R Z1181 u95 95),(R Z4988 u76 76),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z5995,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3196,(R (R Z7223 u18 18) u82 82),Z3196,Z3196⟩,(R Z4102 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4284,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1286,(R (R Z5029 u76 76) u106 106),Z1286,Z1286⟩,⟨Z2347,Z6139,Z2347,Z2347⟩,⟨(R u63 Z3233 63),(R (R (R Z7247 u18 18) u82 82) u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z251,Z4496,Z251,Z251⟩,⟨Z1505,(R Z5382 u102 102),Z1505,Z1505⟩,⟨Z2652,(R Z6611 u44 44),Z2652,Z2652⟩,⟨Z3510,(R Z7745 u116 116),Z3510,Z3510⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4737 u72 72) u76 76),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u104 Z1857 104),(R Z5512 u102 102),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2870,Z6873,Z2870,Z2870⟩,Z3716⟩,⟨⟨Z1023,(R (R Z4886 u72 72) u106 106),Z1023,Z1023⟩,⟨Z2121,(R (R Z5796 u102 102) u106 106),Z2121,Z2121⟩,⟨(R u127 Z3056 127),Z7106,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z3992 u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4322,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1330,(R Z5048 u76 76),Z1330,Z1330⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6200 u18 18) u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3255 127),(R (R Z7270 u18 18) u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4600 u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5404 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2727 113),(R Z6691 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3553,(R Z7789 u44 44),Z3553,Z3553⟩⟩,⟨⟨(R u78 Z704 78),(R Z4789 u72 72),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R Z1918 u102 102),(R Z5558 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2921 49),(R (R Z6908 u18 18) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3764⟩,⟨⟨Z1075,(R Z4946 u76 76),Z1075,Z1075⟩,⟨Z2156,(R (R Z5819 u106 106) u112 112),Z2156,Z2156⟩,⟨Z3107,(R (R Z7173 u18 18) u82 82),Z3107,Z3107⟩,(R Z4037 u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4366,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1389 u95 95),Z5326,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u113 Z2528 113),Z6287,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R (R Z7292 u18 18) u82 82),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4656 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1762 u106 106),(R Z5434 u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2776,(R (R Z6751 u18 18) u82 82),Z2776,Z2776⟩,⟨Z3620,Z7839,Z3620,Z3620⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4809 u72 72) u112 112),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1948 u40 40),Z5585,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2971,Z7000,Z2971,Z2971⟩,Z3830⟩,⟨⟨(R Z1150 u24 24),(R Z4963 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2235,Z5860,Z2235,Z2235⟩,⟨(R u127 Z3152 127),(R (R (R Z7197 u18 18) u44 44) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4070 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z4440,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1424,Z5346,Z1424,Z1424⟩,⟨(R u49 Z2546 49),Z6539,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3394,(R Z7689 u94 94),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z518 15),Z4700,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1812,Z5486,Z1812,Z1812⟩,⟨(R u63 Z2814 63),(R Z6815 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3665⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4836 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R (R Z2079 u72 72) u102 102) 104),(R Z5683 u112 112),(R u104 (R (R Z2079 u72 72) u102 102) 104),(R u104 (R (R Z2079 u72 72) u102 102) 104)⟩,⟨(R Z3012 u106 106),(R (R Z7040 u18 18) u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3873⟩,⟨⟨(R u96 (R u88 Z1223 88) 96),(R (R Z4993 u76 76) u102 102),(R u96 (R u88 Z1223 88) 96),(R u96 (R u88 Z1223 88) 96)⟩,⟨Z2313,Z6015,Z2313,Z2313⟩,⟨Z3200,(R (R (R Z7227 u18 18) u82 82) u94 94),Z3200,Z3200⟩,(R Z4109 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4118 u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1254,(R (R Z5014 u76 76) u106 106),Z1254,Z1254⟩,⟨Z2327,Z6055,Z2327,Z2327⟩,⟨Z3211,(R (R Z7234 u18 18) u82 82),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z221 65),(R Z4456 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1452,Z5353,Z1452,Z1452⟩,⟨(R u113 Z2575 113),(R Z6559 u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3418,(R (R Z7707 u44 44) u94 94),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z550 79),(R Z4714 u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1818,(R Z5492 u106 106),Z1818,Z1818⟩,⟨(R u127 Z2834 127),Z6842,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3680⟩,⟨⟨(R Z964 u84 84),(R Z4867 u72 72),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2084,(R Z5760 u102 102),Z2084,Z2084⟩,⟨(R Z3017 u106 106),(R (R Z7045 u18 18) u82 82),(R Z3017 u106 106),(R Z3017 u106 106)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4296,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1292,(R (R Z5037 u76 76) u106 106),Z1292,Z1292⟩,⟨Z2353,Z6163,Z2353,Z2353⟩,⟨(R u63 Z3239 63),(R (R Z7253 u18 18) u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z273 u14 14),Z4506,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R (R Z1526 u14 14) u32 32),(R Z5387 u102 102),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R u20 Z2660 20),Z6628,(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3524,(R Z7756 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4743 u72 72) u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1873,Z5530,Z1873,Z1873⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6881 u116 116),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3735⟩,⟨⟨Z1051,(R (R Z4900 u72 72) u112 112),Z1051,Z1051⟩,⟨(R Z2134 u106 106),(R (R Z5801 u102 102) u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3068,Z7133,Z3068,Z3068⟩,(R Z4002 u72 72)⟩⟩,⟨⟨⟨Z88,Z4346,Z88,Z88⟩,⟨Z1341,(R Z5054 u76 76),Z1341,Z1341⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z6215 u18 18) u44 44) u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3264,(R (R Z7281 u18 18) u82 82),Z3264,Z3264⟩⟩,⟨⟨(R Z349 u72 72),(R Z4616 u102 102),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1723,(R Z5412 u112 112),Z1723,Z1723⟩,⟨(R u113 Z2739 113),Z6721,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3577,Z7807,Z3577,Z3577⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R Z4794 u72 72),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1929,(R Z5569 u106 106),Z1929,Z1929⟩,⟨(R u113 Z2946 113),(R (R Z6915 u18 18) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3774⟩,⟨⟨Z1096,(R Z4951 u76 76),Z1096,Z1096⟩,⟨(R Z2212 u44 44),(R (R Z5839 u106 106) u112 112),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3118 u116 116),(R (R Z7180 u18 18) u82 82),(R Z3118 u116 116),(R Z3118 u116 116)⟩,(R Z4044 u72 72)⟩⟩,⟨⟨⟨(R u20 Z149 20),(R Z4387 u102 102),(R u20 Z149 20),(R u20 Z149 20)⟩,⟨(R u20 Z1396 20),Z5332,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u113 Z2533 113),(R Z6431 u44 44),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3320,Z7361,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z450 65),(R Z4672 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1788,(R Z5450 u112 112),Z1788,Z1788⟩,⟨Z2794,(R (R Z6758 u18 18) u82 82),Z2794,Z2794⟩,⟨Z3641,(R Z7848 u44 44),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z751 79),(R Z4814 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z2004 104),(R Z5623 u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2984,Z7015,Z2984,Z2984⟩,Z3847⟩,⟨⟨(R u88 Z1159 88),(R (R Z4970 u76 76) u102 102),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2241,Z5872,Z2241,Z2241⟩,⟨(R u127 Z3164 127),(R (R Z7215 u18 18) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R (R Z4086 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4262,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1264,(R (R (R Z5022 u76 76) u102 102) u106 106),Z1264,Z1264⟩,⟨Z2338,Z6079,Z2338,Z2338⟩,⟨Z3220,(R (R (R Z7238 u18 18) u82 82) u94 94),Z3220,Z3220⟩⟩,⟨⟨(R u65 Z232 65),Z4466,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1491,(R Z5373 u102 102),Z1491,Z1491⟩,⟨(R u49 Z2610 49),Z6579,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3436,(R (R Z7725 u44 44) u94 94),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z557 79),Z4722,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1834,Z5501,Z1834,Z1834⟩,⟨(R u127 Z2846 127),(R Z6851 u44 44),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3697⟩,⟨⟨Z969,(R (R Z4874 u72 72) u102 102),Z969,Z969⟩,⟨Z2093,(R Z5775 u112 112),Z2093,Z2093⟩,⟨(R u63 Z3024 63),(R (R (R Z7050 u18 18) u82 82) u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4308,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1300,(R (R Z5041 u76 76) u106 106),Z1300,Z1300⟩,⟨Z2360,(R (R Z6184 u18 18) u82 82),Z2360,Z2360⟩,⟨(R u63 Z3247 63),(R (R (R Z7260 u18 18) u44 44) u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z300,(R Z4561 u106 106),Z300,Z300⟩,⟨(R u96 (R u88 Z1650 88) 96),Z5394,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u20 Z2666 20),(R Z6663 u116 116),(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3531,(R Z7761 u44 44),Z3531,Z3531⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),(R (R (R Z4747 u72 72) u76 76) u112 112),(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨Z1893,(R Z5551 u102 102),Z1893,Z1893⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6896 u44 44),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3756⟩,⟨⟨Z1059,(R Z4938 u76 76),Z1059,Z1059⟩,⟨Z2143,(R Z5810 u102 102),Z2143,Z2143⟩,⟨Z3093,Z7151,Z3093,Z3093⟩,(R (R Z4024 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4356 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1366,Z5314,Z1366,Z1366⟩,⟨(R Z2478 u40 40),(R (R (R Z6223 u18 18) u82 82) u116 116),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3269 63),(R (R (R Z7285 u18 18) u44 44) u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4632,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1735,Z5416,Z1735,Z1735⟩,⟨Z2750,(R (R Z6731 u18 18) u82 82),Z2750,Z2750⟩,⟨Z3591,Z7813,Z3591,Z3591⟩⟩,⟨⟨(R u15 Z728 15),(R Z4798 u72 72),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1933,Z5575,Z1933,Z1933⟩,⟨(R u113 Z2955 113),(R Z6982 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3816⟩,⟨⟨(R (R Z1102 u18 18) u24 24),(R Z4956 u76 76),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2218,(R Z5846 u106 106),Z2218,Z2218⟩,⟨(R Z3123 u116 116),(R (R (R Z7185 u18 18) u82 82) u116 116),(R Z3123 u116 116),(R Z3123 u116 116)⟩,(R Z4059 u76 76)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4406 u112 112),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u20 Z1403 20),(R Z5336 u112 112),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u113 Z2537 113),Z6479,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3327,Z7445,Z3327,Z3327⟩⟩,⟨⟨Z475,(R Z4680 u112 112),Z475,Z475⟩,⟨Z1797,(R (R Z5474 u102 102) u106 106),Z1797,Z1797⟩,⟨(R Z2802 u102 102),(R (R Z6762 u18 18) u82 82),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3647⟩,⟨⟨(R u15 Z765 15),(R (R Z4819 u72 72) u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z2010 104),Z5640,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2991,(R Z7029 u44 44),Z2991,Z2991⟩,Z3858⟩,⟨⟨Z1167,(R (R Z4982 u76 76) u102 102),Z1167,Z1167⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R Z5964 u18 18) u82 82),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3177,(R (R Z7219 u18 18) u82 82),Z3177,Z3177⟩,(R (R Z4096 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4274,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1282,(R (R Z5026 u76 76) u102 102),Z1282,Z1282⟩,⟨Z2343,(R (R Z6103 u18 18) u82 82),Z2343,Z2343⟩,⟨(R Z3227 u94 94),(R (R (R Z7244 u18 18) u82 82) u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4488 u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5378 u112 112),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u113 Z2635 113),Z6595,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3464,Z7742,Z3464,Z3464⟩⟩,⟨⟨(R Z587 u44 44),Z4732,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u104 Z1849 104),Z5506,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u127 Z2852 127),Z6861,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3704⟩,⟨⟨(R u20 Z990 20),(R (R Z4883 u72 72) u106 106),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2107,(R Z5791 u102 102),Z2107,Z2107⟩,⟨(R u127 Z3049 127),Z7062,(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z3986 u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4316,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1317,(R Z5045 u76 76),Z1317,Z1317⟩,⟨(R u78 Z2384 78),(R (R Z6195 u18 18) u82 82),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u127 Z3251 127),(R (R (R Z7267 u18 18) u44 44) u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4592 u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5400 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2706 49),(R Z6683 u44 44),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3539,(R Z7766 u116 116),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z659 79),(R Z4784 u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1911,(R (R Z5555 u102 102) u112 112),Z1911,Z1911⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R Z6905 u18 18) u82 82),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3761⟩,⟨⟨Z1071,(R (R Z4943 u76 76) u102 102),Z1071,Z1071⟩,⟨Z2153,(R Z5814 u102 102),Z2153,Z2153⟩,⟨(R Z3097 u44 44),(R Z7166 u44 44),(R Z3097 u44 44),(R Z3097 u44 44)⟩,(R Z4032 u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4362,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1375,(R Z5320 u106 106),Z1375,Z1375⟩,⟨(R u113 Z2525 113),(R (R Z6231 u18 18) u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3292 127),(R (R Z7289 u18 18) u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z429,Z4644,Z429,Z429⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5427 u112 112),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2768,Z6747,Z2768,Z2768⟩,⟨Z3603,(R Z7833 u44 44),Z3603,Z3603⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4804 u72 72) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1943,(R Z5582 u112 112),Z1943,Z1943⟩,⟨Z2965,(R Z6996 u44 44),Z2965,Z2965⟩,Z3827⟩,⟨⟨(R u88 Z1118 88),(R Z4960 u76 76),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2225,(R Z5851 u106 106),Z2225,Z2225⟩,⟨(R u63 Z3137 63),(R (R (R Z7191 u18 18) u82 82) u94 94),(R u63 Z3137 63),(R u63 Z3137 63)⟩,(R Z4064 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z4422,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1410,Z5342,Z1410,Z1410⟩,⟨(R u49 Z2542 49),(R (R Z6515 u44 44) u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3378,Z7629,Z3378,Z3378⟩⟩,⟨⟨(R u78 Z502 78),Z4692,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1808,(R Z5481 u106 106),Z1808,Z1808⟩,⟨Z2806,(R Z6776 u116 116),Z2806,Z2806⟩,Z3656⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4825 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2062 104),Z5652,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z3004,Z7036,Z3004,Z3004⟩,Z3863⟩,⟨⟨(R u96 (R u88 Z1210 88) 96),(R Z4989 u76 76),(R u96 (R u88 Z1210 88) 96),(R u96 (R u88 Z1210 88) 96)⟩,⟨Z2295,Z5996,Z2295,Z2295⟩,⟨Z3197,(R (R (R Z7224 u18 18) u82 82) u116 116),Z3197,Z3197⟩,(R Z4104 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4288 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1287,(R (R Z5032 u76 76) u112 112),Z1287,Z1287⟩,⟨Z2348,Z6147,Z2348,Z2348⟩,⟨(R u63 Z3234 63),(R (R Z7248 u18 18) u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z260,(R Z4498 u112 112),Z260,Z260⟩,⟨Z1507,(R (R Z5383 u102 102) u106 106),Z1507,Z1507⟩,⟨(R u20 Z2654 20),(R Z6612 u44 44),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3512,Z7746,Z3512,Z3512⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4738 u72 72) u76 76),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1859,(R Z5514 u106 106),Z1859,Z1859⟩,⟨(R Z2880 u40 40),(R Z6874 u44 44),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3718⟩,⟨⟨Z1025,(R (R Z4888 u72 72) u106 106),Z1025,Z1025⟩,⟨Z2122,(R (R Z5797 u102 102) u106 106),Z2122,Z2122⟩,⟨(R u127 Z3057 127),(R Z7127 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z3994 u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4324,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5050 u76 76),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6203 u18 18) u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3257 127),(R (R Z7271 u18 18) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4604 u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5405,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2731 113),Z6695,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3557,Z7793,Z3557,Z3557⟩⟩,⟨⟨(R u78 Z706 78),(R (R Z4790 u72 72) u102 102),(R u78 Z706 78),(R u78 Z706 78)⟩,⟨(R Z1919 u102 102),(R Z5559 u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2932 49),(R (R Z6909 u18 18) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3765⟩,⟨⟨Z1076,(R Z4947 u76 76),Z1076,Z1076⟩,⟨(R Z2157 u44 44),(R Z5820 u106 106),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3109,(R (R Z7175 u18 18) u82 82),Z3109,Z3109⟩,(R Z4038 u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4368,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1390 u95 95),Z5327,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u113 Z2529 113),Z6319,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R Z7296 u94 94),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4658 u106 106) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5436 u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2778,(R (R Z6752 u18 18) u82 82),Z2778,Z2778⟩,⟨Z3632,Z7842,Z3632,Z3632⟩⟩,⟨⟨(R u15 Z741 15),(R Z4810 u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1950 u40 40),Z5586,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2972,Z7010,Z2972,Z2972⟩,Z3831⟩,⟨⟨(R Z1153 u24 24),(R Z4964 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2236,Z5861,Z2236,Z2236⟩,⟨(R u127 Z3153 127),(R (R Z7198 u18 18) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4072 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z4444 u106 106),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u96 Z1427 96),(R Z5348 u112 112),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u49 Z2547 49),Z6540,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3395,(R Z7691 u94 94),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z519 15),Z4702,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1813,(R Z5488 u106 106),Z1813,Z1813⟩,⟨(R u63 Z2815 63),Z6816,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3666⟩,⟨⟨Z917,(R Z4839 u72 72),Z917,Z917⟩,⟨(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u112 112),(R (R Z5689 u106 106) u112 112),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u112 112),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u112 112)⟩,⟨Z3013,(R (R Z7041 u18 18) u82 82),Z3013,Z3013⟩,Z3874⟩,⟨⟨(R u88 (R (R Z1231 u72 72) u84 84) 88),(R (R Z4995 u76 76) u106 106),(R u88 (R (R Z1231 u72 72) u84 84) 88),(R u88 (R (R Z1231 u72 72) u84 84) 88)⟩,⟨Z2316,(R Z6019 u116 116),Z2316,Z2316⟩,⟨Z3201,(R (R Z7228 u18 18) u82 82),Z3201,Z3201⟩,(R Z4110 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26619 ok26619)
