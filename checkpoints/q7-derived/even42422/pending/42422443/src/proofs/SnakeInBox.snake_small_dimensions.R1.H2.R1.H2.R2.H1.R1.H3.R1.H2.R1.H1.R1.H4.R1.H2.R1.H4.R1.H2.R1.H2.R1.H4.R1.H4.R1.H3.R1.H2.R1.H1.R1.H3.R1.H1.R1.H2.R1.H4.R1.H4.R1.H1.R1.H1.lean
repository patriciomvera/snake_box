import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s36040 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457359) (lf 945837291111497748) (lf 57349)) (node (lf 2214797329) (lf 102264245534736) (lf 2214797329) (lf 2214797329)) (node (lf 182525104783372) (lf 131955623329876) (lf 182525104783372) (lf 182525104783372)) (node (lf 2105585) (lf 127556167467056) (lf 2105585) (lf 2105585))) (node (node (lf 22541666230281) (lf 3408255) (lf 828752497564123172) (lf 22541666230281)) (node (lf 1044936279962452104) (lf 100060390408216) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 12617996332616565440534) (lf 8855401042256591503444) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 136905775554793) (lf 1044946171204460618) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10035172900632860393480) (lf 927848736896958504) (lf 882798991627550762) (lf 10035172900632860393480)) (node (lf 11437512781245968695318) (lf 9150666010240467468316) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 2105569) (lf 882810539720867852) (lf 2105569) (lf 2105569)) (node (lf 2023615) (lf 7305676339897124077576) (lf 2023615) (lf 2023615))) (node (node (lf 6107144219) (lf 981897981551394894) (lf 8560181064089500958776) (lf 6107144219)) (node (lf 1441222253261226016) (lf 9298239969427482083368) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 108807751488355205487591464) (lf 90166329573412) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3227941) (lf 7748371178268217606156) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335435) (lf 3391835) (lf 7231952420594004721684) (lf 1335435)) (node (lf 1466531) (lf 1080943082922901520) (lf 1466531) (lf 1466531)) (node (lf 16107962574) (lf 138555109113976) (lf 16107962574) (lf 16107962574)) (node (lf 16846315699) (lf 860290895269298232) (lf 16846315699) (lf 16846315699))) (node (node (lf 2885787659) (lf 954870333050617872) (lf 909817290856939556) (lf 2885787659)) (node (lf 1400997) (lf 92369446043676) (lf 1400997) (lf 1400997)) (node (lf 16644751572) (lf 105015709261880) (lf 16644751572) (lf 16644751572)) (node (lf 9445854497302812360888) (lf 1099005865245966440) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5570207763) (lf 981891932828155950) (lf 1098979471933243440) (lf 5570207763)) (node (lf 8120639513) (lf 113260972589096) (lf 8120639513) (lf 8120639513)) (node (lf 1892547) (lf 1098955282677751820) (lf 1892547) (lf 1892547)) (node (lf 17249050849) (lf 6936804508817045258248) (lf 17249050849) (lf 17249050849))) (node (node (lf 33537051025429) (lf 1008926174237950042) (lf 8560199080687033729084) (lf 33537051025429)) (node (lf 116561454579844) (lf 837765193034842158) (lf 116561454579844) (lf 116561454579844)) (node (lf 7181262891) (lf 108858027065382) (lf 7181262891) (lf 7181262891)) (node (lf 3440943) (lf 882782497342357516) (lf 3440943) (lf 3440943)))) (node (node (node (lf 9463472261) (lf 3342691) (lf 9002893894868871446548) (lf 9463472261)) (node (lf 88859811120682653817520134) (lf 85766739034136) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 133605092925651) (lf 954876376337989704) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104933028053) (lf 103360469106748) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1946263563) (lf 117658683621400) (lf 1098976173398310950) (lf 1946263563)) (node (lf 104465350082702) (lf 8855220867485170778140) (lf 104465350082702) (lf 104465350082702)) (node (lf 9224371956382669815962) (lf 860290892048072712) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9298289549712696230074) (lf 666607514191822856) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10182981046451145187346) (lf 15033983072) (lf 945866977925742640) (lf 10182981046451145187346)) (node (lf 103916399648939) (lf 7896044225443127574568) (lf 103916399648939) (lf 103916399648939)) (node (lf 15638241477) (lf 909832138022010900) (lf 15638241477) (lf 15638241477)) (node (lf 3293449) (lf 882780299929878536) (lf 3293449) (lf 3293449))) (node (node (lf 846764701413228692) (lf 9663873040) (lf 1098986069003305028) (lf 846764701413228692)) (node (lf 127007486173319) (lf 9150666020136072118318) (lf 127007486173319) (lf 127007486173319)) (node (lf 138554573144292) (lf 860288695306485802) (lf 138554573144292) (lf 138554573144292)) (node (lf 3506491) (lf 7231970430594467725324) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4764852231) (lf 3252619) (lf 882795691481808932) (lf 4764852231)) (node (lf 57728185999397) (lf 1134999473395925016) (lf 57728185999397) (lf 57728185999397)) (node (lf 46734814781461) (lf 1135030259721961544) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130775) (lf 1044957722250641476) (lf 16712130775) (lf 16712130775))) (node (node (lf 5301723143) (lf 981891931620196380) (lf 111056849027110) (lf 5301723143)) (node (lf 63225878470707) (lf 927827290380369948) (lf 63225878470707) (lf 63225878470707)) (node (lf 8389369885) (lf 666609717040283660) (lf 8389369885) (lf 8389369885)) (node (lf 1056887) (lf 6789140484234552836104) (lf 1056887) (lf 1056887))) (node (node (lf 12282159251) (lf 927848738104918074) (lf 9002920932959310135346) (lf 12282159251)) (node (lf 8389107771) (lf 8043735271623384268840) (lf 8389107771) (lf 8389107771)) (node (lf 16040911047) (lf 90166329212964) (lf 16040911047) (lf 16040911047)) (node (lf 3424537) (lf 9003056017858387312648) (lf 3424537) (lf 3424537))) (node (node (lf 1564833) (lf 7895963147455695224848) (lf 1099005860212703324) (lf 1564833)) (node (lf 7181295691) (lf 138550948364346) (lf 7181295691) (lf 7181295691)) (node (lf 16040911023) (lf 105015306240048) (lf 16040911023) (lf 16040911023)) (node (lf 3227975) (lf 8560235083095773691916) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 155659) (lf 3195219) (lf 765693306687799316) (lf 155659)) (node (lf 6509830161) (lf 117657408552976) (lf 6509830161) (lf 6509830161)) (node (lf 12322920488879339913230) (lf 131955757547606) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7852679251) (lf 860288695843356722) (lf 7852679251) (lf 7852679251))) (node (node (lf 79790579942186610048679940) (lf 13086818339) (lf 7453331372673524531236) (lf 79790579942186610048679940)) (node (lf 10994520702000933650442) (lf 116553870278680) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 16577650899) (lf 9298167936022699835476) (lf 16577650899) (lf 16577650899)) (node (lf 136905775456441) (lf 115455097012306) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10035244966473436856328) (lf 1008913530189774888) (lf 9002920928561263624234) (lf 10035244966473436856328)) (node (lf 855785096552530070) (lf 6862972514117985091624) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 942181) (lf 891789698409218060) (lf 942181) (lf 942181)) (node (lf 8658067577) (lf 828737101985349640) (lf 8658067577) (lf 8658067577))) (node (node (lf 10537361555) (lf 1117005965339246659) (lf 945857082992246840) (lf 10537361555)) (node (lf 614467) (lf 11677532206) (lf 614467) (lf 614467)) (node (lf 136904835915945) (lf 1098983323445657636) (lf 136904835915945) (lf 136904835915945)) (node (lf 3162407) (lf 76969035481100) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7158066364012550996100) (lf 3293533) (lf 8560117993903508357140) (lf 7158066364012550996100)) (node (lf 10773348921001831055364) (lf 8265096187314162008080) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 131956429406352) (lf 963870381587365942) (lf 131956429406352) (lf 131956429406352)) (node (lf 68727597867123) (lf 909832140437930040) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9597722763) (lf 1008913528579162128) (lf 8560235096289913225252) (lf 9597722763)) (node (lf 12684927117) (lf 7822176177757792567324) (lf 12684927117) (lf 12684927117)) (node (lf 51133398278219) (lf 630578720997998600) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255332411) (lf 630578717172793352) (lf 8255332411) (lf 8255332411))) (node (node (lf 10403094675) (lf 13087719478) (lf 1044938474622779440) (lf 10403094675)) (node (lf 12416630952) (lf 123156577386536) (lf 12416630952) (lf 12416630952)) (node (lf 1925283) (lf 81370236108820) (lf 1925283) (lf 1925283)) (node (lf 1157563659344281824) (lf 7748461248061741924360) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 51129237020685) (lf 1117012567442522202) (lf 1098981670956793916) (lf 51129237020685)) (node (lf 1630279) (lf 1008901980485648430) (lf 1630279) (lf 1630279)) (node (lf 1925291) (lf 122609640030246) (lf 1925291) (lf 1925291)) (node (lf 3244337) (lf 76971988353036) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10000375941) (lf 3342697) (lf 7748542319452104507412) (lf 10000375941)) (node (lf 22542605918217) (lf 1080949679992307736) (lf 22542605918217) (lf 22542605918217)) (node (lf 133605092909203) (lf 1117005965339246664) (lf 133605092909203) (lf 133605092909203)) (node (lf 1135043461982863588) (lf 891820491177246788) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 9731940491) (lf 131954482479128) (lf 1044936275599491110) (lf 9731940491)) (node (lf 3288719401) (lf 10469572636) (lf 3288719401) (lf 3288719401)) (node (lf 6241869909) (lf 891787499385962504) (lf 6241869909) (lf 6241869909)) (node (lf 14020102025499227619420) (lf 6789068426640514777096) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 117108525670547) (lf 16644333688) (lf 1044950569250865200) (lf 117108525670547)) (node (lf 138001394393243) (lf 963862685005971496) (lf 138001394393243) (lf 138001394393243)) (node (lf 1876133) (lf 945837291984273428) (lf 1876133) (lf 1876133)) (node (lf 3260685) (lf 891787499184635912) (lf 3260685) (lf 3260685))) (node (node (lf 270359) (lf 6198808649475800924176) (lf 945864779573641286) (lf 270359)) (node (lf 1035941177349128326) (lf 113261912113206) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584211023) (lf 1004410480452206634) (lf 7584211023) (lf 7584211023)) (node (lf 3440961) (lf 9002857861673805905932) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9597689991) (lf 3506553) (lf 1044925280483065892) (lf 9597689991)) (node (lf 57727649128457) (lf 1135002771930857496) (lf 57727649128457) (lf 57727649128457)) (node (lf 64327672045589) (lf 8265096221399022469198) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577781975) (lf 945864786217418822) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745239183) (lf 1116999920441557020) (lf 1044950569250865190) (lf 11745239183)) (node (lf 133603213631667) (lf 1008892084880998428) (lf 133603213631667) (lf 133603213631667)) (node (lf 778331) (lf 105012756004876) (lf 778331) (lf 778331)) (node (lf 1007711) (lf 7453223270889304653832) (lf 1007711) (lf 1007711))) (node (node (lf 14429905047) (lf 113262784528456) (lf 7305757431078695960632) (lf 14429905047)) (node (lf 16980091067) (lf 9298113868637915480104) (lf 16980091067) (lf 16980091067)) (node (lf 66528037642343) (lf 860290893927120932) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375389) (lf 6936642381429482881036) (lf 3375389) (lf 3375389))) (node (node (lf 1564827) (lf 9150341744470226436112) (lf 1564827) (lf 1564827)) (node (lf 99740291233317385788735498) (lf 14630469704) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856913457) (lf 107758515421232) (lf 62129856913457) (lf 62129856913457)) (node (lf 3375433) (lf 9003056020057410568204) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1204357) (lf 3342675) (lf 882786895388868628) (lf 1204357)) (node (lf 15100813457) (lf 138548129792016) (lf 15100813457) (lf 15100813457)) (node (lf 16040714439) (lf 131956025983066) (lf 16040714439) (lf 16040714439)) (node (lf 7718199347) (lf 891817741525762098) (lf 7718199347) (lf 7718199347))) (node (node (lf 92918464454789) (lf 878294295977984016) (lf 7453367401470543560740) (lf 92918464454789)) (node (lf 12550791339) (lf 1117009263874179096) (lf 12550791339) (lf 12550791339)) (node (lf 16577650839) (lf 9150593986731289870426) (lf 16577650839) (lf 16577650839)) (node (lf 141303956283577) (lf 1098993770618060882) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 88520417976457) (lf 11678277678) (lf 1098976173398310960) (lf 88520417976457)) (node (lf 1107989974220161174) (lf 7895990182247599030312) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 106994141370981130044981282) (lf 945860934504169484) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034801) (lf 909801896485978120) (lf 8658034801) (lf 8658034801))) (node (node (lf 12550627475) (lf 1080980471888609364) (lf 7305793462074738245692) (lf 12550627475)) (node (lf 1663171) (lf 123156980039726) (lf 1663171) (lf 1663171)) (node (lf 136905372803241) (lf 105015306240038) (lf 136905372803241) (lf 136905372803241)) (node (lf 3326247) (lf 945832893064986636) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483101701) (lf 3440993) (lf 7453331363877431509012) (lf 2483101701)) (node (lf 15369314469) (lf 8265123208911926280208) (lf 15369314469) (lf 15369314469)) (node (lf 50033483997203) (lf 8265123229802647207990) (lf 50033483997203) (lf 50033483997203)) (node (lf 13724936103172250681428) (lf 1044940129259290680) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 11476787339) (lf 107212852920344) (lf 9003056033251550101540) (lf 11476787339)) (node (lf 103365502861452) (lf 8855193845887406506012) (lf 103365502861452) (lf 103365502861452)) (node (lf 104576584825608357357895706) (lf 738665112055087112) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599019) (lf 7231754255613330292744) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161207443) (lf 13825761358) (lf 945863679390810160) (lf 14161207443)) (node (lf 136351858475176) (lf 6863008542915004121128) (lf 136351858475176) (lf 136351858475176)) (node (lf 7852597349) (lf 860285395295158292) (lf 7852597349) (lf 7852597349)) (node (lf 3219847) (lf 7231970428395444469768) (lf 3219847) (lf 3219847))) (node (node (lf 85837127663781805736280076) (lf 1135030262339436640) (lf 8560181070686570725444) (lf 85837127663781805736280076)) (node (lf 56630687883271) (lf 9150512897748741242926) (lf 56630687883271) (lf 56630687883271)) (node (lf 16846250155) (lf 127556167467046) (lf 16846250155) (lf 16846250155)) (node (lf 3359031) (lf 6936804511016068513804) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221666949) (lf 3457393) (lf 945837291782946836) (lf 13221666949)) (node (lf 57727649128487) (lf 819747494782369816) (lf 57727649128487) (lf 57727649128487)) (node (lf 8929188018558074372242) (lf 1080980466318344264) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135043461982748884) (lf 1004413780731969604) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 10537246853) (lf 878297595318222876) (lf 909834881834975270) (lf 10537246853)) (node (lf 62125695688721) (lf 123155772080156) (lf 62125695688721) (lf 62125695688721)) (node (lf 68725718605853) (lf 945830694914506760) (lf 68725718605853) (lf 68725718605853)) (node (lf 14020102025498824769596) (lf 7453151213295266594824) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 116558702747794) (lf 16913031292) (lf 1099005860212703280) (lf 116558702747794)) (node (lf 138001260044443) (lf 1116985074618269736) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892455) (lf 1044940126843371540) (lf 1892455) (lf 1892455)) (node (lf 3490065) (lf 909801897694150664) (lf 3490065) (lf 3490065))) (node (node (lf 221199) (lf 8855139796094808195088) (lf 945866978596896842) (lf 221199)) (node (lf 40136939708425) (lf 131953610063926) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449731119) (lf 945849386612178986) (lf 7449731119) (lf 7449731119)) (node (lf 3547567) (lf 8560172032700990390284) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355901063) (lf 3375485) (lf 882795691481890852) (lf 13355901063)) (node (lf 128105521160357) (lf 13825064984) (lf 128105521160357) (lf 128105521160357)) (node (lf 14295916693) (lf 9150548944137946316878) (lf 14295916693) (lf 14295916693)) (node (lf 2039929) (lf 122608834805830) (lf 2039929) (lf 2039929))) (node (node (lf 11745222791) (lf 878297596123529256) (lf 9002812842170206535722) (lf 11745222791)) (node (lf 1089973376620322978) (lf 8043735265026314502172) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1827035) (lf 765688908842614796) (lf 1827035) (lf 1827035)) (node (lf 2105595) (lf 9002749773083725561864) (lf 2105595) (lf 2105595))) (node (node (lf 31337759285257) (lf 119859854393416) (lf 7305793459875714990136) (lf 31337759285257)) (node (lf 1564859) (lf 9298122875837170237480) (lf 1564859) (lf 1564859)) (node (lf 66528037642313) (lf 1004410480049553444) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522845) (lf 8559955859918876213260) (lf 3522845) (lf 3522845))) (node (node (lf 1564815) (lf 783705504831881232) (lf 1564815) (lf 1564815)) (node (lf 1053955576127045770) (lf 16912449608) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1657386792662138928) (lf 111063492804656) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 3162443) (lf 7305649324896429572116) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1204359) (lf 3473751) (lf 81370034864148) (lf 1204359)) (node (lf 352291) (lf 927820693310603280) (lf 352291) (lf 352291)) (node (lf 16175079631) (lf 136354475212896) (lf 16175079631) (lf 16175079631)) (node (lf 16443662515) (lf 122607492628530) (lf 16443662515) (lf 16443662515))) (node (node (lf 92368171745412) (lf 878301992559493136) (lf 9002893903664964468772) (lf 92368171745412)) (node (lf 15772115115) (lf 1135030259721961496) (lf 15772115115) (lf 15772115115)) (node (lf 16711950551) (lf 9298276029010826690656) (lf 16711950551) (lf 16711950551)) (node (lf 17249018089) (lf 127558314950748) (lf 17249018089) (lf 17249018089))) (node (node (lf 720655664502898824) (lf 107214061240366) (lf 909828284765110320) (lf 720655664502898824)) (node (lf 8120639543) (lf 9297942731852075089960) (lf 8120639543) (lf 8120639543)) (node (lf 1876163) (lf 122604942491660) (lf 1876163) (lf 1876163)) (node (lf 1056881) (lf 1098953083654111240) (lf 1056881) (lf 1056881))) (node (node (lf 14698373275) (lf 1008923975214694486) (lf 9002893916859104002108) (lf 14698373275)) (node (lf 6778593349) (lf 6863008546213539004462) (lf 6778593349) (lf 6778593349)) (node (lf 1117024664621465768) (lf 105015977410598) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3244331) (lf 7748398199865981878284) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630618117) (lf 3539297) (lf 7305793440084505690132) (lf 4630618117)) (node (lf 56628540203047) (lf 9298239956233342550032) (lf 56628540203047) (lf 56628540203047)) (node (lf 102158438002440724053245970) (lf 1116994970222919738) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104933028083) (lf 882810542942093372) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13624500363) (lf 1597464) (lf 108856349163558) (lf 13624500363)) (node (lf 61026184060967) (lf 6862972507520915324956) (lf 61026184060967) (lf 61026184060967)) (node (lf 1126021967331868874) (lf 105012487651336) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16846315707) (lf 630578720796672008) (lf 16846315707) (lf 16846315707))) (node (node (lf 1220629) (lf 14362894422) (lf 945864778902454320) (lf 1220629)) (node (lf 32439015923739) (lf 8855256902879259574312) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852564517) (lf 882810540257738772) (lf 7852564517) (lf 7852564517)) (node (lf 3350935) (lf 8560136001704948105224) (lf 3350935) (lf 3350935))) (node (node (lf 103914654638229) (lf 1135043458626453624) (lf 945863680062013508) (lf 103914654638229)) (node (lf 98531217821732469624815622) (lf 8265123225404600696878) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2072811) (lf 134155384815654) (lf 2072811) (lf 2072811)) (node (lf 3211577) (lf 7748461250260765179916) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1006706695) (lf 3178869) (lf 9003056024455457079316) (lf 1006706695)) (node (lf 31339370061861) (lf 981877083783626776) (lf 31339370061861) (lf 31339370061861)) (node (lf 51132995625029) (lf 1008923970718318664) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147447) (lf 107758515617860) (lf 8121147447) (lf 8121147447))) (node (node (lf 3154255887) (lf 89620667236380) (lf 1098986069003108390) (lf 3154255887)) (node (lf 7583703057) (lf 7822239228152575868956) (lf 7583703057) (lf 7583703057)) (node (lf 68725987057693) (lf 1044909887320743944) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249050813) (lf 9002677715489687502856) (lf 17249050813) (lf 17249050813))) (node (node (lf 1237015) (lf 1008913531129298998) (lf 8560172053591711318066) (lf 1237015)) (node (lf 9224227824150619963546) (lf 8043708250025619996712) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6912794663) (lf 122606552662052) (lf 6912794663) (lf 6912794663)) (node (lf 3277077) (lf 8560235080896750436360) (lf 3277077) (lf 3277077))) (node (node (lf 10551960966120767406094) (lf 6862945479326081286160) (lf 9003056054142271029322) (lf 10551960966120767406094)) (node (lf 1477220814650114056) (lf 116560715481146) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16175194287) (lf 1044940128319766570) (lf 16175194287) (lf 16175194287)) (node (lf 3293509) (lf 909804096717406220) (lf 3293509) (lf 3293509)))) (node (node (node (lf 22541666164743) (lf 3506557) (lf 1098968476816900132) (lf 22541666164743)) (node (lf 127555698237604) (lf 15033171992) (lf 127555698237604) (lf 127555698237604)) (node (lf 16443416725) (lf 9298140911126400680014) (lf 16443416725) (lf 16443416725)) (node (lf 13872528070710259515448) (lf 111063492952138) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1187857) (lf 837761900606865448) (lf 828755796099006506) (lf 1187857)) (node (lf 1499191) (lf 8265105201110486532124) (lf 1499191) (lf 1499191)) (node (lf 1585337444088922204) (lf 860288693293219852) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2056439) (lf 882780298319020040) (lf 2056439) (lf 2056439))) (node (node (lf 10330428900450345598984) (lf 131954482479176) (lf 8560172056890246201400) (lf 10330428900450345598984)) (node (lf 1441184869865881632) (lf 8855446054063609479208) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 108807751488355205487820872) (lf 909817291058266148) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3490079) (lf 6789140486433576091660) (lf 3490079) (lf 3490079))) (node (node (lf 2214830105) (lf 8855220860888101011472) (lf 2214830105) (lf 2214830105)) (node (lf 5033730061) (lf 136353267253326) (lf 5033730061) (lf 5033730061)) (node (lf 16175194345) (lf 115455096930352) (lf 16175194345) (lf 16175194345)) (node (lf 3391821) (lf 8560027921910960783380) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 155653) (lf 3490127) (lf 1098959680723795988) (lf 155653)) (node (lf 270361) (lf 9664266256) (lf 270361) (lf 270361)) (node (lf 1695823) (lf 136353669906516) (lf 1695823) (lf 1695823)) (node (lf 1990771) (lf 127550328922160) (lf 1990771) (lf 1990771))) (node (node (lf 40133852274697) (lf 3506559) (lf 8560118002699601379364) (lf 40133852274697)) (node (lf 1400875) (lf 927841584031383576) (lf 1400875) (lf 1400875)) (node (lf 12618104422856248672278) (lf 8265123246295321624660) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130805) (lf 1044957722653294666) (lf 16712130805) (lf 16712130805))) (node (node (lf 10035244958226898321416) (lf 954870334661230632) (lf 8560172049193664806954) (lf 10035244958226898321416)) (node (lf 11437512781245968597014) (lf 9298239962830412316700) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1843361) (lf 882782499154460684) (lf 1843361) (lf 1843361)) (node (lf 1958111) (lf 765686709618032648) (lf 1958111) (lf 1958111))) (node (node (lf 6107127827) (lf 1008919577168183374) (lf 9002902921859335503928) (lf 6107127827)) (node (lf 1597507) (lf 9298275998224501112872) (lf 1597507) (lf 1597507)) (node (lf 108807751488355205353373736) (lf 122606553104420) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3260709) (lf 738667310877016076) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597579) (lf 3490139) (lf 7305739396888977145876) (lf 1597579)) (node (lf 1351717) (lf 7822347307946563190800) (lf 1351717) (lf 1351717)) (node (lf 15034073232) (lf 8855274924974350483510) (lf 15034073232) (lf 15034073232)) (node (lf 16309182643) (lf 882810542673657912) (lf 16309182643) (lf 16309182643))) (node (node (lf 5033271307) (lf 963877532305375248) (lf 8560199067492894195748) (lf 5033271307)) (node (lf 12684976269) (lf 6715371533333206204444) (lf 12684976269) (lf 12684976269)) (node (lf 16644833494) (lf 107764958093380) (lf 16644833494) (lf 16644833494)) (node (lf 2056315) (lf 1099005860212703327) (lf 2056315) (lf 2056315))) (node (node (lf 5570256915) (lf 1008913530592428078) (lf 882808885621522480) (lf 5570256915)) (node (lf 66524279021593) (lf 116559507521576) (lf 66524279021593) (lf 66524279021593)) (node (lf 1892515) (lf 860277698713649172) (lf 1892515) (lf 1892515)) (node (lf 17249018097) (lf 7231952413996934955016) (lf 17249018097) (lf 17249018097))) (node (node (lf 18143888187405) (lf 1008926176385433690) (lf 9002920938456868274236) (lf 18143888187405)) (node (lf 125357547602052) (lf 9297996778346138517550) (lf 125357547602052) (lf 125357547602052)) (node (lf 1958123) (lf 122608834625574) (lf 1958123) (lf 1958123)) (node (lf 3457327) (lf 891789696731316236) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10000343173) (lf 3178857) (lf 891794096254402580) (lf 10000343173)) (node (lf 1384489) (lf 954848888546885656) (lf 1384489) (lf 1384489)) (node (lf 133605361361107) (lf 963883575726948424) (lf 133605361361107) (lf 133605361361107)) (node (lf 136905641205973) (lf 122608163717180) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1140957189) (lf 117660831105048) (lf 846777889042399270) (lf 1140957189)) (node (lf 130854635823274) (lf 9297942725255005323292) (lf 130854635823274) (lf 130854635823274)) (node (lf 6510321755) (lf 882810539452432392) (lf 6510321755) (lf 6510321755)) (node (lf 2072701) (lf 6272559592575707807752) (lf 2072701) (lf 2072701))) (node (node (lf 10182981044251920580612) (lf 16107462768) (lf 111056849027120) (lf 10182981044251920580612)) (node (lf 103916399648923) (lf 9297996775047603634216) (lf 103916399648923) (lf 103916399648923)) (node (lf 15638241445) (lf 909808494965243924) (lf 15638241445) (lf 15638241445)) (node (lf 3326217) (lf 8560172030501967134728) (lf 3326217) (lf 3326217))) (node (node (lf 846764701413228684) (lf 954842291477086224) (lf 9003056050843736145988) (lf 846764701413228684)) (node (lf 127008023044231) (lf 9298239972726016966702) (lf 127008023044231) (lf 127008023044231)) (node (lf 1957999) (lf 860290894329774122) (lf 1957999) (lf 1957999)) (node (lf 3350935) (lf 7748479264659274694668) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617434119) (lf 3375481) (lf 909817289648685092) (lf 2617434119)) (node (lf 57727112224777) (lf 11677319192) (lf 57727112224777) (lf 57727112224777)) (node (lf 64327135158293) (lf 1117024657037197384) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130743) (lf 1098986074036666436) (lf 16712130743) (lf 16712130743))) (node (node (lf 5301985295) (lf 1008895937198424092) (lf 1044946171204288550) (lf 5301985295)) (node (lf 11289920813158002606098) (lf 954848888547246108) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 105181121531399715726983196) (lf 1004384090159480844) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1056879) (lf 6936714436824497684488) (lf 1056879) (lf 1056879))) (node (node (lf 14429642899) (lf 981891933633462330) (lf 1098976173398655026) (lf 14429642899)) (node (lf 68723570860061) (lf 8265096200508301541416) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577781959) (lf 860285396368900132) (lf 16577781959) (lf 16577781959)) (node (lf 3473689) (lf 6051198665889813790732) (lf 3473689) (lf 3473689))) (node (node (lf 1826977) (lf 8043537100045640073232) (lf 1826977) (lf 1826977)) (node (lf 5302214667) (lf 13825065032) (lf 5302214667) (lf 5302214667)) (node (lf 16040714415) (lf 105015708942384) (lf 16040714415) (lf 16040714415)) (node (lf 3260743) (lf 9002956940865608237068) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227987) (lf 9002776801278559600660) (lf 77978150488493595035746308)) (node (lf 794657) (lf 123154966773776) (lf 794657) (lf 794657)) (node (lf 13893198023) (lf 136353804124246) (lf 13893198023) (lf 13893198023)) (node (lf 7852679219) (lf 860290894866645042) (lf 7852679219) (lf 7852679219))) (node (node (lf 79791760605864921497911300) (lf 113262784528419) (lf 846766896073637924) (lf 79791760605864921497911300)) (node (lf 10994736881380318601250) (lf 123151745351704) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 14430134423) (lf 9150666041026793046100) (lf 14430134423) (lf 14430134423)) (node (lf 16712130745) (lf 122609640112210) (lf 16712130745) (lf 16712130745))) (node (node (lf 79724190736521) (lf 1080956280485314600) (lf 882803388063301680) (lf 79724190736521)) (node (lf 1107989974287311026) (lf 783718698971414568) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 876647) (lf 909832137485139980) (lf 876647) (lf 876647)) (node (lf 8658067569) (lf 846751500763267080) (lf 8658067569) (lf 8658067569))) (node (node (lf 10537361547) (lf 1117005970372755534) (lf 1044936275599786040) (lf 10537361547)) (node (lf 680003) (lf 116559910174766) (lf 680003) (lf 680003)) (node (lf 136905372803301) (lf 1098968476817285156) (lf 136905372803301) (lf 136905372803301)) (node (lf 3211559) (lf 846753699786440716) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1089541) (lf 3318163) (lf 9002839851673342902292) (lf 1089541)) (node (lf 10773348921001831055364) (lf 8855391997673941401616) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 16107962512) (lf 1008906378532159542) (lf 16107962512) (lf 16107962512)) (node (lf 68727597867109) (lf 945860937456959544) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10403029131) (lf 1080953530431176720) (lf 9002956954059747770404) (lf 10403029131)) (node (lf 1548453) (lf 7895963154052764991516) (lf 1548453) (lf 1548453)) (node (lf 51133398212635) (lf 860268901815189512) (lf 51133398212635) (lf 51133398212635)) (node (lf 8255266875) (lf 630578717843881992) (lf 8255266875) (lf 8255266875))) (node (node (lf 12013707411) (lf 12483584058) (lf 1098981670956531760) (lf 12013707411)) (node (lf 136351858475176) (lf 131952670539816) (lf 136351858475176) (lf 136351858475176)) (node (lf 1990851) (lf 860280997248581652) (lf 1990851) (lf 1990851)) (node (lf 3162371) (lf 828737104401334280) (lf 3162371) (lf 3162371))) (node (node (lf 51131384569877) (lf 1135026965952036954) (lf 7453376426261984362564) (lf 51131384569877)) (node (lf 47834058006599) (lf 1080959575597318190) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040943819) (lf 12818546726) (lf 16040943819) (lf 16040943819)) (node (lf 3162419) (lf 1044912086343614476) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11074117765) (lf 3285391) (lf 909808494763917332) (lf 11074117765)) (node (lf 57727112241189) (lf 1134992876326060056) (lf 57727112241189) (lf 57727112241189)) (node (lf 133605361344659) (lf 963886874261880904) (lf 133605361344659) (lf 133605361344659)) (node (lf 1135043461982863572) (lf 891820484734795844) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10537246859) (lf 136352529055768) (lf 103360267517990) (lf 10537246859)) (node (lf 26941189333009) (lf 116558702215196) (lf 26941189333009) (lf 26941189333009)) (node (lf 68725718605909) (lf 909801897895477256) (lf 68725718605909) (lf 68725718605909)) (node (lf 14020102025499227619388) (lf 6936642379230459625480) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 117108525670533) (lf 16643981379) (lf 1098993765584617520) (lf 117108525670533)) (node (lf 102816351084699) (lf 981877083783888936) (lf 102816351084699) (lf 102816351084699)) (node (lf 16443547845) (lf 105013293318164) (lf 16443547845) (lf 16443547845)) (node (lf 3293453) (lf 8560181037701221892104) (lf 3293453) (lf 3293453))) (node (node (lf 270351) (lf 6420169578360718196752) (lf 1044943972181180486) (lf 270351)) (node (lf 1035945575395639430) (lf 116560447045686) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584210991) (lf 909832139498405930) (lf 7584210991) (lf 7584210991)) (node (lf 3473729) (lf 7305793435686459179020) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10134560903) (lf 3539321) (lf 7453250307880231714852) (lf 10134560903)) (node (lf 57728185999369) (lf 12214255640) (lf 57728185999369) (lf 57728185999369)) (node (lf 64327135043605) (lf 9150539936938691559502) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781943) (lf 945864779774967878) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892722831) (lf 1134996726765027356) (lf 1098993765584617510) (lf 13892722831)) (node (lf 133602945163411) (lf 1080949679992668188) (lf 133602945163411) (lf 133602945163411)) (node (lf 778327) (lf 76972189597708) (lf 778327) (lf 778327)) (node (lf 974959) (lf 7748371176069194350600) (lf 974959) (lf 974959))) (node (node (lf 963870385950048390) (lf 116559171977288) (lf 846777891189915704) (lf 963870385950048390)) (node (lf 139100906021021) (lf 8043744278822639026216) (lf 139100906021021) (lf 139100906021021)) (node (lf 62129454243913) (lf 846766896274964516) (lf 62129454243913) (lf 62129454243913)) (node (lf 3391773) (lf 7231790286609372577804) (lf 3391773) (lf 3391773))) (node (node (lf 1826971) (lf 9297915697060171284496) (lf 1826971) (lf 1826971)) (node (lf 129207314800843) (lf 15033172040) (lf 129207314800843) (lf 129207314800843)) (node (lf 70926084153393) (lf 122608700391472) (lf 70926084153393) (lf 70926084153393)) (node (lf 3424585) (lf 6789140490831622602772) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 891794094777827348) (lf 1335429)) (node (lf 123156108116112) (lf 7896026197850478526480) (lf 123156108116112) (lf 123156108116112)) (node (lf 13893165199) (lf 136354072559706) (lf 13893165199) (lf 13893165199)) (node (lf 16577896691) (lf 945860937054306354) (lf 16577896691) (lf 16577896691))) (node (node (lf 756683911430455428) (lf 878297594512916496) (lf 7748515306650433257508) (lf 756683911430455428)) (node (lf 11745452171) (lf 1008926169741606936) (lf 11745452171) (lf 11745452171)) (node (lf 9076798001593970114710) (lf 9298167939321234718810) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114409) (lf 1098993765584724050) (lf 16712114409) (lf 16712114409))) (node (node (lf 9731940489) (lf 13087653934) (lf 846777889042399280) (lf 9731940489)) (node (lf 1515577) (lf 8264925063722461151272) (lf 1515577) (lf 1515577)) (node (lf 1892581) (lf 945832893937762316) (lf 1892581) (lf 1892581)) (node (lf 8658034785) (lf 945830694041813000) (lf 8658034785) (lf 8658034785))) (node (node (lf 14698111123) (lf 1117009268907638868) (lf 7453367414664683094076) (lf 14698111123)) (node (lf 1728707) (lf 131953073193006) (lf 1728707) (lf 1728707)) (node (lf 1117024664621465828) (lf 122607492284454) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3522857) (lf 1044912086343532556) (lf 3522857) (lf 3522857)))) (node (node (node (lf 4630585349) (lf 3473761) (lf 846758099980615700) (lf 4630585349)) (node (lf 1026913085091496068) (lf 8855446040869469945872) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 63227757748243) (lf 9150593966940080570422) (lf 63227757748243) (lf 63227757748243)) (node (lf 13724918087124272316500) (lf 1044936275599810616) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 13624270987) (lf 107213658325016) (lf 101158828245030) (lf 13624270987)) (node (lf 1433647) (lf 9150341751067296202780) (lf 1433647) (lf 1433647)) (node (lf 138003407855819) (lf 105012487569416) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599003) (lf 7305541231908302716936) (lf 16980599003) (lf 16980599003))) (node (node (lf 12013756563) (lf 13826023502) (lf 107758314094640) (lf 12013756563)) (node (lf 16644513960) (lf 819747495990444072) (lf 16644513960) (lf 16644513960)) (node (lf 7047258181) (lf 801722103908155412) (lf 7047258181) (lf 7047258181)) (node (lf 3260675) (lf 7305757404690416893960) (lf 3260675) (lf 3260675))) (node (node (lf 86322065875085) (lf 1135030264486920288) (lf 9002902928456405270596) (lf 86322065875085)) (node (lf 98531217821735768226848834) (lf 8855392014166615818286) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15772246187) (lf 127550328922150) (lf 15772246187) (lf 15772246187)) (node (lf 3424567) (lf 7231952416195958210572) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221798021) (lf 3482023) (lf 9002956945263654748180) (lf 13221798021)) (node (lf 31338833174537) (lf 92363808899096) (lf 31338833174537) (lf 31338833174537)) (node (lf 8929206032956583854226) (lf 1117009263874179144) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2023543) (lf 945863686705791044) (lf 2023543) (lf 2023543))) (node (node (lf 702640716170477700) (lf 10940022812) (lf 945863679390810150) (lf 702640716170477700)) (node (lf 3288670225) (lf 131951865233436) (lf 3288670225) (lf 3288670225)) (node (lf 6510321749) (lf 74773166784520) (lf 6510321749) (lf 6510321749)) (node (lf 16980599029) (lf 7748299118475156291592) (lf 16980599029) (lf 16980599029))) (node (node (lf 116558232961156) (lf 107214598111286) (lf 9002839868166017318962) (lf 116558232961156)) (node (lf 7010609527555859234970) (lf 1134999473396187176) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7449944167) (lf 1044916484390510612) (lf 7449944167) (lf 7449944167)) (node (lf 3522833) (lf 8560199052099731406856) (lf 3522833) (lf 3522833))) (node (node (lf 778267) (lf 6420223621556246741008) (lf 8560235117180634153034) (lf 778267)) (node (lf 57729259986953) (lf 136351656640566) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175194347) (lf 105014769713194) (lf 16175194347) (lf 16175194347)) (node (lf 3178821) (lf 9002893890470824935436) (lf 3178821) (lf 3178821)))) (node (node (node (lf 891795199122014343) (lf 3391869) (lf 909817289648767012) (lf 891795199122014343)) (node (lf 128104447385737) (lf 14227767320) (lf 128104447385737) (lf 128104447385737)) (node (lf 134704470319253) (lf 8265123242996786741326) (lf 134704470319253) (lf 134704470319253)) (node (lf 66528440393833) (lf 1044943972181205062) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 13892706439) (lf 11275624488) (lf 6936804527508742930474) (lf 13892706439)) (node (lf 1089971177395601554) (lf 8265096193911231774748) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1827031) (lf 105012756086796) (lf 1827031) (lf 1827031)) (node (lf 2105591) (lf 74770012225544) (lf 2105591) (lf 2105591))) (node (node (lf 84626873552489231146975240) (lf 123156241842248) (lf 7453367412465659838520) (lf 84626873552489231146975240)) (node (lf 1564855) (lf 8265123222106065813544) (lf 1564855) (lf 1564855)) (node (lf 66528037642281) (lf 891817740586237988) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359007) (lf 9002677717688710758412) (lf 3359007) (lf 3359007))) (node (node (lf 1826959) (lf 7822203192758487072784) (lf 1826959) (lf 1826959)) (node (lf 1053962173196812426) (lf 116562057658446) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1657395039200722992) (lf 111057050353712) (lf 1657395039200722992) (lf 1657395039200722992)) (node (lf 3195211) (lf 7453223277486374420500) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1335431) (lf 3490135) (lf 1044916484390125588) (lf 1335431)) (node (lf 417827) (lf 954842291477479440) (lf 417827) (lf 417827)) (node (lf 15101190289) (lf 138553498501216) (lf 15101190289) (lf 15101190289)) (node (lf 16577880275) (lf 1044940128856637490) (lf 16577880275) (lf 16577880275))) (node (node (lf 92368641532038) (lf 878304191582781456) (lf 7748524313849688014884) (lf 92368641532038)) (node (lf 8633913991695749628042) (lf 1117024657037197336) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16711950549) (lf 105012756471820) (lf 16711950549) (lf 16711950549)) (node (lf 141303956185273) (lf 134153237332060) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1204243) (lf 927848737299611694) (lf 945857082320945200) (lf 1204243)) (node (lf 66524279136281) (lf 100066832859176) (lf 66524279136281) (lf 66524279136281)) (node (lf 1876131) (lf 1044940126306500620) (lf 1876131) (lf 1876131)) (node (lf 1056865) (lf 7305712368694143107080) (lf 1056865) (lf 1056865))) (node (node (lf 8043618171440365453450) (lf 1008923977362178134) (lf 891816086486958140) (lf 8043618171440365453450)) (node (lf 4899512325) (lf 8264961095818015064110) (lf 4899512325) (lf 4899512325)) (node (lf 1117024664621449384) (lf 107764957872166) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3309867) (lf 765688908641288204) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483200005) (lf 3162467) (lf 7748515297854340235284) (lf 2483200005)) (node (lf 88858040197222780681601030) (lf 756690501989793816) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 102158438020455122562727954) (lf 8265069188806141919290) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 136905641320661) (lf 882808887433527356) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 7453250302387237781643) (lf 107214597963800) (lf 111055640854566) (lf 7453250302387237781643)) (node (lf 11142328842871013457934) (lf 783712101901647900) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 999919527894007962) (lf 74773166424072) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 16846250203) (lf 8559919828922833928200) (lf 16846250203) (lf 16846250203))) (node (node (lf 15944596496403) (lf 14631067738) (lf 108857825738800) (lf 15944596496403)) (node (lf 11584825526706189451290) (lf 9150404808059149271080) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6778560549) (lf 882786897200971796) (lf 6778560549) (lf 6778560549)) (node (lf 3482023) (lf 9002857859474782650376) (lf 3482023) (lf 3482023))) (node (node (lf 103914386137229) (lf 702640708586242064) (lf 8560235113882099269700) (lf 103914386137229)) (node (lf 98531217821735768159698950) (lf 8855446057362144362542) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1974501) (lf 105014769352746) (lf 1974501) (lf 1974501)) (node (lf 3277113) (lf 828739303424589836) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2617319431) (lf 3277173) (lf 90163175014436) (lf 2617319431)) (node (lf 26940786647049) (lf 1008898681950502936) (lf 26940786647049) (lf 26940786647049)) (node (lf 64327672045651) (lf 1008926169741606984) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986667575) (lf 122608700588100) (lf 7986667575) (lf 7986667575))) (node (node (lf 5301739535) (lf 107212853280796) (lf 108857825738790) (lf 5301739535)) (node (lf 11216124826914795094032) (lf 8264961085922410414108) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8389369941) (lf 1098983321566609416) (lf 8389369941) (lf 8389369941)) (node (lf 16980549821) (lf 738665108229881864) (lf 16980549821) (lf 16980549821))) (node (node (lf 3691192343) (lf 1080971125167358006) (lf 9002893911361545863218) (lf 3691192343)) (node (lf 9224227823600260169882) (lf 8265069178910537269288) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040927463) (lf 860280998322323492) (lf 16040927463) (lf 16040927463)) (node (lf 3293461) (lf 9002956938666584981512) (lf 3293461) (lf 3293461))) (node (node (lf 1319067) (lf 756683907067609104) (lf 1044950569250947154) (lf 1319067)) (node (lf 1477237857281687560) (lf 123157785346106) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16040943823) (lf 1044928579018416170) (lf 16040943823) (lf 16040943823)) (node (lf 3342661) (lf 8560199054298754662412) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13745036271621) (lf 3539325) (lf 9002812838871671652388) (lf 13745036271621)) (node (lf 127554691563656) (lf 16107044888) (lf 127554691563656) (lf 127554691563656)) (node (lf 134704470204565) (lf 9150593980134220103758) (lf 134704470204565) (lf 134704470204565)) (node (lf 13872496543863466164280) (lf 111057050501194) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 26939175854089) (lf 92363808899107) (lf 846770194608521258) (lf 26939175854089)) (node (lf 31339772796967) (lf 8265123215508996046876) (lf 31339772796967) (lf 31339772796967)) (node (lf 12987084341976450695200) (lf 828739303625916428) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056431) (lf 74772965015560) (lf 2056431) (lf 2056431))) (node (node (lf 10330428900450345582600) (lf 136352529055816) (lf 9002893914660080746552) (lf 10330428900450345582600)) (node (lf 1441222253529727024) (lf 9150593959243499175976) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 108807751488355205487820840) (lf 945860936114782244) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3522847) (lf 6936714439023520940044) (lf 3522847) (lf 3522847))) (node (node (lf 2214830097) (lf 9150368766067990708240) (lf 2214830097) (lf 2214830097)) (node (lf 6241738765) (lf 138552290541646) (lf 6241738765) (lf 6241738765)) (node (lf 1974511) (lf 12818546736) (lf 1974511) (lf 1974511)) (node (lf 3359055) (lf 9002749779680795328532) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 286725) (lf 3539279) (lf 6936741465019331723284) (lf 286725)) (node (lf 6509830169) (lf 113259361976336) (lf 6509830169) (lf 6509830169)) (node (lf 12322920488879339946054) (lf 138552693194836) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7986913395) (lf 134153237332016) (lf 7986913395) (lf 7986913395))) (node (node (lf 40134926016521) (lf 3539327) (lf 9002839860469435924516) (lf 40134926016521)) (node (lf 32438747488267) (lf 1008906378532012056) (lf 32438747488267) (lf 32438747488267)) (node (lf 12618104422856248573974) (lf 9298140914424935563348) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905775554745) (lf 1098989372571549770) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10035244966473436872716) (lf 963877533915988008) (lf 8560181056392919564330) (lf 10035244966473436872716)) (node (lf 101717107957911) (lf 95668786282536) (lf 101717107957911) (lf 101717107957911)) (node (lf 843877) (lf 1004410478438940684) (lf 843877) (lf 843877)) (node (lf 1958079) (lf 8560054936911655288840) (lf 1958079) (lf 1958079))) (node (node (lf 6107127819) (lf 1008919579315667022) (lf 909828285973217336) (lf 6107127819)) (node (lf 565315) (lf 100067235512366) (lf 565315) (lf 565315)) (node (lf 136905372803303) (lf 1044940127917113380) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309861) (lf 8560027917512914272268) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335443) (lf 3539291) (lf 7453313349478921994260) (lf 1335443)) (node (lf 1315073083908046852) (lf 8265069165716397735952) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 16107815056) (lf 9297996782744185028662) (lf 16107815056) (lf 16107815056)) (node (lf 9224480056519836713138) (lf 882806688410271800) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5033287691) (lf 981891930814890000) (lf 9002920925262728740900) (lf 5033287691)) (node (lf 1548459) (lf 756690504137375772) (lf 1548459) (lf 1548459)) (node (lf 16644833492) (lf 127556167467103) (lf 16644833492) (lf 16644833492)) (node (lf 8389615707) (lf 5460866824533992112136) (lf 8389615707) (lf 8389615707))) (node (node (lf 5570453523) (lf 1080971124630487086) (lf 909830483788398640) (lf 5570453523)) (node (lf 11511308765289750265880) (lf 117659019165736) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1990891) (lf 738671709124853780) (lf 1990891) (lf 1990891)) (node (lf 17249018081) (lf 7305739390291907379208) (lf 17249018081) (lf 17249018081))) (node (node (lf 33537319477269) (lf 1080983768276009050) (lf 8560235109484052758588) (lf 33537319477269)) (node (lf 1026937276495052932) (lf 954858784151896110) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2056427) (lf 122609103093798) (lf 2056427) (lf 2056427)) (node (lf 3506479) (lf 909804095509233676) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11074084997) (lf 3211625) (lf 8560181044298291658772) (lf 11074084997)) (node (lf 26940786663461) (lf 981870486713761816) (lf 26940786663461) (lf 26940786663461)) (node (lf 133605361377491) (lf 981897974504865864) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104664461525) (lf 1044940129527726140) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1946296333) (lf 119859854393368) (lf 882806686598234150) (lf 1946296333)) (node (lf 1071961176664260750) (lf 100066027552796) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 68725987057755) (lf 882780300131205128) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727732084797) (lf 666607514862911496) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10182981046450943836164) (lf 16107724912) (lf 1044946171204288560) (lf 10182981046450943836164)) (node (lf 138001394393267) (lf 927833887450136616) (lf 138001394393267) (lf 138001394393267)) (node (lf 2007269) (lf 1004413777510744084) (lf 2007269) (lf 2007269)) (node (lf 3195149) (lf 9002893888271801679880) (lf 3195149) (lf 3195149))) (node (node (lf 846763051944411276) (lf 1008885487810838544) (lf 909835982554611782) (lf 846763051944411276)) (node (lf 1035945575865442498) (lf 102266795671606) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7584211051) (lf 882810541734133802) (lf 7584211051) (lf 7584211051)) (node (lf 3375425) (lf 846753701934104588) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4764917767) (lf 3424633) (lf 945846087204519972) (lf 4764917767)) (node (lf 31339370061833) (lf 95662343831576) (lf 31339370061833) (lf 31339370061833)) (node (lf 64327672045637) (lf 7896161339924160348238) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880279) (lf 1098986069003329604) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956875) (lf 1008913529384468508) (lf 1098989367538040870) (lf 9731956875)) (node (lf 11289920815357025861650) (lf 963856087936204828) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1826911) (lf 860277698176778252) (lf 1826911) (lf 1826911)) (node (lf 1056863) (lf 7231862342004387381256) (lf 1056863) (lf 1056863))) (node (node (lf 12282159239) (lf 1008908582051905594) (lf 9003056040948131495986) (lf 12282159239)) (node (lf 8389107741) (lf 8855392010868080934952) (lf 8389107741) (lf 8389107741)) (node (lf 1108016365787996358) (lf 860288694903832612) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 3490073) (lf 666609713886167052) (lf 3490073) (lf 3490073))) (node (node (lf 1269911) (lf 8264898028930557345808) (lf 1269911) (lf 1269911)) (node (lf 7181393995) (lf 14227767368) (lf 7181393995) (lf 7181393995)) (node (lf 8855513644349823500462) (lf 105015977410608) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3293511) (lf 1044912086343974924) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1106053) (lf 3277139) (lf 828743699055116308) (lf 1106053)) (node (lf 10805813393) (lf 131951059927056) (lf 10805813393) (lf 10805813393)) (node (lf 16040714443) (lf 138552827412566) (lf 16040714443) (lf 16040714443)) (node (lf 7986896947) (lf 882810542271004722) (lf 7986896947) (lf 7986896947))) (node (node (lf 79791760605869319544422404) (lf 107212047581200) (lf 8560136017098110894116) (lf 79791760605869319544422404)) (node (lf 10994736874783047434250) (lf 136347495497752) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16577650887) (lf 8265123247394833252438) (lf 16577650887) (lf 16577650887)) (node (lf 141303956283625) (lf 1044950575089516626) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 9731956877) (lf 1080971124227833896) (lf 891810587452260400) (lf 9731956877)) (node (lf 9076653869361651925142) (lf 7600842277067709333544) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942183) (lf 909804096918732812) (lf 942183) (lf 942183)) (node (lf 8658067553) (lf 882780298319101960) (lf 8658067553) (lf 8658067553))) (node (node (lf 12550643867) (lf 1135020368882270286) (lf 1098979471933538360) (lf 12550643867)) (node (lf 1614019) (lf 117659421818926) (lf 1614019) (lf 1614019)) (node (lf 132506789388457) (lf 105014769303590) (lf 132506789388457) (lf 132506789388457)) (node (lf 3227943) (lf 882782497342275596) (lf 3227943) (lf 3227943)))) (node (node (node (lf 872488965) (lf 3375457) (lf 7231970434992514236436) (lf 872488965)) (node (lf 1315106069256880132) (lf 8265105194513416765456) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1728595) (lf 1116992771199664182) (lf 1728595) (lf 1728595)) (node (lf 68727597867093) (lf 105015709237304) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11476770955) (lf 1080971122617221136) (lf 1044925280483508260) (lf 11476770955)) (node (lf 1351821) (lf 8043537106642709839900) (lf 1351821) (lf 1351821)) (node (lf 67626072694859) (lf 666607518017028104) (lf 67626072694859) (lf 67626072694859)) (node (lf 8255135803) (lf 6789032397843495747592) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161191059) (lf 13087752250) (lf 891820483057057840) (lf 14161191059)) (node (lf 16644513974) (lf 136350717116456) (lf 16644513974) (lf 16644513974)) (node (lf 1990819) (lf 105013292957716) (lf 1990819) (lf 1990819)) (node (lf 3187075) (lf 8560117987306438590472) (lf 3187075) (lf 3187075))) (node (node (lf 51131384569869) (lf 1080987066810892384) (lf 7748524331441874059332) (lf 51131384569869)) (node (lf 56630687948871) (lf 1116988373153153070) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040943787) (lf 6376095782) (lf 16040943787) (lf 16040943787)) (node (lf 3195187) (lf 7748434228663000907788) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13221601413) (lf 3375473) (lf 8560199058696801173524) (lf 13221601413)) (node (lf 31339370061863) (lf 783718697226534936) (lf 31339370061863) (lf 31339370061863)) (node (lf 8929206034056162730178) (lf 981901273039798344) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1117027414004498644) (lf 909834889686761540) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 9731940485) (lf 138551552344088) (lf 1044938474622779430) (lf 9731940485)) (node (lf 3288719377) (lf 117658213859356) (lf 3288719377) (lf 3288719377)) (node (lf 8389369947) (lf 1004413776705437704) (lf 8389369947) (lf 8389369947)) (node (lf 14020102025499227422780) (lf 7231790284410349322248) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 85771907383428) (lf 16644595832) (lf 127550328897584) (lf 85771907383428)) (node (lf 138001260109995) (lf 1008898681950765096) (lf 138001260109995) (lf 138001260109995)) (node (lf 16443547813) (lf 81370236551188) (lf 16443547813) (lf 16443547813)) (node (lf 3375377) (lf 9002902895471056437256) (lf 3375377) (lf 3375377))) (node (node (lf 778273) (lf 85771570872336) (lf 1098987168514932806) (lf 778273)) (node (lf 8486466157489704943750) (lf 119858981978166) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449960527) (lf 909820589593149482) (lf 7449960527) (lf 7449960527)) (node (lf 3506497) (lf 7748515293456293724172) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355786375) (lf 3187075) (lf 828752495148138532) (lf 13355786375)) (node (lf 89464347826477860678565896) (lf 12482723864) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14295916741) (lf 8043744299713359953998) (lf 14295916741) (lf 14295916741)) (node (lf 16577650871) (lf 108864469696582) (lf 16577650871) (lf 16577650871))) (node (node (lf 11745222795) (lf 1135014318951071772) (lf 127550328897574) (lf 11745222795)) (node (lf 133603213598867) (lf 7822347314543632957468) (lf 133603213598867) (lf 133603213598867)) (node (lf 778319) (lf 122604942049292) (lf 778319) (lf 778319)) (node (lf 909407) (lf 738665111853760520) (lf 909407) (lf 909407))) (node (node (lf 13745439023113) (lf 116561319460936) (lf 8560136028093227171896) (lf 13745439023113)) (node (lf 16980091037) (lf 8265105207707556298792) (lf 16980091037) (lf 16980091037)) (node (lf 66528037642341) (lf 882810541331480612) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440925) (lf 7748299120674179547148) (lf 3440925) (lf 3440925))) (node (node (lf 1237135) (lf 95667175669776) (lf 1237135) (lf 1237135)) (node (lf 1053962173398212802) (lf 16107044936) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1657395039200723048) (lf 108864469516336) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3457353) (lf 6936714443421567451156) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1597573) (lf 3408215) (lf 909808493555744788) (lf 1597573)) (node (lf 303139) (lf 8855256889685120040976) (lf 303139) (lf 303139)) (node (lf 16040714383) (lf 138553095848026) (lf 16040714383) (lf 16040714383)) (node (lf 16846332147) (lf 105015306584114) (lf 16846332147) (lf 16846332147))) (node (node (lf 79174032212100) (lf 10939924496) (lf 882795693092667428) (lf 79174032212100)) (node (lf 15772016811) (lf 1135026961187029016) (lf 15772016811) (lf 15772016811)) (node (lf 15101255893) (lf 9150666047623862812768) (lf 15101255893) (lf 15101255893)) (node (lf 136905641238713) (lf 127556167467100) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10805715085) (lf 878301994572759086) (lf 882806686598234160) (lf 10805715085)) (node (lf 3825655849) (lf 8855220874082240544808) (lf 3825655849) (lf 3825655849)) (node (lf 1925349) (lf 105012756447244) (lf 1925349) (lf 1925349)) (node (lf 1056889) (lf 74772965097480) (lf 1056889) (lf 1056889))) (node (node (lf 12550627467) (lf 1135023667417153620) (lf 882808887232200764) (lf 12550627467)) (node (lf 1613893) (lf 136351119769646) (lf 1613893) (lf 1613893)) (node (lf 1080992019110461608) (lf 105015708942374) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3162411) (lf 6936741460621285212172) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409392645) (lf 3490145) (lf 8560136008302017871892) (lf 1409392645)) (node (lf 30239724216359) (lf 9298167898639304491024) (lf 30239724216359) (lf 30239724216359)) (node (lf 102158438020456222141603906) (lf 9298167919530025418806) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13724936101522781798484) (lf 1098983324787834936) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 11476885643) (lf 107214061027352) (lf 103358119936038) (lf 11476885643)) (node (lf 26941189349415) (lf 9297915703657241051164) (lf 26941189349415) (lf 26941189349415)) (node (lf 120410684874907) (lf 122604673613832) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980598971) (lf 7453115184498247565320) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161240211) (lf 14228676692) (lf 1044942872669356080) (lf 14161240211)) (node (lf 1531963) (lf 7896026211044618059816) (lf 1531963) (lf 1531963)) (node (lf 7047258149) (lf 860288693830090772) (lf 7047258149) (lf 7047258149)) (node (lf 3285391) (lf 7453331357280361742344) (lf 3285391) (lf 3285391))) (node (node (lf 103914386186389) (lf 1117024662070427760) (lf 909834883042984004) (lf 103914386186389)) (node (lf 98530627489893313900199942) (lf 8265105211006091182126) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16980517099) (lf 134153237332006) (lf 16980517099) (lf 16980517099)) (node (lf 3506487) (lf 7305739392490930634764) (lf 3506487) (lf 3506487)))) (node (node (node (lf 7231862348606289805445) (lf 3506545) (lf 1044916484390486036) (lf 7231862348606289805445)) (node (lf 57728185999399) (lf 927833887449874456) (lf 57728185999399) (lf 57728185999399)) (node (lf 8929206034056095482002) (lf 1135023662652096584) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147495) (lf 945863680263340100) (lf 8121147495) (lf 8121147495))) (node (node (lf 1171471) (lf 13087506460) (lf 107758314094630) (lf 1171471)) (node (lf 7583703081) (lf 136349911810076) (lf 7583703081) (lf 7583703081)) (node (lf 8389402717) (lf 122604674056200) (lf 8389402717) (lf 8389402717)) (node (lf 16980598973) (lf 666607517815701512) (lf 16980598973) (lf 16980598973))) (node (node (lf 954848892909928580) (lf 927848737836482614) (lf 9002857882564526833714) (lf 954848892909928580)) (node (lf 9224227824150620029098) (lf 7822347321140702724136) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047274567) (lf 1098983322371915796) (lf 7047274567) (lf 7047274567)) (node (lf 3178773) (lf 9002920909869565952008) (lf 3178773) (lf 3178773))) (node (node (lf 188431) (lf 92368640737296) (lf 1044946171204436042) (lf 188431)) (node (lf 57729259970569) (lf 138550679928886) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175194343) (lf 93464864456746) (lf 16175194343) (lf 16175194343)) (node (lf 3195205) (lf 8560181039900245147660) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122313) (lf 3416479) (lf 90166127886372) (lf 1122313)) (node (lf 128105521160329) (lf 14362001432) (lf 128105521160329) (lf 128105521160329)) (node (lf 16443416773) (lf 8855419053356566134862) (lf 16443416773) (lf 16443416773)) (node (lf 70926621122665) (lf 1098987168514957382) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 13892968591) (lf 13087604776) (lf 7231952432688632627242) (lf 13892968591)) (node (lf 1089973376418857106) (lf 8855392004271011168284) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1827023) (lf 76972189679628) (lf 1827023) (lf 1827023)) (node (lf 2105583) (lf 828737101985267720) (lf 2105583) (lf 2105583))) (node (node (lf 10330320810210796666888) (lf 123158389325896) (lf 7748515317645549535288) (lf 10330320810210796666888)) (node (lf 1564847) (lf 8855419032465845207080) (lf 1564847) (lf 1564847)) (node (lf 62129453998121) (lf 891802892548751396) (lf 62129453998121) (lf 62129453998121)) (node (lf 3408159) (lf 738667307253137420) (lf 3408159) (lf 3408159))) (node (node (lf 8191210140627507527822) (lf 7895990169053459496976) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8634058124478159274122) (lf 123159127523406) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323209264) (lf 122609103093808) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3244363) (lf 7748371182666264117268) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1597575) (lf 3539287) (lf 1098959680723877908) (lf 1597575)) (node (lf 1351843) (lf 963849490866438160) (lf 1351843) (lf 1351843)) (node (lf 16174932113) (lf 136355548954736) (lf 16174932113) (lf 16174932113)) (node (lf 16577880243) (lf 1044932977064927282) (lf 16577880243) (lf 16577880243))) (node (node (lf 92368641532036) (lf 107212047974416) (lf 8560181053094384680996) (lf 92368641532036)) (node (lf 12684976293) (lf 1135039055815114776) (lf 12684976293) (lf 12684976293)) (node (lf 136354475983060) (lf 105013293342740) (lf 136354475983060) (lf 136354475983060)) (node (lf 17249018041) (lf 134148203995228) (lf 17249018041) (lf 17249018041))) (node (node (lf 1812111379) (lf 954870335063883822) (lf 101161244229680) (lf 1812111379)) (node (lf 3825541145) (lf 102265856147496) (lf 3825541145) (lf 3825541145)) (node (lf 1925351) (lf 1044912086343999500) (lf 1925351) (lf 1925351)) (node (lf 17249050873) (lf 8560090965708674318344) (lf 17249050873) (lf 17249050873))) (node (node (lf 1286173) (lf 1080981571400237142) (lf 8560181066288524214332) (lf 1286173)) (node (lf 97926681115941660810297348) (lf 8855256906177794457646) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925227) (lf 107758515421222) (lf 1925227) (lf 1925227)) (node (lf 3326251) (lf 828739301008605196) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630683653) (lf 3195235) (lf 882786896999645204) (lf 4630683653)) (node (lf 88859811120685952419553314) (lf 783712100156669976) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 102158438020456222074355730) (lf 9298167921729048674362) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 139104664576213) (lf 945860937725395004) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1155085) (lf 13086818328) (lf 6174408742) (lf 1155085)) (node (lf 11142328842871013425166) (lf 7822203199355556839452) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 1126021967331868826) (lf 860288693024784392) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16846250171) (lf 9002641686692668473352) (lf 16846250171) (lf 16846250171))) (node (node (lf 15944596496389) (lf 14631329882) (lf 1044943972181000240) (lf 15944596496389)) (node (lf 11585104750433446281242) (lf 837761894499958824) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1908965) (lf 1004410478975811604) (lf 1908965) (lf 1908965)) (node (lf 3178761) (lf 7453367386077380771848) (lf 3178761) (lf 3178761))) (node (node (lf 6936696433977169445004) (lf 756683904919994384) (lf 9002956971651933814852) (lf 6936696433977169445004)) (node (lf 127008023109831) (lf 9150593962542034059310) (lf 127008023109831) (lf 127008023109831)) (node (lf 2072817) (lf 93464864096298) (lf 2072817) (lf 2072817)) (node (lf 3359035) (lf 8560117989505461846028) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4764803079) (lf 3309941) (lf 828752495148056612) (lf 4764803079)) (node (lf 57727649128485) (lf 1080956277062172696) (lf 57727649128485) (lf 57727649128485)) (node (lf 51132995624981) (lf 1117012562409111624) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130803) (lf 1044942878508122180) (lf 16712130803) (lf 16712130803))) (node (node (lf 3154239499) (lf 927848736091652124) (lf 1044943972181000230) (lf 3154239499)) (node (lf 1466419) (lf 8855256896282189807644) (lf 1466419) (lf 1466419)) (node (lf 6241820701) (lf 1098953083654496264) (lf 6241820701) (lf 6241820701)) (node (lf 1153060609606975676) (lf 6272631650169745866760) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 5838675991) (lf 1116999922186387510) (lf 8560181060790966075442) (lf 5838675991)) (node (lf 1548349) (lf 9298086847040151207976) (lf 1548349) (lf 1548349)) (node (lf 16577798375) (lf 765702102982148132) (lf 16577798375) (lf 16577798375)) (node (lf 3326229) (lf 1044909887320719368) (lf 3326229) (lf 3326229))) (node (node (lf 1319063) (lf 7600815242275805528080) (lf 1098993765584699474) (lf 1319063)) (node (lf 1663051) (lf 131953878499386) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 1098983323848310826) (lf 16040943791) (lf 16040943791)) (node (lf 3162439) (lf 9002920912068589207564) (lf 3162439) (lf 3162439)))) (node (node (node (lf 22541666164741) (lf 3359103) (lf 7231952429390097743908) (lf 22541666164741)) (node (lf 1044936279962452104) (lf 16643981336) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1098995421161226388) (lf 9298167932724164952142) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13872528070710259417144) (lf 122609103241290) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 26939175837705) (lf 92363809120296) (lf 7305793452179133595690) (lf 26939175837705)) (node (lf 65424633258023) (lf 9298140883638609985564) (lf 65424633258023) (lf 65424633258023)) (node (lf 12987084341976450695200) (lf 860290892316508172) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056383) (lf 1044909887320277000) (lf 2056383) (lf 2056383))) (node (node (lf 1269787) (lf 954876383787122766) (lf 7748524324844804292664) (lf 1269787)) (node (lf 1441222253529727008) (lf 9298167911833444024360) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 108807456308923179341512744) (lf 945846088077295652) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3178789) (lf 7231862344203410636812) (lf 3178789) (lf 3178789))) (node (node (lf 270365) (lf 9297942718657935556624) (lf 270365) (lf 270365)) (node (lf 6241689613) (lf 119860995244116) (lf 6241689613) (lf 6241689613)) (node (lf 17248952553) (lf 6376095792) (lf 17248952553) (lf 17248952553)) (node (lf 3408207) (lf 846758097832951828) (lf 3408207) (lf 3408207)))))) (node (node (node (node (node (lf 155655) (lf 3162451) (lf 7453250299084138692628) (lf 155655)) (node (lf 270353) (lf 116557896908816) (lf 270353) (lf 270353)) (node (lf 12322920488879339945998) (lf 123159664394326) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8255348851) (lf 134148203995184) (lf 8255348851) (lf 8255348851))) (node (node (lf 40134926082057) (lf 1597475) (lf 7231970443788607258660) (lf 40134926082057)) (node (lf 58827831894059) (lf 1116992771199516696) (lf 58827831894059) (lf 58827831894059)) (node (lf 14430134471) (lf 8855446078252865290324) (lf 14430134471) (lf 14430134471)) (node (lf 16712130793) (lf 1098989367538212938) (lf 16712130793) (lf 16712130793))) (node (node (lf 10035244966473436872712) (lf 1008898686447255592) (lf 8560199070791429079082) (lf 10035244966473436872712)) (node (lf 135802102669491) (lf 6715398561528040243240) (lf 135802102669491) (lf 135802102669491)) (node (lf 876645) (lf 891817738975625228) (lf 876645) (lf 876645)) (node (lf 9445859000902036996286) (lf 9002776794681489833992) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 6107389979) (lf 1080977173353726030) (lf 9002920936257845018680) (lf 6107389979)) (node (lf 581699) (lf 102266258800686) (lf 581699) (lf 581699)) (node (lf 132506789404841) (lf 1044925280483532836) (lf 132506789404841) (lf 132506789404841)) (node (lf 3326245) (lf 9002749775282748817420) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1597587) (lf 3277149) (lf 828743701471100948) (lf 1597587)) (node (lf 1315106069458231330) (lf 7896161305839299887120) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 131956429406352) (lf 954863182198407222) (lf 131956429406352) (lf 131956429406352)) (node (lf 2007157) (lf 891817741928415288) (lf 2007157) (lf 2007157))) (node (node (lf 5033517067) (lf 1008895936393117712) (lf 945846087875969060) (lf 5033517067)) (node (lf 1400973) (lf 7600815248872875294748) (lf 1400973) (lf 1400973)) (node (lf 1794139) (lf 860264503768612872) (lf 1794139) (lf 1794139)) (node (lf 8389615675) (lf 6051162634893771505672) (lf 8389615675) (lf 8389615675))) (node (node (lf 10134659219) (lf 12215148598) (lf 103360267518000) (lf 10134659219)) (node (lf 136901614297257) (lf 119858042454056) (lf 136901614297257) (lf 136901614297257)) (node (lf 1925315) (lf 105013292875796) (lf 1925315) (lf 1925315)) (node (lf 17248952545) (lf 7453313342881852227592) (lf 17248952545) (lf 17248952545))) (node (node (lf 33537050976269) (lf 1080983770423492698) (lf 1044938474623041596) (lf 33537050976269)) (node (lf 1026937276495052932) (lf 963865983540854830) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925323) (lf 115461539381286) (lf 1925323) (lf 1925323)) (node (lf 3211569) (lf 945832893065068556) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221568645) (lf 3309929) (lf 9002902902068126203924) (lf 13221568645)) (node (lf 31338833174565) (lf 1008892084880637976) (lf 31338833174565) (lf 31338833174565)) (node (lf 120410953375891) (lf 1008919572671742024) (lf 120410953375891) (lf 120410953375891)) (node (lf 9298276040563618513108) (lf 1098983325056270396) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 9887580933094851559428) (lf 123158389325848) (lf 891813885987192870) (lf 9887580933094851559428)) (node (lf 130854635823246) (lf 102265050841116) (lf 130854635823246) (lf 130854635823246)) (node (lf 53332555816989) (lf 1004410478170505224) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727329235005) (lf 6567707497755597504520) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10182981046451145187332) (lf 16643981347) (lf 115454895603760) (lf 10182981046451145187332)) (node (lf 138001394393259) (lf 954855485617012776) (lf 138001394393259) (lf 138001394393259)) (node (lf 1876165) (lf 945860935041040404) (lf 1876165) (lf 1876165)) (node (lf 3244301) (lf 7453376393276635529224) (lf 3244301) (lf 3244301))) (node (node (lf 846764701413179532) (lf 1080943082922508304) (lf 8560199086184591867974) (lf 846764701413179532)) (node (lf 963883583311200390) (lf 12214403126) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584211047) (lf 882798991828877354) (lf 7584211047) (lf 7584211047)) (node (lf 3408193) (lf 8560136003903971360780) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4765048839) (lf 3449251) (lf 90166127804452) (lf 4765048839)) (node (lf 57728186064937) (lf 1080959575597105176) (lf 57728186064937) (lf 57728186064937)) (node (lf 51132995510293) (lf 8043735292514105196622) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880247) (lf 909835989198389318) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731956871) (lf 1080953531236483100) (lf 115454895603750) (lf 9731956871)) (node (lf 102816619585683) (lf 981870486714122268) (lf 102816619585683) (lf 102816619585683)) (node (lf 794719) (lf 738667311078342668) (lf 794719) (lf 794719)) (node (lf 1007727) (lf 7305649318299359805448) (lf 1007727) (lf 1007727))) (node (node (lf 14429642887) (lf 1135014320964337722) (lf 7231970454783723536440) (lf 14429642887)) (node (lf 12685107357) (lf 9150539916047970631720) (lf 12685107357) (lf 12685107357)) (node (lf 1908841) (lf 828752497765449764) (lf 1908841) (lf 1908841)) (node (lf 3522841) (lf 6789068428839538032652) (lf 3522841) (lf 3522841))) (node (node (lf 1269903) (lf 8855193839290336739344) (lf 1269903) (lf 1269903)) (node (lf 6107521035) (lf 14362001480) (lf 6107521035) (lf 6107521035)) (node (lf 1974385) (lf 107764957872176) (lf 1974385) (lf 1974385)) (node (lf 3342663) (lf 1098955282677727244) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138821) (lf 3293523) (lf 846758097833033748) (lf 1138821)) (node (lf 15100813469) (lf 136349106503696) (lf 15100813469) (lf 15100813469)) (node (lf 13893197967) (lf 123159932829786) (lf 13893197967) (lf 13893197967)) (node (lf 8255332403) (lf 882803389875388466) (lf 8255332403) (lf 8255332403))) (node (node (lf 92918464454791) (lf 878287698908119056) (lf 7305793448880598712356) (lf 92918464454791)) (node (lf 10994736881380117200906) (lf 1117005965339246616) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14430036119) (lf 8855446079352376918102) (lf 14430036119) (lf 14430036119)) (node (lf 17249018101) (lf 1044950569250971730) (lf 17249018101) (lf 17249018101))) (node (node (lf 9731956873) (lf 1116985074618228776) (lf 97862709297200) (lf 9731956873)) (node (lf 1107989974287310998) (lf 7822203205952626606120) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 942187) (lf 1004413776973873164) (lf 942187) (lf 942187)) (node (lf 1056893) (lf 891787497708060680) (lf 1056893) (lf 1056893))) (node (node (lf 14698127515) (lf 981901280086278228) (lf 9003056044246666379320) (lf 14698127515)) (node (lf 1630403) (lf 119858445107246) (lf 1630403) (lf 1630403)) (node (lf 136904835899561) (lf 12818186278) (lf 136904835899561) (lf 136904835899561)) (node (lf 3309863) (lf 909804095509151756) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409359877) (lf 3408225) (lf 7305757411287486660628) (lf 1409359877)) (node (lf 11342749829) (lf 8855401004873196158992) (lf 11342749829) (lf 11342749829)) (node (lf 50033618231379) (lf 9150512902146787754038) (lf 50033618231379) (lf 50033618231379)) (node (lf 13724936103172250681444) (lf 101161445851192) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13624254603) (lf 1116999919636250640) (lf 1098968476817260580) (lf 13624254603)) (node (lf 1548429) (lf 8264898035527627112476) (lf 1548429) (lf 1548429)) (node (lf 104576584825608357357961242) (lf 860277697908342792) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599027) (lf 6936606350433440595976) (lf 16980599027) (lf 16980599027))) (node (node (lf 12013723795) (lf 1597512) (lf 909834881834975280) (lf 12013723795)) (node (lf 136351858475176) (lf 138549740404776) (lf 136351858475176) (lf 136351858475176)) (node (lf 8929278100447367282850) (lf 81370236190740) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195139) (lf 9002839845076273135624) (lf 3195139) (lf 3195139))) (node (node (lf 85837127663781805736280084) (lf 1117015863829921888) (lf 891820484533469252) (lf 85837127663781805736280084)) (node (lf 47834057990151) (lf 1135002771931070510) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846250187) (lf 14966030374) (lf 16846250187) (lf 16846250187)) (node (lf 3227955) (lf 9002812825677532119052) (lf 3227955) (lf 3227955)))) (node (node (node (lf 11074183301) (lf 3441009) (lf 9002920916466635718676) (lf 11074183301)) (node (lf 26940786663433) (lf 11274616856) (lf 26940786663433) (lf 26940786663433)) (node (lf 8043744303020015894674) (lf 1008922871206674504) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1135041812513980628) (lf 909834883244310596) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10537279629) (lf 756694358065217564) (lf 891820483057057830) (lf 10537279629)) (node (lf 7583703087) (lf 119857237147676) (lf 7583703087) (lf 7583703087)) (node (lf 6241869853) (lf 945860934235734024) (lf 6241869853) (lf 6241869853)) (node (lf 14020088513050675216444) (lf 7305577260705321746440) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 954848892909928580) (lf 16912769148) (lf 134148203970608) (lf 954848892909928580)) (node (lf 138001260109979) (lf 1080956277062434856) (lf 138001260109979) (lf 138001260109979)) (node (lf 15369543845) (lf 122605479362580) (lf 15369543845) (lf 15369543845)) (node (lf 3457297) (lf 7748542312855034740744) (lf 3457297) (lf 3457297))) (node (node (lf 221207) (lf 702640711539064848) (lf 9003056051943247773766) (lf 221207)) (node (lf 57729259987013) (lf 123157516910646) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927727) (lf 945860936517435434) (lf 7449927727) (lf 7449927727)) (node (lf 3522881) (lf 882782498953134092) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13355835527) (lf 3219847) (lf 846766893926055972) (lf 13355835527)) (node (lf 101716168319113) (lf 589848) (lf 101716168319113) (lf 101716168319113)) (node (lf 16443416787) (lf 8265105228598277226574) (lf 16443416787) (lf 16443416787)) (node (lf 9150697582724241866934) (lf 108858027245638) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13892706443) (lf 783718705078321192) (lf 1099005860212703270) (lf 13892706443)) (node (lf 837769598262853778) (lf 8265069172313467502620) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1843423) (lf 860280996711710732) (lf 1843423) (lf 1843423)) (node (lf 14093889000144529899614) (lf 8560027915313891016712) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 31338296188949) (lf 117660831105096) (lf 9002857885863061717048) (lf 31338296188949)) (node (lf 138551150198940) (lf 8855401018067335692328) (lf 138551150198940) (lf 138551150198940)) (node (lf 62129454227529) (lf 882795693293994020) (lf 62129454227529) (lf 62129454227529)) (node (lf 3490077) (lf 666609716838957068) (lf 3490077) (lf 3490077))) (node (node (lf 1564823) (lf 6715398548333900709904) (lf 1564823) (lf 1564823)) (node (lf 981897982089117834) (lf 16643981384) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13577380161132323209264) (lf 108858027065392) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3490121) (lf 7231862348601457147924) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1138823) (lf 3424599) (lf 945837291111579668) (lf 1138823)) (node (lf 319523) (lf 9297996761853464100880) (lf 319523) (lf 319523)) (node (lf 8781650092016033906830) (lf 131956428636256) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662547) (lf 97862910967858) (lf 16443662547) (lf 16443662547))) (node (node (lf 756683911430455428) (lf 13087408144) (lf 8560172045895129923620) (lf 756683911430455428)) (node (lf 12550758539) (lf 1117015860944044056) (lf 12550758539) (lf 12550758539)) (node (lf 16711868629) (lf 9298240000213807661152) (lf 16711868629) (lf 16711868629)) (node (lf 16712114361) (lf 127550328922204) (lf 16712114361) (lf 16712114361))) (node (node (lf 10805715081) (lf 878304193596047406) (lf 891813885987192880) (lf 10805715081)) (node (lf 3825655833) (lf 9150368779262130241576) (lf 3825655833) (lf 3825655833)) (node (lf 1990885) (lf 76972190040076) (lf 1990885) (lf 1990885)) (node (lf 8657969249) (lf 1044909887320358920) (lf 8657969249) (lf 8657969249))) (node (node (lf 14698111115) (lf 981902379597906006) (lf 8560172059089269456956) (lf 14698111115)) (node (lf 5704851525) (lf 138550143057966) (lf 5704851525) (lf 5704851525)) (node (lf 1117020816129425576) (lf 122607894986790) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3195179) (lf 7453250294686092181516) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 9002857866071852417044) (lf 2483134469)) (node (lf 30239724199943) (lf 9150666003643397701648) (lf 30239724199943) (lf 30239724199943)) (node (lf 102157552558725185994768402) (lf 9150666024534118629430) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13724936103172250566740) (lf 1098979471933562936) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 13624369291) (lf 1335320) (lf 107756703318054) (lf 13624369291)) (node (lf 26941189316623) (lf 95667980976156) (lf 26941189316623) (lf 26941189316623)) (node (lf 138003407855771) (lf 860280996443275272) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846315739) (lf 7748263089678137262088) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161436819) (lf 14362632278) (lf 1098986069003108400) (lf 14161436819)) (node (lf 33539064487979) (lf 8264961092519480180776) (lf 33539064487979) (lf 33539064487979)) (node (lf 7852564549) (lf 860290892853379092) (lf 7852564549) (lf 7852564549)) (node (lf 3293443) (lf 846751502910849032) (lf 3293443) (lf 3293443))) (node (node (lf 88521223348365) (lf 1135039058432458864) (lf 8560199085085080240196) (lf 88521223348365)) (node (lf 98531217785703672605851654) (lf 8855401021365870575662) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1974507) (lf 134148203995174) (lf 1974507) (lf 1974507)) (node (lf 3522871) (lf 7453313345080875483148) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1105927) (lf 3539313) (lf 1098959680724238356) (lf 1105927)) (node (lf 57727112241161) (lf 954855485616750616) (lf 57727112241161) (lf 57727112241161)) (node (lf 1744981) (lf 981902372551442504) (lf 1744981) (lf 1744981)) (node (lf 8121147479) (lf 107764958068804) (lf 8121147479) (lf 8121147479))) (node (node (lf 1140973579) (lf 837759151358033948) (lf 1044942872669356070) (lf 1140973579)) (node (lf 62125695639569) (lf 138548935098396) (lf 62125695639569) (lf 62125695639569)) (node (lf 6510321693) (lf 1044940126038065160) (lf 6510321693) (lf 6510321693)) (node (lf 17249050869) (lf 8559955857719852957704) (lf 17249050869) (lf 17249050869))) (node (node (lf 116558702747780) (lf 1008906383028650038) (lf 882803389674061874) (lf 116558702747780)) (node (lf 9224227824150620029082) (lf 7896134297435675148328) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047274535) (lf 105014366617636) (lf 7047274535) (lf 7047274535)) (node (lf 3195157) (lf 945830694713180168) (lf 3195157) (lf 3195157))) (node (node (lf 778255) (lf 6715371526736136437776) (lf 1098989367538188362) (lf 778255)) (node (lf 1477237857281687620) (lf 12482838586) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 16175194319) (lf 122606955757610) (lf 16175194319) (lf 16175194319)) (node (lf 3260741) (lf 7748542315054057996300) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13745036271623) (lf 3441021) (lf 1044925280483147812) (lf 13745036271623)) (node (lf 101166412497032) (lf 14630469656) (lf 101166412497032) (lf 101166412497032)) (node (lf 14295802005) (lf 9150566958536455831630) (lf 14295802005) (lf 14295802005)) (node (lf 66528306077753) (lf 945866978798223434) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7600842263877932630150) (lf 878301994170105896) (lf 7453313361573549899818) (lf 7600842263877932630150)) (node (lf 8929061901273685835922) (lf 9298113862040845713436) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1843297) (lf 860285394758287372) (lf 1843297) (lf 1843297)) (node (lf 2105535) (lf 846751500763185160) (lf 2105535) (lf 2105535))) (node (node (lf 10330428900450345598996) (lf 131952334995528) (lf 882806688208945208) (lf 10330428900450345598996)) (node (lf 4094107697) (lf 9298140890235679752232) (lf 4094107697) (lf 4094107697)) (node (lf 66527500509225) (lf 909832139095752740) (lf 66527500509225) (lf 66527500509225)) (node (lf 3473695) (lf 738667307924226060) (lf 3473695) (lf 3473695))) (node (node (lf 1318945) (lf 8264925050528321617936) (lf 1318945) (lf 1318945)) (node (lf 6241738821) (lf 131955220676686) (lf 6241738821) (lf 6241738821)) (node (lf 1657395039200673840) (lf 115461539381296) (lf 1657395039200673840) (lf 1657395039200673840)) (node (lf 3342667) (lf 738671708923527188) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1204363) (lf 3359067) (lf 6936804515414115024916) (lf 1204363)) (node (lf 1400995) (lf 1008885487811231760) (lf 1400995) (lf 1400995)) (node (lf 16175079569) (lf 138554572243056) (lf 16175079569) (lf 16175079569)) (node (lf 16846315731) (lf 1098983324385181746) (lf 16846315731) (lf 16846315731))) (node (node (lf 1138699) (lf 927848735286345744) (lf 7748542328248197529636) (lf 1138699)) (node (lf 11476967565) (lf 6420223628153316507676) (lf 11476967565) (lf 11476967565)) (node (lf 15034138836) (lf 12818571312) (lf 15034138836) (lf 15034138836)) (node (lf 16712016057) (lf 134155384815708) (lf 16712016057) (lf 16712016057))) (node (node (lf 3422724115) (lf 963877534318641198) (lf 1044936275599491120) (lf 3422724115)) (node (lf 8120639529) (lf 11274879016) (lf 8120639529) (lf 8120639529)) (node (lf 1990887) (lf 1098983321835044876) (lf 1990887) (lf 1990887)) (node (lf 17249050865) (lf 9002812823478508863496) (lf 17249050865) (lf 17249050865))) (node (node (lf 15944730714125) (lf 1117010368419266646) (lf 909830484996472892) (lf 15944730714125)) (node (lf 125358554259650) (lf 9297978763947629002798) (lf 125358554259650) (lf 125358554259650)) (node (lf 7449960491) (lf 122608700391462) (lf 7449960491) (lf 7449960491)) (node (lf 3359023) (lf 846753699786522636) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630814725) (lf 3309923) (lf 8560172037099036901396) (lf 4630814725)) (node (lf 88859811084653856798556166) (lf 10469212184) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410953392339) (lf 9298239979323086733370) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028069) (lf 105015977672764) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1140957195) (lf 113262784528408) (lf 127550328537126) (lf 1140957195)) (node (lf 131403384971407) (lf 8264925057125391384604) (lf 131403384971407) (lf 131403384971407)) (node (lf 1126021967331803290) (lf 828737104602660872) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 16846119099) (lf 6051198663690790535176) (lf 16846119099) (lf 16846119099))) (node (node (lf 46731190542357) (lf 15033720928) (lf 1098987168514752560) (lf 46731190542357)) (node (lf 11585104750433446215706) (lf 7600896320263237877800) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 16443580645) (lf 891794096455729172) (lf 16443580645) (lf 16443580645)) (node (lf 3211529) (lf 7748515291257270468616) (lf 3211529) (lf 3211529))) (node (node (lf 720662262378037388) (lf 783705503086870544) (lf 1044942872669552708) (lf 720662262378037388)) (node (lf 118211393151111) (lf 9298167915131978907694) (lf 118211393151111) (lf 118211393151111)) (node (lf 2072805) (lf 860285396771553322) (lf 2072805) (lf 2072805)) (node (lf 3391803) (lf 9002839847275296391180) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2617368583) (lf 3342709) (lf 846766893925974052) (lf 2617368583)) (node (lf 31338833158153) (lf 1116985074618007576) (lf 31338833158153) (lf 31338833158153)) (node (lf 64327135158341) (lf 1080987063388209224) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130791) (lf 1044942872669577284) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301723147) (lf 981874339434151964) (lf 945866977925742630) (lf 5301723147)) (node (lf 32439284424723) (lf 9297978754052024352796) (lf 32439284424723) (lf 32439284424723)) (node (lf 68725718556701) (lf 860268902083624972) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056891) (lf 738665108900970504) (lf 1056891) (lf 1056891))) (node (node (lf 5838921751) (lf 107214866546746) (lf 9002902918560800620594) (lf 5838921751)) (node (lf 4094124061) (lf 7896161319033439420456) (lf 4094124061) (lf 4094124061)) (node (lf 15638257863) (lf 105014366699556) (lf 15638257863) (lf 15638257863)) (node (lf 3375385) (lf 1098953083654471688) (lf 3375385) (lf 3375385))) (node (node (lf 1319055) (lf 7822176171160722800656) (lf 9003056058540317540434) (lf 1319055)) (node (lf 6107553867) (lf 136351925076026) (lf 6107553867) (lf 6107553867)) (node (lf 16040911055) (lf 1098971775352168490) (lf 16040911055) (lf 16040911055)) (node (lf 3211591) (lf 945832893736435724) (lf 3211591) (lf 3211591)))) (node (node (node (lf 40133852209157) (lf 3383707) (lf 7453313358275015016484) (lf 40133852209157)) (node (lf 127555698237576) (lf 16912449560) (lf 127555698237576) (lf 127555698237576)) (node (lf 1761367) (lf 8265105231896812109908) (lf 1761367) (lf 1761367)) (node (lf 13872528070710125199416) (lf 1044946177043005514) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 26940249612301) (lf 107213658587176) (lf 7453367404769078444074) (lf 26940249612301)) (node (lf 65424633159703) (lf 8855446047466539712540) (lf 65424633159703) (lf 65424633159703)) (node (lf 1585337444088922144) (lf 846753702135431180) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2023663) (lf 7231889363602151653384) (lf 2023663) (lf 2023663))) (node (node (lf 3959660571) (lf 963883583041880142) (lf 891813887463702584) (lf 3959660571)) (node (lf 1441222253529661472) (lf 9150666016837537234984) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 108807751456828358694338600) (lf 105014367060004) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3195173) (lf 7453223273088327909388) (lf 3195173) (lf 3195173))) (node (node (lf 6509830173) (lf 100065222246416) (lf 6509830173) (lf 6509830173)) (node (lf 182525104832580) (lf 123159530176596) (lf 182525104832580) (lf 182525104832580)) (node (lf 1974505) (lf 14966030384) (lf 1974505) (lf 1974505)) (node (lf 3440975) (lf 882786895388786708) (lf 3440975) (lf 3440975)))))))
set_option maxRecDepth 524288 in
private def p36040 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe44935530780da490291bc221246d49c61c89270a4af0e1c92b43a3871a0e8a911c37524454c160269202a4131504904521580a24852161c375058508ce10e8232882f13d420b44b989e212e21d0c38d07410e7e1c6839e87eb0e441fa43ef87220fba1f6c39107d90c2e1b9830a861f0dcc187431186e60c42226c39308990d6e1b8835a86ab0dc41aa435386e20d4a177c22105dd0bce11082f288ab0e4c22a444f8726113a1e5c38f0795124e279849286130dcc184430d86e60c3217bc22105ed0bc611082f085eb088417a429b843e0a6a1e6c38f07990f261c783c8878b0e3c1e243c7871e0f1a1f8c39107e10fce1c883f288a70e4c22944c189e2130225ec4f1097912ee27884ba897f13c425f51f1872247c2962c39325894c0e2a6927ea533087494c525d8442497291ec37324794c06026920e88f7014423d52ff82ee4bf6418876190ce1d8297dc12d02a91dd63ba81d8a5f300f41ce52f78a3e192240dc83710351ece43387b2a5eb0a441a952d1831a06f242ec633073a1f6442e4fff9ffe4b42979c32310b94bc60cb8150a5df03c40768028873b0e141ce52ed89ce1c6c27d52bda032449c0d38fa8a1a7434c52983171665434e18e92bca0031acc36e4451872611427ffcfff200211ac8694fff88c6117c7ff52eb86ea03a491152e983fa0d7c0bf81aea5cf118c8dc52e588d6118c8dd52e381ca07d2970c53d0b2d1dc63e88770a5bf082c96652dd830e1ab421784aea5b71ad41aa44ff89ce13fa1d2c0470749174e2ea85d30a5d4b66418886590ce219296bc31f06420c6452852d5819e0712969d2d325aa06ac0d68ea4a5ab3b540d38eb8a5a73b2c75781a91e6d2cee82b91c108c24772228c62308a12a1e59d8a86a5a3400c875846121b14b3e89b901d08c2452a228c13708a14b36273871b09f649a41bf52cb872216cc297435786e20d5a3cec7c30f392cee18e831716752a1e543831514bd4b260968452a58f005400e8092a58b13c4279844c85c7086c17152c3872604b422852c18d6a0d5a95fc39308a14af618a8a80a577155402e857f011a4ae6423874190561d0295bc04301314ad61c7855f07914ace06c82bc86b30dc41ac52b186e21ad41ac52af831a070a163c375058d4ab6299857ea55708640508288a5530b0c2eec5e10bba14ba953c21901420a3a952c3d50a660e72951d2a3062e0c845e952a394fa0c6453552a1809e053294fc269049e3e4a94ed0b704ae44d294dc219014e0a3a3ecc82b0fb14a662a78053046520362a686488eb7048401d8463246648b40a1432390561d6a115c539042a2034403884b10da1e0c42c822b064618ca94bc69706651d763e1875ca52b3d5c7af845f1e814a4e28e851f0d814a462e5873aa51f172c16880d905754a362e585f2a5171c3c1be52898f2a1df2943d2730e3a1c1a942c6890d361c1a941c0a705194a06149829507e51eae43687aaa4ff08740278232a4fb14bc31c85c0a4f704dc22a52798e7e1f5293bc02923f20bac1865275831e062c1f7479f90fe1e7a3b5c8750ed51f763ee87faa4e71ac4357852ea4e302bc1f8526f8b5e0fc41f680210d6e14ba936c181096149ae05783f289fb139c105926509fa49a63e68835906e20d2933c31524cb082c1c0526386e21af42e98706a4c313c41b886bf0e0d0e8e02883a2a4bf190436e525d8c4604dc17941c78c2614bc32f864c838b07140ed81c6a4b711ac08f8144a4b314d411552578ab2019c1dc5255816a148c290851d05360644014525384924946114924f811649363bf873f90de1cfa925c11301a54926409887f0ebd491e1318228a48b00143e9524384ba08a2920c5190a260f2291fc19d028908b610a822ca47b19b40b4830ca477044c04a52398bfa17e438352378c421afc17a523588c604840a252338a7208b2918c38b0c12048421d522f828a48b63c1875990961d62915c6810d1a1c1a914c15d0cae05e433e92278eca20dc434522588f20272911c5d9058d055e3d8887f10c5054635984bc813b055c008815081370274006809aa443164c90fc6870d321c1a90dc3912435487690c814ca43716cc05c83f0a43304a409381f4908b1eac43688588f1321143c442c586ea0b123c8c4f50bc6105a39cc7390f211fc63c787e590561f923eec87f10991cb643687f0800b1cb43ee4001800a00042ab823ea42f1f74422c86d108511ee1c6847a8f2b21b43ca47f38fbe1fca39ac73510191cc639888448fbf1cc43ef5215871a11dc1d05213871a153c1d1478b8f1621bc3d6521190de1e2a23dc54b08f5483e1c68541074511ee23d83a485830dd4160520d8f1621bc3cb520b8e2219e2904c477240f0e341d2520590da1e22901c38d074548063d7879990c21e628ffc5570afd47f6419874f90a61d3a8fdc16302ce00a28fcc16502c200a28fbc6b3031e12f28fac0d9059a041a39dc8330e7621442f94651811e0244014464b8ca2145c32551f383ba07940e15185a3e645dc1fc9184a3e70fec1fe9172a3e3062c0c783f2a3df077c0f381c28453085411451e9a3d2249416688aca3db0e441c6919923460fdc8d451eb825600a429582f4a3d30b3c16c889293f70b3c16c89fa874f01341d351e7809205528f2d1e523ce00b40188f62a3cf479475f80371d494796017803500763a9a8f1c20b06f9) (ReplayFast.packedGroup 6 0x1b3437386a70be62f7c9b982d9172a4dac507538781d20b029c1c0db08120f4c2fa536da6da30849c1836ea70b0b3406c9378a7072b5420f8a0f018a07f4387835d08322fe406d9379059a4e065ca937f8bb24df614882c2a6f70124069537594fa4a8c9ba92a925154de61bf92a902094dde0418beea6eb10645f78bf90106036c08053738b960b3c9b3537181d24dbe14882c4a6db3074610870b15aa13841ae836f26da283c16c935126ce1f1c373930ea6db1c2c1ae841b17f217249b382cf172a4dae074936985220b029b3d35126cb4cd42f953638e1613840c086a507be1b349aa84b0a6b3207c3b45325833212fa43dc6cd06f31dc443d426da64a09b41b68ad484db09b41bc8c19165a0d740ff84d70e364b3427d825910721f3c8f1532586f230641058c210e1a2cb41ae84d509f64b34417885b264a4d2e5ef86a70d991b8e26a931286f34d641ae826d26962cb439384ef083e106498e8a0f17de2fe4042820701b6041c3a6874f0f3e1fec3e5837906fe0c5412386e317a64acc203840906e62e541ef83ab0bb2304c60586b30cda1c1a9a5d34b18414d862a3839ea6974d64596835d083e10645078bef17f2021406d870f263a081c9a5535f82ba05e29aec18f097d4d6e35284b0a6b32cb460e82d506ba2fbc2ba85f126af215c3e7934326994d563f78878a6a717245fc526fa4de17ca2fbc767104917c62fb86e30be14d460fe934ca69f07fc26b92cca69b1c641bf534b86fe041c954c7510f9909b6136836d25514d26105871b06fe4d1e3e6883509fd4d1607482c4a687080c53e533f808a08ca954cad52552306426b8ad5255230640ff835d267e4b329a0c0e926414cfe1368b2d05aa16f460e533d90a217d299dc6b3097d4ce62e483ab08114cd63e78856a5532b545968a7d25524cd4507809b165a0b4c53e80811dbe0aa40628eaaa66b107c20d8bef183a2fe404384dd0aea0b542e48c03092a302c1d583db0fd6213c2f852a994fa2fbc954809b165a021c1558eeca5532cb4043841f183a15d416a90751e2a453402292a8a4df4ca427f426d84da308499a926ea66f1d943e6533584da2fbc6108b2d14fa021c99a809b14fa2cb4199831d263a3c2299ac41f083630745fc870b0aea172426d8c030bda12544278c0b0fd64cce1d583da84db29f46108b2d06ba09b460c870d040a13ec41c87cf26630c748f1426d866629f4596831d17de021c98e8f0901362fbc5968a7d010e09b4610532f8fa2041c5ca80d501b60a44996c2c50bc62fe2995c41f083630745fc85750b9217d2994c83510a94c9e3fd874ca64b0b5416982c9183a283c5ca932381d20a44990c5d905894c7e2f182c4a63b0b541698c1d083e283a98dc0c502111e4e2e882bc84db107c20d8c1d17f21c2c2ba85c904da17bc3c98856a63315041cf47d78e6a1f5a98bc6a5095d4c5642d8840a62713ec366885b105d4c4612b9076a61f216c366530d80224afa985c7cd25eb20d498452dd81b62fe296bc6a50d994aee3ce877aa553150c11952a5831e304a941c73710594a06034806b03e91de60058778a4fb076441f5277820a17cc3a9c75310ad217629b885ca4df135460c526d89b213ea933c45f2021497e07682c0a4b717641615259826e188c17a525386e649da921c54524f948ce1ba92a8a3eb0f4c95d51eb8062494a543c22123d522161b892f4910713a496e488180664a9243fd2d7150d1d6e10a875a90fb1684941487587224a02439c4e924d921be01d923290db14e41164867842a4962430c71b24cd214e1c8926e906f00f492d482b8e3a497a411c5352485089610a822485170864145428f84320a3a146c21905190fa61c483e88fa3081c8fa43b3870e0eca1dcc3870771090610b8240847b085c11e423f842e08fa11dc2170475089e10a82268513086414442e584360b9221cc38b08710ed61c383b4876f0e1c1db43bb870e0eea21ac38b086910f61c5843c886f0e2c21b44b189d212c2203c4ed080d1dce3e887728f9f1f443e747b78fa21eda3c9c7d10f251d9e3e887668ea71f443a941d9906e07623b7c8370edd200e41b88028fdf20dc4114751906e1d423e1c8370fdd1d9641b87648f0f1f0c3c347438f861d0a005c82b001520a641588288e9720ac3a5480f9056203a428c85310a1200642988008fdb214c3f647a390a61e8a40bc867102d1fae43387ea90b721d4439482190ea20823fcc8750ff11efe43a87be907b21fc41e473790fe1cda40fc87f103d204e43f88128ff721fc3fd47bd90fe1ef23d8c87f0f61212e425885a904f212c41347bb90961eea3fac8610fe91ea643087a88e8f21843a347b990de1ee23d3c86f0f4d20ee436883a8e5721b4395480790da201a377c8850ddd210644086ee907f220c377483d90fa1bba288c83d0a2120ee41d85108ef721042884779907e14420ecc77903b11dde3bb81d88ee71dec0ec47378ee60762005c73700151cce399800a8e5f1cbc005472b8e56002a257c4e9095d120e2758482890313ac240448589d61212202c4ed08091026276840888770e2c21d44fb89ce13ea27cc4e709f14bc627892f0a613082c97652db86e24b6a1d2c38d074905462788150874f0e341d352cb843e4b2a960c37125814b261c992c8a4cb1c6c932529b8b424a6a93ac39124e949ee311927aa4d7)) (q (ReplayFast.packedGroup 6 0x36c93b80bd01a204143a687fb265a2e549a98bdf27164de6387836126f14d4e0c688852702070409592eea65b083c13685d127aa101c60983dd031e12ec0e092dd825a11c40a95277a65e21d420c8769041e09b40e281c32286485493a8fa99f523e841fb8fa4a287083c0e281c3242a49d48974875941e081c60e91430e3221d499682a726a60b142e185e325ba49da996d32f0ed2283c107826d183a081c8a18875265a30847d481c5038648547d083f71f4a16e48f8532d8e32081c136937d26a64e045ef836126f2036c153932ca6a7035407a935324ed4df6136894d12923e7c9ec937c90eb283c103914304da4cbc3b4820f017a07148f781c3242a063c897927510ea4c7a605c71904da1a9c1b08c0b099a4a929ecc18d110a0a449c081bd02560ac402792eea72f13549c5532f88564e2c1368a0f18321c6c10384d5224e13ec1b0883317be1d3c9cb932ea7af199438353d587be4f4e2e88406a7a31ae41ab861d8c3a1c1a9e7c5d105754f362bf93cb8e621dfa9c0c18d2701450e60e8b950e32283c8a193c0a79301b404a51438ed22e54215820f04da02f49e48c21038607142dc921523e244be8a183fd07f644ba8a1d13307f2450a9e4cc1d04da1c642e58a0f01b21da436185f310aa213442b87510f3e1f3c083928f25660dfc1c0825305060d8459682b117be08c40c685c1278f1af41ac537d86c22f7a948c717252213fa952d2a503854c6e395876b8efa08b23b4cad5141e4c6c60e85bd184213845078ad50ed64c6c60e841917f24f1c1668b950bb203140fd876926fa2f7a3b4c36502fe1a9c9e287690f7a0cfc14182c2a78f283c06d8ad5018a07ec082874f0f964f0c9c553c582fe0d7c0d853c386ca1c3c1bf531ba63603149e18b9504da0b640fd835f06ca2f7c61082912562079c9b785c30bc62fe406d9325264e04129e1c2d90e3207ec9e0c0d90b9649da9dfc8310fd60f6a3b5cad51832135c50780c503f610ac38d84fb10661d3c9df8b950ed64e2e2de8c208ed720bc3b581fb04da0d949c581b117be05f40c0829118261afc1ac53bf81b20b3408253bd8e1a13ea9ddc15124ba4b029c0c29126de4d7637d835886771a9c19f42958a96481a136c33b04da0a52373c20b0e3613fa136c35d04da1b9c20f8c190e36082c26a84fb105e216c19d836726951b8e3878c0a84db283c13686e298174edc1bf4bd390b61f1a136c33b04da1c3c14a458d87ba0f7c609829d8d664d72136c33b04da0a561b68c2084db0d74373841917f209b45f7894d12922f4c1898c0b059a2e542ec92a327120b0c3358667053a0a54297858d04f1302e103938106fd2f4e1ae820725161f143de87c90ec20cec5f7836717be1a9c53e808302f205640e7815d02b60cf46058bd305ba4ee63368310a7031f343a880db040e4e0408353b7a61e1f1a9dac7ed10651b8e19d8a0f18320db4610836717be1a9c38d820906ba1b8a9d9c0f508454e2618781ed24454d5e1ae93488dcf0cec9c4820f09de3074136835d129a25243738a0f26ae1c641678b9506da0d9c067837501d230845ef81190d4e29f49d1807504064a2c3e487c70ec2216c36684cd1826063c0fa81bf02b204e40b95377902e12129abcc1d0e320d749bb93570be54dde60e86e7141e4e242e4841b17f11b9e60e82d906760db453e937706764e24103835d183a4d343e487cd0ea230843e588510e1617cc2e48bf90f8e216c37386cd09b6300c2668c13031e13bc2e58b9506ea03d410781f514fa05643b0894d1292042405e81bf0272052c9d08172a763013c13e53ad8106041a9c4c33b06da308460c8c1d06ba13541059389275a283a9d7c6cd10f220d427c53ad84161c5c136835d129a252496684fb059e20e45ca87cf27464a2a9d5c20901064ea627f92fd02f14e9e18792a2a64b1ad499253a5809a0e82992c40707ba0f7c9928c12a73b1e1c3ed5399a3fa13fa9b5c79f0e990cee9b585bd06754d9e35683df09610cee1ae939915aa0cec60c936b17de307438c81fd04da25344a4841b17f217249ce84dd099e300c60984950d66302c53e83ab02ba4d9c1678b9527460df43e487cd102e200c2408405085a0f7425c53a381d24e929b3c5c90e324d9a9cec33b18324e641ae8ad526d6307438c836917be05fc0fe826d129a25249ce82cf172a03a49d1876b0f8e0df49d2c313274202441178276a74725244a6826d042229f407481fd06ba06bc0d8813f017a300c08c849500ea0244605815d27424cde1be933702f14e8618992a305820b1c14986ff273f47e4187539d88362fe42e4871906ba4d9a19dd399183a4dac1b48bdf15aa135c19d539b81c6102219dc71902fe07f41ae84fb259a20b441c82cf0f7a1f3c5ca91e301d20c4c95182c1058e0a0c37f833b05ba0c2a9cccc1d06ba283c56a931b85b24d443e6875103fa4c6c9cbcbef2703020c53e536d8d7e13029b5d36d26d630749c0836f26464e445ca53958b7614ba9c9c0cd019200a29c8c41d17f22b546108c1909b207fc38684fb105a1fec2e880e3080e0f741ef8c130d7e4c929c0d36b183a2b54610936d18321c340ff835d141e0dbc062938527014e3e32d938d82be12129c5c17f09b207fc417876b018a06c29b5cad518424db49b58c18a7130b64966536b89b21c340ff835d09f620bc419885b10a2) (q (ReplayFast.packedGroup 6 0xc5c527540b8dee0dcc38083290d4150261648d8ea80f01142a68232a80b1a9c41e540386c22f5a224c51f07921122a00c21f0585112622484928c3b188430e494d80524bbc4a653ff807608929fec0c503f606c29fdc54b26094fe62e582d10be94fde2d485c0a7a7038c9e953f58cae05742424fa58412036c7d284fea7e70234926d24d04514fc60cc86bf09794fbe07280e700514fb69548380a7d705fc353833ca7d30da495853e78cd60c429f2c20909fd0c0e32d815f06054f8e0ae865709054f86270887aa27b44f41e89134a7bf097c83b53db8a760e7243dc36310f54f669ec93db21064f7612d911ea7b709a4131906ca7b33c24796825d1dc14f464188833278b2194428867d0dd617b29e1c4ff27661edc41c536986364da29d9c31b02b619641814b838ae22e0a9d4c1690925292e2628a4aa7471a9460153a1840a05e29cec6570cf14da60ad9368a73306240de4131826a04c40fa5397887e128a57ec4d509ae130c57e5391808e02629c5c4d509ae292a9c0c48b08f94df620b8420a6ef135426b84d315ed4dd6007801701314da63899351840a4ea29a5c371031a07d29a1c18d06b12e560af8b94941f0dac5075331831a4b02996c6190c994a3e10792ae950f081c94787190f3e1f141c0459b907a2a1a2ccc5990a26166a995c15f0cb607643da8300a64f4e64083528389ce057494184fea51b4a340c982eea63f1514324531d80b60902989c42517bf178c5ef52fd854a251c21252cd83da0c42952c08302f14a3692e82f10c4212f293ac0430129450e0b083089f4b101c610c801106530760c48149037d306609582ee9827036c06c8bb09817115423e4c038e1a4c4a5fcd2ef058d2fbe1c9839109752f7e07a82c6972b196c1804b2d8032053256ad3770ffd20163b9880494fb4c9c083437986f206c23e0c76f0f8121ee0bf86a710f606c23bcc05b0aae1de24a6c2930589252e398851092930b0c16086ff03da0c3a4a3c0f5263d208690c81528ed30dc49e846ab80864a0401446a9808e0e822c6c7610f920e022b5c18f038513f6095815285cf1454292864c827b0a5c09e426d902e20c20b9c821105d03869ce839c81bf1da406f841f1832082c38d939709f620e43e78173172a4c8c5ef8a7d01c21c6c4a6894923c64cc49d18b2c82e71da406f841f183205cc9cb80cf041a10745fc80e3265905ce3b480df083e3064105871b15aa135c27d882d0f7a05cc5ca85d901d24c8c1628bdf050605fc1af833f0d4e4e2a0b9c76901be107c60c871b04162b5426b84fb105e216c56a817306ca4e2a0b9c5bd083e306456a84d70e3630849c8934a827b0b9c01440e186c24e2a06fc4fd183a1da4136894d1292163498e82cf165a2e540708ad503fa037a070c0e906ea084427780cf02320b041498651031248640de40df8ed230742c682cf172a03a427e931d165a106c5fc8bef042213bc56a80df251a2b5460e82cf172a03a438c826d129a25241af80e118421c849d185bf0b720a9c1be82c50f9a1bec2f0876f0dba14bc952863d09ba300a070c35f0d4e138436683792549037e1678b9501d20dd438c85c9129a25244a5894702324e8c53e807505820a0c148829317be19440bf835f1816046c1be81d501be03843e487c50f961d843de885102e60cfc2f6813d0d521aac2b54c0b89da25344a4817f06be0df43e6880303b2101c0ac83df03ea304c0cb81930ca116369a18769259a2e5407484fd08362fe41088c1d04da4bf456a80cf27022f7c6058c212286070c2c692751f494bf69668b95183a1c643b484fd08362fe45f7826d25fa2cb42ba932b10ae1f3c9a693c306be30845ef93710522178495885990332065460983ef07be451297ed2cd172a30743b484fd08362fe42e48719129a25249d1936507014b3660e87190ed213f420d8bf9259a4bf49ba8380a5fb1da427e841b17f2307438c821104da25344a492cd25fa2b5406791ef03860464992c1890316194297ec76909fa106c5fc80e3183a1c642e4935127860d7c6108bdf25fa4c92966c5c926c913f660e876909fa0b3c5ca80e90842178c16352a581d202f49e2928da6d22f7a19dc17f067513f660c820b0ed2307460c928d15aa083438b894d1292033c95284fd259a2e549d19375965a0c7453e53538312062c01452a584da4a92966c5cb0e771c5c39d84faa51b1c5c26b84fb259a20cc1af885117be1c5c3b4928d172a4dc42e185f2a51b1c5c94652a589864a9219dc363067515be0ad81788ad715ac2b78778a65b09b495781c317be05f40c78c1327aa4d9c3fec8210ff94bf63fd8a87909a17ca507c18d256121d60c48149038105ee27f92fd02f51da63b48a0f04da25344a4820710ea4cb410782d9059a30745ca85bd083230849be80bd01a2032c9a98bdf06c2488c0f381ed01e24bbc0e08a8702924dd49dc84a0a6fb2fe4136894d12924f640e18bdf031e49d41b08c13099a0f7c8cf532da65a4e2c60c8769265a1c6c507820710ea0b345ca939709f620e43e7882f10b64df40688c1904da25344a493a117be4ecc9c053a18e360d848f1842301ea4e829becc19272e09b44a6894927b24df45ef53d9a702077c9ec537d8e364cbe35383610d994cb643a8a0f05b2307293bc47902a521d6136932f0ed2083c5078207129a252443a841917f2) (ReplayFast.packedGroup 6 0x5292a69c37106e63642a68c37106e6364470254c99bee327ca6653c99966091412183730652378a729d24b0bee50246598ca31ca634e401d93c92992533411494cf848a379aa66c60908c604841c58cb3042e1df43c28783100e0c8c4258439087648d40a186330c6a195c0ae86a509a206040fc87090cfa48a4434805b0fde076439580a50961532630484630076048465982470452355e3c287830646212c6ab547380b605c404453c985ba51d2925c37106e63062143c239050e20ea91dc2291d0b09141238de29cd30dc41ba94729bbb09dc2cb45f786e20dcc60c85f69b9f19dc31945f7a99250241b883730bee351c66f8dcf08be37726e7c03f070a32cc1258dcf195622043ed878710cd37766c88d549b9f0dc41b982ef0032333e020923a8bef532401f83851966155c1259409042e219c3be87850f060c8c3ec884b1b9e11ac440839d079e37742fb8ccf1cd221ce0208113279117de40381210c1248d40a1883b087210ec319863503f205741f286a5099e21cc33b85f702f137764038cb3042e34446538d0702421824036883b087210ec23f83e5078e102c6854dcf86e20dcc6e78d911a3d373e01f8cb30496219c3c287d906463a146e7837106e60dd4056829b0a4a0bc26e7c38528120dc41b98dcf1bba04842308619028a220417b819d196e004400f924a9d0b00fc659824b10ce50241b883731d0a36447484e859966155c1b883730242118474282f0a997044c66d4e858c0618641c28cb3042e1df4403883b0876168425394551d095326a048e5307163404659855704960b7410b837106e60dd41778c1905e251d408d801f1a72180c292803b08c60a6c4338dc50efa201c41d843b0b42129ca2a8e4ca98f102c21254c59b8a530e15a8de6a9830dc41ba85a928e552fe1e78deca573022c95c857ca97b52f4019802d1a0152f66618039194d52ee67794711a1552e62aa857ca96f185c95f54b58a7e11d490354b386e20dd4a5354b1862e0c8461654af8d26164aa56c12106e20dcca0482f70c323a42a55c0a101463714a388e4ca953357c07e8ce4a4f300cc1ce92790115529e15885a9053552962ff8592a94709ac01987db0faa1d0c398808d06364ab2a43c02d290d52861b992a2a93f0ab46804d859b0a14d42998d6c9b0b397429d8d84a93b14742e0481990022062a4dc1250e5552662a286470a4a1702a4bc11324e952569138176a92711fc25054918b4e49c2a06d40d1635523e1b98328a91b0dcc196548b8cee037aa44c03b02e2097c9f9548781fa022aa42c5250c91520e30b812d08e64afaa40ce2d07fa33e2a3fc0a1018d51f6006801902a5502e1b9940aa8f74f2c2bd54798efe1cc4a1740e181c208a2a3bc05d02e20232a3ac37106e6398c6c88e0ca8e702b414d547186e20dd4a37c5b301720a6aa36c80f087151ae0188866a8d34f2c2be5467801a480aa32c011240d518e338832d1c115186395877d0451517e28e83f0a79b14d49e68866a8bb14e41145439823e50e2a2dc77d0f0a1cac19180c10289203e4078784a8b3002c3c25457807605c4a1c54558b4e49aaa29c09528a3005c069544f8816486aa26c5550765512e243944980da0f2aa20c54b073d18be3c1884b0c5d505e30b8646a8130dc41b981370c460bda904c5a70b8136d62a094189b3315041d34d8f80a248226c6c0530a9e481a6abc143064218ca693c14325e618ca659cd8d196533a61668b92996732cc6ab82ab1b1e32cc6ab82ad19d2349c1b881e103d236640de8d95834e510a6c8c61905e1363e6598d57055632cc6ab82ad1a4e07840f483751b3236440de8ab70b7a363c1678ad29b2332cc6ab81a7055a33a25f0c35f17c136361b98371183236446598d57281207c40f083751b6a363415582ad1b32363c19b8b8706ee0b346ca8a0104de0462a08c33717c136d665982a11aad36c600f81528e8f1d1c3c04cb3a82232cc6d5c3731b4f1a7c1964d9b8a7e1932659d411282e3644a04824306e636c429a94411b3600fc43387850f061f644258dab07aa32cc19686710d2e36d4305863308d6115c22f8d271b4e010ca124dab873a511c6da84651b55511e1b994458d2e0cb2a21cac706c22b5aa20d409044650fe13d943d808e50ee2a39202a873050c9168866a86f19c4196543587a6155402e83b8a867152c1d254318076050c9168228a85f0f3c2aa92aca85b121c961542b890e50a62af83caa84f18440928438a8472e241678beca82336541b992a328221a4ca115425825a054aa11c22304f25022a10c54b08ea0e92a0fcbc7062e29baa08c3731b2a4a8c37b87011b6a1a84a0f8d27282200ac01f92091b3550466ca8db506e64a8c37b87010d42507c6939409282e364430585390ce2090c1148783109618cc22b94212822010c6cd815308be04b46d35421844609dca04541f86e64a8ca04858f282e364430585390ce2090c01d82290f06212c319845708d60e7c6cd5417a812090c1b8837305e2497460c86191b4e349c6da8463007614e411487831096505c338832d25463652a0ec22d0c66506e4258782a82b0dc41b982f105de145c0088232a817502c1955409a82a0dcc1ba8b1b28122e12a0cc0472405505e1b8837305e2180c30c86331b6950561b98329281a3652a09c315164550462a083a4a81f185c964540d862a)))) (q (q (ReplayFast.packedGroup 6 0x14ec01f8457050a3554723811f045a1e14191814503563a6a142ccb306e20dd41428d37106f530469583371a462e1a142c60b0a7600fc6598373023e0a14652877d0f061eac42582e30c660bec338832d1c410a1608f860b0a7600fc142822c851714ec01f8cf719be33f468f811f045a182c142c77d0f0a1e0c3d5832310960b9441b83630c6906c611c809f08ae17dc07d828505160abc67b8cdf0362347a145c53b007e0abc1454d5788ae0514090846f1c25354629d803f247632ca3d7c45708de38ac7168799899e0a1a145ccb319ee337c67c811f05f6091c114877d0f560b8c308846f1a210a162fb82390a7600fc04f845701f60abc67b8cdf023e06c468f828b245a08b20d8c60b023e0d7429d803f19660a941168cef19e61df43c28783036209143d58323109650e417288370c6a18cc0fc82848547218c33e428b88ae0dc41b98145033a0a2a11cc09f0bee03ec68082af04710a2e1b78641065908e67068cb31a7208e408f803b1c720a8c11685070a1253046e2833727fe0b9411a87af0f320a2a151ce391c1a34e408f803b054508e665994cf007608e471c8225023e0a8e22b8785064605140d58e56847300ec08f8cb30546048a04fc09f04720b8219cc5390c1608a417187ab0ef9048e091877d0452142428282e30f1608f2091d2050f56048a170c2af1a010a8e15194c48473027c2fb82af19be0ce407d8cf71aa233bc08f853b007e0e14659837106e60dd45e58bd917160b8411a82290efa1e1c11c4d51823e0ce411b476d8e6e1f1211bccb306e20dcc1ba8bcb17b208dc5c5433988ce345217ec53f0c2e1a4c326428589c21c2443d41b18c16047c3be87850f061eac191884b05c60b9441b81430c6a18cc17d82fd067207e42708709036219f4432876c846f0a1429d803f070a085c11a823728c10a1e09286110875027e2fb80fb013e38e467e803f0a76382c69b8ca50efa0e14a608dc3050e119c71f42879966085c1b8837306ea2f2c5ec8b8b05c20a1a652ccb3045209146f2409f8bee03ec0f081e9194a340467b8cdf037a00fc29d822d0efa1e14191809e847332cc10b837106ea08e204fc11f1966294417d8cf91aa20d7c1c28cb3042e0dc41ba8b87046e1cac04f94b2847308e411b877b0e56167404f829a9aa30dcc41b94451a3d329607d8ca501f63834659837106ea53046e2833729862e1a6a3c2fb06493506168823e9a470ad46964ca5994a0dc40f081e917b20d7c0e08aca994b329469884671c29329e2a2864e994b329465384672982374a66dc6970c9932ae34b864a994f53046954ca5866e0dc41cb8bd698331c5433c83810f9e21aa2fbc371183235a407d8d6319ca53046ad833719660dd42fb8b8699431f3c1c04c9b89522ff260cc2af19c929461b88373178a0d7c562450d840e4de216ec17114a1048e11e850d05c503ee07d812328120dc41b982ef18320bc400f861906e214941ba829b1ab635ec6b68d2308c232cc16e85f7856a357a16ec37508fa2e2a091d4d301f6048ca4f8385281232cc15082ad1a2233bc22f82dd19f25054121826f04e2329c68d8cf300b622042ab82b50fa60bde902823e85bb0aac67e837719e5048e6c482ad1a3d03ee16e80fb0a7614e4a3a40fb8bee492c7298ca101f636ac729924b0bee328407d8cdf281234442308121193600fc30481230452355ca6641239966091467940fba81232cc07d81231d1a0bdc65282451c0132962308121194a00fc11494cd0f0a0c8c0a1814502e2067464e8cd685ef534c75041239966048c3388d4105ee0914a6842f7a81232aca56803f06e20dcc11487850646050c0a2819d0b2e327417b861919b605c434f8e349a8300fca04837106e611ac6a082290f0a1e0c191884b0c66180c17b811b247e165a6a0c03f1966085c1228247299221ba655c4610d263a42091d4090246118423594d31d21048e01f940906e652340918cab04521e141918d41033a48d49518e2a9a830dc41b9859705dd32ae091803f04460dc41b994ad04521e141918145033a165c17b851f0a2e377464ec04128a5165e008801f01a5048e7428cb281f70dc41b98d5105e250246a392791a6a534c6aa860908be0b7434f8d2d0a4a39a469585170a3e34d464e803f1966085c12282b504521df43c08795240a201c3d4887d1a8249ac2c98597094e179c13a843b086a0b6c65580070246081c07d932b047549e61578d3706ee34b2650ce53007e492ca048cb31942091c93c8d4729a6355422f860904521e0c42594dca4f332cc65082471ca600fc1148783109649e4a6f8cb3007e03e412382290f0a1d04a3993c8a95b046ca5653c9a7921864a6554df88d64f2430194dd8c6619c4a5053c986e20dcc1785279996600fc12382290f0a1e0c42583230efa201ca048d11024211840a294d31a3e182421d863509a23452650ce53249617dc9e48ca09b57534c68f4ca181f200fca0483731b565374650927908d6537c6d38e8ca9bf08a43be88070242533430484eb087149e6a6983731b4e3a82650c03f044632cc7188ca11c5632f423094cd00b649e471a83d10a7e389c349855f1bb953766d5803f28120dc41b994dd194238aca668d911c69537601f940929a6536c6528e8d1d425336a6682289b5735446d58d34a9b709d4a6cc37329af1a7c19854d58a7a) (ReplayFast.packedGroup 6 0x532627984f10236048422a8da8a85b13bc27a942ca98b118c3194a9583561b1c54a4a998d2e2a623abd41b04511cfe39f8756a987098411453f3a4f2368a6a7c5570aaa368c2a884f309ea0f1239ed2050e79038601f80e0893b1a5c24e4d458e861f9a69ec05b27e5127627784f308f21272671c80519c6505469e84f128aa35141fb8d4ea3eb14cc01991f49d1b11bc74654c1856a08e2a5dc01f02a947ae02d91ea900b38f440254a382560532a4fc0371045516ea2d87d4a8e7155c02d8257047d491e29a9246a8cf0f54a51530b84161c6c9858380a8cb13cc27a9467078d2016a32880508ee4de2402d47307fa527a203c805080d52b629983d504c615faa4fc3fb1ca151ce73e937908ee0fe472d546d80a20e82a32cd4f07f63512a31c53528c300dc116545b8e6215e2a29c619287304ac17a4e9984de4cfa3ccc53b0f310ede0338559076d3a0e3b6837c9cc350547308e3d1d060fdc74c4a958c122a5491a542d8226108aa0ac4ef09ea3bc67788422a79f0fb428a94188e671cd439953c988ae4de627784f3093d4cf6102871309f64cae96c867ca5e70574102870d25fe13ea729ce530c653a6e2388e9aa51f145ca32527989e613d4525523f8a8e4c1291dc3a10022113a916c52508a9484e30c82f4a02b014c9094fa990ca19f27aac4f309e239a27a4c31106593cee028847702a52a6627784f309452a56979863487630ec454c8a9309b22a5254cc4c709a22a62783c0e3279d3b4676884fa9de307cc0f1854728323b7698281189d8f3b1c1c04ed1a65217d2763d33d0f953b0e1e383c5001a144c9014ec1856a08fa75fc54924fd3a860d581449d3713cc2788e849d2304ac9504e8d8c2e4b12742c12d089d39a61c9927a9caf152499f4d418afa35040454e538ce2128a71ec4f109ea387e2d383ec949701b41e34a458cae057438a832107021f243b0881710ca05e424283d30cf921de35f819906b121068978fa88ef73d9480a83f9202112b610e8278876329145258a468513140c08b8428850f4d8414383b10512014c02380511d7e048430484570056003c3bd8ee907e6129c21d88110eba12b23bdc053008e2102256d23503523bb2144c02b05120a1c29c936108ae12b46c482150c120e2c437875b0efa1e143c188070646212c21d8439246a18d431984e902ba068c0cf81a90e121a9432b86cd10ee21e440b87ef090a12c4051800b00c207623b5c067047d12b614482870a720ec4304936108ae011c028802b001e08b43be88070876129c1f98ed109523b52144c28700560a243be886c85130a1c9b083b100a2011c09085390c12115c015822d0f06212c31a82890d8e3b521d6c5ff0b810a260088051008e04840928ec70f2a3b2c0048289008e014476584570c1214e4015822d0f06212c31a86c3001e0034216851f0c420a9476183ad1da20fcc9f884bd031e0dba144c2a505ea3b0c762833505120ad476043b1808e01442d383b102423b441fd8ed487634d8414385a70c12115c023805300a200ac006877b1d7e3b4410a853901461dac28e859d0716201c41d872b087211fc1d884ac8ef70a1c9b0804700a638f470f8e531c3e14e402980471c7a1674304845700560e2c408877b0872395c1d8945b10dd395e006851d08fe0f2c2d380471e8e0fec7a44e538f0e21ba70fc053008e169c70f4e3d842a08642d48edc9c3f3ba4420c3fb1dd90a1e0238e1f1eaa014c77880511db204849b084570056004400785a707e6129c4208795100e10ec143850f0a12180c78f8d891e760a9478392a7066a0bd2420d361008e014476c812100561d5422b88410289387e02383fb1ebd384e2ff85c10a3a16942d1928529a921060d48f5e8cab051421d85cf900e1d52256c3cb1d9d0f3612e9468875b16843048539042a32b41c5822d0efa1e0c3ca883b075a212c14684a9095a18cc2e78634875b0e2c396880710760fa421a8403075a11fc1e68ece8b9f173c3848655261e21026eec1a7246936ae35984b89b13069c917822c9af7169c1f84d698b660fca6b1c4a51aae1c8c3834d57894a198424f4d3784c61824092946d28d534c62aa83d300ba0eda695c5572639348e39c877a9a0f15541e9857e99bf106c1e4472fa4221cba652c8110eba050a64dc67109412b1e33693a8906f1454289840b07921ebe00b83f08f3300fc116478d86d64a3a145c03700623ac2142c297032a0d4a11cc23f05b61ea43c641b1836233da11bc245045106c623c8d150a7600fc65981b1297608dc6888617288e50b467c8d0705f6091c2ac806704520904908877e846f116409282368363345437e81e907ba12fca078d1108b2326a04fc5f701f6027c22b8239007e14ec0d88285051633dc66f8cfd023e08b43c28323028a06ac68a428b958e14ec01f8457051634dc652811f0efa1e144038323028a115c2378e3d0f3238fa145cac70a7600fc22b8cb306e608b43be8785100e0c8c14582fb106e047c0a294450f5d20de659837106ea20da563c53b007e34c4705822d0f0a0c8c6958d56851707840f48d22850b14ec01f845703c207a414582851c16387c11687850f060c8c4258ac71a4707045284ac7958e382c6988d2b1c1634c422b814706e60d846914ac79c160dc40f081e91ac607045634d639a6234ae0d58e149a470c5ca318636850b)) (q (ReplayFast.packedGroup 6 0xd6aae0c0490299073e110830a82ef073c0bb55bf87922b1aadec55b0b253a6e2ef8e9aab370804acd55b982d256e45635227a44e4a22addc571072e40fa151c2a32ae156e63118310aaf715c4abd478b8f160b92adbc32704fd56d61cb83d8ab67010404c509da13a0f4484b42a38cae204c15146e18882129233fc21f270d19ee33f86e10cf556c632b867ca9cf539c13293d8a38f3d1c8e383d5235556be0c78452ab5b1c3426a84f88ffb4d9c3fe93d4ab5708140ad92fe95ab038c0af8ad4ab53057499b55a78c5a2e2aa90c3212a412b561d5865b15a95676251959d094956969d490d6ab4709741228efcab4304846d146c990b61b22acfc46d0925567621f8ac6a0d309a4127825b20d1566e041957eab33525433c55978cb25012acac5d70845564e38984feab23007c00c80f6a5ff4bfc976558f82be120aac6cd45011554262b89508aa0f17b4a83867e8f1f1e3c3b54ad595aa1022ac5c4c907be46d2ac4c6e12a39561e18b958582b65572ac1c117251d5606106928eaaff0574ab8957da49205e2999c4d906ca545a3e1c7110ae217b43e19332aaf70c64a855579827211f2abbc39709ba3f3aab8c15d2ae155d684b825b1e850c060ad8300aae712fc25c8193257d4f0e38993c2aae30eac32b8484a78708149e1556f8e2e13faab6c71709f1252e1f0894aaad70e5c26e813f207955a61ae951aa11f0f541e9908eaacf0c4ca8d524d8ae25412044d24d011155962aa93ccaac748640b555618e0a1c0c37f8311069607d2aafc659063619f2a82c7172a0a13faaaec71b26a1556e09981f4aab3489c0bc5397a72e1292aabc559077555560cc819108a5554e90a846d20aa04848ed524f8062491c1e9805d249d55460b4830e8fd31fec3f4554f807e08a217bc2f70ef9553600c80948f871f0c42a51fd841213fc8fe81008ed715643b5554b85e60d5aaa4c1332a5d551e0fe8365251555161999178aa5754ac08c437983020de496b41cf839e06baaa1c3c901e20b02aa0c1910ca154fe0ad9336aa7b099c1269068aa771c5499b553981be2f4418d8a7aaa6f54dc79682511de954de134824f21913b6e132824d1db54cde1019336aa6b01ac249553383320d6a7b0cedb04a23bba3c4c55728e61e242be4f4d9e9a3d841e78f449e970eac7a5553180e2123c1e5552f86860bd2a96d03f28264162a95c211084154a60358310a4af1c4c10284fea41b056c9a847e5a41a08fa3c7c78f0fca495aa93c5e3084954963d98302a9fb003ca7e552388da2b1a7d4c37d1f521f22a90c2032a294cae105932aaa3f4bfc27f551d87561212a8dc20b2a29543ea87951983da0462a8bd30924d2478aa8ac71b268e478aa89c13108a94cae99584feaa23103490d550f8a2a144c38294fb02324a3c07485e4aa1b1a5c252550b8cb219f295ac06d25694b6696c84feaa131c4432c85ed0cfa541e432884eaa0b20cc42885ecaa071a7c2cc550181be0c8453d54ff96fe0c8452e54fd802e0252a7dc1db03ce046239ec03307aa016ca39873d011553e610681bca9ef103493854f580da0f22a79c20d0231350608f8db88fb7016c3e987db0faa48143a187311a8153c6168857c929b50044a654ef8bba0b1a0bdc20502f54a0e1029282a7830b449e052538a56494a6e7c5311b9d06c607d81b0952b117454a4d89806e36229d1c4c527454dce38c9372a70b081c9c254c98ab6532297cc13325f153b601d82289b5314cc6d44ddd806a3772543c2d9150d4f5607193d4a6cf061c9b354eb82ca0c3a461c66d1185491e01892469a57095c695428b807e0a2a9f5c36327d515ae107856a91030e14440487d843221f2437c21510dd478e38d91e2a81f11cca0751f789e247daa74c18d06b5539e9ec825904ce3bbaa72d21902a9538e0218152a98714cc01f94c2a9c3156c2ae87069a8f091c6a343018cb20c02a6fc367052221da056c0ad01520b12a6ec4fb18421022a68c18f0979533e29085190b25533603883c6889307940ee81be82c700640b18448a993168c29e852ea8ef09d404d546b8ac20f22a32c06f03e9515e9ec93df84ca09ac9ef541388ca11ac82a53f384de026a9d4c3d507a243729c1d30324fe150ca0541b1836234029bcccb30492091465c52f983d607a4962c61d05e94a3e27a80eb03e94a261018176918711bc9d448c19182230c29749bb83fa081c10189baa4f70d7c568522f8b92036c3e687cb0ea2200c4289383020d3a6e2ed852e9d1b036c2e48408952f0c6418b8a969ca71c4c9ce4db98c160b8a6d4c3cf25f1369630c86489b4700ec91782289b3f4e74431c81310c5365e2f384209b27504c5e54d599b5e50546cf83f71c7a3692676c26f0131338e10a886f251221f266dc54d19b532d63f28784953300bca3b449d893a356454c854f28ca368a54cc49d1ab2367c1568e3d19da0fe46d2449da6f2364c6d4849d1b7218249f98cb50062098c29a84ef09e6115c11487831096394a24ed3f3196a098c2b38a9919c64f241118479093a0a045914a99a7924fcc65a82632992515c54c8d969b27364c7468db89b2713cc278839324f6364c74d946b08ae11ac22792c5251e367aa35d3f3196a098ca3587831096182c29a84ef09e6394a74dce9b19c50e9e2a583a6a993048408f94c91b52188c6c954cb84c614d4a2b80072911) (q (ReplayFast.packedGroup 6 0x13fa926c2ad050108e65db8238a3fb16fc2974b9d85b22e7211cc23915b9478e2cb95c093970b3c4e550f3826e114a861cf2f07a245ea7edc0df06422702674c0672aad1e3e15a878e942b010404a49ef93de285264ac715265527365088365139930de2fc95f091570b3c4554b9d859a2e724f7c2cf13dd2b7656e89ec97830efc0394bb785b233a256ec2cf141928de3898083275607548fe49fd93fa0b3c51c4a2f85b22b724fdc9fb144127d65db8a2f13e928ce51b8a32976f0b345db4a3785b228da5dbc2d9176d28ce61b8a32945f0b3c5174a37859a2eea4fdc2cf13e1271e4e389fb059a2f024e3c9fb146d26fe4e382d9059e26fa4e3c9c7059a299a61bc2cf13ed308e009802101a52e86006945095bb0b345d54abb879e52e251ec319117508e62fd823892bb0c5c4ae49b587ee1b861fe8fda8473580c2d186e1136a084411c80cf08365714afa9507264a1704142c36d038508e64da82110dc208e456e83130836037c142835d2b922e82142c6e1011e02444da823915ba0c4c1378a3d08365724ae2950704222aec06f85a30bca01d437f82b12c224f9cb0e828502b22f74a9d4add8df61bfc20d8adc947b1b844da82390836572406f8211147a0d745d0c10f17422ef638287030dfe0c440fa8c372a5d2e8603a95f6947b168c37089b50472106c10895072b8a2aec2f295c904de037c048808f00ea170c37f82b12c224f9cb0e828502b228f4a9d4addab92576415582a12c020c2c0f2816106b20bd255dc0910192042c8fc9582847326d420d8abb0dc254e42d185e50aa2541c047946b01f2090c37d832d2bb20aac15095ef17ba430c8799169056a019c11c4abb81be4a8c2e19508947b1c4451e82cf02f21d8c42885ed0ae22aec1af8ba0936b1b84af88075249a2b74b028bbd184612b44da871525c60834048808f0e0a1c0c37f9601061a5764075928f269630dc0c5925305e926d610680750e0a1bfc64a89b5264a1c6cb0f962098472ef4370924d15ba581403a8c230e2a478c971d61f2bbd478e13780cf0b46024404787050dfe4b8c18882b104420db48f195f50b81478e106928f0b8214649924c2384de033c048808f00ea325438d961f25c60ac41ae95e8977b1b849268add2c0a57c419684ad04f20aac5de87152bbe033c10680750e0a587c61195c5264a070a611c20d251e25149924bbd80ea2ef256ec0df0dc24934af887152c0a308caef91e315ba564c03a87050e061bfc1b481132c3e580418695d9056203ac1a5811703e92b7625680750df609e415582a115ba57be1ac83552a8204ccaf751e3865a09bc38a91e32b272f74a8d55838e0a1c0c37f83112a1e07d28f1c091011e01d438286ff06d2044c158961f043e0c4409e834b2b065712611d24d01be57cca9095de95bb0814ac9936910722b748f18c22ac43580494795d8a5c7087c10687050dfe0c44971818d027a4a3cae2561f82b24d42926c5c301be577c105924d2845556e2a285c0986f1c14381812f2ab52ef65de9585186d57e614b80baa5c71c1438185ad2bf24b8aaa0c1952a81587619691f90621582638c837cac0309bc18755f9816a16b2afbc1592a755766afb8278aa1f08840998650aa0f148c29485e494931c541be46e18b461bec2e186ff2c3e53eca8c85fb2be21b84108841b2a1e04642f295f90b8203942b095d9055657acaf3960906260cb40e18627265a12fc4618a492846037c2b887112a0d1b86b0f85fb2be25464a7d86fb0dfe128cb0e821d04620aac15086e106b25724b00849324b25822b0fc2ad2c3b17ecaf8827aac370b3c5df5611827a58442d656198c320bca7d4c7151f51585e07380728897112c3125605ac0a037ab0ac7050e0648722d6c5ad0535584e10680cf0231584600f82f4ac1f15841e2551983ba5462b06c0e72c17059403955f58a2657d2af0d51b2bc158267a4827eac0f11f42504a4997ee30245f68c1115a60eac1ef84cf238928f60fe820314920b3c51e56058642580e53d82cf14c5580637f946b003209fc17a8f488dc31bfc07584110232077424986e107263a6a614c15d02b630a2affd4eb24a557f606f8321117149ee93d8bdaabf70c8453755f9abee09eaaf0d5e118bd318e38a871918c52aee57582cf157557c629e95bc95ff57c457f5509859e5422afbc7050df61c0c37a94e12b7a57d628a85e499331c3c64c55f3983e0d9456955f1859e2afaaf7c52b05e557b655b8365172d2f76569835f17b9571629095c4abd71bec37a86dcabd3546c64a55e78b560fc2af2d1c123c20f3c8e651cb8ae23d748e583d1237d578e0758420977b32541678bbcabc30b3c5d455df982e0b3c5c840ab815602a40fa55dd80de0f22aedc617097157662ad827eab2f565c3e255d78e12135427d55d589aa545aa84cb852a122e22a4ac65702ba525433e55d386365422691cd230ed55746550813f16451b86370849282eb020c0ba448182ba55721ecc6db0c9d05d61d5815d27361ffc3b087eb102e05d41ec8461090130861d58c2109fd573e2d185e4984330849cd55cd80360f220abc1572a15572e10e8276a3c71f3c1af91e2888b111431255c98a3e14942f24177827e080c1b284df25161f243e687610ede05daaccc15b0cb25662924d24927c5571e37d86ff05d2570eae18310ab8b149c2f255c383ca) (ReplayFast.packedGroup 6 0x13a4275860908695ae60578028ad6f0ab46c5544d89da13aca2656b58fae5ac2b59c04501315ac627484eb024210dab57c12d00515ab602e83b4ad570cdc15a92aa846f14ec11b5467805a022a98ec55700b61f4ca339205263909b6ab7826d09094d9607193649ec308647b056a98c7218fc74d539586e6198c38350fd8b6e4e526b4c0b91ad1162e2c585850a5d427633086a0a11f48fc90a81be9dff43f488183d31dfd3b9e773908f21394ff64ea8083149d3bbe537808114053b9e7778ee5079e3b9a9acc087010a27023e0d36726b24ff219dc17f06761f049fe56a797e25a9c5f2541d8a725072b53c62d01bd3f7690d8fdd07e15a9630f861b0e0d424e22d9092ad47117c85356a19af6486c7eec0ed05893f4e7ee8fe707ee3f4ab4fc6150c261c1ab4ec6490936193ab4dc54d0c9d5a6693586bd0b660d62b4bc14902964bba3c9c0e30f255a562e8823525652a5e2b88a970dd619f2b49c53d0b254fe632f865d0a5d1d4e38c87d10ea64fe2b48c38103aa1f243b092a4a3fb16e48fe568f92925a361508278a7db081c9f68106ad170b64ac952a584024a92b44c6eb0be95a1e1909264ac9f08340df49e7acf62c5416689e6a657037c3168bf094574cac515563bac9e58ec130825520b55a162e4837aacd359a45a35683878a583cb40c5630e0d59fea708592acfb09dc2cc49fb945e27ea861d0c323052b765db8adcacf70b6416789d2a8030b1c2f1960ea3bf116423291dea5cb0b644a24bf9a8022fe2967d2cf25ca54b2b3cc571165543261228259219159de103934c86ff081c1bf51d9a3b2478425491de952f1c4454b53658ba24f4c9b282bcaceb4fb408256738ae219f2967d2cf2385573629195cc8f8717243e15671840e0404954837cacdf147caee563dac7a44cc8a7846b203159b62339130ac9f447cb27906cacd744cc1ea8f14acd32d9c2b88b64accf379ca5fd4bf1c015996899914708c24062b31c5af07d94d1e1059346a6cb200c3d2437b8e324d941bd41478a76118409094308283051c0018140acc3157c2ca565f842a092402d9459a8b20892768c71703fe3b4254fca9f059e2ac2b2ec46708c23f7aa57c55b295d596e0d481ad201d57be2a385c0950b0c7418a8a8497772eecaf75659a29a44ec1e79132acaf15d42f85145a26a3eac1fc9144acab0b3c58b430186360c02adcc66d2b714e6e2e8939a82c719940b155518cda5542a7bc5ab29ed4cc61b59330880f13b42034e138a7a384ab29d11f222a0f3c88b553580da54d2b1dd0bf048e41da616d63b063e0c546165651882251aaaf9c5f92be5593e12590b295230c7418f8a90ac8b178c1c896452bcd593600880190131592e2ad85410b2959264ce89a7085e2642b23c5ab07d9591601085dcac87004c00d8098abd301b4a3545ef840617ba5d5d5e905aa0b245d55641899e135c64152cfa3be118482c5087a10e3dea933d2e5238543368669267259d58fe7d5824b1f115896b129128ac7b58f480e8465202158f62348467226d2ece16482d517655896837824b21694aee0fe9634a0d303a408c505fac4a41a4131824921d917be2f7959297770b2416a8bba9ec3168495d887c96633d8482f4aa396620d7c551563b96a20c64599563996a20c84529563794ba0b3c5264b39960e0b3c59c5635ac52564a650c7190406328442b56339e12447c12b90b2ac630e5c2b883df236d4cd62b084110bc94bfe10292fe8bdf4cd42f7534dac524d32b17cead07aa3ecab16d11f222a0f547844eb39d660f3c75d51cf87aa0f448e74c8b8aee15d46454a4584062912b15c57105471c441515629a66a5562843d08707f24222b13d2f11af53d6e23284591eb5589677d8eed04963d72381c7050e0604c495f562387fa4532b10cf8504923e4ab0fcea904963aeaad1cf8504ae3dd2834d0ad04ae419a39ec2b50e793d8683495a31ec1587658782cf16c9584629b90b0ac0b428c12b90629de7097c7794efdac0a09841238efcac0b581479653dd84c64f72b02c24b1de9580e12593cc8e7b095c39e55f7abee3b34769845f1db157deafb846b08c23d6aafbcf4508c63cfa988c60b0c69417e9888f1720be3b7a988d5f72622416aafbc263049242faafacf1704c23b7a866d2cf08c611ac898505f84c6092c7794ef78c1218d2771d05f1e723b8c1258ef6a0bf4334846825720bd43361248263219957ce2ad95f18a7a1652af7cb79059e2c4a492d5ef05aa0b2449255ef921a0b3c478513d958e128a787d13d1e2e3c3c1e78f0ca27b44f41e983d5225957a658582cf169d2a0e18c8a82a1e7188c87955df8e8e0892aecd115222e0f44784559f894a567c251559986365662227c131089d2a5e2b885f492bb2a5c4ae83211509232e51e88caab8b414422f903cab271c641c04a3d864228f2ac1c07f02f1556638c85f2a4cf499c80b5329aada4ca42f85347a68e49927eac3d11fa949be38b926e8bdf1c642f755578416080c0fe8a46986704b4312495d952e30ca465c95d119554be1668b88a5b31c4c96c8e5297870b645e1550993962742a83c21f043a0ac29cec067048149b60ae955927392e76384926c93df2e744f75451859a2e4211cc5fb0471284e0ae8a12a757124c250532b85b24caa5e1c2cd17854cae1668bb2945728ac16789f2a5c7168c2e052538416))))) (q (q (q (ReplayFast.packedGroup 6 0x55ba0f1c60b03c510ce02e838b000a1cac21994349c33147c28b8592906f20dc2059203001a003ca2f83c89c1b0ad40914dff88160f226f3c4031a61375e8d4846b2329040e95481029b8b195cb394daf83f603149e04d83862e0b3cb1a437989a20de26b6c5150a4a193a2b7c3170add34e6131924e9a4f0b5416c89ea9a3311ec00043ad8a7a0eb2680c2b528e5335614f809e9987149422944f389e64f5a657c457013a58f2651c5170b8130ee16c934c976f05a49dc4b9d8c1204846934655986e0b1a0e5c1211b12142432a410980865aba081c1030396042233ec7110f921f2c43288512d1219f25ccc15b0ee529f66598caf049e357a258c20705b2036c53e8e8c82e713ec0b984b08fbb144c28f864e85af1f749ea410785ae08d406c85cb25664dac0834b09848e09247844ad59de642ca55cd0f3158d2a6e199830e8b1b080c2c649c5925e037c4999571127120162d383f284330b2410c47a98b12163c29741b1836233923cbd56303e91e06291851b0b251d1e2999610845b00dc1168747018d1dd618e8a9a8e5f14a428d85c085bf149c28c85c0847f147428a859282ff1c540ae92272b61048e397823e800300041ae8de703c207a41ba812305420ab46e287751a0205fc706924b1a7208f60de81a7156d05fe680835d19660dc40f081e906e60dd419b96ab17321e5c17d92111c4605fc9c18d39037a069c55c417f996609bc1388cc328e63972091c0011bce0dc41ba81230eea16a4153829b1a0235b401b8cb3048a08943c2874b02fe08f40ce828d803e003c0a6423d9ada00dc1ba83710eea51bc72680a3018e03e407e94fd198508ee2ab857c82ff0dd41b8877528de39340518d39034e0b3406341239ada00041b8837502fe3714a3785a9054e393414d8d010712028c6808037003e379c6598245051a383411e822502461df4003920504750a361b8837305dd08f66808de706e20dd45c38cb3048a00dc11282df2cbe330c11e80f929f908f63c2874b06be031a0bfc35d06e20dd414182b1017a03ec70680ff866e2e1a000cde7196638e41528dc50eea0004661805b049e0abc1558d01297a1f946b640019bce38e400082a50eea371465982af055634046b689c5295600dc1228e4d100a21f403387970f2a3924908877d0abe08a4282853929aa08f473194750d2a0bec71140019bce38e415287751b8a32cc6518e5d04a2000415782ab1a0235b413c94ab006e527c18988050efa1e143c0806700c6017c3ca874b0f52392443e92ab1c9a0a3407f85bd15aa0b6c06385eb03fa05fc7414ad581f2531a07fcde7054a1dd407f840788160b86a7e8d7a851b0abc68082ab1ada00dca55837106ea16fc2dd836f033a2edc06340ff81f20b6c2f39208800338e41708de7196639741288e39054a1dd46e280ff1c9a21f43cb8795055648443be8d6d0002208a07fd4ab1bce32cc72e82510aae38e4651837106e60dd41ee94711b8a1dd45848b07055635b46c2803710461f943be87850efe019c031805f0f2a1d2c3988e49051a167c07f80f9018e102c0fe817f080e2c3207fc9e713a659ec2de80ff0af62c6418c87152b2e29224e2d4711ada00dca558cb31bce201403387bf1c9120166e28cb30eea091428547bf88164ad23dac53d2cc11dd665982b51b89139690c94e2884f080c10389c4875f0d3c97c43418ba22b5210cc315046a42ca0f9d65b1eca06ac7cf41e38aae0bec12a857f108648143d58241000e0b8a032c21901421caa030c0651cb601846c18e3d1cfa0ab41fc8d1880cb018480a8d8280c30184032923f1cb501960f185ff03c6179c0328cd52dd214ec73096e71a9e51a492341e380ca3354b7496eb0a7600fc27784f5084e03e46ff825b24a10196a16806180c237fc1228dae80c3078c66a84f109ea07cc72d8061279e39f2030c1e319aa07cc72d80610a72508474f40619a32078c66a81f31cb649e473888052792508474f96e5006e08a43c1884b0f0a0c8c3be88070f2a028c1c3821509de139427a96e300163624a1881450c6a5074033806500c2390c0fc819f0e6e1dd40ec882d0f7e1ed45ce93b3067238649f58f5525363a2c6eb843906820ebc61d41f39a320fe471e8e7c83c701d40f984ef03c613d408c8422addb0ad43f256eb80b636bab74c4f309ea0f541e88e612dae39c23abc5390eae3bdab71c121023e5b8ab73ce6104ba37fab72c60b0c125b8e70c8f551d155b8609084630c1210eab6fc54724111f96050850b8a16141c28287e50519142e11482f70efa142c3ca828c9a0f14d413192472796341a17bc2f704515b760c796db841e0702998d331031a4abc0e0804909f918ee321863b0a5d17861ba85e10e0d5b6610680cf03855b5e2af83c4ad97065cb6556b980825ae2b6ac6b70a5e0fac25f56d38c2a185ca6856d183321afc1ab56cf8abe5122b66d55118615b061c885452d815b2e0c98028a76f4edc1be536d8abe124a63bc19926d91aee27684e918ed1ade35b86bb0a5d5b2629c845b0d8e3bda64dc45719351f5e29b87d6ad8f169cb62c0b707e5319e27684e909ce31cc24a8c66a977003ca5d4c798aba19942974c7798ee18b463c56c3ad7a35bab60c5a70a5d5afe23693608b4313b427480a70b420fa2676c04519d95af6a4f8de89b73047c17d8db88faf117c1ce87d72d77) (ReplayFast.packedGroup 6 0x45dc8c4845f23193b4e0f281dd0381237646e82d30592224a46ec891059a23c2447cf93126a223c46e849e91c30e341c988e123722396231903c91c30e3c1c988e1079e4724230904291c3476c230905491bb23741c78393094a198424981e503ba47cc0e088e10d2623947314dcda3160f5479549a3871e0e442eb841691cb007400a80cf0129238600e838d071e0e4c47088e5239a57941e88591256e4a52470c38d232a23846e6869f22ee0ddc89948e5803a0e3c1c9845f23920f44a4b8f5691c30e4c1c691b9004e470423194e32079237673888b189a613244d1488f9f2624d447284d3071e009c00a814f111e107446e838d07220e4c1cb91b51aae127c24981e507be2fbc470488f916200741c68015111e02547694f93926a009c00e838d002a107c462888f11b60254458814f1da7020c7698f931e82118476a4f9388ba11647664ed3871a0e4c7698f5708ce3cfa462c41f003a005404a88c493030e341c983971f263e5c4c0897f099210bc8dc4f97872e0e341c883ab2b16265a7c9c38d071e0e4c8d791ad08ba40e27bac6931b352316738841f083239e41cb8f75114a23142de8e4c918b0e347a0808311893dd61cb838d072213247a091b507be227c04188be9cf3009c1c6801507220e4c4b4897109920f7c8e891b508c2054c8254e71831e2fba731c3971b99393626d84c9135537361c6838f237e3d046e5c3d3235d2f861c6838f232a466c1e88f368f2303d43c84b7f9f8a46541fc919e96f74e94a3681be9673099c1bb908c8f632f84a21402b805601b43d84b158e0e12cc3024a65854a07123d8cbdf28d60b1c074809a8edb102c6bd402b8056026a302d6a508a517ae1668b0a880b0b34589417b86ce4b42015c5eb00da026402293752b6600ac0bd8a4b0666554443f820b2a2a0d74a5994a7056201b41e4856328d6292c27b9279022e043c21086010e0e0d4424781f482f710742f5802b02f601d4b1b840526d2548459c83770c0a55740ac8a9a8c0b158c33694488bd701b404c80452c9a4dd4ad9802b00ea0ea42f5817b0c0a292c1e483330a3e554443f876d083e58dc2028b3902b6080c0bc875f0f621fec9d982b705721024590476d90fe2dec52d8b5b166e1c5410184ed01c6174432c815b02f24cdc3af835d0e6e20f4a53817d0d46552a302c41b083a2eea2f5cb0502f701b404c804502f629922f4c1952bf11016b2a8b7e868f130c26b84d315e105ee015855f25c100ae0bd87b500da5acc015419f89b207fc601402b868e0c4c0158a65034605ec089806d2ca249e403a869d013259349c88043033e0ac420287070b461b542e085130a2e4c1ca24841b26d62eea0cfc06d0132010c9c8819f080b027c1fc8000868f29941a3402b94ca00ac1a3c17b00ea58dc1a38a4b2aa22ce4ac3849917750d1e532817b2c6e01d420d8bbb068e55449c643478836068c03683cb0a2614742e0805f8e3a1a84320849e805701b40158e7114ca017c73881131f1e342c189869d033e3e5c15a8b0480c72edc194405f94ca017c031831302264dd41a3869d033d0d1e1b882a5294d067e9ba821f034605ec087811700da594493c80750e0e16c40cf829b06a24324b1b81f502b255745dd841b260e17020d1c5630cc251220cfc5b1068e0a6a031c17b022601b4b289279075202649c88043062658dc158835d00c6067c86883fd21c1067e338855705720ad46e5906b21fe3734803949f0a6a1a5c34e868b0f061dfc884870710961cc41fe846b0c6e1a8c2bd86330e161b34302931480c72c542f485eb040658243e68835100613fc2028b1308362c3202fca6502f603e403690e321463a0418980992722010c8db904d046e14ec3c2874b00be441c0318009054a46846c483971755018e06381a7054a468202fc0a1056a142c0638b1500c6017c0d181a7033e1db4b044a6594ca39c47314e499c9254f47264e7180da102c1e4851d26ea0fc2015c02b013129960898a651cf20fe47384e7980da4e4272ece711cc60fe4532ca65048a3972532cf9304ba3dd20bdc41d260e506420f811302f51fa61fe83f91cf105ee525849700da0264022937514964ad403a83a90b7a05ec3f48b0b16262c6458795b5276a56b23f4ca65169a2d6c5b1939b0fd256d2532c71b041629945d7c4d509a62da2532d24f09f62d145aa88310fd656d20bdcd7b1cc639c416493bf090e0fe41cb8baf14ca2ea4387831d2cba05ea9dfc2c917154ee6259847ca71b561c59c536bac6e0c4caae815b16724e541948bb705ea0d341a282b0a553242c16788eea4a32cac1678b048b47168c2d28706a49f038c2e894dca44f27541668b04a1931ad41c787690e0e158c8fe50838a265272506d08314193a2e2a286170c9d28367458a0ca1070b5416c89d494730b4c51c506397be579cb5050618a2a52127aac7fb273527464e882cd15813bce32d815d2afa4e3274fcbd1062e29ea746c6390c7e14ba745c2d316553a0e5ef921a81db0dd407680b703e939f61b2944293e70b2416989f29ce339c48308251212d39c612e824521ad398e731825d048a438a731d0a304a2418a72ec2511f0927e616a82c905a627e272dc0eb01ca0fc2726ce4920ba09448414e4984ba4322721c6172d8104760d0811d0289038629d80e09c7b03a41634e39812a011413c4e23a77e)) (q (ReplayFast.packedGroup 6 0x25142e48932886339c472643e7824625420d7c4e109ba2652091d0c911d221a409184cf035e0f9c21884251f8a533c26786e10572173431588a1123a12bc4c8462b803a005431545cd92f2246444e84af8e2236ba218c6e105720e3420d94cf12d2261c4be8571072e46fa1f3c1af11d2048c26782b908060f7ca67838d071e0e448da91c523aa0f3c73c896c835f048c4748869004600540ce841f01a6106426782b9071a0e4c1af83e7035e10c444f896912fe03141cb842f1f9910c626783df26ce20943b892e902721dba1f3c4cf030e25f43e088a0824723a415c8123099224d2091c123056f0ae449a41238dc21c5447481870d5a21a400e8015071e0e4c4658123104a21ac33c9367110612bc0ac87ef158e28f415b87c90ec20f9c20d8419012a533c33d8e6308c64a2445e43e78dc21c5415c838d071e39e445f85cd072e080c0bc8dcb2a150ade370871505720adc73c85cd2af63e4c4c342b78dc21c5400e8015056d048e37087150572007400a838f07261f3c250895b158e056451e8123056f3f1420d841923d20254a6783811cc6080c45e41238dc20e3c1c982b909422b1c51e847f0ece1f3c3db871509d20e0c1c683911cf20e5c42c91b5237246bc8bb888b117e17341f384310662080c0bc958317324ecc121838100ba0adc2ac812292b71d9c3e787b70dc21c5427482b907060e341c783910726128423f8ac7092628f437f84171cf20e5c42c91b5237246bc8bb888b117e17341f384310662080c9d9815b1732090c1c0855900ce560c15b8122919723a40c381ed119619e643486e10e2a23a41c78393104a21ac44187ef158e124c51e86530cf2189c1968f968fdf1fbc4b748cb89d2232a496c32104065a2a465c0d50dc20ae41c6838f072612845638a3d11960e5c1969176919722f44a9820317311fbe37082b9071a0e4c1cb8859237210bc4bf84192c92533c2b891be8edf0e341c88393236a4744230904a835f0d7c0fe86e10e2a061c1c78393158e232c1be87cd0ede1fbc0d79367027e22fa474c5bd134e0ae44c783350dc20e341c994cf12e224b41cb857111d246ec8df82a7055e116c22e9103209a470cadd833728a64562496c9a70572263c370838d0722533c4b883970ae246dc1fd91be91d3269c15c898f0dc20e34a678971072e15c47e848e1885e563a457cfcf1fbe117c7f346e18dc221a615c84a48dc31b8420f86e10832262c15c899312f621a47388859135121a615c899312f622bc011838d002a23a406980c52aed1b8615c89930a5614644bd94cf10d2191c4dc86e1135239c447484df004e0e3400a838f2bca053c47046e1857225ec4c986e110b2262a434d0c913521b844c590c9135225ec15c899310b30e341c884c907be0e5c8da46e1a99e25ec15c8993003a005420d84c90c57025473142b981be0ae42de838f07261b84563862b1282232c1c78393158e1c4c1c692531062219433d862708fa04e442c88bb119255ec45e485984160e3c1c98ac70e26547c0ac815b0926256c3298c948cf719e433d865912b520fe102951e8dc3128c315c2b90b7a149c290862b057214642958495118225bc8648997133a533c2b8883f003a0e3400a8391012a106c089897f07be475437091b6907f0ae424a896f299e43244cb838d072220fc20d897f07be25547a983d1236d20fe1c888a3133e020c7a94765871e0e449b5476390b23bda315c8b92bfa057423f862b128224bc3b192a5112e107c20d89452c5624ca3b1c92f0ebe1d8c3b2881310a221a44e28fc50832106c4898945112e1c441688a968c5705741c683930e26081496c951f0c4e55e2314c20d019e41a215cc951057222e22a9c5cb0ba2251420e89328573037c384888708ae14ac013838f07260c841018dc51282139c99993b511aa20c441c88351ce21d8440b87b310ca1f3c49e928b24ca1a94262835d06c224b40c6855312722b1c1798929110a19649d98913057220fa2a9c4e70e120e0c32b815d1ca64bcc9f195b1107e4e8431586290aa5371606f83210e1214ac28c8649092a24bc49c939d0ebe1d944098869138a371420c8944a73b0e341c9847d092a04e49ce8938a76b4c242629333127a39c446a539d82ba4a229c8c2052bad30862e88c20a71b3f1420e8924a3971d3408051c789d613a44cb5007917e05744bf499f8a561464293838d0a420e3c1c988c1133e228c4ce8997010615c480391ca92ab0e341c78391238d17361c7839312aa2b1c4bf4553805e154c09092350eaa0014403883b0872173469893f492b7256c2b88952923f0e3c1c98915158e247a364c6c9105d30ee2e48c3a9da3159c76849b38e361c3c4d942e58c220b929b5c0eb082d4c6e1d5939aa62b0fe48d141078102041a0f5c1eb0e0d4b8629d954ea403198c18542e5824a0cdc172920125354b460c68352887b13ac274843c9a8f19c46a34e7d842a00dc051931a8f6339f43d852b78a561464b4e47e5806e1f9293cc905075624028d2c291129146863ca929a9d8f1c6444f888d0b92080c763519f8ab24e72884ce492c75441e1b5818d2db143fe37f82c2a1c3568c1319620a1930e441c98daa8d4f1a9c0cf508d8b9249ba835c2a505893d7e7f38f5f01fa453a826c38d072646948d38459232d401e2548f589f8b178c1c7839101ea105a7cbc38d0726) (q (ReplayFast.packedGroup 6 0xb4c451888d113e149c44e474da58e002c1c6838f2bb23c2444e88ff010222f20d0c2b90342048c01141a1802a007404c838f083a0e4c563815903da546420f81a1054e4d020d0c1a11166241448088ff11e22424101871b1841068600a801d0132002cb0995570e9a22f44b4896f12ea246446d871b2a36547c07181a125051d36005838d071e576416f82c9010e55744914527810e149a39dcbef114917d60418f2485730ae44a2455380165572293c3ab1e490ae600e801505720254011866327120aec1c78393158e14ac28c85270a4210742de864f093626cc2a988c1116a231c45f88cd117a082c26a83ab249d154e4d9838f07262b1c10182b68573008c331938905761644121838f00160a0415c85530bea224c39d891901061b8239dc00b071a0e3c8b891791e460f4c48c45f5804616441c7800b071a17d48b891791e4644541e982cd113917d6011859105020e3c00585f5059a227431686e19e4a0f3c796462d80160e3c315c3d107aa46022fac00b072244641fc82ad1f39154e00580230ce20e341c788b5111a0b34784911f222e47d488a42b980460e3c1c98ac70a5614642938521083a16f4b4d849b13660ae446088bd116a231c45f820b18410ae61c78393158e16f410180230a565a6c24d82b88997002c1c6838f072645f48ba83d11e5112be24b909d0b7a5a6a218c5671e1d0b5e2e582d72ab110be04c8f0e85bf22cc16488b48017002c45c41d1913a081c38d84ff03a220cc4b4874f1f8a1f4448c42bb8e46164435042b993660ade4978945128224e4489841d184224ca0e8c0db264d060e5848ad482eb0b3444b41558106225a02fc3d52209002e011815500160c4c295802705ea4802005c3171252080c1c9839118ee0c4c0058897127a017c7e2841d0eca106c48989450b86250416784c30e75017e8d28933071e0e4c56389390406244c02f89410e363084497405f92660e3c1c98ac7112e017c011872509de149c29086b5272a107c2f2405f92720e4c1c88c77004624f424d893507be393421782de8017017c18e831303a2002c20180f90046198c1c78393158e007400a893911ea4e244a292e5095e1c640ba88550bea159c04a95b7004505d64019339125d002e0e8805f063a0c4c1c78393158e080c0118913127223d42e8800b0e36250424d892f02ea24d2005c02307260e4463b838f158e471c166893902ba0adc49e8663057606040c1818511aa002c78387a50f3e20d440187c527ca0dfc4a0835d041e126c9988430801703e419a8023004e00741c6801507260a0c507800b10664f9415c89408017174444383830e9e200421889411f4a4a6c3e8879b00ee01ec005443180461c9495b86a10b2224bc99c894485771744166839301f2080c0118027003a0e3400a87370eee20b43e287a327ca0dfc15d894106ba0a0c95882b989364adc49a8153012a24bc04195f6856f079409141d180be0c4c0e88393072231dc1c78ac7238e080c48989391266057415c817d0e6e1d3415b42b980460ae40f6812285730b341c783911346105c4a285c30df61c6415c87a50f9a0aec1bf828306ba0d6215cc751056f1f44041892e83a33f14499405f80be055618b892880bf0c5c101805f0626469202fc393072231dc1898023071e24a4563866303a205544898897127a154c0718933083a441c20d894511aa250402f82cf09863b420e8c0d9122505564a88155122603544d182b682ab055444b802307260e4463b838f03a20adc48d89231242247c24d8919123a0eac265842f23910ade071893283a3106c4a04155912e25140e88393072231dc0aa8921098a4c24416881f26b61314984883310a24e8c1ef8377123655642e1876482ab0e4c1c88c770b960b3c49e84c50e75048e331830e80470adc15c81550862008c15b82b90a561464091415580460adc15c852b0a321e34091c1550c9a048a16fc391072647420aac38d07220e4c8da845f23a1048e1c891d680470b7c15b81230dc20ae42958519004600541c8839310d21e340aa8c77219239c432389670c5a1d9c20f80d282ab21a43c682df08320adc37082b90a5614640aa86470c5618b43b38023002a107c46280d28ecf0e343b8462b93560f7c4c6415582460b7c434841902aa258c1ef896082ab0b7c20f878d056e0ae40138023071a005446280d30c561d9c36d81550ee2117c472476785be1ad439387670db91e3616f82b7057213747c94431916243242184771a3820fe47f342df85be2512218c1af09b610c4476476fa30a3eea315c38d07220e4c8e891b907f23f7a16fc2b702460ae429585190c561dc416f90c912c61324326876e8ee30e4c1c88c770c560adc28c85270ece170435a83690dba1c84458876f871a0e4c8a7914708be44ca3b3c2b90a56146432646ad8e421b7233dc6f90db918ae43482df024643243158963056e048c370838d07220b3c48b8fc5299e257cb1889608c5718ac50782a70f1918ae16782d90c5619ec4498fc5084919ee864841b056e1b8415c838d072239e4a6783970ae219e68df8fd107f646da315c2a70046005406982b705724e1c1678027071a00544688919029e55ac45a412382460ada1f3d32f25ea21e2091c3e709b61b84316852b0a320ae40918647071a0e448eb91c107f23f4c157836123d917361009598895f) (ReplayFast.packedGroup 6 0xc9c90045798b2a58922a9c0210a520fc426184d709aa2694473829d136d14ae110821f29d1149e870961f1d4d14862e492ba8a33126c19944cb840e30ea257c21d0a36148c2ca84338d3e09da218c911085f19fc5ef821f24b61092204c0210a52004c20c943b07e221021bcc21d043e0ac405e837887c7088410f836925b50f86110821f06ce4b421dcc0cf2a0d072e0cc81ca872723bc48588f9119e0d7c9b94391841e06fa1c7c6d10dbe1b3a1c6c3ab0ff6204c20486eb2a390e0e2f195e685bf56c443193f485b71a0c3478706857b01742ac824f29810ade2fd86012d3d08966308ae909a2316a10cc53b0a6641da104c65f0ac907ce12b906483a307cc95e41cb8442087c35f835a835f308ca8341a193f2279a03ccc0506ca2b2a013c1a70395008e5b18aa926662da200ec53d0b81005600a8f3107a6465a00ac3d1079e3ce2005c8b903422504497800b0046009c00a84990936106c03c801d1ce2054c4c040798046126c49a401d804e008c24d8015029e2354497838d2ad5002e03c800b05b2225a005c92f035e3f1403c87190342002c00e88a9130a081c917968a803b06bc7e28079001600741c68015071e02540e884311d8d0746011849900f21c6400582072d161f249178761200e4a9445f41af80f21c64005892f112e244c06c88b901064fb20d0c219035e3f140d041af80f20b3c48941a180f213dc6cb41758a6e0e720aac2092781035638b883e80fb0f4c8b84079928a007400a80d500f2008c2c8815504f624bc1c6838f1e1e01f434585bd055a06840ba891283430e3c45c82030726107ca8c89b309260ada0c3c20d03850556497838d00f20e3c01185911e1e01f434b824305663f142ec81871dce055407c934105b60a9c3d3828b0efe08920aac92f1172008c211849b02aa1dc20c3c2a1058501f603c80230b2224bc29581a1004e0bcc0c38fc50bb216f40e8828105420aac1569321268201f40f381df0846070c24d888f0f6206bc5f041d1803a005406ac09501aa107c4a04187804601e42c8892f0e460684295801d002a09fc13c8095083a107c06a8959130a248c1a084af1335035645c80750342002c38d920d1251025e7de83cf1f6901f69b781e7110901e600e80150132068403c838300fa025c06a8521115a24949c380e9271a14642ca8b31053e54aa06ac1d11132002c3b288dd113e496c91184ed052203540f3889b111a056c10181790ebe1cdc0c3873a83a3002c97582c9122a107c491871b241a0b7a04bc39100fa0e0c03c801d0342008c1c68015071e0af41dc809703a10ee620e92eb083e0ee410c895887730f8411a83b887c3086449143b98432248c0058023071e0e4c4c287930f421d843d983031336198424988c702b2080c0bc42bd8016008c4a9889d083a4bac4b4891901c6174411a82bd0f421e7c3d987c5060621844b7849912e90e4628c85210b2a25e400e838d002a0e3c217407d81f20e0c03c801d0342008c1c68015071e025c03e895305a607460e8869f1e1d07460058f0880fb005400e80f9012e0e0c03c81a1001601f41698f0905a6008c34b8015003a03e404b800b0046009c1c6839303a2081c4ba8499093622f44b7896d185205e432d95f70ebe053c4098e7111c225c203ec015003a03e404b8383072201f40114391802a007407c80970706002c1c6838f05a657621c1c0790342243447b8383112223fc00580231166056c10085531212126420c890524f23bca1c1c41f1166056c005955d1211086600582b880fb146400a869f04662cc203cc1a100160e341c785f500f2149c03e821922e217fc3164219a5d608643cd807509960e3c20e800b00460e341e883d324f245e424c86930f1a430a10cc00b071a0e3c86383d1218901f697588ff12a6086448c40798bea0684011838f0d2e1a7c3a6897911fe22f44a992eb00fa01e448c82350706437413490b8870725e49758919083a25a40d08953046a22241c683830772435c2988390877306844a98235004619c41c98537072243a4304845f10b90e4611a800b004619c42aa857904d2210c3c980050f4254941dc4383804619c41c1838d07220e4c87290eb21de43641f083e30aaa14cc2bc8843086620ea3a6c0230d3e1a5c0d0800b071a0e3c1c9874d083a4bac20f87670f3622cc480890911ee23c41a08905092e240c1cb84d30eee56ac1e992668f37021c45a823511751e360058023116649e448488f7092e240c26984632b551dde03a80230d3e0e3c1c68767042e1a5c3388383072625548d691b12366182412b85570a6224044a5857a8ecf56949d483d3219d1d3646480871219068601181a1064e1d9c34f88f50a3200541198075166117d63a688b30bea22f23b3c02303420c9c00a801d01321d9c01181a1071e0e4c563800b0d2e1dc424d8975117a12044b74771804e0e3400a839302a657dc49a4767804606841938519002a08cc1c6801d01320e3c34f8ee71e1e0e4c563894511ea24e43b2825d1e9624ca3b2cfc5083a23723a6c74d113a020447f474d810e020c44842b98e364d1a0d0c2b90342149e48688c90016007428c838d0a4200541c789790132165404386e11e45068615c80230342149c09145f5810a2232293c1ed13460e3c1c98ac7258e002c1c7874d0a4e22cc44888ff24f217d2293c00b071e)))) (q (q (ReplayFast.packedGroup 6 0x184b5248ff80c25a7a47cc0612d0523de030939491eb0184a7248f180c25382477c0611c2523b60308d628c3b018430e48eb80c24d2a098c06102611aae03086aa8ed301843b448e980c24a02473c0612509204e030881291cb018491548e180c248e246fc06124c52376030922091b7018490e48d780c24862383c0610e0d07d603081f491ab0c4c9ef94e72be923467a88f3d07fa3ad2466c0612d4a544a465c06103664872464c06111660f2230dc61b0621231e11a9364918b147c28b8594918330ac11a8ba8917f1dfc39894b8917b00c41248d3c908b182c17d8d41108a373a453c389042e029c70648a5963e0b4c50147db864e128a1f6c2510fb501861f680608fb70f543ed8880912b09bc72b483d801a2cb23e8c03104be1d5a2bac04302990fd691683f48a5300dca0e44f58a724c42278c5710aea2aca277c03b2c05127634f833287db0fb427784f508410fb63e884f509e214a41f684ef093a3bc4728449d8fa213d4278852907da37d42ff8e611a9e179c27783fd0a66343c21180f9022633341ea803304d215f442387410116016c02e849c8fa317fc1fb83fb1cc213bc27a94151a0a108c3e882ad1ae11f466f58113198e03e43e882a71b911f4601888231a721df43e8849c85970b2c60d45298a3a14a429288788fa3481468047c78cbe197443c47c588a6185c35786dc8f4f0dc427787210d6a226a3c5c3a1073e003492045838402160a32dc65b172a1e9c24286110f161daa3d3c65b2b1d1e7e16682d316251b8e71c809a8a87150c452455382e22e72255c12108c210e21bfc4d5099a303a165cad109a2303a0d7c895035e253c2de894300360db425588d2835f154c0d788950596106400d835d06fe24fa165c2cb128514ae387938489571c6400d835d086203149c242d1a48e1df43bf92050e6234ac17c82d088132edc19642ff89320f2a0ecc2cf269106be218889503b206ba168d4370afd0b2e21881d985a2172c00d835d2ced06be00d835d086210240ec81af112a0b2c4b288e303960f8c0fd89a113621a9416682ff0dc50b2e165801b06ba10c4166934e8597006c1ae843111ae1e9c0e588eb05fe0b3496f41af866a076400d836f0b7a06ba0ecc553035e102400d835d03b24d2445341d98036076445e836d136107660ec82cb00360d741bfc4d525bd0b2e00d835d086208844c189570e1e2edc1bf89990f9a200c9cd83ab12e5076600d835d086222f44c1870f09da17441bf87cd0f8a1f1c3a888030f3e216c3e893d3059601d448388bf12ca14ac0e586a3134220f496b84ab03b122fe10e94050cb226bc2c8827a917b4d5c00d455388620b3444a41af881226b400d835d035e154c96f4409884a2254218801b059a0abc20448bb80360db439748b98a8a0f6245ac53f0c9d22ce03894649163066435f93f108a20d5a456c199277522ae35581be915322240df418181e600a20b9c18103fe05ca452c27124fd228e29c82611b9e506c113443b824210ea450c5230abe01cc014434986920dba262c6a5098a20f441693bc913f1bfc37a86a0913b0854a2c458381b60574041838d239516061b681c48a0b160c282858091371584b4047f18ab2019c15a83bb0fe21daa005c00b1d19042600581088f53002c3d4463b801618ea44cc00b2d71225e00591fc9127002cb6a46b780161ada448c00b18f1223e00596ca911b002c5fc488b80165a5a444c00b26a5221e00593f8910b002c9cf488380165aa22c5c00b0b1521e600590fc827b002c09e486980165502431c00b26492186005950e90bb002c74d485980165322428c00b129920fe00593ee9077002ca7745dd80161772355c00b0d55209600593928ba7002c2e9481f801648ca409c00b250d20060059242838f002c0e347fb801649ca3f7c00b23f11f0600591fa8ca3002c3284029801600a2297c00b0a5d0e3e1b2954717a60e3a3dbc00b245616c431d47a780360f8c1b688d68f4b00ec3d1c60b28391e866598d5903e907ae0f481ea87cf1c3c1f34155840e0552367c6cf25511e6e1228b088f27094c98e4237807e08da165c2cb2d291e3629f94ae8eef143477e477180ea515a36fc52d0dbd15e622085788ecf4de453e4765806e21b23a3c53b0e8d1d3623a9440884f082c213473b840e5a2a39bc00b056610c497746df8cce57fa2fac7152af515e628f95be8a370c84a9d450d84be4f721dcc4dd2c810e4e0c1905b20da094c76f43798e1a4eba0d7c431059a22ac218401b80360ee40d7401b8a1a006a0aac2cd0701006e28d852302aa23cc2ca801a82ab10c4159889512862b7410385cb2c52564c0aa89270bea037c49688b682ab0c5c45b40938e2e055200dc01b043a004c0498b30835f234c0d783790a1a541c28d8523022612bc2c943798af214341bc8221043e4b6c21882b307260874a83867f822609ea2bcc3790442087c96d867f0af11b4628d85230b2915e628686cf0486087428d85230af11b3e16484308cff0d7c4954661859e4d3a316c5cb059e4d32286c5bd06f113665db84a285ff143426c82fe8a1b237c26288e285ff13444d041d98f8a1e7c3e680d9040e4acc17f81d887c300c4b2f4379929e541c1bc80cf07c202f4218892b112a0364166850c86f31c3ca8380bd0c5a234c0fe83791276072c9f0892a8c5b0d9446945f58442) (q (ReplayFast.packedGroup 6 0x6c43181c29fa3006c14b835705da19427e6c90112a13f1604886510f8204c42494f338df2223c35b89650ac90de626a837899cb0c4cab447458e8a1dfc9708f3319c92cee05a829a857b449c8cd8f3721960af487d4b0996762c2497389129f6b2b241b28bf09f4b469c8458d0723353e8e09886049a2b00043f4809e89f71c3427d46c98fd2345227dc6c909f53e5e332844103de124a7cacdcd22ed3e4e1e7918a9e970c8406f4f39822e043c0fa44f389e61c1a353c3630d4d3cce6ad803928fd3bd62be8ee1a7964b823cdc18320da3b84127905c8307060c3cd825b04b23bd2783cde3048a3592782d25922793c0625184a508e22b1a77fc345120930be0c78c2e870350f46bd914483fb07f41c04c2f83d207ac0c68c2e8ebf05740bc838d0ebd3bf6a6693e707893bce131824921c52a3618e831f15193bc61fc91249dd3006c0e181c50086222276fc88f097525160f489449daf422c79b8263234d3b460f280bb0fdd2ab626184d715593a6e26a8e9a836306c404f4ecf82d253341044ecd86e61fbc01481f502660c42763c88f2d893ad600f8d7a9d1b51ec4334b6d9d1a453259bca5b062e2cda4bcc8e912f12d6e59b8b1316da0d045ad4eb389ae134c5544eb196e6133c55748d591aa4f6274dc4e1155d3a3678a83d3227539e601e8f629ce30c7c06f46698cd21592733c15d0a35398e6bd88409cc358fc7bb4e5386e207d2044c03101113946a1086a09c9b11d4325495f84ae257a71cd6051dd1154e0178552918f0ae45a643df87be231a709c54b240538365928b1b160a0d045904df5a6922df24b2c06112ca07d26f5c97d213a23e26e4c333133d37161ef93649b2f44a478583d5224535c68948f0b04ae42d2616cc2d16a657545a64d63a0de44a41318f0a98bb453488e8677229d31260008cb907aa3802540cfab1f420f3c7d14319a9622a3418c8a80844b2bf41124c399592135c5f54bad843a013c7488149107f20fca7947fd98722eb462e87fd189135664e480831549353e96692229a7b11a47a04c098cce0c4253ec8ff14f92fde5c98bd117ee0d046044d0f815e105a0a3c171028d2ace1b8870711bf237c5594d058d720d6a66dc4a3199b55449514cc79d2a0fdc73f4c959cda0fdc7334c79907a49d263bc13108a91af643486bd03ea04bc499496190d21f040fa46bd86e221a40fa835b0df21af435c852f12c2159261dc6bf2a6530be2d186c08c9f151415b864e985706440fa812f06b530a647f931e9367005c4d94c2389761b02610c901257d303e0f081f102312fe608a810d03e92fbe3338706972b2e5475983d51fa92f8639084a297a714043834b9d8e3a23da0ffc5d9056610c41ba8723110e1c1a0fdc1ff03f627925cacfcb1fa20f4c7584b2d965a42542349098965b119c23590ae962b119c4894b09922611ac59d4ad58b4a2ace35c852e930300344c044f389e619a42974a9787aa0f4c8d691b308b646ba51ad51b146912462508503092207d253ec90108f928f657e9516888b1adc2224a0f9ee23a941ea8f6a93f311bc66d49f7920227c609892be93cf226c1e44939927240fc76b83d1208924e649c83d5079e3b3a49ccecd07a640e2333c66b0cce14ba2d7c5af0e0d1e5e24b879690c3218449c49c583ea13cc0b549b98d0a1a4438349b78b5214ba4d9c01f02d526c62488706935f1b5436c8706935b0cb44d5c68b0d3a1c1a4d4c6210d8125c67e389711f81269e91e84a2934b3c848b383d122d1268e7568fb307a23ed24d0c0b101ed267eaa884a2933b0f1ca7a848f24aa07d24cdc651107e02ea4ccc00119820f5472249979982370c39e8e44932b006c434835880bf3bfc4ca805f1e0126561e783d11e0925d644386a0802b00544ba9190932758bc7de41e38cee14c40f149918dba1be44c7c5650ff51aee35d8c66931b53eca7c498b816e35ea4c3cfc71f163abc7ca873d1f81261633186a0930743e487a83f721ed260600c888c92ff079c0ef81c092fb1be437886a092f71bec3c686dc92f305ac0fa4975a33a0f547994505a79614124b8c3d51d5d25be12e825b1e7125b62c98969910e204a4b3c6d711fd259624783c692c700444994961891e292a4afc05b0aae4ae24add5c910b125662d288dc92af04ac0144955841a05ea4a9d07320ea0fec7bb44bd911e12f24a8c6b70971218605a8860929f0c5c617494d82460c3c2ae859292970b244fb49458dfa12fa4a0d18903523ee249ec53929d924ee1668a1c927304bc0fa493593e20b244ed49338c3a0bca25bc4b703d524be35b84be86a30d4414d492b9ef242040d48fea832b06540c88028832f007c0cb9237098124a692b92692d0d249696b9355262d248e2ff87b492430f5448fc26301c112ae30484aa923b00d40d49234923714c48ff4919a7ce058422a4917836607d248ac04311b523061ba8373118232ca489c913122a414c232903a922b116422d90409227571482b4911816a07d2486c3f107de16bc25e48b39f563e841ea83cf1d5657a47d1406180c222ca44dc061113522ae03088aa856f018415b47b780c21eda16dc06105b503b603080ec8b4701842d1490b80c22c52302c0610c091e5e030879690430184410490980c2487a2f0c0610bc1139603084e4889f0184227490580c24b12481c0612cfd02ae03080aa9203) (ReplayFast.packedGroup 6 0x7940f789c510a6266a35ec4a325460244047848d29ea2afc37e8f330d7a4a4a55fc1eb0e0e26540e187b11c412abe010802504f128f699b851b1931258e25282bb8b7a0aea416c11324991b2e53c8317179d0f7e15a90f485770084012859104fe16dc01080250b2212b43e382bb083a17ec1ef84970c76292c2b243df87be07bc32740218b7a0082313cec703e9174609981f489f732cc129824d197113166598de3049e32f2123ccb3048e09346af41ff9e0e32ca010c5ff03fe008408980cf004a0ab446a887f165e2ca49998aa0867f06445fc41ff8e46131400d81ff0042044c06680c9019e4c8c1b880250b6e16ec15682a7110e25d446a88770c4e107408a810d0bf64c142e8833f0e0e1a8c7d1849f0f8213ea2e8d007163e2bf47ca44c5855e00820e5c6192d3500860e594fb03fe0dc42dd85fb0c02008415582a106a6258c1194021804221fc01081cb004a235420e81ff2646131227dcb372aae127c75992ed092613ec41683a916ba3d5458c44c58c0216ec2db837111e625d4327833f892e0cfa010c1cb0042006cab48d4a804300840e5802511aa18042fd85bb0b6e10740ff932306e21294251845709e61afc63380df165e2c6c5828b2916422c9c38a86590ba2082c26240218396009446a841d147a004c010943b1af61b2a51ec1cb004a235430085fb0b7616dc20e81ff110e25d4930874d1c3e1b2e58f91851325072e0ff81cb1cae21fc012910911e616ec2db888706e210742fd86cb0aca216a0e5ce570395230639186a08397072c012910900ea037c58d8b2926d2293a0e5c02503fe0dc439181cb003616dc2dd8887083a17ec36590388397009488481ff06ce0d741b880250b6e16ec20e85fb0d96082442d81cb147a241a42dc723110e2aca365c7231bd6292c24b864e83ff00940ff885b019e230443f836f155e4a643654aaf90fe23545948a858f62546a4b0d16d222609a479048c18226216e42d802503fe21fc2dd88c105564a6493f898d0d9523062db885b03fe009446a88c106ba1ec415896130c52039414d485b83fe21fc42d48c190fe546c594485b9cae0094975910916524dd4ab494a68d9718543d88c2d22da3c841ea91668c2b54dcb1941ff8e4600942db85bb03fe02f406782af055a0a9c00d934112ea1074089930511aa1ec4912809f0c9e125c5ad951b067f383486941ff8b7616dc3918025083a17ec0ff821d1cae08cc443897529f6303c00787070c9e23fc1f8833e83ff17ec20e85bb0b6e1c8c012861506de006c158888712ea486c0ff94fb181e1c1c32788ff067f11bc61141ff804a185408b810f0b6e1c8c2dd836f003625d431382b105064dd4b269225294e52cc0ff864f0d46125c4bc817d11821ec419f8b3720750cfe38d86e7105a20bc3de885b067e1b2c5a148c191822a1481d48c186de23043d8934904b22ce2460c36f2a36510c49581d104ba462c0d68fbc8c2b16ec2db8723004a1854a7d8c0f11aa19fc47989748cff19fc3274615804a08342fd841d0b7616dc391964326ea5934443897511821bf430a8c2f1155230638381eb03de0f7c33fc4792c9d0f7e6538e8b093e147ca7a8492804b16f420f8024846b13742708c88804b369c0128235055a19fa11ad4d7004a10742fd81130b764c141539341055e0ab40678ce50626555c19788c106e221dc4d586a312c20f7c1b28c3516fa31f45df8c93046a0b246e243df95b62abc5778abf1b2a0f7c57d48c1862649ec46089ab0d4625865988b7d1d363f12460c9991181009620f85fb208a0ca4012832d0d2e16446c2801b19ca0c4c4b094fb04f60a8480a835324ba3a4423e8a7915162b44ab58bfe92c310742c88117021e2582822c32d0d161c8c6c28ce50626411460785fb0e0e1a8c81dcc1b15a2138481d5045804a33946c28329065a09bc15892eb294e03942fd801b083a486c048808f24f616ec2c88313022e411435186fd1e660b2c81d5045935638fc4a282ca9b0b0094194820d1b0a40fea7d81c2a07729e460d8bdb04060d847e24d85841a3f4a012c02506521d162ff8341855609ea012c02506520dbc19685fb083a09d46728117021e24fc4b04025883a0cb4012849725d633941a08bea804b0cb4194849f0bf6083420e868b0e4619c40ce82a5287a0244047826f04ea090c2f380f9021e40ec41094e31b0a00043a2801f004a058c3988d7b10f215442bd8cc6a0770834454964f0a5a30ba468c3fb11a12a2e6308a8b189e05dc574503984122aca803cfd5092e2d6e5ad8b4c9fab2df452d8b6302ee2aba7e2c70f276d365655f82c9155d2fd64348b3a86832fd45e78b910682301a4b0c5bb0f8e1c8c9308ab31c3e08244b08a4a918323045a64d4b9662241a672c5bd065a339415683290b2219fa4b0c09106e217a44b04ce5865a16ec1948ce500361c8c2c886970d1610742fd8d4b181e53ec4d58d951f8a2b5493095671faa20f404e8497078e08227eacafd04f60a8480a835324ba2c2423e80789f4b3e9479b4fc59b2a1ec4ab34d959a9653ec67281869a9717ec20e868b065216442dd8ce500360c4c137808f012250f4087811705624bac7e98fd5092e02749bb8d4b133a3f1405a90069a97027c71f8d4b06e23652803c49726ee027434b831303ea122ca8d8b0900f13f563918a4b0412546c55987b09fa7))) (q (ReplayFast.packedGroup 6 0x2afc2404b05900a10349dc88f689571db4420422b84561aa4115809b094a106c6bd8e60845708aca1089f30b3215dc89a96231f550e06b0c8619065f04cc0978e5305e108aea1e8e5713e6166470685771f5644d45828457013645141c0880507fa106c9cb84a308fe0cbc2bb913520ee454480d911f229254e430484ab265208ac53c457781be15dc58f857317d9383604d88411b4e20147068d7a8aef15dcb3c4f658b560fca7aad06f01c2448a730c3331ce2154a55fce61157e45146a583f91ea92e4e16a8b929cfb1c743504adbaa5a39f456d45af94e60c7459145ab8b5616ba175c2eb06212d6e1b98b5a960b2c1401e80391ec93ffe22b80e09fab1a5c7cad0612ab53e3659786a715413d2e36d955a97270b245c94481964a2ca42408a4e8883110458f4b5b96b60c426b6cd6d2ab539c67388f4b149d3dfe9fb82b09ec3019c15a87e49eab092c85d4f33902626bc00d4b5b80862d6ca514f2186e6198c2d1463b8d2218ea783d1851f65326601f8c988a2b145400e4ecfa1a243541fd8f8c9d1713847e24e7daa5a504c23391e09cf31c744ba4e0d88365672613cc5115122e943d28c269b8b0fe46f84da78816517ca7a4d958b4617026c2c71d0db9360e9cb815097df0dcc5f7495192a22caa6a5cf7720e20fe48394bbfa0c62efa560cad914862bd43d28abc953f2b0416a8a9e99cb12d423e4775a9fe0c7c3ba45158a3a14542ca4bb397665872651c0391cf1326601b803b1ed531f615c8c5e8b5b10846b48bdf0b5a105a61ac18d167530b624d86a889df32cc7008001297e13bc6af4c2380da59425fcc421082e2efe6b496d128dd2eb695f90cc92b71c244ad4951859e2c1c18b8a4c8887110c4a84b19859e2c625b3c54708ee0e925adc20d0d552d0e341868f0b46556a59cd115201a118488d4b378b52556a58ac42f0d9d2c3e2d4801c89df155c12584ef279a00dc7b24b01a42e50ba55fcabf226913c62788b010aee2ac2582cfa1006a4042577c6b5294d2a36546963895832a7c1648ac095b7470c23491be957f42dc1259070955f149465149f38042026a4e2c61d0b15269e299945b07391a1634289a7212a0fec7be49a787ee0fe47c146859efe42441fe90a08c771a142d1863a92c741fc7bc83f920f9154e88c8f9d07f24452263c4630aa505ce263817292b70c84ad447a584061e9240fc2750939186e2fc895a89f7188c30d417f864205fa19dc4e106751316217881e848f13ec26241ff848e07fa49ac03f27b523861c48e7c85af0b3c16b485b8e224f423d2c5cb1b050dae1b593308f130084210467f804254aa257c4af0f01009e01d802686c70e247b0433b86c60cea2fec2570f1113be2ab84ee8b1716ec01081af10f2174c2b2441fa716135c26a831d156900964f98024875f44dc88590710f4a4042012c9df059a2c3a011c2d31269008620f85bd00420ebc3318023004a033406482af003615e63f78310804b0ebc01080250cc6008ca8c8310883b306c1b28ad0804b17fc01083af0cc6008c1b9841d0bf600942bc8ecf1e7115e60f28310804b4bac010802500460ebcb2186632a5256cc2fd8117013201149ba85bb2c9a16dc1b9885b294e0c441b781e51155136653c831d1651110618e8a6e875f008c01280210666269a11ac45d162a46f20cbcb670642295a011c0230042032411080cd0fde16ec2db866706e618042fd8bf9075e1c1a011c41d0042008c2ff85b70442065c2dd86671182186439185d311ee00941b982350c3216f41a295490cfe0dba11ac2352a320c3a165cafd059508d699f964d05620d3448241978046267c01040238b76008411085b70cce0dcc22080230b161884470402389b20084220872325d616ec11085b70cce16f401283730af253ec2fd861d11ee21e45578565032e0d34158929924fe08cca7c800d078e121c1898697092e008c11a80791ffe58f412892ce846b17f49bb823515a117f679b912704d2469a011c0231faa2ebc5844197a4b21b0417a8197002208cca5345798e4608840128021267e4dd415894a7069a0ba42e988f689b3008422087230b7a0dcc26c94fb0bf6187447b834506de50e4b2744d988821c8c012802106e659342fd8eff11ed11060128332827b188caaa9258804b16ec010813d003616dc3338025247e0ab406480cd019e11041938373094a1364a51857904f6161c2fc85fd14fa21e22bcc1110216023c766413d855e00964b18091011e11041378021064e4bac2518bb704420094158813d294e007c20e857905e90096220896300420c9c2518bb7044205a42de8373004a3ce24b1c5bd0042110419383730bf618042ff8c2912c60884183861d04f621e44e28564955f35ec70f801f246d271680a84a3094a121c5d6847c92c700842208885864e1362416d4a701ca584a2bcc4a30af21292220c0210b6e16ec22080cd01920abc00d86bd8cce2212220c0210b7616dc22085ff095a199c048837304f20c3c1858885054207940f681610176107430085fb1c3e1c1c35f8904888316ec2db95cb2a320aee333830e83df073c44240218b7a00820b1d17722fe0f4479540218bfe0082012c86310d20dba010c021004a20b4010802504fe00842dd8025095a0aec047809112c610742fd8601022e043c2518aaf05560a8435e866910f2058c22086650926) (q (ReplayFast.packedGroup 6 0x198caa881dd03da058435086190b7a21e42c5889b093e11e458d9237068a3b4c46384410762365c20e8afd1e2a0f548a649a78bfe09fc1ef87230ce200840d785e70b7616f42db8975062a378c88f91151e1242ccb1680330aae269c22b864e918f09fc30a88c693b30ef424f49d3869a2f6a2d5c5ab24d5059e0b38bc08f3729f46054713abf6037a32ccfab07aa3aaa1efccdb07bd10160548d0e876344cc1d88f0d02e240421efc0210bfe09fc30a87132c5a108c5ef840513260f7c07e8f231e5a0f3c4ec840b1e490f7e2ff87130946554413f86150042108c5ef962d0b7a275c4f589e9137a27944e9879b0cb24da49e184d5267a0f541ef4405804202f420289d48e2717fc13f86150b7a00844ed8a53169a2d445a98713272220e43e7842317be055458542198042179c15682a70432496c011479b80420a843cd827713a9276607e8f2307f23c9a10cd1152166447c83682190aae3bd2353c9e5139227ac35389d8946f02e45df48c7ac5a231a202cdc9162e28dc2024bc181e62f0279dd17900fa3c8a768c30b0612199c0f685a71da13c4e0f68ed09db73c8c02d90c49117077c44581be9d5b15945594e5d829206cc03080289caf18f4322852e9ca7034406581ee815702ac0694a91a4020c522f5cdc91379008e01185ea832f2a440cb4e4992021132706c2990a5d17ae2f589da9b930b345264b17859a2c5a428c14910a1328600683ca862b0c54a064c898e3236ba63bceab050e3c4a265c9db168a132c5a74bdb8b621b025adc22b05e51a0610f86808f6f008421144ef89de3ab2340c7b70d0113be7de82631ef10e4e27781f483070e4c3cd81831db52c86478852e94d755441e294cd0ac60c3a45ad3c70a5d19be383889b0cdd18de333830a8c6318dc28486308e7f1cfc0a0431d8406564a18ac31d062a29aa340c68d0d02204c47f88b4826704cc1ac4b1b84560bd2584cc7708f92c165ed836118351c5e47480f68d231a4447f871695e72d4c1b08b3c92ab25541e54a67a8062fc2532cbe917122fb416b8be29373168c00e43b987722bca38bc6c113711c2e38b870b191127ce4f98fcf03563daa4f9c1ad034e40f24aad2931135244e36b86d317dd175654f813f1765026604d8113013117461b9822b228516b628992f68aeb58dc16a82c914cd08ae09785d0827b17542b24099827a0264b268f3a813327cc115813d008602642cc964d02a6126c6c94099813604f4021809908364dd4b268153093614645ad4099827a010c4aa8913027a010c11589f3013215d423c889f13022e4a2bac22b005604f4021809900d6026c08781172c9a15d447589f326ea0ca41b98e571e7206d40c785ad05612556b2681529227395c19980752212372458d413da87a394c4f9813d118a1664b268b0504561a4c24c92bf1f6e08d6584891308d208d209ecb21280e026c582822b13e604f419491091f6e299411589f31c1904f6590809b2c9a2c14115802b13e604f46508e5d242625547db8e491c19397634b92009c93293cab58aa09943026c590822b00562c1409e8697280e392209ec4a1066604f2590ce57013608ac4f98b210652328444f8e3d1725328659083291ca6026c9ba8ca0965b0ff48134a659726293c9c3956b14ca2a82590c9f30456026c729937500562c142808e5d06661264596841b1f6e38345908b2507560e5c7e58d7b235e0fec8d54e5d827a26142504b2da6ea2c14115802b13e638345968bb320c6397209ec13d24792c6e58d8b29149e5034ac2413d86e605a409e8ac6965b2b6c12e8b2d1fe20f3c7f74fb796460b546004b05960a126c7294fa397be10827c6c7010dee1a82783c18f2c9d398658e8f8d1651394e11589f31b2538365f682d5163d364e2108bdf17250d2ea53834b0561339642e841697272e4c9284b0581360ccc9ba8b051943106c5adce711af61dbe8c2876f1e0e0fdc7db4b059cae0ccc4f98599045610845ef8e4924a12afea4f825d28f1190e12e80e084574dd4115964d0136045cb218f3b0c861aac491ccf3095712ac00046438456010cb26857502a6248c24d89f30136190c087809900da063caf98abe8c8708acb2685750136043c02180990c86248c0a9806d093611c423c89f312fa227ca688abf8842201420b49238c8639c47ce911d07fa50f488a46438456010cb2681530aea026c0878117013201ac475964313e60ccc19486630d3a54a45ad92f9287206d437d85250a2e20ac2e0459585722ca2240c2b917d508aea1e822a875f404422c9016845708ac24086970d26395c1d789f31ada1b6c0e281d122122a82240c481075e27ccb1e8be5164629cc6008d931942595a277c4b71f45120604d8373075e398c20d849f02d23ce44208da7100a12d4563413d827a3ce21d7c3af013608ac24b849b0c86190408789f30842420c90492e32892105a1d7d64d0456026c08789f31cae1204491853d0b2a147caf986990936115c3388421082e201458293b905e624241d78cf309570ff46fd44819cae5934115849b092e19c404d8117021e27cc21084ab0902227c20b84ef100a2afc6728978957f08ac24d8e570956026c240810f13e6108444f84170b4e25f4b2681170cc62e742e0851706160bd40bd910916522cbc550836526911206194822b092e126c189869d13e6108472b8075160a) (ReplayFast.packedGroup 6 0x51bc058841702321092748c27b054231f64a39387084930be20688409753395c724483f854241b20c3cfa3030e087c15282a7085630bc41f8f3706262eac15c8c7d17523cb45744c2f830e0a9c2158c2f2bc653ca617cfa31e6e0c4caab8bab0572313c7488c2e907f53ec41f94f89e6f30cc0c34e9189ba134c5744c39a19a46fa619c2a104f52f5e838913504c63c32428c14b10a12f4655790830a8a5b04971841695f7244c7a64a8b93b60b645a749ad97da0b64501499795ba58f479f43b997d630e4a8b4187830e0ab413d8b31163d0d7e5eb835f15910d1e1a38afb0771061e21594fb062642d41558187135a265c4c68fb52a362a2a4d6c187216a0aac215951929f6303c18992b10842251c947820d094a3fc48648baa8c7718ec1678a7b2b562f4231dca632b562e12112d005205a40d4765873d1ff9061e85a821d0856303c0c3863b030e42d42a4821d0856303c2dc863d0da6108442e89131359061e85a82ab085653ec0c3831318663ed41128549043a420c904892e986742d4155842b29f654646198421128e4ac433d847d24b23cda619d0b5055610aca7d81870a9254647488c330cf63cde1888f309d5f3abc5368f369d5f3f247578fc71f823e2c298803307d93fc67f88c5ea19b46bc69c8f40a16b0ac41ae83132169325eb0d8c96a1972fc45f59333159143261938f30844b0894a8b8beaa18f555c8034c5f98fa0ae462f50c3928e42ee074867ea16b546c5f550b3a5863a1428f892ea157251c262966f058130ce0278c3286ab01e43d8835504694276232902ca1270c441945091912e1fec312507f8cce41de74892a1024e0c424cbc2ab2db2027231dd083155e18ec40648b5a09a32cc0008de5116a265a839d06118120cb2837c1e703be06f2836c333065a08bc175d0ff05d50d0e0f28343062120fe0a4814b107d3cde8658f37232a43ec39e91a698670b0c26282c10dfe1bec39b812b1865419683a914d04c63c5282ec0b31af53bf66d881530fde04ac18842eb898a0b040f682eb0e6d2b361b983c51dfa23e4a6683c70a3e01bc1a74a45959a291451f505b860a0c1c829c34f03d607d2826c3710f61412e1a7831098bf2ea49b98ae8985f4c2c62f8c2f175106061b98bb72b72104430e40ef81de0602822c5a3266a1c1a81ec01b2db2052c444503b9e4a40e65368970a02f47cc9f34eb1955a3ac2803c2b9182e30bc5c84ff1857249ea33dc6f30cf53f2eb138e1e9d6b0ef43344bc7889a4afc75a9572961b172c2e48b0c820f2e245378bed14062f1c58f8201020d3cee5c48bed1e76280a1bdc5cb06f53ef68b083f91f5d3e7698a8fc88997251c2654f6b89320cca6d8c00f1b613d6e47389029e9b13cc3374c8995c631445d28c89143509267a7824921bd3446688845f1a3d3d162ab82f69e7f281c5c58c011e77081c6174f3194de2e245f687a5178d392600d85bf1c1b1fec36e4dcd8c424d0a5a8cbcf172229e43d28c16931f006c2df898e869f07d41a78b1a9667121c724498f8dba1bec4c749f3a5a63c944f983d520aa19f60d38fe4863b19f418e4af58e8e14e429a91c295e337345a88e0c95db2ccc5298b4f0f4a2c2a55ecc012d0a2fca16bc2d71579283e0d581ad141d0b5e57a8aed05ae2bc2796c5cb25753c9e48092c29e4b3cdc8ca83d5234d3bd676b908b01c246525c1cb831701375e8ef8dd685cb455c88091b905ca46d276dc4dd09b62ad226fcbf109be2b22706d0932131375e8dd845b2385132e77184ca9b9b42bcb5190949b9347848df845f23b5343e7ad8f3f08b63d12536c3fb07fa464a1dcc347077102065448b470102286a30fca6d06c229fa1aac87721e60d541a9861f2aa9336e6eb9032998f080c617c5cb2c692f6e8df8fe507f2475257dc4c909ba2bea5e0c37f18352efe0c784ba80e71acc0a892f10972223c0f3876d00e52d462328459215510063fc8400962f281c6008acb0e7603140814afd9ed20fe481849a78c7a1b4c44d889693071be437f870109e50cbe19782f28c4f169c207862692233a9c1358f8492172c741af8aa0918f3d348e791b307a6470a260c6b7098122d66608de501fa33f23b4c7691c1a0ec23d7c4791b351e8679880fd1f811b8603081f5119203bc014462b816224421d8c769116901f60958904804700840d783b10e4e17fc01185b704fe16ec03e8975110e10642fd831506e629ac47f858a8bd729ac18a44c78cee14c4263407d8bfe09fc03e4563878a0f1c28e87ae814f12641e3407d9ce2008e2ff83b10832029c01189930a061dbc6bd80b7016601f4285c3fd1b99008e05383b10bf610642ff827f00421dbcb5080230847445410ccf9d07fa4472053c5ff0c2a0ec42fd841904fe16f43938021055a0a9ca48821924b658b42f585031306108c01283971e46431476d917320fa01fc15a80a70a15108e20f949108ae12541e294cd078e147c2a8856300de2e84617807d00c21e84663839907360fb465e441f9e7618ac370407d800245e4791896500f91076244890a87bf03f47a043b1804206bc1ef87230bfe0ec413f85bb0b7a16dc4ba841d062a0dcc90081230c3207740f685d3194e2c6c91188f708f20d14769922709b20994133841f1eb910762ff83b10042185413f842317be489a1d8c5ff07be1c8c01081af04fe269c1b992010246)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x302c11f83ad181614f45d48c37047e06bc76ac6d50db23c82605ced500aa3bf479d8c0b17520aac13d8f469e932b341944f478d3a1a2c2159083155e109428195310822104c194909311ee0dcc1a74f1b879e3c6a79ecf471ea60f3c79e434983ea0d243834f3b86660d045d44ed5a5fa2ea2605cba9054a0aac02a83130b7e16e436d86d50db20db42158425128e3cec0d7832b1e1e068411c8f2086574cd45f7827b06552f0e11f85c097532ea4a818ba90d3e2f0c4c38ba897872ea434f842508561c842dc8ba904e214f40d78593186e147c2af855d1786302c76a86dd0b2e1ad435982f528aa105c0f68f489787244c1964ba9a62610ac02a8ba903423c3c281850117863dac199868b06520dcc56690450826420c557953120953e6e0d58ec4978710ac02a93131752068428085031e1e0c4c21284130666126c34b83291c920dcc28f87a71e6a2c6c9f381611da647cc068815293fb2f0c4fe4f379e6e07125d4cba9262609ec156854924123d7656e8840975310ac0d78ba91eba1c842dc85bf110e1a5c4c74f5d80aa10ac9898ba91e1e1c840d782391eb70cb4781c5b90b7e199c489898e975310ac390827b045e0ab421285b9035e3c0c10781c50386062444483c11752054a781c4250816104c98985b9266a10ac13d822f05420ab42df83131e060cb434b8f3b89363cd604e89969e071c840d783730cce3c4c5f783110d5e140c1a74efd95ba3c3a054c9470151331ea0080f101ea0f1a644c32d094a128c333891320ee121c23e4191acd64532072cf5d049e43b2054d0ab0a26550a02ac0550d3e261c0c880550a7a1c84054836d0d3e25ec2cc859304e2157c2ae80e51daa302c067842481cb1a7c0724c0b86da006c107872120023b54a2a80d1082e079c07781c102923bf419640a980aa02a4a81461ba09e0fe47b940a980aa1a7c02a80a901cb511c5d540a981ca02a40c8872100aa14f42c982af0abe043410886dd0dfa186c09888d708fa08d45f2461b80362094b06832c8153015434f80e50b2e0abc153805504e2090c0c8853d0b2630dc28f855f0586331c5d589fb0b2e1c8421286dd0d66515420b80a926f658f464484951815039602a827103221c8429e8f030422303c7a6841b0232039430d86d51169186e29e801b294e186c35a8f5a9e0701540c887210b7214f40d78f030daa1a7c61b8f2197de0cb2781c05504e20ac4781869517560004a3887e903613c0e02a8271032214f434f8593186e157c76acf8b1e593abeb058ecc832301540c88e83803a1a7c11f4e5d836e3972663c0bd0002027c2fb8fff23cd261e11f801c914303f479a43e380361da405843b9821a4df20c8c1912a0601520c8c42b00aa0ee44c3836907c60dc42dc853d054e032406692b1270e07940f38191104a2284b0b933512d9261e1dc836900aa09c421582b1084203ac4c38c372d26157c20b882d9ad24e5c9f843b980aa09c421583b906da18a4067882c975714f4579c6d30dae240a4c3c6950d361624724419383ca064c45048b58d3e240a1dcc313077102c65ef82b1294e1cfc05843b986be0ee239fce8328dd02c60588416811b1cfc04647378e6e0b0215ec2bd20311ff62dc801b0b7e128c4c1898e8ad3486c15844cb9e0603f47cd44bf855e21020c3c557114d015602a82af030e12fc7a6841b06ba0c4c5f144c584d2097477244bf86263cec97e8054857b3b5407e8f6e81db35ec4d980ec80ab0af402a84bf055a0a9c598827b0a8a0c4c55784c5198d12fe15e8055030e2abcaad85a905625a6c24d880c857b0c4c15e82ad054e09ec59884bf270e331a25fc2bd055a09ec25f8b310626331a25fc2bd055a2cc413d82a700aa0b0416181e70df60d6457984ca857b01540c38313057a12fc1088f4d0232106ca7d80e51af6331c5d58b310542152475f85c1131a4f1c3d88ef0897f0af402a818706264c4c19983290e4a3c842e08cc70a922cc215ec27b0a9201541508187155e170490484c50b4a0af41079343207e27ec5338ef0857b015413d85490b8216941508aaf098a4b8c9049083030e22d480b80f90422046420d94fb01ce0f241ac8fb51f3a3bc44d596a7097e115c75782bd14da261a15ec2bd17b615a43fe4f9d9f3a466280bc05504f60a842a48aaf098a48244fd8fb51de33e7c778912297c72f8c5f68b89059e5a127f8c3131e7727ec79d4fc1841e2cee0e192af16753d36108906889bf137c5f2491997e2138456442eba26244dc22d913280ab061c2df89191e9a0aac15782a50db60db419983290936027402a8b3105d62d1c5d58cae9e9b2464194818706661a2c34b8f6b0e42140caf5898f1f162b3420d8f4c9f172f7c71e84249e9b2eac1898f3a9517486c92f4a2195160b4c16a8a20998f2eac5298b4f198e2c2a79fc9471ad21e4248cc341123139a6734966492332464748c2ad04f539a622e966c9233006c0c387210b7216fc74889190d2e1b4c1968bef0472006c2dc85bf0e421b4c5f78a651cae11bc2ef8b339f962102532c69709424cb45db491984f608bc748801b030e1c842dc85bf0a06392436e867b2bd61bf435a86b3131e2ccc1938a65092a246423e807d202e41fa48cc51f1cd22462532c4a1077a2992599c32d0936309c5998235013a3cde0a9812903853cb615887210a061b74af586b5294e) (ReplayFast.packedGroup 6 0xdb404e809f15b60ff46bf8abf1cd90ee67d1810b00aa432404c4199821601540d7871d00e602649f98243262627ec0cc86fb0d2e1a6c15786dc833316fc2dc88870ce2044434b819a82230824799410b80aa066437f809907720104157801b0ed20324088810b011e064a3b4c2af003616e42df95eb084a18ee2ef8e5714ca0cb21dcc055013209bc0cc86f50dfe01cc189863b065a1b8410885610472106c1dc82b12a222102370c4a509462b1c5db88c30ffa0da492c463b833218ec34dc9fb185e109231dd52703311586074842f0122023c9c3832d05263b321a0c5351b1106661a08e3d033201cc189841b06ae0ee61ae8be286af1c8400d8f5a868306643908073035e3d6c17fc5b90b7e1b54790419980e612942518669085638f418980b1003622ec0cc835d18bd02c60588f97112d02c602a84210226045c08780b0833310c416789768163105c04c808f012209bc2dc85bf1d8e3b5405882b10d6a0a5c1ab88610ca104560d78597113101ce02a806d00e604540cc856105fd066608a805500e601b40cc841b014d066608a805500e601b40cc8697014e126424d8099012a2f7ca2483270022010c28f8bad184d045602a806d2ca204520cdccb3000238046af8e051dc2246a08ac055013201cc2158e3d2191039e04e8d1480e7015407380730132045402a806d04de5234b2880911c7a066a08ac05500da2854367842480e7015404c842b00aa039c210840b097e01ca073c055005609bc07381150332024471e833fa91a066e390806d03361b5420d89e683370844036841b0226043c4ce82b083333e2c4fd41939d9a0cb208ac02b2bd22f7c11c410d8dae269a073c055005601b4189842b2ca238f4039835d2bc101ce03696511c7a044c13785b900360ac45fa948d1e72123c251405580aa01cc073853d021a066484185c125c6066cb4985a511cd04365d481150422039c39081990d361a7c4bd85991c7a09c40c980c9019a043429e84af0d3e164c2ae83b88337000465c83d11bd9064e6078bab1e5904560738e8301ce045434f81928333302c073411581ce14f45d495190d36108407581150d3e16642c98c37094609c42ae841709260ac405c939710090456073869b0abe18ecb4940e780e62ea402a8f0f06821a7462481150422106c24c80a7078a23e400b801901ce018484187a70d66584c0cd411580aa01cc62483410d3a1a2c7878ba90ed20ab415382af019e033408a80a90036365c13d8b31208a20fc84187b1033254c419f86e0907f1acc41f46598cb23e820ccc7b1033220fe758819086830d0402a80731e1e2ea441f841b0a02084460794fb00c223244f390830d66598c420483f86821da219fc371067d1da603980551e1e1084367c40b10810d06748833280e72ea40398341055e303c477869b975214f41578c0f0d131b5436c88b4868301cc74180730d3e0d0231dc6890d361a5400d853d17521ed42af82710ff618ec05e82a7019e4e1c822809f01f6570409690908c771ed413886890d36303c15888e7208a178c15f867e86832ea400d80730a7a16642c982710abe15741a080c9019a045408683b99d5e0cb20c9cba9021a14f406680c90b26157c61b83b928aa064c6c14341986e38f429e85930abe303c5d58f2d0a7a164c61b82b129f6157c21080eb082e360c6b44073975201cc15782a50556430c31d407f97de0ca2039c073175203e402a8341055a0a9c0678115021a01fc8418aaf0d9e106c13d8499078a0054773904d270e2a7c34b849b176627c41cb84dd219a372231dc27b172501fe5d48341019e0a9c156807301f20154367849b0c7601fc7738769153e2ecc1cb84dd18711da69a286972bd501fe31d807317520d04367849b08361c7406782a7055a01540548a9f17662cc41cb84dd0d2e029c7249101212a3d0486a8af50aea015c2a8807f056a0bda367c341054e10844a38b930c773a441a0c63b068215245d48073181e1a2c34e8d948c770d041508ba929f601cc02a92b1218618ec108841b0936046407380a7002a2e548f786cf1d7e2a7c0d389388d9f0c9c04e86cf17b918ee1a08ba90542430c5c98055175201cc1a082a12186152400d85b9110e108407594f329f64ac438e8313064e1a5c31d898e8d9f24e40d383b08c771084205903b17ba49ec1d884d713e604e431d43b1956e28fc3d28ac4868309ec5d48d931e9a2e4a195c3570df62fe2039c33306820ccc748807285af46d48ea83cf238901ce1998ba929f601cc16b801b00aa08e41d8801518660ac42a4832b0a02140c84181c30ed21ec2195c2b10a920caa1d8c073175230cc15885490762140c20d8119210657721d8cc0f0e52128c2468d9486571ca4a7d801b210610841d880eb29e61ec216bc3331d222ea4314805529f60b5c3d88015186602a216bd37105224d72039c0730556089613d833280e70ccc0398ba9044a08e4619832d1d22006c2dc85bf0cce5464a7d92b11e060c443908f04844b16fc41f827a80e716e42df807305560a9436a86d901520cac13d86ce80e70ccc74885b91dfa4cd4196801b0b7e199c489805517523cec07c951929f60ac495896d9045e322483f83110836496423e823500e60b5c4f98a0f12e206a41124f3b98660cca77ec5bf175203a485582a717be19fa605c55f0d3e5a4a5d4cc0b0d3e)) (q (ReplayFast.packedGroup 6 0xdbc1b8835d021e045c03a810b065621a479c815904560d74085836f054a30ec1ad8d050d46067c20d849b093211345fb823526e62e2a0cfc10b06ba2d44863871b033e4d441f1432b88624dcc4a142bf8326066c1ae8bed15924dcc5c4422b955e2d6a0cdc07300aa09bc14480910226045c08783430326066c189801b056216a45fa834b057e0c9c19582b1003608aa195c01b02260ac42d48bf5021e045c048832b08362abc90d842d06e20a5c79c86510f8204c424d823517ee01e425f442d8ce2529c00f849b09324afc4bc823507350cae5a8832b15090afe1a5826f02260ac400d8091022e043c1a1832d06e63ce40ac81690fde0a5c3d882bf0ffa037c03a851b147e13841f1434b9f6a3cc4193834b17e108ae216801f296608aa216c651052e0bba1a5c075065a0dcc79c816901be29bc4ad8be68687053409388db2c2a007c38086f7022252ca144c19306260d2c1a1834b00aa53f43708289035e064c0cd807306260cb41b9842d055e0d9c25c84a50942083cadc8bb72a9222aa25cc44908fa496427d8bb7094611541c8c18f072110b6216818d2db610aa216c4b9176e265c557842b08fa5b7422a434b80aa1b84144819304de066c02181530696105624d842a869749d4034806b0dc2010c0a994fd065a0dcc1a58471158e128c10788e911d6232ca53434ba4ea0d160dc81b511d10a260c98055062631e414483438856126c4cb4289832618bc1a582a506e2015463c80730dc253f41968703068a1bfc37d95c70686570c182841505121c5c5de434586e20d141a6c371176e30ec3cd84a086971da4317837100aa31e40c9826f062653f41968c9d05620d3411c87fd176e05a41a58415051223a44d09560882b10543a381f4869b32741588075069a128423e842d0ac20a9c3fe834d86e219b45db834d17a610aa3fec0df03a229123b4c1931fe11d1e281842a8e071404394462f80aa064c039836f04de18bc64e82b08c5f16a4a7e829a8327064c1528c7c832701540c98041054e1cdc9c386e089732abc17a434988d2427215fd19b234e0f3c8ca419380aa09bc158829117be10bc1ba80731f160d24317842508421bec15f80110032045c7749615032604c43d8849b097208d46008bfd180a2fcc9b18aca8dc30044aa6469baa6a1282317c5e30c5e109414986508c772bd43a390990a62425a317d3872a4d0e4e2458489072515864df89c713ea080c924935e87c729a41678a9c86932f7c1a44193803e1bfc15882bf03250b1e16182c7054e41ba1a2c307068a1c1a19fca370561066e02a8c2300e60cfc0cd8054867f0cfc02a806d00e6420c1e58497079254c4a25872f01320c9c0d1869d0ce20f8c71e809119da044c08b840b0ac2218c4548f3909fa15cc1cd8c268ae700043f48d108ac30154841953100da0f242058117022603ac39780991c7a33b408880e705623ce42d18bf4867f01541f18073067e106c84194f4867f015403983e3067e123c246805500da420c55783c901d6045c196872906e6414c18844c186e20bba1f1c05500da02540218a1529fa01cc841842b1f161db4a2583cb092a1264a4c8235145621021d8c88f09810e0e149873686932a2c1c1433fa10651220cdc06d21062abc6b683cb092e4c7a088c36f06e20d22085c3b115a502c6628857318a501ce02a809902220c9c34b833f021602c437d86f500e60c4c08b810f07c6126424d819b08363614ae4835d06da0274381823517ee12fe5c582cf15790f8e21085e3097e1bd437f898e82230cfc0858055013202442df80b10dea1bfc039832d0dc2084408885610226043c20d88b32b920f8c326846f16650f8eb2c95eb06da2ef4b0a816901be29140d483fd20210cfe08580550132023cb2880b082231bfc2b08238816316fc058868b00aa0264085808f067e106c05381110002126c13786970e3a01cc4c7836d013a027c1fe8e95079e39b219fc33f0b7e02c43458055013204440f48565021638f4193826f0e3a0c4c089842107c612fe1ae951b16a10d5ea2a82b0867f015404c810b01620c9c13786970ce201cc089842108160cfc1b8835706da039c22b84972892147c178839b80021fa41cd86851a3e1e8c67b43578dfa361219fc113013238f4193826f0d1626ac4d784bf0d6a529c24789b281630cfc058872100aa042c039807508360d5c17f863b1262037c49b87c312850cfe08580b100aa026471e809104de0cfa058c10b094a128c3178669016218ee11084088c5f042ca4680550946123c243848d094a02640478091135e006c086847d207a0cb4a518310897f044c2dc8f39135e006c5fa82b08217042c21584bf0d2e126c18984250bc657ac1b68f34897f042c0d784bf084a16e42df863a897f01540858099084a178c20695eb047212fa1dcc62f044d042e02a8073035e16e42df83130856042c44386970932126c1dc811106ea0004b33839714550ee603a806d198e512450a80950a3e00440218581257e08d45158b16821710ac390805527e606bc17f8f5b0e4253f40d785b90b7e01b450a94b31f160664369810a83332bbc36e410b92ce2bea039c10b033201cc34b86fb00aa0264193871d1e62066e9c382a50db901ce08581990772126c02a8099064e09bc121867100e616fc71e868b0d2e04440cd80010dfa1a5c3388c271b0a) (q (ReplayFast.packedGroup 6 0x1956010841b01ce08fc29e85c10e4236d40878113013209d410886550942554446688a7000123362508021047e14f42e08c3707263f2c459465581ce36d4089809904ea19540008373114f4a8ca404655892a0084073823f0a7a170439096930aba02640878655186e1e046da81130422023c1398091120626bc36986b30d6a19b446694a7051a11f2073c099004216242c7872501ce1a4c3f4c5a9054a39242e045e5806e577c06340e781324e1c2c7858908364ad46da82730486008424d868701ce169c6bd92090bca36c46598001013e0ff47368dd31bf63d846bf40e78226026413982b1083636d42c4858f0e4a4e1c24d868700424ad412186851082039c4dc872f03d232cc0008c950fd21da401f855900ce33bc685811b114d039e01085b906da039c2f24a85804256524b6c53d12d929de2af8dfe8d371a6c04a4a7584e6008a538c5ad2d2529a601b822894cb331c3c84071891e01c2523c5bd00a9291603480f68cd3121c334498f83d615542ab898f21b524ee49d8ba686772cf455289db06762d4a046c02f011928f63e186b694733d5c1438eb8946f3ddc75582631f55283e2268a971195274e0108f3091df0084803820b8416080c53c468993a61a7c4e988ef2a321a241388021141e0154a6a855d0abe567a477c9d300424c0402a468991de274c010853d0d1123be47789d282d7151c02a407180e205aa4e9c9d304f528ae006943a941f08440108055247e50ec83482b1001e16a414d95ef13f71ad4356478b8f16125476149b18a0226c24f9d13907a645224f8c48b13e1274e80a802100a926d630e89d30e0d22662ab82408d1f226c1e546799c32366a262c4c517ad16c6172919486a31a3c34185a3100222642ef86d305b507ae5ed89b50cf102d605a81eb0b620d424e3c447097502c6b348c8b016126fe55c923c8cdf1b4c36b866e936f329491844bf803612fa2f2c5e51e65265e35995728927139424949439286265a4d3d6d704f50fd616289472c1d04d609a83f48233008408c43f5816e12d41fa454f8a9e50624d0d18b1e560f4c8bf499d953e135c5dd499b972e0b3c60f499795ae135c60d4119abc60462412c8252a311006200882e85a7209408c42c985a60b2222ac8cd2b221152499c1af0af10fbe25a83ee898b1314aba40e581ca09a41288efa89831304499498f9d9e0fdc1fe8f8e921b243425d498388ca11648a541f383e63baa4bdcfe51d72098c7c149779d56095c7c4437f86fe2f024b4c4e709d613b4637495b9b620fc2411c7871045178600588870bc1255e0248152929f11d46c6434386862b421f6c53307d90dfe1bf84c3182924c674d8931156915a693885688c4b18942c54945859a2c1a450c5510af91e863d083f91141250e26a84e115a124de38385650d6d24c626b8b7c85a70b4c91342c993aa0b244f643e387c6037a493d16707fa3ec21f3c23507cd246e1668b968ae7054ca12857291d7451c22f914e87cf0f9c4758bff09b6306a475c4d309aa30121f3c3e717fd239e44388c09197375c6e448c98b7225a245dcb1d06c22cba168c53505a122de9c58a46916b52ec97d8151100922ce951876e91573c4c09148a995fa40b244ccb432931218626184d5190920fe26984c909b6324a1f3cc0507ce2f6241dc321129d076e0f481da87db00cc1f644fb84aa13ea08acba102291ebe34987ae8ffb10bc41d47178de21c5a3e1c5df1d69088611089568f37087c4db4797835e00844a1465b835e00844bb415f82be196a168c25705a112462488d5686b33f441ac47698122266a3a3cf8d1bd5076e0ed88ca87db155c1f647178df63bfa0cdc19b0a2e4b0a381c62f035a06ac7b343df87be3f3a336c88903850bc60a58149005104ce179813305e118be80f916b03523ec22b9c1270925158603a827c8a371c8480044fb8cee246a216c42d01bd13963798982897f2b541ac44b9881a1072226cd0f252910b61908a6287c70c8451f4249808e38e41248ef3050d0e6e1d181c4869b062c05d434b8a3e25147e643438986135c56742898a8e0a22195cc11179a29dc3d28b8e85ff02b4162897f01a50a2624d839e833301540cc8547082a0e7a0ccc2890b320a2411f801d00aa151c901800f186e48fc13881af08563e2c39082ff03310a261448332860b3b1480d83d320250a2602a901505110afe32b815d1b3e1212144d43f00a908ae3908e0c833f349c51c8b808327064c8a6419b9d0a063c85941939e2a41d4683913a82d357ac971405580aa207c039c055013201cc7ea80550512044c039819b033e064c0b4844906e63ce4397886282d30c9c1b9835d00ea0c4c0da8f3902b205a406f822b057e546c20d8a3d14f10afe28d8a7514f61f0c538422b8a3629ba0c9c19b033e0d9c0398193155e0bc20c9c0550512066c08b8113011e02440c988a9086222dc49387a51285064e02a82890336067c1ae819300e606d4087811702263cc41968671011e09bc1898aaf04561bf4a8d8b510836126c24c8db1178e35ec2b9839a84570cb43cb84e4833f066c02a8289022e044c7e9419b80aa0a2408781170226024413780730686066c1ae82a506de067c1938371045621a479c830506e23ce40b0835b0de21bec1a6422b8656234a0cfc2bf00e6066c02a826f051202440898117021e0d0c0c98313065a) (ReplayFast.packedGroup 6 0x41ec7d78037218209142a3943d24063c7c9b09163001e016c23683fb22c220149f8873f2dda43c2424cfaf07fa458a40cc05d07a2519a3f6c53504c6491c1e988be8f6f14d445f94ec80e70aac8aa807322a60ddc888479b8176026a039d01522221e4478f879b22ca0ab47d7802d01fa456c1ea8533218201cc4af479b84e24a643cbc5ff00a91e463cb93f328ee41ec8b28791222243044248787046e527c8ad923f1f5d1e5e01083468f231e4486040738bce01ca3c8d1110aae097429a87910afa179c1a34791a87a456c1e7915f00da2854a7e876d1f79076e41e8069001a076c0db88e88f13008474f473b8806109238fc36515411c2e279868e8d933d9400f86048d731c1c16d82e7038d19be23c94e282070b64081873a8cc3198c72991f302450db61b6801b01de16f4330866f0cf210aa340c2ad04f119e643196d88cdf0264330c5bd01de10ac077820d019e046232ace7111dd178607785e1041a033c05d81188bf30bec5e245e18b7a03bc21545c7a88e008a2dac27114e915ce3c5802287eb0e7c1d0851319410a161fa879082d3582c19641079df60f5486a40ef86da03bc08392d50b7a1092083c107053a03bc28187210832106c0d7836d038a3b4c0e0923f03ce07a40c485bf148e16e4068888902d20a14086863d19c90a160d787c506a20a1420b86ff27550a1620883bf057623fc33741698b7e05a42b9410781de140c2d391f106da0702077c0ef020e169c142841b12b50a1607785a723e2140c2da9491050916d607785a723e2140c39085b50a3e0db40e18e492da651522dac0ef081a102c20181af0b4e47c490a81070a061c841b685c70b7e225c0e18551017a51540578049055a47dc359851b025a4b0c5f784f32c3200a423f8cb3000207fc2fb805725c21df400292050776090471382fb1c210bae4f881f482930bac4c188ea820f03bc23891f728aa0db428196c7038503be390836d003616d40678049019616f42128107029211e417880ef2bd615ce72483c1082d041e1b6801b0b6a032c2df80490b72171c35e82a70b7a033c2128947055a041c28187210ae61bf436e867904f221fc0d08de28ae701244ab88d70942104c27285728bb71b84a7145b586da16fc2dc921523e6041c2e3801b057622ca1b5c2790131041e281849b06d6041ca29863f0d2651f41b685c700361c842de85b90da617842da85db0cda3ba49d845db819e285492645b588f6068c3b780cf084a06846f18350820f140c24d836b28fa12641b685b50b8e006c39095eb0dba1a8490a85bd0b721bf435794290f5201f404c81a306161dbc06782a7141a0b0caec81068b8f485452345c5981e1a222dac6830cf516ce2e485cb1761163e37b86fd0db913e6a7d886301310cbe82d832e88971c7c29f86d30b6a17e44b38b20884349749f8928c87b70b641ac43b98f6e10821ccc2030cae0c8460c438590324c6a18ec32106390d6610080830e2a0c84b4893ec868f50f402a427586e621fa0d1ca911ce1042664c8ca2817702640488a8b0b1e480c225811301322a2c2c785890caa09cc121856700ea008421081a301761034904871d02121fec158889711920db447b860319660004a0f8e9f2aae0e141cc86cb042e541471185cb0b8a171c69140bb81320084545858f0b1202ec13a92e312b2007213ac0bb0346026432a844b02262a2c2c7858904e6024413a8567021222ac158836d2aae008446485c305db3a7ca8286ca8177195417680bb0213006c1b6866081770bb4010865508421c149b596cf021e068c08981e901760264000870115161da424b8109138e0d1c36441099516044c04c858f0b12023c048964f02120884349909085db008432a84210e0a4dacb6783a900020dcc22580991516163c2c4808f0122159c03a872f092e507c74f83970e16512c1ed83b10d961fb4430883309f1068e04c80211516163c2c4821f03461e6c2d482a5155e008440086f71c91068e10f8099004219542108bdf022e044c545858f0b1219c404782730122159c35c81a30b86176c42e8bf505da1b0c4418359054a070a1acc603043e026412180212aae0a941ac85b31f3a421c29c83b88b6749eca828bdc85db008497141a3813202440478a8b0b12163c01086550842087c17681a310262242225c11301322a2c2c78589011e09cc048827504861e2422585b30d021ae653b951105d91a06338802112c61e6c3018aaf0c721b0c3cb83b91f7e45ec1fc91868b67000467c947107f238a2225c1130132023c13982750486112c659800119f235946e08de3056a0fe43f28e2900ce29dc713444b889616cc54580210d3226e22d9c6871515112e3c4809904ea2a2c2c4858f02261a1c799840d0edd0bb610f936b0d0202e42d992cb0e7e35a401488870d720bb42254891955e1e6a3c4c6550f111e5e29c853b22f50d6656a83588cc3006c1ae8431127e1e5c33088d28f031e0411f853d2d2622449b64a8b80421e0470c823f0caa0264139809104ea090c6da8113021e045c2108a970a7a5a4c61b85c10aba157c9b58a8b054a26bc65980011bc6370467c8e271aca019c01f96ec952f026401086550842045c087811304e6024413a80210f02386411f853d2d2630dc2e0855d0abe4dac54594a1135d2a2e19f82b101721af419748cd83de4a8a453d2a31bc5)))) (q (q (ReplayFast.packedGroup 6 0x186c3df8055122f09e4015461b8c363b643df85cd00aa23cc820891707a2411c13b87b4922f186c76c87bf203a245c07c80fd084a3dcc1538947145d245e2e6904111e63fec30d8ed90a7647ac80148dd8ff62372477c8f31ff6407412d825d11dd244e20594f491e71efc2e6805511e640aa2e6c5cd1226186c980901520ae1efc6aa901d08560ee4a7d95192b022f7c4ce868904ed173648985412406003c9808f73073e1efc6aa849b20ae164cade855d210626bc28d88050b99244e489943d1db1244e80e8913247e3dca489c913122e413a489d05901fa20dc8238d3912251efe80e891b0f7e3b641279002923717fc49f8ffb0f7e246c76c493f927e0ab47b9493f8f7e3b642f3901d01fa400c02d893f0bfe09ec82c82a10aae5304805493f8f7e3b6480e80fd004227523dfd43d208200841ca87bf208e01b449f8a151ee51efe3df8ffb2082186c82c85e7203a256601f853504ba219c9e58aba927f0ff482b491b917a416248bc3fb20ad23be76c861b20b11efe80e809904de40ac15588ee8f37090c04c461b8c3636d4820461b8bfe02ec3cd824304e63fec80e9003046e1df4902861b208e1dac1598adc8c3702ec03687bf142a186a489d0151ff522f680188bd1ee6022c91f9040917b400c04590412876003c82b901d01fa34e4823876d0b9b0fec827423b8a3610aa045c2570aae016c01888670efa4814120877f0e621e143a0853507aa52b4045823b117a1c442e648f788165242479c2ab203a23be1bb903691d71f0c24c83b891a728e48ed83d3239122fe51e84f2916f22cc1b087c09167246c50847c1970e0b3450047a5910e128a332d151227e41e43f68f18888b1994222473d9a5a11846fb469b83ce077c0df43579ad20d5a325c4792a1a02740778caa8c4b185c4f845878f82124a10dc21b293505960b283088a874c14787414f8d26192a073c6f30df21bfc35c4093817a485404982ad0bed024e0738373065a523c11180930d3e126c13d947d292d039e1578223012602f490a80fb0002053c1b980491aa21e0c42592dd0a864a8c0d18f8d093609dc073947d0129150e71a8e211c565b24716424785f62942049c0bd242a03ec000814f048e024c2fb803f0a8638146f08dfb08ca51743c1884b09ea0abc3638de48a870abc0a785430b0e0dd456e80cf1c7e1bdc37e86dd2099150e37b814f0dfa1b742c383750a86189464b80cf09c22bfa312c3750b0e1bdc0a786fd0dba150c1b984d509ae033c45b8adf15861e945814543946613544fe4093817a485407d8587029e0dd414f82a90a862b7437b86fd0dba0dc41ba8e051bc237ec6dd8de50d8e0cdc61e8a17187e024c5d1454385520a7c05e921501f6161c0a7837301f218942a1869b06263e34951469b8dee1bf436e83710d3638146f08dbb1bca1b1ca08469b80021bf437b86dd0e7a1a6c36380551c691cf66598dc31c8a388439e938304de330234dc3751335150e312829f017a485407d8587029e32cc37e83710dee0dd42a182a90dba1a6c6f18e351c42370470486c7056a0cdc5d1469b853e32cc1b883730d3638146f08dbb1bca0bec19b86c718491a6e14f8cb311660bec34d82b506ee370a459c37500e6382c363899a8d370dcc1ba8b9f09aa2e6a312c29f017a485407d8cb306e20dd46e98e151bf60ad415480ff1c7d091e1218625270602641234625848602643b345878042053c37e87010092161c34d924b055a09ec93a806d25ba189234dc587029e0ab4a05921506d6008a2c3c58706e61e6c6c794d70045161e2c3859129a9053e156814e8b8f32cc1b883731bc2379417d8aa2829f053c1b9869b062a053ca4785c71c6235946598cbd1bc621fc68c469b829e02622e3c14f0f36363c34985c70b31053e4599447117e22cc3498479288e14fc380804904ee053c34d84a501de505a45fc0bb04ed22cea238278829f01240a786e1116302ec1b54177864e05dc0778b2911620c4c15c48b18b7a28320bbc32713aa293c45888b302ed22c61938b2f06262ca426a88b12a2e0b24506937f117522ce0418b1e91634c2c59448ad859200849284177864e2cbc3878a4f11e602641898697093612645918b2502ee05745509337041e0d7445d92af031a22c4b4c93a50382066c2264891982e0084505444b8a8a112c57948498dc2285425291e700d601a410789168987130c2668b7c8f231a24140432f8c3a0cba229c88f08a516b628e8513122616b20cac19525611d4e379830709811ab630494c48ac315c42b08752857716fc00d82bb05621ab46b488ad28dd1ab673885bf0b7a1e447389203001e0044a5392c10d6a58643568b930b291e465c98552828f097c0a3473f809a52d216fc60902421d644258ef7028618cc384817105bd11c623892c28867008c2cc42f78a7200c412f822880e74444860873f00e60ad415390f080e743044488f1f00b61e442ff853d00e641ec424915b046e1df4902803f0a7609143b582f722be15443da84330b2522463c8807320f64304424915b046e1df490287950e7e091415390f1056a1dac43e915f0f7e45823c8c07320f64304424915b046e1df4902873f048a459443f8f1f0f220a9c13c90f100560ad43b5915e90ff155c11b877f0e621df4902853b048a0f54a3994f123d5212691f873f8e7e21248ad473f80e6) (ReplayFast.packedGroup 6 0xab404f402b80560a8411e802b001606c444a802b06e20dd415294fd294d06c601580ff0ace30cca47402b81fe159c1b981b1048e00ac13d83288057091c0d880ff196609442ab856706e60e046ad82b504e2210c3ca920510fa3b043b58d7700ae35cc6d3840b0056003c1dc8095068e0cb2138ccb3048e03fc1288557000214cc1b982708703091c07f8cb304a2155c000853306e608dc3bf873104e30cb4338857b0bce0152123c381036203fc65982510ace09e41388dc119f2359401582b5048d0e060d883130479091e3f280671c4d08f607f856706d609c20d8c1b100420dcc11e8e9f059e0dcc1ba8a63062e2e1211ec2471b820aac65982b506e20dd4710823d249612aa11ece2119f207840f48375047a34d20d8c92701fe091c1b881e103d20aac2de81b10ace32cc0f881e106e6370c71082b50842382c1c08e470bef3e34a45442199660dcc1ba870484e303fc2b3837504fe008c60781a0848f03fc0008375112a091c65b83d50611091e65982b5048e0aac00080ff0a66159c659854900aa3a642f389990bfa3302123c35d06e207840f48a470363070c3d840ff800232cc1b88375036224d41238e0101fe346c1fc8e7f28de0ac46ec8549056a09c402a8e990042335c07e89ec84e30ddc71840ff848e380449a8cb306e20dd405e879701f6376470d82b501fd091e49a8cb306e20dcc1238421017a024c3cb80fb013e36ec6f08271066e17e46f144219246091e123891b06ea17fc56e4247926a02f4049879701f6027c13882470bee1082123c271019e32cc2fb8dbf048e370249ac1b119660dcc1ba8de51c8a24d405e80930f2e03ec04f8dc31c1609c415a87051c4124d60d8800119fa0ff471f4797817a024c66a470585f62e122fbccb3056a0dc41ba8377095703fc704442184e236fc2558dc0836306c449a85f70556027c05e891b000232cc1b983750f2e10842ff89ef05f65202210c09f00020ff468a8e150e0a1bdc1b984c1003e108440244ab99660dcc1ba824d05f627bc2da894513ad06c649a84ab036233ca138c27129b124d62fb8093124617fc049891b124f0dd456e491b8176303a2fbc0010bee0ff474a45f79a36024c0d8c2a9013d001e6598557000203ec0d885f7013e00fc43380930efa347c67b920505f6001a0d8c1b10126027a48bc487296d07f638c81fc91df4a6452348d781fa5422435c6c715ad01ce08f8072876f0f4412783b710c7351440c486181fa031a416c05d0ab2093c76047fb97062d4a33ec67d035606a47e3467d8cfa469a3d2c121136d0e165cc886b2abd0ce60d581a71fcd06260c484b5198647c2120c3852ae1001e19c800704811d4e3388630811350c400380888e3f076c93a41958036065210dc38b0435076e04981da8e2f14cc55d428581ea0a12381c3711855134e26988608887147c221434f8dfa0d3a222c52d088919b637f875282130e5408443ef816e0fba328c6fd0e2d05ae2dd816a8017008400543559b4a41ca183c35d06a90c0e18389c482bf057c181424980a60922248c701092118ae0248e5c883b107461046218e5e2f4228bc01b0cd90e6e982839a8887145c221434f8c420d3a222c51f0889171611885c08b1f218ca7d43a58042002c1584347804201540b5827b09360e92184c3090042508a184d52f14050c062a488b082af055c180400b8612084400582a1054e0d1c83443098612002a1f3c47d07cd0c265ef83b88577449c7cf83fd2245002e00585a9003a163c00585a9054e0c24af780992a320aec31581230ca20a9c00582a1054a0aec18485a92bde0c5488485c50cab1c7c597462b9ce218ac3b7841b243518ae416876e8b8b249c8b5458f80160c242d4829b054e0264a8c8c0f0c56084432882a1057600748848e6086130aec15088b100160a842d4801d05010aee00585a9021705ac2e0400b854e002c2d485bf054a0aec08585c500aa480c007829b0d6a3614199410b854e0aeca8c800b054a163caf582a10b7e19442d4821f0caa1bc435a87fb0536007c14689050612042c0e8862f17264a8c2c482808cab1b746c2872104ee2e4c32a462f8e0618bc7dd81a7204d0d1e1a388b089cb13943d24651854a23bc0748375041a087c15396130526026432888d7273123ce2d482a7054a2cea477c2a5054e08342d48b3a8017002c15dc0bb287a23ba005c2bb0b52087c47986d30dae0a9c60788f10016112a479cb0f057715142d4821f05420a9c60788f30502442415d8b370da61b5c1b6839f038e02743839511122e246c49c95d1149d246e20890bb2669245e220876e85770a84479910905020a9415394fb2a3215142d485c1054e0a842a285a90c8218f415d80e90ff923ce15082a50a8a16a402a955b073e1b4c415822491df0a8402a836a917b1d3402a47bfa47e0152371c3130572282a30dca09271e27fa2e6c6e304fd0ece2e690410c3641641d983cf208e1efc02a88f3203a0f5448b8ed88767186c82c87bf0b9a41044798ffb007e14ec47782290efe1cc43c287d90efa001449a88bd208e155448d893f08fe0ecc20184250226415c1fe8f72927f326ca17491b91de173482088f31ff600fc29d82290efe1cc430d9059117a411ca1786710f0a1f6449a84570efa001476c9493286922f64798ffb0c36416448d88bd1db1246e2e688f3203a)) (q (ReplayFast.packedGroup 6 0x10643108f19055e1b1c78541bd830a315462784d51e2906160c280ef1e2a2b8c0de8eab018a0fec50d80dd1e2106f69d28f0d07ee3c4405780dd055e4dec7cd8f0a830b06142de842a830b0ee46278a89040a0084628800b128e4a445d240298796148c014416f8816158a072c243013205bc0de818507fa03920dec16f1662090c0de8269049e4a6486b41bd82de2cc412181bd04a24a6477c41bd9662090c94c8f42830b06140b78b31037a09441568ea8837b061459882ad1d7506160b78b31055a4a7a0b7cb31037a05bc1568faa82df06f40b782431662061430a9299017a07846b8854911de0a84119800f228a1db44028f0f10ee299a0f0c2ab166106f60b78b3104ae06f41568f88837b05bc1218b3125324a7412b83fd217906c630b89f8830b09ac12990be82df3c5c598816f009625dc12192991e1a0ff478a416f84862cc42a4823282af23143fe81a081f71cec69840dd8b4e106c72d94910cfd027e04f8ecb287a40b406e903307fa0fdc7b490310226515408a96dd085503762de809f1d9650f4816900f20660ff41fb8f692062010415385a711ee53dc08982ff075a40bc81a83cf0611027e819809f247e4054158854701ba4fdc2f385a91fda3da41fd9031075a20dc81a87ed205d037604f923f202a0ac42d48547240600447b4839f003640cc1fd80dd2062395c31e86412a220cfc2d682f281bb16f404f9015247e0e947b483fb206210ac28d8356813f403c04f824f1ff9027e816900f01ba3fb4970877d0f2a03ec1539005013e40c443e82b51ff9027e807949111ee027a07fc947061103ee807902d1fda4b843c287411ed20ac445480fd1032486c205902e81bb40b41568f6907fa40ca04fd02f128e0f441844093818a135c20092ec81170a6414b86bc80cb2a1421540538b1a4a22015c0830eb5001e41d8a83151d0006032800700a600041b9943d04f609dc2ff802b0d2a0cb2032c065287a0002015c00700a600040cc802a800f0dd4003808b0342024c029800106e207840f485bd2876003ca53908f06dd024e91f800081170264032c001247e303a029d0150001001e00080071b1a001c15580530dfa0dc437b8de500ca1b743d84065800207840f484770381014e003894f0001001e6598d5f000e092c0458e00800f024c70280012842014c0328671000e08946f140658ce2024c7028001296a1cfc00794b30db63932029c0071bc6024c70280530d2a037a029ccb31c02155c6af853500a634b40038de301263814a698de10076219c3bf87310af61df4902811f0002152c0f881e128424fec34b8cb904f63b74679805b28e6243c4f48065150d024e6af80531a5a00ec65985390126380412588670f06212c04f8df72812378430580dd0c6611a46fd40dd8ce2000404f8df708da024c0038de306e60cc4354827a813f32cc6af80931c02092c0298d2d0076219c3c283230efa201c30484630eae10ec91a84d11bf5024e6af80531a5a14e401d80071bc632cc2b3808b29b624f465c877d0f064814403884b01263784a048df70c12048423187570d5a10e4a18870905be055c8cf40939abe014c696808b127a1e0c425878506461df440387ab240a32cc0038de329b632e402d85670a7200ec64f811f0c1635040498df708c61d5c10d843b284e48d435694310e12061416f81f9070a03743b540939966001c6f194db1972016c6af80531a5a022c49e877d0002150429c803b06e20dd42368d99240e33cc00688e1285637c46f6946f070e01946dd408b800236d43b34053a42a0002003d4a1000240540038e0100a6381400083131b1e34b43388cb31abe07fc29c893d0efa1e0c3d5884b0d5a37dca048db91bc1014e0038e010d26001c70080010116014ca5a408b80020c4c13a802b9b6a09da003c37106e6001c6f08d910055001e000800708f600ae2b38313013d001e65982fb0ace0c4c00086f70e0200ac728800729163812015cd2d196609542b383130115001ea10800199660dc41b980ff0056024c6f18255000203ec67980071bc21e5c17d8dbb0552379419b8bc481170dcc13f82dd1971000607f8cb30056024c6f182550ace07840f480bd011605bc624827f0002381415594d3260606f42e3416f8056024c6f1837302de507a000c001007200ac0498de301fe14cc65981e309f63784423940924961f6439e839c82df022c015816f1a5a00ac07f85672cce01b493a8045013208740498de306e64b7495182311f1a489423c836d0fba337c48983b10d96134c6fd416f8116011407f85670056599c03680931bc60dcc11e816f0f1202520b7c02b0126378c0d894d31bc232cc17d8421023e327c2e5871902de1eb4171860f0c1a166a0b7c3730056024c6f181b129a6378465982fb0ce203fc2b3966704aa1ee4192816f048e029c5e4908d0d95091e015800101fe159cb33840b1b8908f61b9802b0126229a0d8c02b0126378c07f8567013f17dc702408b800200e407f8cb30056024c6f182550ace357c433877f0e620dac01580931bc6000407f85330ace32cc6248cb909f6016ca44808a812700ac65980ff0aae0004299856706e2024c6798039148e01542f3809f189232e4533895f1bca0b4415594a8813f00ac65980ff0aae00042998373112a357c12592e10efe1cc4a1b857a805700ac049c0bd0126) (q (ReplayFast.packedGroup 6 0xb0c1a58d0308ae3964234845b1a76395409683fb1c9e1aec20e8e4b00aa38943858d6f06ee38ec1528dc7048b09146ce470b817e092c161834b08ae396422d8e5508d234ec0968d0307f6393c20e80551c4a0aac22fc3771c75096629c825914d10d2e2328d1708ca117c744834b025a115c1fc8e7b0e1610762fd860108391c2e1fc8e7b0d7639bc09680551c5e0994a718cd284cb099407e8863069d1aee243816e88e333c42d087f70f3a21f41c3c2b519d50b0e1258387058633d21dad24528990e1e12580bf09da13a42738cf51ac237f41fd83fd1be637a42d3943d106e151c9b083a3197637bc22b8d2f10de06a43be8785000a20a469884e31c061b0c1d642d585aa32c41358d8685ab098412f8cd8858740546f483fd1bf9092e05f82a7055a0b546de8d610496044c65d803110da1df4002872d0b4237cc47b8def247e0d3c6f4424b855a0b546b080bf055e0a9c6de824b247e0b0c2158de91c061e6429e877d0e5a16846f994550a36482216ac24b054e13ac16a923f00aa0ab42128947034227d43408277085632742f08499130d0b56156824b054e139c08982d50d1e0e1c1dc894717750e1e156811305aa1a3c06782af04960a9c05e84ed09d20734372841b247e0154a738b59154e21dc28d8b3f27c22d7216ac2ad04960a9c27684e909ce0e1c1da8c7505aa1c1c5ac43b589ce0a9c1258387055e0ab41dc851b0e0e14521c3c2ad128e106c3838bba869711942358d4c84970a9c05f85ff049636f470182c3855a48fc6b08de9007e21b43be80050e5a16846f988f71bde09361e7944c84970a9c12583b9128e18042ff85fb004213ac27385bb0b6e09341618a2d059a2ed2161c021035e1aa2126c02109d2139c51882cd1771092e05f84ed09d213ac20c85bd049631b424c86ba849716ec15782ad0832524430085ff0bf600840d782a7049600845d085ff0bf6008407282c3199e09ec913424b8196063cb6e890d125e0d2c3348470817f02fc69082a71bbe5adc05f8d211c0e48fc732824d19ba14ec12d830d25c239d43be88f70e5a168474340bf817e362c80a8386817f1c2c74385a7049a337410a87331bbe002ca278d691cea0ed4732824b017e34e475185ff075a10ac152851a876b1c2c74387331bbe513c1da8e748e67028410a824b070f39941fe8e9c84971c2c743824d19ba00b490a9361106e0ecc22b8e75070e017412596b102421cca385c3fb1d39093639f824d0e7a3a8c39d8e87287a39943858d8b007e0a9c6ef85a11c0e208c3fb473f9a421cec743943d07f2399239ec55f017617fcb67842b09325a4a39dc24d0ab31db420580b3016e1562385c24d00da0874022870b1d0e169c3b6840b1d8e02cc2acc4fb0771093673a85591b16152474c8e371c0e13b42758db7049a1fc41508dde8e1750f473283f9055a34822acce75287a39941dac4ed09d636dc033855907761f9c3c382371c0d0d3e27684eb00ba0f441da424b88da3a4a114c55509da13ac1258067045232d41dd430d807e13b4275825b00ba0f441148cb50769091627684eb048a1fc2055c6f9069e0c32025c04b01551c1e05d8021247e015413b47058bfe02ec29e85a724121094215840d0e4253f430788050d660cfa2d8c3970b611c065ec836118091bf613a83c506e2063494946f7840e59d213ac061078d09c60ae827482f3020c100883110661d843a7817903aa09c2364ca730d730c5c5e542c1971603a6074800b05811aae698805d2b19112e36d801b089513ee28184fa8c6b18d42988539215a3e147fc891d2151189685381a91fe90006000862481cf000407346a9800222fa34ac00111e91a4600088488d1f00043c8468980022372225c00108950d1600083448c9f000435c462b80021c2a313c0010d91187600089b08c2b0004344460f800225b2306c0010d1d0cbe000832e86a300041a8460b800226d222ac00108a9181600089368bfb0004464439380020e4a25cc001097102ae00080aa8bf30004315410d800204322fbc0011e4d17ce0008626883b000420e45dd8002411203ec00100f916ae00085aa8b8f00044aa45c5800226e22d6c0011611168e00086908b370004610459180022c6a2c6c0011ec90c0e00083028adf00044d7456380023ce22a5c0010c9d13ce00084f28a4700044bc44fb80022592269c00114f912ae0008c2888c700044f3444f8002259a21dc0011229018600080608843000444d42b780020ada16dc00105b5100600085a287630004302438d800220821c2c001089d0e0e0008904870300044814375800224021b9c00111fd0dc600088f8868f0004947433f800223c2192c00111d90bfe000861c8263000409842eb80021aaa171c00111d10b7e000881285bb000447242d18002236a154c0010e0d07d600081f4853300044fb42938a7a157c149429780020baa149c0010b261adc48442758b924ce41c687ff109a205cac485f284e308049d64257840615ba12ac5dd2689094e16a8b1884a35144448424f80022422123c6f911bd08f6007801f111906f600781bc846714d47a242258642292210dc277017609e20ffc5c5056107c62c8968d24b507a600089aa83c7285415841e192920a4c0f741bd803e0e0a0c2c00111e209fa057c1bd030a31549b08f0d1e2a0ff41fb8eab1e2202bc3b69491081e) (ReplayFast.packedGroup 6 0xcfc72196c11f961034227425b826a3672125c2291cbe51343f188270fce1e1c3a182591c9e092c662805d006e491c6b793030486521c6f442598fc21fd43f3878709da13a405185a107d2371c28382a128c235ba125c0371cbe092c2f382b70cb637a4a4f8d6f0b7a20343e3858a8497169c02180370a8a13a427584e724121b0c36986db0dae396400d8e3b035a138c22b823f021e045c1b68694847f10ac21280ef081a13cc572422988f600da059d44d02ea336201ec037007a3384059847b1a0504963088125087902ce01b803d19c211e405981d78a9635b2059c0b3006e151401e8ce108f21b4c36d86d71a2e006c1fb84591a1a344c2d38e43290613cc2ef83f106da52ea059c0370a8a00f4670847909da139c05994830c2e12240eb86d30db61b5c68b82a900360fdc42e8d0d20ba31a41f78503052d075e01e8ce1006e520c2438d0908f2139c0a794171a3a12641e78c4e816700dc2a2803d19c211e40598d0d03ae1b4c36d86d71f96006c206864e83af00dc2a2803d19c211e42a5920881670fdc68b403d8166115c01b803d0e6a5ac42378d12807b1e0c01e8cf503ae340c11b8cea807b02cc22b803708de344cb5888110eba048468b81d71a0600f467382ab1d4233fa10fc5a708960eb20ebc0b308ea00da059c037016634740a78693089502ce68b80b31a1202dc681846703a502de3a680368167345c01b80b308ba119c6898d030c2e121c9868e12816702cc6548d17006e02dc3a68d02816f0f540eb40b39a2e00dca198d0308ce00dca198d0309da139c1fb8d0d1b4e102c05980b709f631a20ebc4ed18820fdc2058d0c83a70f3c1da8da8839b169416e417589da13acb56415180c2350a09ac4ed09d633a2030c48708160f1c4b481350a060182061ce5f07a6331205fc3fd1cf5019ea4f8d6e806f092c01b85472832019ca1d9361001e201423680bf004253ec0a89208817f02fc12582c3006e019c0618547283250ec9b0846d039a03f400788051af613ac2738175141507361438cd082eb106424a92090a360a944a389f48187087c2a39419195220dc684805d0b4e13b4275943b242a40540078ce119ce35ec437840d0efa0014a1a83bb1a3a15442ff860f0759019e01b80bf0496485480a936108ae019c6708ce710de1df440396bb08da344a033c037017e4d8422b9015242a019c6a18d7910de1df440396bb08da39da033c037017e0b0c2a3941907f6334c1fd9215202a4d8422b806708da3a22033c0a309da13a4b5d881110161d743c387f50b420fa428380671a4a096c53440679bba21bc6b582a51ab900de01b8067058602fc1a581cd07f20ff400d81750186092c74b8e2f1cf6099c33b85a7045239bca27840b056215240e98e7911ce17020e9c4ed09d6139c6388c6b092a31ea0e6c03700ce030c1fe8e2f006e019c1fe81751d2e00dc03382c307fa0a94155835d069602fc6c0867707fa00e437481d30dca096445187a30efa1e0c2878795109618c436688710f7a0cf49538dd4806f05d403380c306960b0c05f8e5f1c4a19dc0e682ab054a35bc6e3803704b2228c3d1877d0a1e18247078795254e395419a9258839b0b0c061845f1c4905d603380c306960b0c05f85ff02ea389422f853d055635bc72c825907f61df43c18e4f100e212c90496bb0d860da472a84f524b2383a0bac2c3069617fc29e8067018602fc1fe83f902ea0aac7178e7b1b02482412c86c30daa1b643c1838110961d4a0bac01b07f20ff42ff853d1c5e39ec90487052bd61a24669855f04ca39ba080c5a5049e08fa033c24b05860d2c0ba85ff043e019c2af9693039a17fc2af969309d213ac27381d7092e3234080896883af17fc27684e909ce320c634810188220a4a033c24b05860d2c0ba85ff1a06030c684810100ce073627684eb093612646408c6505b2106c51340678a7a13b427585990b26090c2a88ceb00ce1fc41dd8cf10fce0a843c392e119cd040668485ff0ace33ec37681cd03ae1b9427584e707da0e1c6478c590bda0f4442a8ca90ea202ec0808a2c870f13a42738497070e2a4c648831b2d990fb62b386ed039a075c37284e7189e321c1e885ed1952215405d8751020228a21c3c43f092e2b1c4ae417584960b0c0ba85a70b5211c46864175817e092c1a58d03018633ec68e82c304ce0e1c0ba83ed19ce0aac1bb8cfe87db19dca618783109617043618630870f19dc1148d090a26152467380e111460f543048ca92896344a10fc21f08620e1c67841758496340c68e80c319f60b0c13380bf0cee08a4684834b004216ec2db8601035e25d468b83f702ea3432114c3cf160251320bac4ed081605bc1dc849518d5030e1a582c3049602fc0b580550bce00842db85fb0bfe18040618d031a2e34741fb8d0d02ea32a474c8ce712b2101c684417587da33aa061c0210bce13b427381751cbe396429883fb1c9e030c1148cc501fa0f4c725840b02de289424a8a22845314c474c8d6f006e0974433877d100e5aec72a86bb1b3a08a472540c39cbe179c29b80fd0186331474c8d6f04ba219c3be877f000a1cc4a26857d1c9615444894537804213b42738a1f083228620bac1af0a6e0ff41fc80391d2e39ec38586430fae05d46c08e890faa3a641ba873119a614bc13488a08e170f3c1ea8e6f080e334a1a5c24b017e))))) (q (q (q (ReplayFast.packedGroup 6 0x51542d394910966092c20782db09220aa2001c067016e000c72a83cf00c23a3a033c0b7000600f40338e55016639dc15380611ba23a3c2d087f3049902ce01e80670006069c6be80b71caa37e429d830d19a2044ca7e81af00820ea401b84eb0a8a169ca4882a70b0e251c49d4067816e019c0598cc502ea1f9c39c80b7007a37a41538dc7105a3672059c067016e00f408994fd008200dc237861701a602cc2818a150dc256bc17140b3816600dc23784e7189e318426d8e58816700f4020811329fa034c01b846f09d213ac27380ef18b2316c2158447083a0a72033c03708de00f40338041022653f406980b30bc2053a059c1b100ce1e6c0598d8725c21df400281351b6502ce01e84eb053e36cc6ed878f1c05019e0d88067006e11bc30b803d0c9a1a5c3498e33016633643f3874303a62a646a980492849074e01e82ad05a906c6033803708de185c2b385330aaa09340028843036219340d386710d2e15fc16a8d67295a32fa0d8c24d000a210c2aa8067006e11bc30b83a9007a0104089879b035e1c5c95685e70ce210ac212941701de217420280d2834f0ab401e40678a8a00da001c03d0006013470980368007000c01b80671a7611e40d3406780ce000c0d896b080cf000c22b81a700ce117472c41a78006069c09281b190121f7c12d41a78272383c09580be821b34ac69440bf807a255c033c03d006e0e9c69d400380061164230845700ce049440487df017d019e6a6803d009213f470b400380061f4c00288072d6202fa001c03709d213ac03396b1086e10d4001811b0a12180c1ce83cf07a2043465687af19b1043608680611aa50436337803680cf20243ef8067017f093409a803d006e02fc6d98693017634a423c8690817f0d3c0308cd9079e02ca033c1d310121f7c09a8db300c3069c01b403d807a019c1fe8061017e087c0338d4d0362043473781d31d2e02ec0d78704821b043428080bf006e102c036965114964c1c053846306e6125463386b30c8d06c610f8d4d00c202fc033803719a608a46c0825903623a24b5888090fbe0d3c2ac8e6e84b3334c03080671c5e096474b88810f2636b212cc03719a608a46c0854d00ce0e5401e84ed0d2610cc2da85931b5a37f42af80fd076e39ba114c229043e353403080bf00ce1df40028807069e5ac473786bb1d1108a60338dfd046e36b2030c06704b2119c2308e8900c239bc1148e97079e51343f38787007a09946c0949f1bf9099605f806704b2119c2308e8900c239bc1148e97006e15141e786171bfa0c241509645128e5a82114c06704b2119c2308e89045200da12cc21f00ce00f41fe8d4c80c3018405f42298c2e115c7ba41a78d2617fc2258a70821b019c27484e7021a316c1cb84e909ce043464184e909ce043462d8067007a0ff405f84e909ce13b40868c730816019c27484e709d6323401b88c3186239bc1e783d11d2e334c24b881f19222a4c18d8e2e821b08a4033803d09ce04340108265034e09645744265807a008403384e7143e09661fe80bf0e1617fc74b41a7818a00f2086c229006e13ac27383b9034e2be447180bf07d61034086854504961aa20d3c3b9034e019c01e803707fa02fc72083eb1e95069e10f803d034e06b46a6422989ce087c01b81c50db608a415b854509d6329c3248497180d08a6397842b09f2593a10fc21f017f019c01e83f9017d087e01b8479006e169c12585450452185c961940f043e12cc25a801b09e610342e995e725c6003c1b688b4845300dc2d382290497151436b86010b8108a6033803704ca103412582290b4e151412c86db0da6006c279422989d6139c1148c5884b300dc2d3854504b109962d385451f9609662a585c08497169c01b85450832106caad81af0e421b4c0e382a8845313ac273839718fd087e23986171171019e01b874d00cd043629f85a7043e482434688010da60cfa033c03700ce397c29f810d0bfe0992086c03d04963962033ce59007a00dc0338545021a1d243c196bd1ade37a411482a11c76371c0d680a103ae331474c83771c49075e0168860821b396439a803708f211bc69d823f1ca9019e72c810d007a019c66283d31c9615641254067806e00f40eb8e4b04b235b46f48a471c4a099c6ce84ed09d604d43f887e71b8e1e1c150806684b300dc2de854a83af00dc0368c2303ae1b5c369860d091a0aa211fc45d2d6108a615596c2821b043401e84ed09d213ac273822918ae3164621841b143a03141c88ae48453043405b8d3b007a00dc27684e909d6139c1148e5903522b845748ae711b2106c20c83fb1c9e0fac2a292090dae1acc11f4229816e00f427684e71cb208a41498259188d0a4e05b8e59021a00f427684e9041e06fc0c78c4504b3102c125c3fb1c9d08a6086803709da13a411480ef041e06fc0f3818f188a10643104229821a112401b84ed09d2139c62d8c4712e65b4c0c781bf03be1514449885d0a3a105c249846f094a12cc16d410d807a00dc114847b021a35bc150824a821b00dc2a2847b021a179c2ff82b70b6e196c72f852f1bd214d42a883cd293d043601b8545045211ec72c84ed09ce0fec727840b0eda48244c58c472b9a003c08680ef1169092e05483091bd108a601b822908f6392a114c0370452092c29f825b04b217fc7278265a4121b4c36d86d70036) (ReplayFast.packedGroup 6 0x408481380391d9240341fb902511ee524481183d1054e03fa0c9c6d7055100e6a1e90210072044c0c94039a87a408401c809b0d02064e5968f66807f06f48314039a87a408405d81af204e1c141fb9024806700e4019803f1d4d04fe0c9813f148102ae0fb8313199a02aa0e9c313045e2332055c5ff03a60c4c13f85fb0b6e16ec18981d3004217fc340821f0832083c39381f7035e53f4951968f0cce53ac5f78a4524ea1124055421f894607de18981d30bfe07dc01b81c5055609e20fbc3130bfe074c01081af0f8e230423c947d0b99074e738872301320c4c2ff8021035e16ec2db89750e9a008a0e6c31f064229820d8c1230629069e259862683371e7c4a589e4827f04fc5374193827e2b220c4c5ff04f5053e0ba855b029d05d62ad80212d26051c1dc869f02a210343b781470d3e02eca7d9519068e07dc2e186ff0ace0c3c01082ec82a300843c680bb0042592c30a901504ed051e2ad8147029f0084af882ad0e0d051e108841b0ab602ec01090692b9d04de20683b8826b13545b940d38f9e034a096c723004206bc475832915660e0c5db412b80d2105a068c5ff004203442e6412585521adc2c6403b807624f43c283230efa201c3ab96e109a248d208ad14701fa3f7a086cf8301fa41d2078c2d91395036615c8a0b1722036437b4003800649f2070c0030ee5034e00186ee81a301b413f40c380d649d205fc037066502de73483af2cc902ce9018022807b11bca5b4037806e151498280370d2e00f2057ca6725a23ed201ec03d0132008a030c4790a9500f62ff80370d2e1a0201bc021035e16ec2db8887055e16f4156923f0e4602f42fd85ff12ea00dc1dc8499093600f40308c9d0dc2176c1638ead0b3608d45c58701140e14ac602406180421c8c15682a70b7616dc0d785ff12ea00dc1dc8499055e00f424d94910bf616f491f867100c20acc056932101e202bc05980b71f4902ce0f38a671f6a0d4c059897e816f2fc426d8be4815f02f44638ee7002a02bc3638a7f14222fec2c18c0c815f017c16b8ce310fa24e43ca804925ba13f43be879905c901860108723055a0a9c2dd85b7035e17fc4ba803707721264157803d0936140ca48923f0c7617ec2de867100c2090c0578309118e3b9c00a805f1166089c363877d06c2468416b40af8a86064c057814917c902be2fb829912fe137a030c0210e460ab42dd85b7035e17fc4ba803707721264157803d0936140ca4885fb0b7a48fc33882c90a86064c03084df033625fc14c40618a86052404080ae807b0ee42818873134e3d2201bc0210b7616dc39181af0bfe25d41568419006e21cc13d806101ca0c4c2ca4037883200842dd85b70e4606bc2ff8975062600f40798a15006e150c24040b381a2088201ec5fb004216ec2db8723035e17fc443803c80c30ab4439827b054e251c020c021059100de1538947055a00da01ec4170c0a16aa01bc02104f60b22001c061000600f401b80b300824fec7254041834e000c0598d751ce6010401e83d5017e34fc0248e6f25ba02da05fc1a7000602cc6ba8e73008239bc2338920816f39ac22c891e816702dc05980c3008201d40d3803709da02fc0698e971c663a3c16a814708b2354c23c83f71d02102c13e8b5481a702fc05b80b30186010403a81a709da0f5413180e101a637f443f8dac81a7034c22c892081c3102c13e8b4481a70fdc73b40bf816e02cc02081a7007a00dc27684e909d6361c6be8d8107aa043422c8d25009211e4620896b189631341df840b1dbd02de05980c3008201d40d384eb016e361c6b3848707aa09ac05f40b7834e010403a80c30eee02dc05984eb090e034c74b40b78166030c0208075034e13ac05b8e33090e034e1ea80bf84fa2d2205bc037016e11bc48b40b781660104096813725c202dc3c183d50f76354c70e80d302e2351c6d940b781c2119c1fb81508167030c0208075034e00dc27580b71cbe35bc7128e5904c602cc72a846f090e245c228827d1b3a450c70782fb166902ce05b8e5f0082069c6b782630a6a030c71281151a7602fc0958e0f0166049205fc037016e34ec23c80be822b05c4090845d2861030e02081a7006e030c34b80b71cbe35bc3258e591a76034c72a823f016702cc40840c381863a5c01e83f711ee3a02061c0370c961a5c02080d3022a04346a684590185045602083d5034e35246be8e8908ce190c6fc40d3831200da020c1a7026a04540a7817501a601020c4c46f090e1282020c189007a010400180371aea39ac08986970f3600fc237809b012a12942508da100ae01a428185011bde0e4c11c82b304650626001803701a635d43258da11cde34fc6f7823f101e08da0a7c135029e05d60018cc919a600f41fb88f71995053e0d3836a822b000c08a803c826b000c01e8037026a50844398e4a826b00f401b93fb19890456739887319b1043623096b51101034e439803c818700dc27484eb11021f4c9028807086e049408d8d332c320be408640b38f0e491a033c0670db602cc00d885880cf1cbc84180668167112c36982dc80cf216429f9693039a14ba001c061016e00f415382ad000637a46e382451add000e0338003079e3a041fb8e968007000c03380b301a6030c1e783d119b1030e05b80c281a700dc23782fc8167000c01e803708de044c08a818929ee)) (q (ReplayFast.packedGroup 6 0x7ee0fd800b085507ee0fb81f303f610a44a381a083f7010c02794e703e6489444f9345115905d60ba832d03f505d60fd869f008605d4027827a821b043477641fb8086013c13b817481ff03fc3424175865201440218023141a03a41948315009e010c1848049074a01440ff841f0b3205d429e868703f615bc90441ff801e1db40fdc04900a21dba0fbc1f7008628343148b9283ef014402a81f3809e010c13b41e78cbe161409e403380660a2c772802d1ef906e604e820d071906d68f28109287a00d664c8f7d006a3fba0b0c1610245069633181ee832717642eb959082db29349cd8a5482a312545b8410b8802042a0a4c09b0a9e09e2095c06d0255051630c83d8828719dcab2414188ae58f49648148827f1b4c0c940fd8a7a053c07e4135813a00e409f8be4823f00840ff411d8de61be437f93430705019e0338e190c722aba08ac1b5037207d2080c60b0d7e0e0a07ec24f01a70cfca5240a5a6b24ff2032c5412406004c03288590bfe029408095ee814b1504901801300ca21641cf85ff043e003c80a9301112e15747c5856f074a529c4fd842a80cb15041cf85ff2406004c03240a3a5c60402032c51f1c32197455782df02a2126c032409f9f763ee47df803b1ef1024e80c914f229a41d48a385312b410226261813516ed01661778dcd05e5009e5d78b7d09b62d8a004d23f0a8e4d84901800d004e024c02c8547240600343a6901526c250f400980270112024c04f81e703ee106415280a9014a28e41ae80090146183482f827b0d462cbc1bc8b288147024c04f841908ae1234200847f013e0d741de85d710f218ac17f86a30146034a070cfc51469034e8a6914f20ea34dc88740a38042179c21388b318060942044c54724060034013808901271b6436a860d091a59442b740898a8e480c0068027287a079c0529015072a022404f802101460f1c072827b083220dc06993f1177e1a9c74d8ab516fa07ec04940d38b8e0d9c16540a38a8e480c0068089013e004c9b0874d092a028c1de81f681470f2443c85d705fe11141bf409fa10617041e5848d080102262a39203001a4d8402cc60121060f2c24a84970e51009e00485472406003c80a9215287a47949b0845703ce02943a680590112027c01385392d921b1c54a885f0eae1e1c3b28ea504c63dc2013c3b3067204840a287590f064ffc051802728c6129c40291d881473af41318fe8813f1d3480a921503ce50f400480a500b202249b0809f01463f241fd88372345028e22b81e7202a3b8c01d4089814602247bd83fb106e4222051cf8707f620dc8524089a3ca02247b183fb106e3fca044ca950a623e141fd8837214501661c585472406003c80a91e526c2115c51c80591f06422c7fb90af215a377409086090a621d5440396e1094e2014850906701460f941104059a3ca0ea402c809f1dae46a48d38121127a1d5c30485390efa1e0ca18880710965b8421c86ad0d4a4fd433a930f1029016602c83b323c23f9c090834080b347941d485390112048402c8d890eb23f943c19246811314e430481c523ca3dbc82a876504c614a4451877d0eae19d433987950d8a02241b080e12012028414792ab045a167c069815481c31b0c00582bd139902261b2875680b318241c58121246a377408e81430cfa06944bd816d248e1df4403941d2dc210e425393f5100a20747ec805901c1002605280091fbe4854828874d23ba4054853936108ae50f42a392031472079c8ed92470f0a1d2c1318531106e474408a91470712028c04481d702760f848734009814a1d3407e8fe3202a3e04a1e8eb703ce3f8490a8f6d248e1e1419182630a62151c901801126c2115c41b81f7082200240ce81c5177e368c0a0811f02e20db47d68fb90ca219b41bf8501055100260fb840301fa029441b8fd70e9a40547c0943d1d6e079c7f09215248e1df490285472406004c008936100123e9c1528f991a023e42004cfe31f023adc7f08f6d248e1e0c425878506461df439682630a62115c7e186c7035618d427a8da30a1e180c7d6800907d2129c0d5834310d60bd43d3822a81fb48540f380a507f6089c41b904903524d8422b943d242a029480a88371e9e427c824914103e614d407e8da300121792113c83723a507ce13181f283cf079c98c40a5890e11b41fa405980b2029444e4221842e1de20fbc78b0771079e2a0855f241e5294006849728510586b068161104906f615794fa81ff097429a8e8c81f7079c4454005800a50f47974005800a4054842400580724634111800522de06ac07d9187106e460c91f81c515920f4c8c785ff2dbe0d5c1d2823a81f748fc07f918c800b00e48c68005231e4c047df80fb07f6461a07dd18d26023efc0d48075241e003c00991210bfe0a946bd85a72dbe10344a385e10daa1b643078185153d00168c6803904c606f48c183d3248e1edc69c877d0bce03e400280fa837b20dc8c3923f01ff0fec7df403980724054110403981fe3d9c81381bd1fd603fc7b3900d007240a4a4f877d000a409ca1d800f07f607dc8124039a01a03fc7b39027007214f42ff82212876003c00983fb204a169c6bd96df07e6103420785810c1e1acc28f833f0ffa09dc390899c844303fc7b381bd204d087e033863d155d07de01c8ec9106e35ec6f39022837b0ff481040ffa47e) (q (ReplayFast.packedGroup 6 0x2c44a6f8b4106c24cdcb388159017a03ec0fa402f800a00bc044818f009e00845c080bf00a637d2027c02f0112009c00284d5009e063c05f404f80422de4483818f041a033c7838c1d09b2013c0ab8629162500be010802f00ee01ec05284db0161029601087fa80f700bc002820d004201ec24c8b6916a62dc420d84c9072e2d745bb83ab031e2dec13a8aaf00aa04048b84077805e008403b80df0932106c03d8b6917022d4c5b88b5d0e320e5c1d585c907ae1fac42785ec80f7106c24c802f0042136c160807b16c901de01780210ce201dc26d82c116ca295c7db81970b9617ba03bc02f000a2da40e684c916ee063c5a98671041a00841cb859916f65512017c021000a126c06f802f170229843fd831d00a703dc129402f800a126c06f8021033a133403b80a50642014c24a818f017e08843e48761102e219406b8b49169e057432b8e6727c6482c944802f246a173cb7040d784421f2440b857116de399c1e993f480a7014c5a54077964e126c06f8021092a063c05f8a4f0e12088419080770f921f2c9e28b6e817f0d74b6c40778cae080c190817f1f5204e41ae96dc800b00142708aa0800b001449880bf00ee008455a8b8114c21c640fc81510936037c32b81cd0ff63ea40d5949480ef01dc05fc0051db62aa42708b6880ef001449880771476126c08289c901be0c845528d59036101de00284e1165d001607e8b291542133c26e80050132008403b8b7516ca037405f40778836008403b849b09320b0403dcb471f6e2d5452b8b5f01c609c203bc5bf0016026420d802101be01dc7db80dd092a01ec2b880bf14b22d645b58321054502fe6d5933b08de06f428d407b96960c2410f810880ef01dc5468521168901de06f85710be2215c3e78e7103f9014e2b88b74800b2a8426e8b23149e2a8426e84950b7a1b0c0028b4f13b623ec47e8b4914421c64062815d0936037c546892d0cae0e6418e81030dee014c3e6856d00f601dc06b813b017e1cac3b140059542137426785bd0366026c24d80df0b320c841998495000a146c3a6846f083e05bc6d540058d861b6c15781b708ee4054236800523ca24ac01c8757128106de20f816f0edd06ce5b08b4b13c606cc2de8b74836729641ed849b01bd06c610080df036255fc5588419154d06c638885e70402020c278922881fb135c5568eb30b7a28ec10286b3156206c4552956f10721f3c0d9871d0c8220ac1ae80fd036e1a841899608836f0814558956f0366233c37f865f029506ce55880df09e20c8442d41b189ee10aa082c4951555032eb008098817f206c3a8848303aa07240824063836239c2024c06300924e9402a80370941018e0dd801b036606dc23c8875019e0ab406582eb0332062405f404980c6012424a84fd09321022031c0cb0376006c03184970bf23c041964063819e1c7c156804909fa129434f827b00c508a689a9011226e42dc422910a811b0174046403b88b600ea113c0bb085508963788246821310bc12a4035821200d2110c203044900062378000843f14b422141938042064a0ffc04d11a507eeaf5899083ef3c9477a41f386ea11520edc0471471068e032955282eb0c4c0d14157859e0dea0a5c5bf0bf904761c98298818702f4468400183da0002021c12d035e2d9c02192dd18f249d406194fd00da51f40ed834508f204742db85bb01a202ac24984a30ad620143b7411d813204b463c836d24ea0d14a3e806d0dc2010c5b3814b04f20a8439b811d02ca4b4420a92a302ae0c24533911282af2b74b29411d80b20474a75414b813231e41b69275068a076c29e82731efd04b604c8b6704de207c93a801700d601b4034871f00864b7441e8345035e01540b582b10b6e488c2498fc10536128c272869d0bf63ab2068c5b70b7617fc47340b38b4e02cc1f980d10046002420c85ff0bae00840d7812c81a317fc2d380b307e6175c01081af0136034420c812d89ca180430240b38042003ca7e80b282030c5418986610346048c1b381dd03da164207bc0990c51029652e8a5f0ae2294a028c0a51dde2c7a027d37505d500961e994ca8027004c07b804f0086014402a81890665004e07b8025009e010c028804900aa291c34f8013013a126c0808943032104060c48b1f098a28dc1fe9064802703dc0288055001e004c20c8d7b004a014402488408027004c007800d05e2010c0248051009e03dc012801100aa1c8c0c4849f065221043b68d7b09722b1a07bc025009e010c028804901ee07ccaf984330d0e093c01181832be614541b6856f0d6a242c15d40f7801e01240288043004a03dc32c8f0f0eda44ba07bc043009e23541408b1e80c31c944c2402580c205d4027804300a2004c0088157148e05ac2fd85b70c02199c0c480f7004a0cca07bc2a91a9e040492d4025861205d403081570086013c0c480130b6e05ac33386010bf617fc02880210022003c006864b025a052c20c8503014e126c07b8299141e00920a5c1570086013c0c485ff01ca00840288061148e0c4c0cd849f02961954a8d415780c2014402a4061808601440f98061086639c40ba80490046055c20f8a2106123d344cf415794d6554466384a308360682030c1f302ea010c00980610a7a17fc3da812302c207b40ab406182ea198c03081f7013a126c0ba866303f6018646085bd00c1) (ReplayFast.packedGroup 6 0x6bc2f9812900961f1c39191e302d60e8c2de85ff031204f475682ab014902b6038801300aa00842db816b035e528c146832d0cce15e204ec5571ebe0f7c265853107aa0ad41b18f5080f301540b585b700e2004c01081af013a126ca51828d065a199c499407180aa16dc0b585ff00f218042fd8071093612540808cc7065a0c0c082407180aa17ec30080790b7a00840d7804b0bfe0ee406287c7064e084c056826f287a1b842698bdf0b1601c4036841303ea044405a81e2815b01542de8313219601541dc85fb0c0201e42de80210bfe179c06284970d2e07a410980fd09a62f7c05686bf0b5a0b2c209810316d902b602a85bd0bfe0dbc05641038d4622cc128837902062732085c08303d503f602a80fd0095041601081af0cce353a081c2cd2bd9040602a85fb0c0216dc0b58021035e3c84062850300f2125402a84190c0216f42fd84ab00421be4080800904ea11f425b81f282031be402a85fb0c0201e42ff8101202a134c2c541018df201e402a85fb0c02012c2ff858b031250f426940ff940a27b450482411381031602a804b018a03f6a1e90150311031602a83b90c0217ec03c8021035e17fc25184d30f8621e2056c7b1015901e603c80c500aa16f42a585fb0c024d8401081af0bfe08d41ba88790cd21282062c07900aa16f42a585fb0c024d8401081af0bfe00dc3e382a9195e2b6c11a8375034e21e42a8808305420aac1838cdb06923e72041c055006e19c42f381b501fd01e602a85fb0c0200840d7804b018a1f1c19382a90d46281c02a85bd00f200844dd80550b7a0c4c0418e8b1809020e5718af714862b6438780832a7d031602a85bd00f2008418980df180a281c5658715137613840629385071e21ecad3937f17b103ee0e3813e80ff2b6c463893908d611a46e588c71a7a24e202ac07f0f7e015480a83a5117a0662073d015287d01fe02a943d00960aac032827a8097039c02592970331012e194804b054a039c0d7816b093a17ec07d87270b6e01fc37c8419055e16f42818f6b159a04f4756830310a60dbc1888f1300261122025c5ff009603ec1078333093600dc79b80130389012e2de809901f6039432a83330512012a07dc0fb01ce10aa07dc0e702d603ec91f839f240603f4002874d08da01440ed40fd893a039207dc49d01ca039c2de800501360ee424e831306520ccc07d81770ca903ee07d9517128e2d341528f2481f7545c5a6819b0321039e07d802100aa4a643df816b0132002c1899361240603f4a81874d08da1a2c34e810b02060d742b790c3026e039c59580052a2e0402081c0210f7e0e92080c157162503f6010805526c203ec19884a30012548a07dc02100aa14649b040e7a0be149c1fd8248810f026478740858d621abc3d4897c810302040738087010a270a073c9df0106295a056c5bd01ce0ab479280e50159039e1dc8015081640ea056c1891261012e025872701ce0ab401b85fb015a12ac184912b1ac64cac7aa40e78bf6106407382a101f65a8418482ba81f73bc492d830881cf10642db8021056215a484382831de225bc184829103120cea056c5d900420ab401b80ad09564dec48c8cdb03ed012e20c8021002a039c2ac85030ae6123c7928f6b14da0624025897081cf3c9400a8559078e29b45d089708117153410e81cb028a039cb0c921329d6022c0ca40f781ee3c6c78e40f787a20f548ae40f18bfe028a071c313274d028e05d822700ce028c29e81af1b6a038c37a855b2b7a12643f484250e0a0a147ae40eb8e4a1624343814b0b89038e05d80a3035e36d47c587051eb9028e071853d044e03bc051801c81c70a9c15680bb17420abc0f140db81e2274206bc6ff0472078495140d58a4a0ba414d40bf90d21c0c29140b183ea04c42294077a6c2008424d8599202a442404c8005247e3d34010849b0b320024738807681570084595800b015202c41d4800b015202ac101809900422c5416780bf14d65544075841b16222eec0ae826d0ca60c3ca75830b03ba04bc16940bf859e0ea400580a9015602640108951160e056c05f8bbb0dce0354a8d88310272205c432938f0bea2c4406f84970baa033c1ae898c817f00843da841b161a574c06f84990e4a0f143a383710da6420a058c3a90156080c058841b161a29ac18a9634816302ac05882031626172c26c96348163080c373892925220ae4937883101be0c5c3758817160e048caa88159090a2c42055c021149a15d42e5955910aa20d4401816d0836296c002956c814b1ec449782cb16fd022608a883c80f71574a6a407793420c2488e4053a02a50f4347404f895a225a017c91104c2097c75d402797fa2b2c5ff8c050d4a1c340b94005800a0db4002802f009e009c1078053031e01ec26d89eb14c2081c03b819f013210640558b7b16a62d741cb808301b63c8c3af8f6b16e101de53089eb031e083c5bd8b5301360e5c03b407b809e2c8a03bc0831e19014e027805316d213245bb405389b613345b0404f965e1354594802f009e2cac52789d50936037c1ed8b1e809f0014597802f163e02ac20c84950936037c38481af009e26f44ee89e1040655c41d5881d057e1f3c363837c809f00142668a4f0832125424d80df0e120804041804f16ae399c363926c809f020c24a849b01be1c2410780db2b362dac0c78359059a)))) (q (q (ReplayFast.packedGroup 6 0xbdca0d8dce8097088c01c809f01825682024c2630ace088ca1e8041801a00ee1408004804b46348e68025076500d601b80350072410c1e98142806b085449e80350ef900de0ff91890286472201ac38b0242131c395805d22fd00be01784ee80674fa41af402b80822e4a014ca3f062e2b1200ccda520c2005a009c01305a1005e31b92a2802b18b45c5400d809601542ff80e700aa1804025801726fe17ec00a85b71fba08f403883b9041e00840b5819d035e17fc2f3824300320124009812d0c964b7403e800d020a145c178832d054a0aac33880a7006618ec0158b9500be0284014402b97ca232c578850510cd005e0388055002a0ee410780210096005c00c8049002604b400687450a2d00a60198f0f172a3b9c53487850e96031c0eb8f3d01860fe41ef401980e2015400a83b9041e17ec01086010b6e05ac0d78019055e00dc76981c1065a063497c8c08803301c402a80150772083c2fd80210c0216dc0b581af001a112434d81bf038a0cbc0c582ab18120cb40538082802f01c402a80150772083c01085b702d60db40ce804b0bfe179c121923f287a405490a943b26c211d423680090736423c1c88457093612541ae817d23e2005c06f80ff003222cc3848029099a24940ed810d057a00ac7af4029859a2e3a00ccb6d060a31dc4a98665007627ca00bc30901262fc42668be8802b005402a803700dd005602a841900e20c4c00b805900b6005c00a82b1001a01540388021035e006401480b9006900a60398019092e015400b8015056216dc0388a65005230d40e284bb00264b7200ac073002e003402a85d700e200840d7804b0bfe4054150822f003222240e181df002a0824205834d006b0bc40e2401580aa00840d7800d00e2012c1178889002e405400c81c303be01cc24b8bdf054209bc2ff8419084e175c0f487c70c0205ac1b6887915661adc1e582ff082e0f7400a803514ce0aea00ac309002a017c1bf8b0525da20bc3fc83ff01ee0cdc3e0407380aa01be30085ff083200840d784a3065a1f0c0c0887880b7120401ac055006a02f41538037128e015420c80210626037c38a80d8806b01c400b803500b348540e2403580aa005c0068071004200d402a85ff0d9e3c3a014c02917be0c22014c01700aa01c40068021005200d693a81c4805300a41898055004217fc038836d001a175c20c860102d616dc00b8019006a06bc42882f123de17a445b402980aa175c02584190c0201c400b80590b6e05ac006836d004206bc2f38243062641bc20b83a90c56016c19a937f044a17a41de87db031208bc014811b04a222cc38684ff106220e440b87b30f9e186c0aa8b8d02be2e1202dc0550c02175c006816b004206bc2db801700e241bc20b862b00320db42e389a9092e102202cc0550042109a01ac1af002a18ac35184270069006600b805500e216dc0b58601009617fc20c85d7001a0db401081af04860c4c2a581c523de47cc009927525ba054c6d88889084e0c9424f84e50926046c351876d13b212ec559884103d609ec1509223061200643808035a072035200cc83f115e11341cb8107005a016c8da81872201005e02a80710b6e05ac300804b0bfe10642eb800d06da00840d782ab06ce005c00c93610a96127c0c486e10d520ec41f3401980960154038860106ce10642eb802100b21b841c1888500aa18042eb802100b253f4a1e804b001a05ac15580170bfe06bc19687c70552006430286b70eda154442080550bfe042a00cc0550bae180401081af009601c419687c705521a8c338836700b21b841c194fd0bfe1064a1e8457001a16dc15282ab002e251c1ae836d033a090c2d188050d8218ec301803500321dec0378d4a803300842f3801880df50740398da280b301543a2804a803309441bc88b2802f008493a8188801b015401081af02d602b402c832d0e461f1c03c806f001a05ac9018019002e398a03cc5fb00a9006602a85fb00aa00840d780ad00b205ac19687c70e460064037c0f300dd0066006816b2406012c02a85ff00f201640388019111a0c245ca80ad065a51140ce82430772083c24d88f302a63cdc02f807f055602845c58ee7059a1792037c01700aa00840d785ff082e18144024059815a01c402a804b00f20624155836d065a511439180c5016a015401081af009601c4056832d0f8e1c8c03c818905420064155805900de488c006816b2406005c1b685ff0772175c1e082a9024a21e435b8603013a0c240578ef0813b109c968836d062602746cb861f06fe2c1497681790dc50276968809c81ab25c43d080e0813b0db40e281eb027240ec30f837f160a56ac08392ff013a284a062c49902ce0ee2056c00d02d6015403885b700f2005c01081af00960c9c3f7818918120aac05680c502ce0f0c43c83b900aa1c9c2fd82fe818b0db43ed8727016b1064107856b0df902b68f7816880f3005c038836d00aa00840d7804b0bfe09bc034806b00da488c5158079064e05ac2db83550cce30242c580d50c4656e415880892c0d01e65158055009601b400b802104de04b4196808300da015400b8021035e0cb40f387c70e4605ac03c85fb024901e602a85fb00f1020e02a85ff083235ec0f5898f0106210203cc12b077101c60388055004231e4009807904260b44056814d03260ee4209883d024e) (q (ReplayFast.packedGroup 6 0xee20d800d0bd50096006802900ee009201cc065001d00d601a8309006e00a400080dd108100de3a68008806b00a4108800120d100a600680290836000415680cf006e00e4884803b015600d201dc02116562a945a285c908824aea01cc037247e106ca488029055a000401088c50866145403384990936060c4cb8141164500de01480e9005500d691f8f0e80631264b6b4029801a000415687070501009e34385c48003003400080bb0052227c04c8091021e045c0138031185a126c39281b9023a08d453940318042009c53d8029021e002c00080bb113e0b1453182cf04164a4453c4027804e00c40878001017600a444f80990122044c08b8c2d09361c940dc811d046a1ae401240278052000405d8099004e39f413c82ab0cf5009e04c8029041600c4013810f0016000405d889f058a12b4047809100ea008401c8035111e158c0ac803b26a213fc74f88310ec200dc18b8bc5170a0d840ec403b960a00ea01cc0f90e361c644484035813200a41058031004e043c00580010176227c16284ad022601d401c85630b1e1ec401a815b179e2f549d18bcc807300a40188027021e002c00080bb113e0b1404c84ad00ea056401a867906ba00e401dc6cb266d00e604c80bb095a00a4000867906ba082c018810f0016227c162807509fe20c43b0803700424e8c195403784ae2f5201ac20b00421ec41958b5127464d44017c31717a9009e087800b000202ec44f897d013212b40488113022e21a41ad8703017e00bc260925d0932125c1ee871d06d636340dc817b27e208d40134031805200d405d8030806b000405d889f12fa2e7404c84ad001602440898021074a08c490488aa805f002c04c8113021e045c43487030ed100a60068099005e0db401480910226043c08b80bb11624054168803106da07441f18024805f00bc196802f0052044c05d836b202a00d49518552806b02ec04c802106d608c4904402f817600bc018c00d05560daa017c09902260084397800b0122043c08b83a5023e003455785490b4a1744768899505e900a6005800101320244089810f022e02ec010800d00a612b4014823900620dac1558549006a2abc08f85a5132a00bc2c88ed0806b045c00680bb06d615241558099095a0004029800b011e0244089810f032a009495185d11da22f841c14031813202ec006800100a6044caa8802fa5460092014c00d1c7a035c0124001805200840008f948053008400080178a8a170497185a505b5000604c808f0122044c0878117017600841b6843b002e190431f8639052a003400586db095a00040ca81090b2200a40e880b71da22b02014c0170c72043c08b86db01320244047800b032a16440069201002e18fc31c800b02120264184810f022e1b6c048808f032a164436980bb001a12b43208001097a0a5438e836d02260084027865f084215941a89647004a00a436484dd0b61000631c8641000202c200bc0170c7a043c08b86db01320244047800b032a164405d800d095a50ec3228113004a3b4495140178132024408980bb052a0b9c0068545095a193430c8017004900b680a800f8ede169c0098025035e00b400785ff075a178421584250e421034205860f1346058c2ae833f07fa15bc3598f23134a06b479f88d70845003e0168013001e142c4c9402d8ede108c01f8308804b108c3b785a71cb6002c01080130cfe037486194f30806103420583091346107c0b1853d075a0ff44ce84af0d1245c487a82430b124314251847f0fe1004e3b785a7004a008408b810f01760264256808f01223b1c2b1802d081a106c01b85c109ca0db409f8e7d094a128c0099380805b00943b785a70132023c05d84ad01223b1c2b181170ab200bc05d91150772387c6bd85a70132023c25680911d8e158c0878117004200b401880350d66482401bc54904f100d628080bb013212b430e89b306022fba018c0210df608e4ae484bd09360a5a016ce1f001600b2017ce1f095a002c10c8031061200b671e89490df603b424584bc804b1dbc170876f081600b40518025005e00c604b83fd1f2645fa017c02d0ede0094207840d005e08648358308805f1dbc2d394fd07e600b4012842b0ad60864021862f15d60b644e7402d8ede16ec0594025a2ee10aca7e85a707e63ecc88a804300720e440d4803f01b5003e3b791771f660094011800e804b3ecc791802d0ede169c07c8e5b0cfe3c8c8bc8403081645c420f86ab04d24452007cf230b4e45e4212800f0fce1e1c923907d0a920aac15085c122ce44544a3836d035a235a007c403081634c48b84009801250f491f800d00ca40549b0943b08da076c007802f050e3d6477582611e51003e0328040801340549b08065004a50f490a8009247e003422b846d2876003c01890810ee200ea018d1e5001a00dc01890af006a42c201bc00d1ff23fdc01ac26b007500c60b880311f0242a484d862504d60f4c046403182e2131c3d290ad094e12a440290a2804b0194006850d2d7e4d84111943d001a0094002806505010096012800d006a00dc018806523c100de03291da806b01948c540318c1214e422b8025242a1f4417b86c30f06212c3198671006241540d18171286100c62a385ff17850096018943d242a002491f800d0ace098c29a80492d7e4d8422b8025287600dc01a86090096) (ReplayFast.packedGroup 6 0x1e008851b001216fc2dc8006802b014c015808701ca00945528029004e36bc585401397be0062008c00926c21b6c1ae80ef002e01140198caf002a004a005c4a100131c84077800d006e126c00d801f00a600dc61b807b0ade008c078800d001608bc01085bf0022002200fc2af055a00b4005801e8037006c7388333001d00d629f80d28027004c60040278026318a011c0131c31006e157801300020ab4006923f013259f402a8013013200340008e71007658b458f400b8026002c000801a802f0a944a380188003003400080230e3a012c36e4001809e008c01f849b0a36126401383a12476000400b4027807e126c027802301320db4657800d0b5e012478440238d06006401a813e802f011c00b401f801a1a0200ec0130bb9006e34c8026802f013463b4009801a0072002c0130f01000e00280030026003484194d500a2002400180130032420ca6a80050e262f7c02040098006004c84194d5006e00140068681001d00160098003003200142f180f50b320024162936f054a15dc45d8022800b000c00985990012037c006802b1f2a001462e40098006004c121859901c9000e01f8725002e004c0068009155e009c4be8061003e0a8400182ab026609fc0ba801a803f0034030800900322f7c009836b04f6060c02783152c5a2bb200bc013002d006e001800d0036107cb1680a9003d006e00d8038804f004c013404181be004c006842d00821584a80401f801a014c0154011801a00f415582a10cd6004417a86b5256206140f28a9a802319ac008801f03dd0156006818280a709e4028c00304fd00660098018809f004c01d400180020142003c00701f5012e0038084809300040404045800226ea00ec0070039010e00381fa807b001c44b403b8002283201ac007110500c6003885c805f00042cb40298002276a00cc0010849001e00081ae8007000404d93f304e60524001803b006a00049f98013008a025404d94fd000e10ac03682732ca615340228001035e126c95181d300321b7c3358896800f000404d8273007600d4022809500da1b84001927727e6594c0458165000e02dc364400780024fcc022809500061b8404d803500da00ec139808b02ca594c01e803f09324a8a001c001013609cc9f981490002000c01a809b04e645349f9913507fa1a047d54003807600d400093f30026011404a806d013609cca7e802f222e44fc00181a5006259648968465007e126c36440038002004c2158549008a000404a806d27e600d4017911725460114000809500da4fcc01a802f222e010c89f80411302140c171817d000601a420b85a70051000e0008045012a01b401a90b90aae085c29893f3222e19dc009806b00ae026c12180751826001c17c9551019600a444c86530b3a481490888430af616cc38c84b1040e2a3c4c48c710a2205743038002800f54e4258800680870114000809500da4fcc01a802f222e00049f98045012a01ac37f93a6805f00ec01a800127e6004c0228095013653f402181a5005e00c620a8d8c805f09cc4be83cf00d201b40359115226e596401891231b0a1b1c0178a7e80630ab404480312c7a497423e86c8808700ec1e7803500024fcc2a79115291644da020c0011fb500ee0008013085600049f9804529fa00ec0d28035012a01a424c941f0082126c1078d8d28fa0b8c0c78be5070a2ce2020c00127e60114a7e803b034a507c24d8134807f0004009842a807700049f987130a9e0ab40074039815e444a01ac00100264c4c019c00100262b72018d63d04522a04b1183cf2172404c89f8845221900b60008c9c804b004c5f640238046469c01b919707fa3f1a011c013001a000415384252252251c34081a080434a8c007401d9da216a431b4013803a0034a1e8025055a004c2fd86010046003401085bb0b6e011401492a28047008c01081af001a079c068837310f100a60d794fd0d7900962ff8099001a09e2011c01d013217fc010806d001a173200ec00d006e008a00dc001135a229418485d90bfe0034b4781f10632006c20c96a10d0200dc3b7401b861200340f885ff0b7a5a3c00e801b17d500769bf830880370c64533951a80170034b3e40018036053c018853d001a000401095cb00660ab4a8c894d001616e43078589254600b2005c01b0042002c28e801c8017006c29e8021241200c4019800d00020ab4ae5802929f60aac0058037004a12fc05240338062003410d40318036003401b8001004210cc36887b50062058418a4031803600843da8037000200340a78e3d006200acaec40318036053c71e80210f6a1b4401b8001001a10cc0b089d2803700340008031055a0a04884801b006a2c7a00dc031019a0abc00d80c9001600941dc8947000200341568281221200e43f780628063003400095190062018c018803500522c7c0188035000253ec005800d22120aac4b080331f6900d6072800d006e000401a4039801a00dc0008021062a2bb401ac0ab083d00c6006800104fd00a6106802500020462012c00d0002008401295cb0062051c07580010052003401880392a3201ec071403180020094006827e804b009418a8021006a1664000841b001a00c43688160806b003403b8025006a00a4000802100761dd401f80dd03d500fe2b880de80770094006800100760c5433181cf02c1))) (q (ReplayFast.packedGroup 2 0x7b418784a1000a1f1401780208017004400c8017007a0ef4000800a802b004c36985bf00221c8402140138022005c01e800926c2003400980010e4203bc36e80350842005200bc00900224d8400980010e4203bc28f86af00463924309801d001a000400a4007802200642df86b30a36001c20695db0061) (q (ReplayFast.packedGroup 1 0x4d840068001001e12840038005002215640068001001226fc95140058b7e004400c80170062001c0049361001a000439080ef00261be40058417002a) (ReplayFast.packedGroup 0 0x1f80030012001c008800528aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36040 : (runProg 6 (evenMask 217) (s36040,get4 s36040 0) p36040).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h26 h32 h38 h76 h83 h86 h88 h90 h96 h100 h102 h104 h108 h110 h118
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s36040 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3684,(R Z7062 u83 83),(R u1 Z3 1)⟩,⟨(R u15 Z763 15),(R (R Z4814 u26 26) u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R (R u38 Z1950 38) u40 40) u54 54),(R (R Z5569 u26 26) u90 90),(R (R (R u38 Z1950 38) u40 40) u54 54),(R (R (R u38 Z1950 38) u40 40) u54 54)⟩,⟨(R u118 (R u104 Z2899 104) 118),(R Z6390 u88 88),(R u118 (R u104 Z2899 104) 118),(R u118 (R u104 Z2899 104) 118)⟩⟩,⟨⟨Z158,Z3882,(R Z7234 u110 110),Z158⟩,⟨(R Z1022 u88 88),(R (R Z4981 u76 76) u100 100),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R Z2211 u44 44),Z5840,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3099,Z6619,Z3099,Z3099⟩⟩,⟨⟨(R Z375 u40 40),Z4224,(R Z7449 u110 110),(R Z375 u40 40)⟩,⟨(R Z1364 u31 31),Z5190,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6062,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨(R u127 Z3259 127),Z6784,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4632,Z7657,(R u15 Z622 15)⟩,⟨(R u32 (R Z1631 u31 31) 32),Z5311,(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨Z2672,(R Z6219 u110 110),Z2672,Z2672⟩,⟨Z3491,Z6911,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3735,Z7108,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4865 u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),(R (R Z5586 u26 26) u90 90),(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R u113 Z2956 113),Z6450,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4024,(R Z7268 u110 110),(R u1 Z200 1)⟩,⟨(R u118 (R u86 Z1109 86) 118),(R (R Z5059 u26 26) u90 90),(R u118 (R u86 Z1109 86) 118),(R u118 (R u86 Z1109 86) 118)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z5907,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3119,Z6706,Z3119,Z3119⟩⟩,⟨⟨(R u1 Z415 1),Z4352,(R Z7511 u88 88),(R u1 Z415 1)⟩,⟨(R u32 Z1413 32),(R (R Z5227 u26 26) u90 90),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u113 Z2532 113),Z6099,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3293 127),Z6818,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z677,Z4694,Z7709,Z677⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5444 u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2719 49),(R Z6259 u83 83),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3539,(R Z6949 u88 88),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3774,Z7136,(R u65 Z62 65)⟩,⟨Z941,(R (R Z4911 u76 76) u100 100),Z941,Z941⟩,⟨Z2112,(R Z5761 u100 100),Z2112,Z2112⟩,⟨Z3003,(R Z6519 u110 110),Z3003,Z3003⟩⟩,⟨⟨(R u38 Z256 38),(R Z4098 u76 76),(R Z7331 u83 83),(R u38 Z256 38)⟩,⟨(R (R Z1176 u83 83) u88 88),Z5099,(R (R Z1176 u83 83) u88 88),(R (R Z1176 u83 83) u88 88)⟩,⟨Z2347,Z5986,Z2347,Z2347⟩,⟨Z3175,(R Z6732 u83 83),Z3175,Z3175⟩⟩,⟨⟨(R Z482 u26 26),(R (R Z4408 u26 26) u90 90),(R Z7540 u88 88),(R Z482 u26 26)⟩,⟨Z1478,Z5252,Z1478,Z1478⟩,⟨(R u113 Z2570 113),Z6138,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3357,(R Z6844 u110 110),Z3357,Z3357⟩⟩,⟨⟨(R Z720 u110 110),(R (R (R Z4737 u26 26) u76 76) u90 90),(R Z7765 u110 110),(R Z720 u110 110)⟩,⟨Z1810,Z5506,Z1810,Z1810⟩,⟨(R u118 (R Z2800 u102 102) 118),Z6302,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩,⟨Z3595,Z6982,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3854,(R Z7178 u83 83),(R u1 Z101 1)⟩,⟨Z985,(R Z4936 u76 76),Z985,Z985⟩,⟨Z2145,(R Z5785 u100 100),Z2145,Z2145⟩,⟨(R u127 Z3050 127),Z6560,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4172,(R (R Z7373 u83 83) u110 110),(R u15 Z318 15)⟩,⟨Z1248,(R Z5149 u100 100),Z1248,Z1248⟩,⟨(R u38 Z2368 38),Z6031,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3233 63),Z6752,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4484,Z7611,(R u79 Z550 79)⟩,⟨(R u32 Z1504 32),Z5293,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u113 Z2632 113),(R Z6179 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3434,Z6882,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z745 79),Z4778,(R Z7850 u110 110),(R u79 Z745 79)⟩,⟨(R u38 Z1874 38),(R (R Z5531 u26 26) u90 90),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u127 Z2850 127),(R Z6350 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3645,Z7024,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3699,(R Z7078 u110 110),(R u1 Z12 1)⟩,⟨(R u15 Z767 15),(R (R Z4820 u26 26) u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2002 u40 40),(R (R Z5574 u26 26) u90 90),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2920 49),Z6402,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z162,(R Z3934 u100 100),Z7240,Z162⟩,⟨(R Z1044 u22 22),(R (R Z5014 u76 76) u100 100),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u108 Z2218 108),Z5849,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3106,(R Z6659 u110 110),Z3106,Z3106⟩⟩,⟨⟨(R Z379 u40 40),Z4240,Z7467,(R Z379 u40 40)⟩,⟨(R Z1388 u83 83),Z5210,(R Z1388 u83 83),(R Z1388 u83 83)⟩,⟨(R u49 Z2511 49),Z6067,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3265 63),(R Z6794 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4643,(R Z7674 u110 110),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5421 u26 26) u90 90) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2682,Z6230,Z2682,Z2682⟩,⟨Z3498,(R (R Z6918 u83 83) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3747,Z7115,(R u65 Z34 65)⟩,⟨(R Z887 u22 22),Z4885,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z5611 u100 100),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨Z2966,Z6462,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z221 65),Z4036,Z7280,(R u65 Z221 65)⟩,⟨(R u86 Z1119 86),Z5066,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2300,Z5955,Z2300,Z2300⟩,⟨(R u63 Z3137 63),(R Z6715 u83 83),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4372 u26 26) u90 90),(R Z7519 u88 88),(R u65 Z437 65)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R Z5231 u26 26) u90 90),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2536 113),(R Z6107 u83 83),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R Z3316 u96 96),Z6823,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨Z689,Z4704,(R Z7729 u110 110),Z689⟩,⟨Z1765,(R Z5469 u100 100),Z1765,Z1765⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6272 u83 83),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3547,(R (R Z6955 u88 88) u110 110),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3800,Z7146,(R u65 Z66 65)⟩,⟨Z973,(R Z4918 u76 76),Z973,Z973⟩,⟨Z2125,(R Z5766 u100 100),Z2125,Z2125⟩,⟨(R Z3013 u90 90),Z6534,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4112 u76 76),(R Z7340 u83 83),(R u86 Z276 86)⟩,⟨(R u32 Z1187 32),(R (R (R Z5105 u26 26) u90 90) u100 100),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u38 Z2353 38),Z5995,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R Z3198 u54 54),Z6736,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z492,(R (R Z4414 u26 26) u90 90),(R Z7554 u88 88),Z492⟩,⟨Z1483,(R Z5271 u100 100),Z1483,Z1483⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6147,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3376,(R Z6852 u110 110),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z727 15),Z4751,(R Z7783 u110 110),(R u15 Z727 15)⟩,⟨(R Z1814 u100 100),(R (R Z5513 u26 26) u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2814 63),Z6312,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3616,Z6991,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3863,(R Z7185 u83 83),(R u65 Z115 65)⟩,⟨Z989,(R Z4965 u76 76),Z989,Z989⟩,⟨Z2155,Z5819,Z2155,Z2155⟩,⟨(R u127 Z3061 127),Z6578,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4184,(R Z7385 u83 83),(R u79 Z334 79)⟩,⟨Z1274,(R Z5153 u100 100),Z1274,Z1274⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6038 u83 83),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3239 63),Z6756,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4560 u100 100),Z7634,(R u79 Z557 79)⟩,⟨(R u86 Z1535 86),Z5297,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2652,Z6190,Z2652,Z2652⟩,⟨Z3451,Z6890,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z749 79),Z4782,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1897,(R (R (R Z5546 u26 26) u90 90) u100 100),Z1897,Z1897⟩,⟨Z2866,(R Z6363 u88 88),Z2866,Z2866⟩,⟨Z3652,Z7035,Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3706,(R Z7085 u88 88),(R u65 Z21 65)⟩,⟨(R u79 Z793 79),(R (R Z4825 u26 26) u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 Z2009 104),(R (R Z5578 u26 26) u90 90),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2932 49),Z6414,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z179,Z3984,Z7249,Z179⟩,⟨(R u86 Z1051 86),(R Z5040 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u108 Z2225 108),Z5864,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3110,Z6670,Z3110,Z3110⟩⟩,⟨⟨Z390,(R (R Z4314 u26 26) u90 90),(R Z7500 u88 88),Z390⟩,⟨(R Z1393 u83 83),Z5216,(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨(R u49 Z2524 49),Z6078,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3269 63),(R Z6798 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4664,Z7688,(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5427 u26 26) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2691,(R Z6242 u83 83),Z2691,Z2691⟩,⟨Z3506,(R Z6926 u83 83),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3760,Z7120,(R u1 Z38 1)⟩,⟨(R u86 Z903 86),Z4894,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z2090,Z5643,Z2090,Z2090⟩,⟨(R Z2988 u26 26),Z6482,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4052 u76 76),Z7291,(R u65 Z232 65)⟩,⟨(R (R u86 Z1123 86) u88 88),Z5070,(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,⟨Z2319,Z5963,Z2319,Z2319⟩,⟨(R u127 Z3152 127),Z6721,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4390 u26 26) u90 90),(R Z7525 u88 88),(R u65 Z447 65)⟩,⟨(R (R Z1445 u76 76) u96 96),Z5235,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u49 Z2543 49),Z6118,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3320,Z6829,Z3320,Z3320⟩⟩,⟨⟨Z695,Z4718,Z7738,Z695⟩,⟨Z1785,Z5486,Z1785,Z1785⟩,⟨(R u113 Z2744 113),(R Z6282 u83 83),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3572,Z6971,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3829,(R Z7159 u110 110),(R u65 Z70 65)⟩,⟨Z977,(R Z4924 u76 76),Z977,Z977⟩,⟨Z2133,(R Z5771 u100 100),Z2133,Z2133⟩,⟨(R Z3017 u90 90),Z6540,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u86 Z290 86),Z4132,(R Z7354 u83 83),(R u86 Z290 86)⟩,⟨Z1192,(R (R Z5111 u26 26) u90 90),Z1192,Z1192⟩,⟨Z2358,Z6007,Z2358,Z2358⟩,⟨(R Z3203 u54 54),Z6740,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4420 u26 26) u90 90),(R Z7565 u88 88),(R (R Z508 u76 76) u90 90)⟩,⟨Z1493,(R Z5275 u100 100),Z1493,Z1493⟩,⟨Z2594,Z6158,Z2594,Z2594⟩,⟨Z3397,(R Z6859 u110 110),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z732 15),Z4765,(R Z7804 u110 110),(R u15 Z732 15)⟩,⟨Z1822,(R (R Z5518 u26 26) u90 90),Z1822,Z1822⟩,⟨(R u63 Z2826 63),Z6327,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3620,Z6998,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3873,(R Z7205 u88 88),(R u65 Z129 65)⟩,⟨Z1011,(R (R (R Z4971 u26 26) u76 76) u90 90),Z1011,Z1011⟩,⟨(R u108 Z2166 108),Z5826,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3071,(R Z6588 u110 110),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z343 79),Z4196,Z7422,(R u79 Z343 79)⟩,⟨(R Z1283 u90 90),Z5173,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6043,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3248 127),Z6763,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z579,(R Z4572 u100 100),Z7643,Z579⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5302,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2664,Z6196,Z2664,Z2664⟩,⟨Z3458,Z6898,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z754 79),(R Z4803 u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1920 u102 102),(R (R (R Z5550 u26 26) u90 90) u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2882 u40 40) u54 54),(R Z6370 u88 88),(R (R Z2882 u40 40) u54 54),(R (R Z2882 u40 40) u54 54)⟩,⟨Z3661,Z7044,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3721,(R (R Z7091 u88 88) u110 110),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4860 u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2064 104),(R (R Z5582 u26 26) u90 90),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u113 Z2947 113),(R Z6436 u110 110),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z4000,Z7256,(R (R Z191 u76 76) u100 100)⟩,⟨(R u86 Z1058 86),(R Z5053 u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u108 Z2274 108),Z5871,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u108 Z3114 108),(R Z6692 u110 110),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4332 u100 100),(R Z7504 u88 88),(R Z400 u88 88)⟩,⟨(R u32 Z1401 32),Z5221,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u113 Z2528 113),(R Z6088 u110 110),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z6805 u88 88),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4678,Z7696,(R u79 Z660 79)⟩,⟨(R u38 Z1724 38),Z5431,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R Z2698 u100 100),(R Z6250 u83 83),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3521,Z6940,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3764,Z7128,(R u1 Z42 1)⟩,⟨Z935,Z4902,Z935,Z935⟩,⟨Z2107,(R Z5670 u100 100),Z2107,Z2107⟩,⟨Z2992,Z6494,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4068 u26 26) u76 76) u90 90),(R (R Z7311 u83 83) u88 88),(R u65 Z239 65)⟩,⟨Z1136,Z5090,Z1136,Z1136⟩,⟨(R Z2342 u110 110),(R Z5974 u88 88),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3163 127),(R Z6727 u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z459,(R (R Z4400 u26 26) u90 90),(R Z7533 u88 88),Z459⟩,⟨Z1464,Z5244,Z1464,Z1464⟩,⟨(R u49 Z2550 49),Z6130,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3328,Z6836,Z3328,Z3328⟩⟩,⟨⟨Z709,Z4732,(R Z7755 u110 110),Z709⟩,⟨Z1789,Z5499,Z1789,Z1789⟩,⟨(R u118 (R u86 Z2788 86) 118),(R Z6292 u83 83),(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩,⟨Z3582,Z6976,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3842,Z7171,(R u1 Z89 1)⟩,⟨Z981,(R Z4932 u76 76),Z981,Z981⟩,⟨Z2141,(R Z5775 u100 100),Z2141,Z2141⟩,⟨(R u63 Z3025 63),(R Z6555 u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4150 u100 100),(R Z7361 u83 83),(R u15 Z308 15)⟩,⟨(R u32 Z1202 32),Z5120,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2364,Z6019,Z2364,Z2364⟩,⟨(R u118 Z3218 118),Z6747,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨Z512,Z4456,Z7594,Z512⟩,⟨Z1497,Z5287,Z1497,Z1497⟩,⟨(R u49 Z2610 49),(R Z6172 u83 83),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3417,Z6871,Z3417,Z3417⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4772,Z7816,(R (R u15 Z741 15) u31 31)⟩,⟨(R (R Z1840 u40 40) u44 44),(R (R Z5525 u26 26) u90 90),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u127 Z2841 127),Z6338,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3639,(R Z7012 u110 110),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z149,Z3878,(R Z7214 u88 88),Z149⟩,⟨(R (R Z1018 u83 83) u88 88),(R (R (R Z4975 u26 26) u76 76) u90 90),(R (R Z1018 u83 83) u88 88),(R (R Z1018 u83 83) u88 88)⟩,⟨(R u108 Z2178 108),Z5831,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3094 u44 44),(R Z6614 u110 110),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z353,Z4206,(R Z7430 u110 110),Z353⟩,⟨Z1341,Z5179,Z1341,Z1341⟩,⟨(R (R Z2475 u40 40) u44 44),Z6054,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3253 127),(R Z6769 u83 83),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4580 u100 100),Z7649,(R Z590 u44 44)⟩,⟨(R u32 (R Z1627 u31 31) 32),Z5307,(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨Z2668,Z6203,Z2668,Z2668⟩,⟨Z3465,Z6905,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z759 15),Z4810,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1931 38),(R (R Z5564 u26 26) u90 90),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u118 Z2886 118),(R Z6379 u88 88),(R u118 Z2886 118),(R u118 Z2886 118)⟩,⟨Z3672,Z7050,Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3686,(R Z7067 u83 83),(R u1 Z5 1)⟩,⟨(R u32 (R u15 Z764 15) 32),(R (R (R Z4816 u26 26) u90 90) u100 100),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1977,(R (R Z5570 u26 26) u90 90),Z1977,Z1977⟩,⟨Z2912,(R Z6391 u88 88),Z2912,Z2912⟩⟩,⟨⟨Z159,Z3885,Z7235,Z159⟩,⟨Z1023,(R Z4983 u76 76),Z1023,Z1023⟩,⟨(R Z2212 u44 44),Z5843,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3100 108),Z6620,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R Z376 u40 40),Z4228,Z7450,(R Z376 u40 40)⟩,⟨(R Z1366 u31 31),Z5191,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6063,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨(R u127 Z3260 127),(R Z6789 u110 110),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4634,Z7659,(R u15 Z631 15)⟩,⟨Z1659,Z5312,Z1659,Z1659⟩,⟨Z2673,(R Z6220 u110 110),Z2673,Z2673⟩,⟨Z3493,(R Z6913 u110 110),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3739,Z7109,(R u65 Z30 65)⟩,⟨Z864,Z4876,Z864,Z864⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),Z5595,(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R u113 Z2958 113),Z6454,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4028,Z7269,(R u1 Z201 1)⟩,⟨(R u86 Z1110 86),Z5060,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z5915,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3124,Z6707,Z3124,Z3124⟩⟩,⟨⟨(R u1 Z424 1),Z4356,(R Z7512 u88 88),(R u1 Z424 1)⟩,⟨Z1414,(R (R Z5228 u26 26) u90 90),Z1414,Z1414⟩,⟨(R u113 Z2533 113),Z6102,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3295 127),Z6819,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z682,Z4696,Z7711,Z682⟩,⟨(R (R Z1761 u100 100) u102 102),Z5453,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6260 u83 83),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3540,(R Z6950 u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3793,(R Z7141 u110 110),(R u65 Z63 65)⟩,⟨Z970,(R Z4914 u76 76),Z970,Z970⟩,⟨Z2115,(R Z5762 u100 100),Z2115,Z2115⟩,⟨Z3005,(R Z6520 u110 110),Z3005,Z3005⟩⟩,⟨⟨(R u38 Z260 38),(R Z4100 u76 76),(R Z7332 u83 83),(R u38 Z260 38)⟩,⟨(R (R Z1177 u83 83) u88 88),Z5101,(R (R Z1177 u83 83) u88 88),(R (R Z1177 u83 83) u88 88)⟩,⟨(R u38 Z2350 38),Z5990,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3177,Z6733,Z3177,Z3177⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4410 u26 26) u90 90),(R (R Z7542 u88 88) u110 110),(R Z483 u26 26)⟩,⟨Z1479,Z5257,Z1479,Z1479⟩,⟨(R u113 Z2571 113),Z6139,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3359,Z6845,Z3359,Z3359⟩⟩,⟨⟨(R Z721 u110 110),(R Z4744 u76 76),Z7767,(R Z721 u110 110)⟩,⟨Z1811,Z5507,Z1811,Z1811⟩,⟨Z2806,Z6306,Z2806,Z2806⟩,⟨Z3613,Z6986,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3858,(R Z7180 u83 83),(R u1 Z102 1)⟩,⟨Z986,(R (R (R Z4952 u26 26) u76 76) u90 90),Z986,Z986⟩,⟨Z2146,(R Z5786 u100 100),Z2146,Z2146⟩,⟨(R u127 Z3051 127),Z6566,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4174,(R Z7374 u83 83),(R u15 Z320 15)⟩,⟨(R Z1259 u26 26),(R Z5150 u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2371,Z6032,Z2371,Z2371⟩,⟨(R u63 Z3234 63),Z6753,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4496,(R Z7629 u110 110),(R u79 Z551 79)⟩,⟨Z1510,Z5294,Z1510,Z1510⟩,⟨(R u113 Z2634 113),Z6182,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3436,Z6884,Z3436,Z3436⟩⟩,⟨⟨(R u79 Z746 79),Z4779,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u38 Z1875 38),(R (R (R Z5543 u26 26) u90 90) u100 100),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u127 Z2852 127),(R Z6354 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3647,Z7026,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3701,Z7081,(R u1 Z18 1)⟩,⟨(R u32 (R u15 Z768 15) 32),(R (R Z4822 u26 26) u90 90),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u104 Z2004 104),(R (R Z5575 u26 26) u90 90),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2921 49),Z6406,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z164,Z3942,(R Z7244 u110 110),Z164⟩,⟨(R Z1045 u22 22),(R (R Z5017 u76 76) u100 100),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u108 Z2219 108),Z5850,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u108 Z3107 108),(R Z6660 u110 110),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z380,Z4242,(R Z7491 u88 88),Z380⟩,⟨(R Z1389 u83 83),(R Z5212 u100 100),(R Z1389 u83 83),(R Z1389 u83 83)⟩,⟨(R u49 Z2514 49),Z6070,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3266 63),(R Z6795 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4644,(R Z7682 u110 110),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5424 u26 26) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2684,Z6231,Z2684,Z2684⟩,⟨Z3500,(R Z6921 u83 83),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z35,Z3756,Z7117,Z35⟩,⟨(R Z888 u26 26),Z4886,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),(R Z5613 u100 100),(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨Z2976,Z6470,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z225 65),Z4038,Z7282,(R u65 Z225 65)⟩,⟨(R u118 (R u86 Z1120 86) 118),Z5067,(R u118 (R u86 Z1120 86) 118),(R u118 (R u86 Z1120 86) 118)⟩,⟨Z2304,Z5958,Z2304,Z2304⟩,⟨(R u63 Z3139 63),(R Z6717 u88 88),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4374 u26 26) u90 90),(R Z7521 u88 88),(R u65 Z440 65)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z5232 u26 26) u90 90),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u113 Z2537 113),Z6110,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3317,(R Z6825 u110 110),Z3317,Z3317⟩⟩,⟨⟨Z690,Z4708,Z7733,Z690⟩,⟨Z1770,(R Z5470 u100 100),Z1770,Z1770⟩,⟨(R u113 Z2738 113),(R (R Z6278 u83 83) u110 110),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3553,(R Z6956 u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R Z7148 u110 110),(R u65 Z67 65)⟩,⟨Z974,(R Z4920 u76 76),Z974,Z974⟩,⟨Z2128,(R Z5768 u100 100),Z2128,Z2128⟩,⟨(R Z3014 u90 90),Z6535,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4116 u76 76),(R (R Z7349 u83 83) u110 110),(R u86 Z281 86)⟩,⟨Z1188,(R (R Z5108 u26 26) u90 90),Z1188,Z1188⟩,⟨Z2354,Z5999,Z2354,Z2354⟩,⟨(R Z3199 u54 54),Z6737,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z503,(R (R Z4415 u26 26) u90 90),(R Z7556 u88 88),Z503⟩,⟨Z1490,(R Z5272 u100 100),Z1490,Z1490⟩,⟨(R u113 Z2575 113),(R Z6154 u110 110),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3378,Z6853,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z728 15),Z4753,(R Z7791 u110 110),(R u15 Z728 15)⟩,⟨(R Z1815 u100 100),(R (R Z5514 u26 26) u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u63 Z2815 63),Z6318,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3617,Z6992,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3864,Z7194,(R u65 Z116 65)⟩,⟨Z990,(R (R (R Z4966 u26 26) u76 76) u90 90),Z990,Z990⟩,⟨Z2156,Z5821,Z2156,Z2156⟩,⟨(R u127 Z3062 127),Z6579,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4186,(R Z7387 u83 83),(R u79 Z335 79)⟩,⟨Z1277,(R Z5154 u100 100),Z1277,Z1277⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6039 u83 83),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3241 63),Z6758,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4562 u100 100),(R Z7639 u110 110),(R Z562 u76 76)⟩,⟨Z1536,Z5298,Z1536,Z1536⟩,⟨Z2653,Z6191,Z2653,Z2653⟩,⟨Z3452,Z6891,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z750 79),Z4783,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1911,(R (R (R Z5547 u26 26) u90 90) u100 100),Z1911,Z1911⟩,⟨Z2877,(R Z6364 u88 88),Z2877,Z2877⟩,⟨Z3654,Z7041,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,(R Z7086 u88 88),(R u65 Z22 65)⟩,⟨(R (R Z810 u76 76) u96 96),Z4832,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u104 Z2010 104),(R (R Z5579 u26 26) u90 90),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2940 113),Z6426,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3992,Z7251,(R Z188 u76 76)⟩,⟨(R u86 Z1052 86),(R Z5047 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2241,Z5865,Z2241,Z2241⟩,⟨(R u108 Z3111 108),Z6671,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4316 u26 26) u90 90),(R Z7501 u88 88),(R u104 Z392 104)⟩,⟨Z1394,Z5218,Z1394,Z1394⟩,⟨(R u113 Z2525 113),Z6079,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3270 63),(R Z6800 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4668,Z7689,(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5428 u26 26) u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2694 u100 100),(R Z6244 u83 83),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3515,(R Z6929 u83 83),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3761,(R Z7124 u110 110),(R u1 Z39 1)⟩,⟨(R Z914 u90 90),Z4898,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2099,Z5648,Z2099,Z2099⟩,⟨(R Z2989 u26 26),Z6483,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4056 u76 76),(R (R Z7308 u83 83) u88 88),(R u65 Z233 65)⟩,⟨Z1129,Z5071,Z1129,Z1129⟩,⟨Z2338,(R Z5966 u83 83),Z2338,Z2338⟩,⟨(R u127 Z3153 127),Z6722,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4392 u26 26) u90 90),(R (R Z7527 u88 88) u110 110),(R u65 Z449 65)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z5237 u100 100),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2544 49),Z6119,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3323,Z6830,Z3323,Z3323⟩⟩,⟨⟨Z702,Z4720,Z7740,Z702⟩,⟨Z1786,Z5491,Z1786,Z1786⟩,⟨(R u113 Z2745 113),(R Z6283 u83 83),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3575,Z6972,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,Z7162,(R u65 Z71 65)⟩,⟨Z978,(R (R Z4927 u76 76) u100 100),Z978,Z978⟩,⟨Z2134,(R Z5772 u100 100),Z2134,Z2134⟩,⟨Z3018,Z6546,Z3018,Z3018⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4134 u26 26) u90 90),(R Z7356 u83 83),(R Z295 u102 102)⟩,⟨(R u32 Z1199 32),(R (R Z5112 u26 26) u90 90),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u38 Z2359 38),(R Z6015 u110 110),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u118 Z3208 118),Z6742,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4432 u100 100),Z7577,(R (R Z509 u76 76) u90 90)⟩,⟨Z1494,(R Z5276 u100 100),Z1494,Z1494⟩,⟨(R u49 Z2595 49),Z6159,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3399,Z6860,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z734 15),Z4769,Z7805,(R u15 Z734 15)⟩,⟨Z1828,(R (R Z5519 u26 26) u90 90),Z1828,Z1828⟩,⟨(R u127 Z2834 127),(R Z6334 u110 110),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3632,Z7000,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z139 u83 83),Z3874,(R Z7207 u88 88),(R Z139 u83 83)⟩,⟨Z1012,(R (R (R Z4972 u26 26) u76 76) u90 90),Z1012,Z1012⟩,⟨Z2172,Z5828,Z2172,Z2172⟩,⟨Z3073,Z6591,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4198 u26 26) u90 90),Z7423,(R u79 Z344 79)⟩,⟨(R Z1285 u90 90),Z5174,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6046 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3249 127),(R (R Z6765 u83 83) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z586,(R Z4574 u100 100),Z7644,Z586⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5303,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2665,Z6198,Z2665,Z2665⟩,⟨Z3460,Z6900,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z755 79),Z4806,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1922 u102 102),(R (R Z5559 u26 26) u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2883 u40 40) u54 54),(R Z6371 u88 88),(R (R Z2883 u40 40) u54 54),(R (R Z2883 u40 40) u54 54)⟩,⟨Z3663,Z7045,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3722,(R Z7092 u88 88),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4861 u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2065 104),(R (R Z5583 u26 26) u90 90),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u113 Z2952 113),Z6438,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z4004,Z7259,(R (R Z192 u76 76) u100 100)⟩,⟨Z1075,(R Z5054 u76 76),Z1075,Z1075⟩,⟨(R u108 Z2280 108),Z5879,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3115,(R Z6698 u110 110),Z3115,Z3115⟩⟩,⟨⟨Z406,Z4340,(R Z7506 u88 88),Z406⟩,⟨Z1404,(R (R Z5222 u26 26) u90 90),Z1404,Z1404⟩,⟨(R u113 Z2529 113),Z6090,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 (R u32 Z3274 32) 63),Z6809,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨Z669,Z4680,(R Z7701 u110 110),Z669⟩,⟨(R u38 Z1725 38),Z5439,(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨(R Z2699 u100 100),(R Z6254 u83 83),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3524,(R Z6942 u110 110),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3765,Z7131,(R u1 Z43 1)⟩,⟨Z938,(R Z4904 u76 76),Z938,Z938⟩,⟨Z2108,Z5683,Z2108,Z2108⟩,⟨Z2994,Z6495,Z2994,Z2994⟩⟩,⟨⟨Z244,(R Z4072 u76 76),(R (R Z7312 u83 83) u88 88),Z244⟩,⟨(R Z1153 u31 31),(R Z5092 u100 100),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R Z2343 u110 110),(R Z5975 u88 88),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3164 127),Z6728,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z460,(R (R Z4402 u26 26) u90 90),(R (R Z7535 u88 88) u110 110),Z460⟩,⟨(R Z1468 u31 31),Z5245,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u49 Z2551 49),Z6131,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3335,Z6838,Z3335,Z3335⟩⟩,⟨⟨Z714,(R Z4733 u76 76),Z7756,Z714⟩,⟨Z1791,Z5503,Z1791,Z1791⟩,⟨(R u118 (R u86 Z2792 86) 118),(R Z6294 u88 88),(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩,⟨Z3585,(R Z6978 u110 110),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3847,(R (R Z7174 u83 83) u88 88),(R u1 Z91 1)⟩,⟨Z982,(R Z4933 u76 76),Z982,Z982⟩,⟨Z2142,(R Z5779 u100 100),Z2142,Z2142⟩,⟨(R u63 Z3037 63),(R Z6556 u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4152 u100 100),(R (R Z7366 u83 83) u110 110),(R u15 Z309 15)⟩,⟨(R Z1205 u22 22),Z5123,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u38 Z2365 38),Z6026,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u118 Z3221 118),(R Z6748 u83 83),(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R u15 Z518 15),Z4460,Z7596,(R u15 Z518 15)⟩,⟨Z1499,Z5288,Z1499,Z1499⟩,⟨(R u113 Z2621 113),Z6174,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3418,Z6873,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z742 79),(R Z4774 u100 100),(R Z7837 u110 110),(R u79 Z742 79)⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z5528 u26 26) u90 90),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u127 Z2846 127),Z6339,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3641,Z7013,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z152,Z3879,Z7226,Z152⟩,⟨(R (R Z1019 u83 83) u88 88),(R (R (R Z4976 u26 26) u76 76) u90 90),(R (R Z1019 u83 83) u88 88),(R (R Z1019 u83 83) u88 88)⟩,⟨Z2182,Z5833,Z2182,Z2182⟩,⟨(R Z3095 u44 44),(R Z6615 u110 110),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z359,(R Z4213 u100 100),(R Z7440 u110 110),Z359⟩,⟨Z1343,Z5183,Z1343,Z1343⟩,⟨(R Z2477 u44 44),Z6055,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3254 127),(R (R Z6775 u83 83) u110 110),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4584 u100 100),Z7651,(R Z591 u44 44)⟩,⟨(R u32 (R Z1628 u31 31) 32),Z5308,(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨Z2669,Z6210,Z2669,Z2669⟩,⟨Z3467,Z6906,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z760 15),Z4811,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1933 38),(R (R Z5565 u26 26) u90 90),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u118 (R u104 Z2888 104) 118),(R (R Z6386 u88 88) u110 110),(R u118 (R u104 Z2888 104) 118),(R u118 (R u104 Z2888 104) 118)⟩,⟨Z3680,Z7052,Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3688,Z7071,(R u1 Z6 1)⟩,⟨(R u15 Z765 15),(R (R Z4818 u26 26) u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1998 u40 40),(R (R Z5571 u26 26) u90 90),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u49 Z2914 49),(R Z6398 u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z160,Z3886,Z7237,Z160⟩,⟨Z1037,(R Z4987 u76 76),Z1037,Z1037⟩,⟨(R Z2214 u44 44),Z5846,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3101,Z6626,Z3101,Z3101⟩⟩,⟨⟨(R Z377 u40 40),Z4232,Z7458,(R Z377 u40 40)⟩,⟨Z1370,(R (R Z5208 u26 26) u90 90),Z1370,Z1370⟩,⟨(R u49 Z2509 49),Z6064,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3261 127),Z6790,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4636,(R Z7663 u110 110),(R u15 Z633 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5418 u26 26) u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2678,Z6222,Z2678,Z2678⟩,⟨Z3495,Z6914,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3741,Z7110,(R u65 Z31 65)⟩,⟨(R (R Z885 u22 22) u26 26),Z4879,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),Z5597,(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨Z2961,Z6455,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z207 1),Z4032,Z7271,(R u1 Z207 1)⟩,⟨(R u118 (R u86 Z1111 86) 118),(R Z5063 u100 100),(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z5943,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R u63 Z3127 63),Z6713,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4360,(R Z7514 u88 88),(R u1 Z426 1)⟩,⟨(R Z1418 u26 26),(R (R Z5229 u26 26) u90 90),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u113 Z2534 113),Z6103,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3296 127),Z6820,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z683,Z4698,Z7720,Z683⟩,⟨(R Z1762 u100 100),(R Z5466 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6264 u83 83),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3542,(R Z6951 u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3794,Z7142,(R u65 Z64 65)⟩,⟨Z971,(R Z4916 u76 76),Z971,Z971⟩,⟨Z2121,(R Z5763 u100 100),Z2121,Z2121⟩,⟨Z3008,Z6522,Z3008,Z3008⟩⟩,⟨⟨(R u38 Z262 38),(R Z4104 u76 76),(R Z7333 u83 83),(R u38 Z262 38)⟩,⟨(R Z1179 u88 88),(R (R Z5102 u26 26) u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2351,Z5991,Z2351,Z2351⟩,⟨Z3184,(R Z6734 u88 88),Z3184,Z3184⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4412 u26 26) u90 90),(R Z7543 u88 88),(R Z484 u26 26)⟩,⟨Z1480,(R Z5269 u100 100),Z1480,Z1480⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6140,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3373,Z6847,Z3373,Z3373⟩⟩,⟨⟨(R Z722 u110 110),(R Z4747 u76 76),(R Z7772 u110 110),(R Z722 u110 110)⟩,⟨(R Z1812 u100 100),(R (R Z5509 u26 26) u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u63 Z2808 63),Z6310,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3614,(R Z6988 u110 110),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3860,(R Z7182 u83 83),(R u1 Z103 1)⟩,⟨Z987,(R (R Z4956 u76 76) u100 100),Z987,Z987⟩,⟨Z2153,Z5817,Z2153,Z2153⟩,⟨(R u127 Z3056 127),Z6567,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4176,(R Z7376 u83 83),(R u79 Z328 79)⟩,⟨(R Z1260 u26 26),(R Z5151 u100 100),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2401,Z6034,Z2401,Z2401⟩,⟨(R u63 Z3235 63),Z6754,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4498,Z7631,(R u79 Z555 79)⟩,⟨(R u32 Z1516 32),Z5295,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R Z2645 u83 83),Z6186,(R Z2645 u83 83),(R Z2645 u83 83)⟩,⟨Z3437,(R Z6887 u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z747 79),Z4780,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1879 38),(R (R (R Z5544 u26 26) u90 90) u100 100),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2855,(R Z6358 u88 88),Z2855,Z2855⟩,⟨Z3649,(R Z7031 u110 110),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3703,(R Z7083 u88 88),(R u65 Z19 65)⟩,⟨(R u79 Z786 79),(R (R Z4823 u26 26) u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z2006 104),(R (R Z5576 u26 26) u90 90),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2927 49),Z6410,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z165,(R Z3976 u76 76),Z7245,Z165⟩,⟨(R Z1046 u22 22),(R (R Z5019 u76 76) u100 100),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u108 Z2223 108),Z5853,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3108,Z6662,Z3108,Z3108⟩⟩,⟨⟨(R u104 Z383 104),Z4244,(R Z7492 u88 88),(R u104 Z383 104)⟩,⟨Z1390,Z5214,Z1390,Z1390⟩,⟨(R u49 Z2515 49),Z6071,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3267 63),(R Z6796 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4648,(R Z7684 u110 110),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5425 u26 26) u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2686,(R Z6234 u83 83),Z2686,Z2686⟩,⟨Z3501,(R Z6922 u83 83),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3758,Z7118,(R u1 Z36 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z4890,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2083,(R Z5615 u100 100),Z2083,Z2083⟩,⟨Z2977,(R Z6478 u110 110),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z226 65),Z4040,(R Z7287 u110 110),(R u65 Z226 65)⟩,⟨(R u118 (R u86 Z1121 86) 118),Z5068,(R u118 (R u86 Z1121 86) 118),(R u118 (R u86 Z1121 86) 118)⟩,⟨Z2312,Z5959,Z2312,Z2312⟩,⟨(R u63 Z3140 63),Z6719,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4376 u26 26) u90 90),(R Z7522 u88 88),(R u65 Z441 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z5233 u26 26) u90 90),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2538 113),(R Z6114 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3318,Z6826,Z3318,Z3318⟩⟩,⟨⟨Z691,Z4710,Z7735,Z691⟩,⟨Z1782,(R Z5471 u100 100),Z1782,Z1782⟩,⟨(R u113 Z2739 113),(R (R Z6279 u83 83) u110 110),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3555,Z6965,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3826,Z7149,(R u65 Z68 65)⟩,⟨Z975,(R Z4922 u76 76),Z975,Z975⟩,⟨Z2130,(R Z5769 u100 100),Z2130,Z2130⟩,⟨(R Z3015 u90 90),Z6538,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4120 u76 76),(R Z7350 u83 83),(R u86 Z285 86)⟩,⟨(R u32 Z1190 32),(R (R Z5109 u26 26) u90 90),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u38 Z2356 38),Z6000,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R Z3201 u54 54),Z6738,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4416 u26 26) u90 90),(R (R Z7561 u88 88) u110 110),(R (R Z506 u76 76) u90 90)⟩,⟨Z1491,(R Z5273 u100 100),Z1491,Z1491⟩,⟨(R u113 Z2576 113),(R Z6155 u110 110),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3392,Z6855,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4754 u26 26) u90 90),(R Z7793 u110 110),(R u15 Z730 15)⟩,⟨Z1817,(R (R Z5516 u26 26) u90 90),Z1817,Z1817⟩,⟨(R u63 Z2820 63),Z6319,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3618,Z6995,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3866,(R Z7203 u88 88),(R u65 Z118 65)⟩,⟨Z996,(R (R (R Z4967 u26 26) u76 76) u90 90),Z996,Z996⟩,⟨(R u108 Z2164 108),Z5823,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z3063 127),(R Z6586 u110 110),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4188,(R (R Z7392 u83 83) u110 110),(R u79 Z340 79)⟩,⟨Z1280,Z5165,Z1280,Z1280⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6040 u83 83),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3244 63),(R Z6760 u110 110),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z567,(R Z4564 u100 100),Z7640,Z567⟩,⟨(R u86 Z1546 86),Z5299,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2658,Z6194,Z2658,Z2658⟩,⟨Z3454,Z6895,Z3454,Z3454⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4799 u26 26) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1918 u102 102),(R (R (R Z5548 u26 26) u90 90) u100 100),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2880 u40 40) u54 54),(R Z6366 u88 88),(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩,⟨Z3656,Z7042,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3718,(R Z7087 u88 88),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4835,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z2013 104),(R (R Z5580 u26 26) u90 90),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u113 Z2943 113),(R Z6434 u110 110),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z3994 u26 26) u90 90),(R Z7253 u110 110),(R (R Z189 u76 76) u100 100)⟩,⟨(R u86 Z1053 86),(R Z5050 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u108 Z2269 108),Z5869,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3112,(R Z6690 u110 110),Z3112,Z3112⟩⟩,⟨⟨(R u104 Z394 104),Z4320,(R Z7502 u88 88),(R u104 Z394 104)⟩,⟨(R u32 Z1399 32),Z5219,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u113 Z2526 113),(R Z6086 u110 110),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R (R Z6802 u88 88) u110 110),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4672,(R Z7693 u110 110),(R u79 Z658 79)⟩,⟨Z1712,(R (R Z5429 u26 26) u90 90),Z1712,Z1712⟩,⟨(R Z2696 u100 100),(R Z6246 u83 83),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3517,Z6935,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3762,Z7125,(R u1 Z40 1)⟩,⟨Z922,Z4900,Z922,Z922⟩,⟨Z2104,Z5649,Z2104,Z2104⟩,⟨(R Z2990 u26 26),Z6490,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4064 u76 76),(R (R Z7309 u83 83) u88 88),(R u65 Z237 65)⟩,⟨Z1130,Z5072,Z1130,Z1130⟩,⟨Z2339,(R Z5968 u83 83),Z2339,Z2339⟩,⟨(R u127 Z3154 127),Z6723,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4396 u26 26) u90 90),(R Z7528 u88 88),(R u65 Z450 65)⟩,⟨Z1447,Z5241,Z1447,Z1447⟩,⟨(R u49 Z2545 49),Z6122,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3324,Z6831,Z3324,Z3324⟩⟩,⟨⟨Z703,Z4724,(R Z7744 u110 110),Z703⟩,⟨Z1787,Z5495,Z1787,Z1787⟩,⟨(R u118 Z2781 118),(R Z6290 u83 83),(R u118 Z2781 118),(R u118 Z2781 118)⟩,⟨Z3578,Z6973,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z87,Z3831,(R Z7167 u110 110),Z87⟩,⟨Z979,(R Z4929 u76 76),Z979,Z979⟩,⟨Z2135,(R Z5773 u100 100),Z2135,Z2135⟩,⟨(R u63 Z3023 63),Z6547,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z300,(R (R Z4136 u26 26) u90 90),(R (R Z7358 u83 83) u110 110),Z300⟩,⟨(R u32 Z1200 32),(R (R Z5113 u26 26) u90 90),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u38 Z2362 38),(R Z6016 u110 110),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u118 Z3212 118),(R Z6744 u110 110),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R Z510 u90 90),Z4440,Z7587,(R Z510 u90 90)⟩,⟨Z1495,Z5285,Z1495,Z1495⟩,⟨(R u49 Z2597 49),Z6166,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3412,Z6862,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4770 u26 26) u90 90),(R Z7812 u110 110),(R u15 Z735 15)⟩,⟨Z1834,(R (R Z5520 u26 26) u90 90),Z1834,Z1834⟩,⟨(R u127 Z2837 127),(R Z6335 u110 110),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3633,Z7006,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z141,Z3875,(R (R Z7211 u88 88) u110 110),Z141⟩,⟨Z1016,(R (R (R Z4973 u26 26) u76 76) u90 90),Z1016,Z1016⟩,⟨(R u108 Z2176 108),Z5829,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3082,Z6599,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4200 u26 26) u90 90),Z7424,(R u79 Z346 79)⟩,⟨(R Z1286 u90 90),Z5175,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6047 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3250 127),(R Z6767 u83 83),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4576 u100 100),Z7646,(R Z587 u44 44)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5304,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2666,Z6199,Z2666,Z2666⟩,⟨Z3462,(R Z6901 u83 83),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z757 79),Z4807,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1923,(R (R Z5562 u26 26) u90 90),Z1923,Z1923⟩,⟨(R Z2884 u40 40),(R Z6372 u88 88),(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3665,Z7047,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3724,(R Z7094 u88 88),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4862 u100 100),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 Z2066 104),(R (R Z5584 u26 26) u90 90),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u113 Z2953 113),Z6439,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z4012 u100 100),Z7262,(R (R Z193 u76 76) u100 100)⟩,⟨(R u86 Z1107 86),(R Z5055 u76 76),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z5883,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u108 Z3116 108),(R Z6699 u110 110),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u1 Z411 1),Z4344,(R (R Z7508 u88 88) u110 110),(R u1 Z411 1)⟩,⟨(R u32 Z1411 32),(R (R Z5223 u26 26) u90 90),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u113 Z2530 113),Z6091,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3291 127),Z6815,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z671,Z4684,Z7702,Z671⟩,⟨Z1736,Z5440,Z1736,Z1736⟩,⟨Z2700,(R Z6255 u83 83),Z2700,Z2700⟩,⟨Z3525,(R Z6947 u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3767,(R Z7133 u110 110),(R u1 Z44 1)⟩,⟨Z939,(R Z4906 u76 76),Z939,Z939⟩,⟨Z2109,Z5704,Z2109,Z2109⟩,⟨Z2997,Z6510,Z2997,Z2997⟩⟩,⟨⟨Z247,(R (R Z4084 u76 76) u100 100),(R (R (R Z7316 u83 83) u88 88) u110 110),Z247⟩,⟨(R Z1154 u31 31),Z5095,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R Z2344 u110 110),Z5982,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3165 127),Z6730,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z470,(R (R Z4404 u26 26) u90 90),(R Z7536 u88 88),Z470⟩,⟨(R Z1470 u31 31),(R Z5248 u100 100),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6132,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3351,Z6840,Z3351,Z3351⟩⟩,⟨⟨Z718,(R Z4734 u76 76),Z7758,Z718⟩,⟨Z1808,Z5504,Z1808,Z1808⟩,⟨(R u118 (R u86 Z2794 86) 118),(R Z6295 u88 88),(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩,⟨Z3589,Z6979,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3848,(R Z7176 u83 83),(R u1 Z92 1)⟩,⟨Z983,(R Z4934 u76 76),Z983,Z983⟩,⟨Z2143,(R Z5781 u100 100),Z2143,Z2143⟩,⟨(R u127 Z3045 127),Z6558,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z314 15),Z4160,(R Z7367 u83 83),(R u15 Z314 15)⟩,⟨Z1235,Z5124,Z1235,Z1235⟩,⟨(R u38 Z2366 38),Z6027,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R Z3226 u110 110),Z6749,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u15 Z519 15),Z4464,Z7602,(R u15 Z519 15)⟩,⟨Z1500,Z5291,Z1500,Z1500⟩,⟨(R u113 Z2622 113),Z6175,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3420,(R Z6878 u110 110),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z743 79),Z4776,(R Z7839 u110 110),(R u79 Z743 79)⟩,⟨Z1871,(R (R Z5529 u26 26) u90 90),Z1871,Z1871⟩,⟨(R u127 Z2847 127),Z6346,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3642,Z7015,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z155,Z3880,Z7228,Z155⟩,⟨(R Z1020 u83 83),(R (R (R Z4977 u26 26) u76 76) u90 90),(R Z1020 u83 83),(R Z1020 u83 83)⟩,⟨(R Z2187 u110 110),Z5834,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R Z3096 u44 44),(R Z6616 u110 110),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z365,(R Z4215 u100 100),Z7444,Z365⟩,⟨Z1356,Z5186,Z1356,Z1356⟩,⟨(R Z2478 u40 40),Z6058,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3256 127),(R Z6776 u83 83),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z618,Z4624,Z7654,Z618⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5309,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨Z2670,Z6211,Z2670,Z2670⟩,⟨Z3488,Z6907,Z3488,Z3488⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4812,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u38 Z1942 38),(R (R Z5567 u26 26) u90 90),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u118 Z2896 118),(R (R Z6387 u88 88) u110 110),(R u118 Z2896 118),(R u118 Z2896 118)⟩,⟨Z3682,(R Z7057 u83 83),Z3682,Z3682⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3697,Z7074,(R u1 Z9 1)⟩,⟨(R u32 (R u15 Z766 15) 32),(R (R Z4819 u26 26) u90 90),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R Z2001 u40 40),(R (R Z5573 u26 26) u90 90),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2917 49),(R Z6399 u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z161,(R (R Z3918 u26 26) u90 90),Z7238,Z161⟩,⟨Z1038,(R Z4989 u76 76),Z1038,Z1038⟩,⟨(R u108 Z2217 108),Z5847,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3105 108),Z6627,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R Z378 u40 40),Z4238,Z7465,(R Z378 u40 40)⟩,⟨Z1371,Z5209,Z1371,Z1371⟩,⟨(R u49 Z2510 49),Z6066,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3263 127),Z6792,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4640,Z7666,(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5419 u26 26) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2680,Z6223,Z2680,Z2680⟩,⟨Z3496,Z6916,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3746,(R Z7114 u110 110),(R u65 Z32 65)⟩,⟨(R (R Z886 u22 22) u26 26),Z4883,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5610 u100 100),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z2965,Z6458,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z213 1),Z4034,(R Z7279 u110 110),(R u1 Z213 1)⟩,⟨(R u118 (R u86 Z1112 86) 118),Z5065,(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨Z2295,Z5954,Z2295,Z2295⟩,⟨(R u63 Z3128 63),Z6714,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4370 u26 26) u90 90),(R (R Z7518 u88 88) u110 110),(R u65 Z434 65)⟩,⟨Z1429,(R (R Z5230 u26 26) u90 90),Z1429,Z1429⟩,⟨(R u113 Z2535 113),(R Z6106 u83 83),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3298 127),Z6821,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z688,Z4700,(R Z7727 u110 110),Z688⟩,⟨(R Z1763 u102 102),(R Z5467 u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6270 u83 83),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3546,(R Z6953 u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3799,Z7144,(R u65 Z65 65)⟩,⟨Z972,(R Z4917 u76 76),Z972,Z972⟩,⟨Z2122,(R Z5764 u100 100),Z2122,Z2122⟩,⟨Z3012,Z6530,Z3012,Z3012⟩⟩,⟨⟨(R Z268 u22 22),(R Z4108 u76 76),(R Z7334 u83 83),(R Z268 u22 22)⟩,⟨(R (R Z1180 u83 83) u88 88),(R (R Z5103 u26 26) u90 90),(R (R Z1180 u83 83) u88 88),(R (R Z1180 u83 83) u88 88)⟩,⟨Z2352,Z5992,Z2352,Z2352⟩,⟨Z3196,Z6735,Z3196,Z3196⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4413 u26 26) u90 90),(R (R Z7553 u88 88) u110 110),(R Z485 u26 26)⟩,⟨Z1482,(R Z5270 u100 100),Z1482,Z1482⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6146,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3375,Z6848,Z3375,Z3375⟩⟩,⟨⟨(R Z723 u110 110),(R Z4748 u76 76),Z7773,(R Z723 u110 110)⟩,⟨(R Z1813 u100 100),(R (R (R Z5511 u26 26) u90 90) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 Z2811 63),Z6311,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3615,Z6989,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3861,(R (R Z7184 u83 83) u110 110),(R u1 Z104 1)⟩,⟨Z988,(R Z4963 u76 76),Z988,Z988⟩,⟨Z2154,Z5818,Z2154,Z2154⟩,⟨(R u127 Z3057 127),Z6570,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4178,(R (R Z7384 u83 83) u110 110),(R u79 Z331 79)⟩,⟨Z1273,(R Z5152 u100 100),Z1273,Z1273⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6035,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3238 63),Z6755,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4512,Z7633,(R u79 Z556 79)⟩,⟨(R u86 Z1534 86),Z5296,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2647,Z6187,Z2647,Z2647⟩,⟨Z3439,Z6889,Z3439,Z3439⟩⟩,⟨⟨(R u79 Z748 79),Z4781,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1880 38),(R (R (R Z5545 u26 26) u90 90) u100 100),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨Z2859,(R Z6362 u88 88),Z2859,Z2859⟩,⟨Z3651,(R Z7033 u110 110),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3704,(R Z7084 u88 88),(R u65 Z20 65)⟩,⟨(R u79 Z788 79),(R (R Z4824 u26 26) u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z2007 104),(R (R Z5577 u26 26) u90 90),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2930 49),Z6411,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z173,Z3980,Z7248,Z173⟩,⟨(R Z1048 u22 22),(R Z5034 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u108 Z2224 108),Z5857,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3109 108),Z6663,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u104 Z386 104),Z4247,(R (R Z7497 u88 88) u110 110),(R u104 Z386 104)⟩,⟨(R Z1392 u83 83),Z5215,(R Z1392 u83 83),(R Z1392 u83 83)⟩,⟨(R u49 Z2518 49),Z6072,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z6797 u88 88),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4656,Z7686,(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5426 u26 26) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2688,(R (R Z6238 u83 83) u88 88),Z2688,Z2688⟩,⟨Z3505,(R Z6924 u83 83),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3759,Z7119,(R u1 Z37 1)⟩,⟨(R u86 Z902 86),Z4891,(R u86 Z902 86),(R u86 Z902 86)⟩,⟨Z2084,Z5630,Z2084,Z2084⟩,⟨(R Z2987 u26 26),(R Z6479 u110 110),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z227 65),Z4044,(R Z7289 u110 110),(R u65 Z227 65)⟩,⟨(R u118 (R u86 Z1122 86) 118),Z5069,(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨Z2318,Z5962,Z2318,Z2318⟩,⟨(R u127 Z3151 127),Z6720,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4384 u26 26) u90 90) u100 100),(R Z7523 u88 88),(R u65 Z446 65)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5234 u26 26) u90 90),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2540 113),(R Z6115 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3319,Z6828,Z3319,Z3319⟩⟩,⟨⟨Z694,Z4714,(R Z7737 u110 110),Z694⟩,⟨Z1783,(R Z5472 u100 100),Z1783,Z1783⟩,⟨(R u113 Z2743 113),(R (R Z6280 u83 83) u110 110),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3557,Z6970,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3828,Z7151,(R u65 Z69 65)⟩,⟨Z976,(R (R (R Z4923 u26 26) u76 76) u90 90),Z976,Z976⟩,⟨Z2131,(R Z5770 u100 100),Z2131,Z2131⟩,⟨(R Z3016 u90 90),Z6539,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u86 Z287 86),Z4122,(R Z7353 u83 83),(R u86 Z287 86)⟩,⟨(R u32 Z1191 32),(R (R Z5110 u26 26) u90 90),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u38 Z2357 38),Z6006,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R Z3202 u54 54),Z6739,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4418 u26 26) u90 90),(R (R Z7563 u88 88) u110 110),(R Z507 u76 76)⟩,⟨Z1492,(R Z5274 u100 100),Z1492,Z1492⟩,⟨(R u113 Z2577 113),(R Z6156 u110 110),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3395,Z6857,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z731 15),(R Z4758 u100 100),Z7795,(R u15 Z731 15)⟩,⟨Z1821,(R (R Z5517 u26 26) u90 90),Z1821,Z1821⟩,⟨(R u63 Z2824 63),Z6326,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3619,(R Z6997 u110 110),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,(R Z7204 u88 88),(R u65 Z127 65)⟩,⟨Z1010,(R (R (R (R Z4969 u26 26) u76 76) u90 90) u100 100),Z1010,Z1010⟩,⟨(R u108 Z2165 108),Z5824,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3068,(R Z6587 u110 110),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z341 79),Z4194,(R Z7396 u83 83),(R u79 Z341 79)⟩,⟨(R Z1282 u90 90),Z5168,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6042,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 (R Z3247 u31 31) 63),Z6761,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z577,(R Z4568 u100 100),Z7642,Z577⟩,⟨(R (R Z1549 u90 90) u96 96),Z5300,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2659,Z6195,Z2659,Z2659⟩,⟨Z3456,(R Z6897 u110 110),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z752 79),Z4800,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1919 u102 102),(R (R (R Z5549 u26 26) u90 90) u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2881 u54 54),(R Z6367 u88 88),(R Z2881 u54 54),(R Z2881 u54 54)⟩,⟨Z3658,Z7043,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3719,(R Z7089 u88 88),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4848,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2029,(R (R Z5581 u26 26) u90 90),Z2029,Z2029⟩,⟨(R u113 Z2946 113),(R Z6435 u110 110),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z190 u100 100),(R (R Z3996 u26 26) u90 90),Z7254,(R Z190 u100 100)⟩,⟨(R u86 Z1057 86),(R Z5052 u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u108 Z2271 108),Z5870,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u108 Z3113 108),(R Z6691 u110 110),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u104 Z397 104),Z4324,(R Z7503 u88 88),(R u104 Z397 104)⟩,⟨(R u32 Z1400 32),Z5220,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u113 Z2527 113),(R Z6087 u110 110),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3272 63),(R Z6803 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4676,Z7694,(R u79 Z659 79)⟩,⟨(R u38 Z1723 38),(R (R Z5430 u26 26) u90 90),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R Z2697 u100 100),(R Z6248 u83 83),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3519,Z6938,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,Z7127,(R u1 Z41 1)⟩,⟨Z934,Z4901,Z934,Z934⟩,⟨Z2105,Z5650,Z2105,Z2105⟩,⟨(R Z2991 u26 26),Z6491,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z4066 u26 26) u76 76) u90 90),(R (R Z7310 u83 83) u88 88),(R u65 Z238 65)⟩,⟨Z1135,(R (R Z5088 u26 26) u90 90),Z1135,Z1135⟩,⟨Z2340,Z5970,Z2340,Z2340⟩,⟨(R u127 Z3162 127),Z6725,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4398 u26 26) u90 90),(R Z7530 u88 88),(R u65 Z452 65)⟩,⟨Z1452,Z5243,Z1452,Z1452⟩,⟨(R u49 Z2549 49),Z6126,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3325,(R Z6835 u110 110),Z3325,Z3325⟩⟩,⟨⟨Z708,Z4726,Z7745,Z708⟩,⟨Z1788,Z5496,Z1788,Z1788⟩,⟨(R u118 (R u86 Z2783 86) 118),(R Z6291 u83 83),(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩,⟨Z3579,Z6974,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z88,Z3832,(R Z7169 u110 110),Z88⟩,⟨Z980,(R Z4930 u76 76),Z980,Z980⟩,⟨Z2136,(R Z5774 u100 100),Z2136,Z2136⟩,⟨(R u63 Z3024 63),(R Z6554 u110 110),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z302 15),Z4142,(R Z7359 u83 83),(R u15 Z302 15)⟩,⟨Z1201,(R (R Z5114 u26 26) u90 90),Z1201,Z1201⟩,⟨(R u38 Z2363 38),Z6018,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u118 Z3214 118),Z6745,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4454,(R Z7593 u110 110),(R (R Z511 u76 76) u90 90)⟩,⟨Z1496,Z5286,Z1496,Z1496⟩,⟨(R u49 Z2598 49),(R Z6170 u83 83),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3413,(R Z6870 u110 110),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z739 15),Z4771,(R Z7814 u110 110),(R u15 Z739 15)⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R (R Z5522 u26 26) u90 90) u100 100),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u127 Z2840 127),(R Z6336 u110 110),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3637,Z7010,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z146,Z3876,(R Z7212 u88 88),Z146⟩,⟨(R (R Z1017 u83 83) u88 88),(R (R (R Z4974 u26 26) u76 76) u90 90),(R (R Z1017 u83 83) u88 88),(R (R Z1017 u83 83) u88 88)⟩,⟨(R u108 Z2177 108),Z5830,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3086,Z6607,Z3086,Z3086⟩⟩,⟨⟨Z349,Z4204,Z7426,Z349⟩,⟨Z1287,Z5177,Z1287,Z1287⟩,⟨Z2454,Z6050,Z2454,Z2454⟩,⟨(R u127 Z3252 127),(R Z6768 u83 83),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4578 u100 100),(R Z7648 u110 110),(R Z588 u44 44)⟩,⟨(R u32 Z1617 32),Z5306,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2667,Z6202,Z2667,Z2667⟩,⟨Z3464,(R Z6903 u88 88),Z3464,Z3464⟩⟩,⟨⟨Z758,Z4809,Z758,Z758⟩,⟨(R u38 Z1929 38),(R (R Z5563 u26 26) u90 90),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R (R Z2885 u40 40) u54 54),(R Z6378 u88 88),(R (R Z2885 u40 40) u54 54),(R (R Z2885 u40 40) u54 54)⟩,⟨Z3670,(R Z7049 u110 110),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3733,Z7107,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4864 u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2076 104),(R (R Z5585 u26 26) u90 90),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u113 Z2955 113),Z6446,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z194,Z4020,Z7266,Z194⟩,⟨(R u86 Z1108 86),Z5058,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z5899 u88 88),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R u108 Z3117 108),(R Z6700 u110 110),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u1 Z414 1),Z4348,(R Z7509 u88 88),(R u1 Z414 1)⟩,⟨(R u32 Z1412 32),(R (R (R Z5225 u26 26) u90 90) u100 100),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u113 Z2531 113),Z6098,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3292 127),Z6817,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z676,Z4688,(R Z7708 u110 110),Z676⟩,⟨(R (R Z1759 u100 100) u102 102),Z5442,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2713 49),(R Z6256 u83 83),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3536,(R Z6948 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3773,Z7134,(R u1 Z45 1)⟩,⟨Z940,(R (R (R Z4907 u26 26) u76 76) u90 90),Z940,Z940⟩,⟨Z2110,Z5706,Z2110,Z2110⟩,⟨Z3002,(R Z6518 u110 110),Z3002,Z3002⟩⟩,⟨⟨(R u38 Z251 38),(R Z4092 u76 76),(R (R Z7317 u83 83) u88 88),(R u38 Z251 38)⟩,⟨Z1171,Z5098,Z1171,Z1171⟩,⟨(R Z2345 u110 110),Z5983,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3166 127),Z6731,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z472,(R (R Z4406 u26 26) u90 90),(R Z7538 u88 88),Z472⟩,⟨(R Z1471 u31 31),Z5250,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2569 113),Z6135,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3352,Z6842,Z3352,Z3352⟩⟩,⟨⟨(R Z719 u110 110),(R Z4736 u76 76),(R Z7763 u110 110),(R Z719 u110 110)⟩,⟨Z1809,Z5505,Z1809,Z1809⟩,⟨(R u118 (R u86 Z2797 86) 118),Z6298,(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩,⟨Z3591,Z6981,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3849,(R Z7177 u83 83),(R u1 Z100 1)⟩,⟨Z984,(R Z4935 u76 76),Z984,Z984⟩,⟨Z2144,(R Z5783 u100 100),Z2144,Z2144⟩,⟨(R u127 Z3049 127),Z6559,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4170,(R Z7371 u83 83),(R u15 Z315 15)⟩,⟨Z1247,Z5126,Z1247,Z1247⟩,⟨Z2367,Z6030,Z2367,Z2367⟩,⟨(R u63 Z3232 63),(R Z6750 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4476 u100 100),Z7604,(R u15 Z531 15)⟩,⟨(R u32 Z1503 32),Z5292,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u113 Z2623 113),(R Z6178 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3432,(R Z6880 u110 110),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z744 79),Z4777,Z7841,(R u79 Z744 79)⟩,⟨(R u38 Z1873 38),(R (R Z5530 u26 26) u90 90),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2849 127),Z6347,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3644,(R Z7023 u110 110),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z156,Z3881,Z7230,Z156⟩,⟨(R (R Z1021 u83 83) u88 88),(R (R (R Z4978 u26 26) u76 76) u90 90),(R (R Z1021 u83 83) u88 88),(R (R Z1021 u83 83) u88 88)⟩,⟨Z2189,Z5839,Z2189,Z2189⟩,⟨(R Z3097 u44 44),Z6618,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z367,(R Z4216 u100 100),Z7445,Z367⟩,⟨Z1361,Z5187,Z1361,Z1361⟩,⟨(R (R Z2479 u40 40) u44 44),Z6059,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3257 127),Z6783,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4628,(R Z7656 u110 110),(R u15 Z621 15)⟩,⟨(R u32 (R Z1630 u31 31) 32),Z5310,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨Z2671,(R Z6218 u110 110),Z2671,Z2671⟩,⟨Z3489,Z6909,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4813 u26 26) u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R (R u38 Z1945 38) u40 40) u54 54),(R (R Z5568 u26 26) u90 90),(R (R (R u38 Z1945 38) u40 40) u54 54),(R (R (R u38 Z1945 38) u40 40) u54 54)⟩,⟨(R u118 (R u104 Z2897 104) 118),(R (R Z6388 u88 88) u110 110),(R u118 (R u104 Z2897 104) 118),(R u118 (R u104 Z2897 104) 118)⟩,⟨Z3683,(R Z7058 u83 83),Z3683,Z3683⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36040 ok36040)
