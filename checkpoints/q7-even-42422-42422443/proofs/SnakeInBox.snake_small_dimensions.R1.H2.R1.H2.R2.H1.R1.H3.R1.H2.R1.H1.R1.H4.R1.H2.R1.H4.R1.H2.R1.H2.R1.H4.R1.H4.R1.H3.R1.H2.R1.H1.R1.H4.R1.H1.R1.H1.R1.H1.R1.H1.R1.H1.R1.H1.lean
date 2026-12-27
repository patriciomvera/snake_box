import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s30017 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1335320) (lf 9002956965054864048184) (lf 57349)) (node (lf 100617059377319) (lf 819740899725983772) (lf 100617059377319) (lf 100617059377319)) (node (lf 131405532717199) (lf 120959097626716) (lf 131405532717199) (lf 131405532717199)) (node (lf 138554908639412) (lf 990868890009763852) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 92918464454789) (lf 1135014320695902262) (lf 92918464454789) (lf 92918464454789)) (node (lf 130854635823246) (lf 113260972589096) (lf 130854635823246) (lf 130854635823246)) (node (lf 68725718605909) (lf 1062930883168428052) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056439) (lf 8117396136133673811988) (lf 2056439) (lf 2056439))) (node (node (lf 3422724115) (lf 6641602564839673528336) (lf 3422724115) (lf 3422724115)) (node (lf 135802102669479) (lf 94564443127852) (lf 135802102669479) (lf 135802102669479)) (node (lf 16443547845) (lf 882803389875388466) (lf 16443547845) (lf 16443547845)) (node (lf 3424553) (lf 990900775847247908) (lf 3424553) (lf 3424553))) (node (node (lf 85837127663781805736280076) (lf 819754091852234776) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723570810925) (lf 927843783054721082) (lf 68723570810925) (lf 68723570810925)) (node (lf 1135039063399415980) (lf 7305541231908302716936) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3473761) (lf 129754720993336) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1335431) (lf 13087506460) (lf 1098993765584617532) (lf 1335431)) (node (lf 31338833174537) (lf 1134992876326354972) (lf 31338833174537) (lf 31338833174537)) (node (lf 12470512453668838203458) (lf 909801897895477256) (lf 12470512453668838203458) (lf 12470512453668838203458)) (node (lf 8389615707) (lf 134149814779916) (lf 8389615707) (lf 8389615707))) (node (node (lf 1155085) (lf 13087014976) (lf 1155085) (lf 1155085)) (node (lf 133602810945683) (lf 6641611587432091074604) (lf 133602810945683) (lf 133602810945683)) (node (lf 16913244316) (lf 120952655151140) (lf 16913244316) (lf 16913244316)) (node (lf 8657969217) (lf 1098959680724140052) (lf 8657969217) (lf 8657969217))) (node (node (lf 46731190542357) (lf 9664200720) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524816023607) (lf 11677466670) (lf 66524816023607) (lf 66524816023607)) (node (lf 16577781927) (lf 127556167467068) (lf 16577781927) (lf 16577781927)) (node (lf 3522871) (lf 909818389160345638) (lf 3522871) (lf 3522871))) (node (node (lf 221207) (lf 8053587992) (lf 221207) (lf 221207)) (node (lf 565315) (lf 13825065024) (lf 565315) (lf 565315)) (node (lf 8855513644349823500462) (lf 828737101985251336) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3195245) (lf 127556503011396) (lf 3195245) (lf 3195245)))) (node (node (node (lf 2483200005) (lf 810742501865848876) (lf 9003056050843736145988) (lf 2483200005)) (node (lf 1044936279962468488) (lf 6862963506918730334248) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 64327672045589) (lf 860288693293219852) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727329235005) (lf 801722100888141844) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 774698310208405636) (lf 1597560) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 29140480991253) (lf 819749695819005996) (lf 29140480991253) (lf 29140480991253)) (node (lf 1892581) (lf 115461539381290) (lf 1892581) (lf 1892581)) (node (lf 3244301) (lf 11945787428) (lf 3244301) (lf 3244301))) (node (node (lf 3691192343) (lf 774704900767711256) (lf 3691192343) (lf 3691192343)) (node (lf 101717040857256) (lf 12080119860) (lf 101717040857256) (lf 101717040857256)) (node (lf 16175145129) (lf 945864779774967878) (lf 16175145129) (lf 16175145129)) (node (lf 3195205) (lf 990883183661121574) (lf 3195205) (lf 3195205))) (node (node (lf 1318945) (lf 6346436651858344083484) (lf 1318945) (lf 1318945)) (node (lf 12027736546106338197510) (lf 119860592590926) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7852679251) (lf 111059801817096) (lf 7852679251) (lf 7852679251)) (node (lf 3449251) (lf 120960372670546) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13355786375) (lf 837768497676632116) (lf 13355786375) (lf 13355786375)) (node (lf 59926403915789) (lf 819747495453573160) (lf 59926403915789) (lf 59926403915789)) (node (lf 138003542139091) (lf 747678908379611156) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153060609606975708) (lf 111060607123476) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 13892968591) (lf 131952335061104) (lf 13892968591) (lf 13892968591)) (node (lf 134702591025301) (lf 981879282807078956) (lf 134702591025301) (lf 134702591025301)) (node (lf 1876069) (lf 13556768842) (lf 1876069) (lf 1876069)) (node (lf 3375385) (lf 97861903990820) (lf 3375385) (lf 3375385))) (node (node (lf 10537361547) (lf 1134999473395925016) (lf 10537361547) (lf 10537361547)) (node (lf 35738222026797) (lf 1080962874132299828) (lf 35738222026797) (lf 35738222026797)) (node (lf 13429788193594314408036) (lf 1044950575089516626) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3211601) (lf 134148203872298) (lf 3211601) (lf 3211601))) (node (node (lf 352291) (lf 8855211860285916020764) (lf 352291) (lf 352291)) (node (lf 1613961) (lf 138554572243056) (lf 1613961) (lf 1613961)) (node (lf 68727597867109) (lf 8117450172732132589576) (lf 68727597867109) (lf 68727597867109)) (node (lf 819744752043212816) (lf 1098976173398556722) (lf 819744752043212816) (lf 819744752043212816))))) (node (node (node (node (lf 548869) (lf 131952334995480) (lf 945863679390810172) (lf 548869)) (node (lf 127005875314855) (lf 7600896313666168111132) (lf 127005875314855) (lf 127005875314855)) (node (lf 130855776895118) (lf 105012487553032) (lf 130855776895118) (lf 130855776895118)) (node (lf 16577880247) (lf 9395585036) (lf 16577880247) (lf 16577880247))) (node (node (lf 756683911430455428) (lf 927843788759089210) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 63225610018867) (lf 131952670539816) (lf 63225610018867) (lf 63225610018867)) (node (lf 53332555767837) (lf 778276) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023615) (lf 81369229656084) (lf 2023615) (lf 2023615))) (node (node (lf 10134659219) (lf 774698306382430224) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 8855419034664868462636) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7986815079) (lf 1044940128856637490) (lf 7986815079) (lf 7986815079)) (node (lf 3309867) (lf 115454224498724) (lf 3309867) (lf 3309867))) (node (node (lf 88521223348365) (lf 1080962874132037656) (lf 88521223348365) (lf 88521223348365)) (node (lf 532543) (lf 1080966172667019322) (lf 532543) (lf 532543)) (node (lf 7584211023) (lf 666607514057605128) (lf 7584211023) (lf 7584211023)) (node (lf 3162467) (lf 13556596796) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1597579) (lf 89620667629596) (lf 909834882237677636) (lf 1597579)) (node (lf 57728185999397) (lf 10469769244) (lf 57728185999397) (lf 57728185999397)) (node (lf 16309248211) (lf 1044909887320743944) (lf 16309248211) (lf 16309248211)) (node (lf 16980599019) (lf 7748461250260765179916) (lf 16980599019) (lf 16980599019))) (node (node (lf 9887652997286160605194) (lf 13087211584) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 8929061901273753084066) (lf 9297942734051098345516) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 12987084341976450695248) (lf 129749620613156) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3162371) (lf 8707854076080038838292) (lf 3162371) (lf 3162371))) (node (node (lf 83418980840614172431630340) (lf 113259361976336) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737953542185) (lf 11677925422) (lf 35737953542185) (lf 35737953542185)) (node (lf 66528037642281) (lf 107764957970500) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473723) (lf 107763280150566) (lf 3473723) (lf 3473723))) (node (node (lf 778255) (lf 14630469656) (lf 778255) (lf 778255)) (node (lf 1614019) (lf 16107044928) (lf 1614019) (lf 1614019)) (node (lf 13577380161132323242088) (lf 990866690986508296) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3457393) (lf 120959567364166) (lf 3457393) (lf 3457393)))) (node (node (node (lf 10000343173) (lf 107213926957100) (lf 990902974870585418) (lf 10000343173)) (node (lf 58827831894059) (lf 774711501327269928) (lf 58827831894059) (lf 58827831894059)) (node (lf 1728711) (lf 891789698409218060) (lf 1728711) (lf 1728711)) (node (lf 114852675792889672658288700) (lf 81369229459476) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1171471) (lf 113262784675918) (lf 1171471) (lf 1171471)) (node (lf 33538930286613) (lf 837764092986343468) (lf 33538930286613) (lf 33538930286613)) (node (lf 1876131) (lf 129755190755370) (lf 1876131) (lf 1876131)) (node (lf 3408145) (lf 13288128548) (lf 3408145) (lf 3408145))) (node (node (lf 1237127) (lf 10469212184) (lf 1237127) (lf 1237127)) (node (lf 12416614568) (lf 1080962874132135988) (lf 12416614568) (lf 12416614568)) (node (lf 7315742795) (lf 1062958376529264710) (lf 7315742795) (lf 7315742795)) (node (lf 3342661) (lf 11945787434) (lf 3342661) (lf 3342661))) (node (node (lf 6509830173) (lf 92369446043676) (lf 6509830173) (lf 6509830173)) (node (lf 13893165191) (lf 138552290541646) (lf 13893165191) (lf 13893165191)) (node (lf 16846332147) (lf 127552476479496) (lf 16846332147) (lf 16846332147)) (node (lf 3219847) (lf 127558113624156) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355901063) (lf 1080962877555081268) (lf 13355901063) (lf 13355901063)) (node (lf 1933485) (lf 837761893963087912) (lf 1933485) (lf 1933485)) (node (lf 138003407855819) (lf 860285395295158292) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056887) (lf 127553281785876) (lf 1056887) (lf 1056887))) (node (node (lf 10035172900632860393480) (lf 9663873040) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 134152768102548) (lf 113261241024556) (lf 134152768102548) (lf 134152768102548)) (node (lf 7047258149) (lf 14093639762) (lf 7047258149) (lf 7047258149)) (node (lf 3440925) (lf 101160438923300) (lf 3440925) (lf 3440925))) (node (node (lf 14698111123) (lf 94562295316504) (lf 14698111123) (lf 14698111123)) (node (lf 33539064504349) (lf 102266795671606) (lf 33539064504349) (lf 33539064504349)) (node (lf 13429788191944845590572) (lf 1098993770618060882) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3342673) (lf 11946033202) (lf 3342673) (lf 3342673))) (node (node (lf 29140078370853) (lf 783712101364776988) (lf 29140078370853) (lf 29140078370853)) (node (lf 12175256455500754599946) (lf 1080977167783460942) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 66528305913909) (lf 9002956938666584981512) (lf 66528305913909) (lf 66528305913909)) (node (lf 13087408144) (lf 882806686598266936) (lf 13087408144) (lf 13087408144))))) (node (node (node (node (lf 77978150488493595035746308) (lf 756694358065217564) (lf 990900775847247932) (lf 77978150488493595035746308)) (node (lf 8486322024707362447522) (lf 837755300651417628) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 53331750412305) (lf 9127583752) (lf 53331750412305) (lf 53331750412305)) (node (lf 66528440295481) (lf 9395732492) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5033517067) (lf 102265521111098) (lf 5033517067) (lf 5033517067)) (node (lf 92487031319406406334308386) (lf 92365419872296) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 12839366271999406669852) (lf 107764957872164) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8658067577) (lf 882786896194338836) (lf 8658067577) (lf 8658067577))) (node (node (lf 12013723795) (lf 810727102059282448) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 1135001672419639340) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 108203214782563847118569510) (lf 882810542673657912) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3408175) (lf 1098993765584617508) (lf 3408175) (lf 3408175))) (node (node (lf 720662262378037388) (lf 100063611633688) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1564859) (lf 12482936890) (lf 1564859) (lf 1564859)) (node (lf 16175194343) (lf 7231790284410349322248) (lf 16175194343) (lf 16175194343)) (node (lf 3424615) (lf 15570108476) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1089541) (lf 878304193193394216) (lf 990899676335702084) (lf 1089541)) (node (lf 10920940896786378440712) (lf 927827291588378652) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 51132995625029) (lf 860268902083624972) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315707) (lf 990868890009960460) (lf 16846315707) (lf 16846315707))) (node (node (lf 95117487743115) (lf 1597524) (lf 95117487743115) (lf 95117487743115)) (node (lf 1482805) (lf 98967589650476) (lf 1482805) (lf 1482805)) (node (lf 12987084341976450596896) (lf 778282) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3293443) (lf 11140382756) (lf 3293443) (lf 3293443))) (node (node (lf 99516339626117) (lf 9664659472) (lf 99516339626117) (lf 99516339626117)) (node (lf 66524279119913) (lf 819754092523339828) (lf 66524279119913) (lf 66524279119913)) (node (lf 13282196226605860044840) (lf 990899676537126980) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3375425) (lf 120957419880486) (lf 3375425) (lf 3375425))) (node (node (lf 1319055) (lf 16912449560) (lf 1319055) (lf 1319055)) (node (lf 1613893) (lf 119852807913536) (lf 1613893) (lf 1613893)) (node (lf 141303419347177) (lf 6789149491433807593480) (lf 141303419347177) (lf 141303419347177)) (node (lf 3178869) (lf 13556645962) (lf 3178869) (lf 3178869)))) (node (node (node (lf 13221666949) (lf 94568939520044) (lf 9003002010946742485066) (lf 13221666949)) (node (lf 33538124898341) (lf 95668786282536) (lf 33538124898341) (lf 33538124898341)) (node (lf 1630359) (lf 945832893937762316) (lf 1630359) (lf 1630359)) (node (lf 139105067245789) (lf 1062930883167944724) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 9731956875) (lf 13087014996) (lf 9731956875) (lf 9731956875)) (node (lf 64325255864341) (lf 8043618180232095678508) (lf 64325255864341) (lf 64325255864341)) (node (lf 1892515) (lf 12819300408) (lf 1892515) (lf 1892515)) (node (lf 3522833) (lf 14764703780) (lf 3522833) (lf 3522833))) (node (node (lf 10330428896601853558792) (lf 85769960259608) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 67623924949035) (lf 12080283700) (lf 67623924949035) (lf 67623924949035)) (node (lf 16846266603) (lf 1044946171204460618) (lf 16846266603) (lf 16846266603)) (node (lf 3260743) (lf 655402) (lf 3260743) (lf 3260743))) (node (node (lf 4362346513) (lf 6641602571436743295004) (lf 4362346513) (lf 4362346513)) (node (lf 15503843527) (lf 983124) (lf 15503843527) (lf 15503843527)) (node (lf 16577880243) (lf 828737102253850632) (lf 16577880243) (lf 16577880243)) (node (lf 3539325) (lf 134155988795496) (lf 3539325) (lf 3539325)))) (node (node (node (lf 22541129293831) (lf 12215148598) (lf 22541129293831) (lf 22541129293831)) (node (lf 1433647) (lf 837761897721184296) (lf 1433647) (lf 1433647)) (node (lf 990912328639266970) (lf 882810540257738772) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 974959) (lf 7305712375291212873748) (lf 974959) (lf 974959))) (node (node (lf 88520417976457) (lf 6862891436130552741904) (lf 88520417976457) (lf 88520417976457)) (node (lf 65424633258023) (lf 131952938975276) (lf 65424633258023) (lf 65424633258023)) (node (lf 7852564549) (lf 15570108511) (lf 7852564549) (lf 7852564549)) (node (lf 3490079) (lf 120952453562404) (lf 3490079) (lf 3490079))) (node (node (lf 1286173) (lf 94564442800152) (lf 1286173) (lf 1286173)) (node (lf 68723570860061) (lf 12214501430) (lf 68723570860061) (lf 68723570860061)) (node (lf 139104127639725) (lf 1099005865245966440) (lf 139104127639725) (lf 139104127639725)) (node (lf 3490133) (lf 12348522552) (lf 3490133) (lf 3490133))) (node (node (lf 88255274414891845003001860) (lf 98966515908636) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 120410416439435) (lf 1135020364117311566) (lf 120410416439435) (lf 120410416439435)) (node (lf 112434676557187076642734132) (lf 81373255860236) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (node (lf 89619862323216) (lf 1098979471933276216) (lf 89619862323216) (lf 89619862323216))))) (node (node (node (node (lf 1335429) (lf 819744752848519196) (lf 120952453726268) (lf 1335429)) (node (lf 1384489) (lf 85767544635420) (lf 1384489) (lf 1384489)) (node (lf 1513262256791076880) (lf 882780300131205128) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 13872496543863466164280) (lf 9395896332) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 13624254603) (lf 1597504) (lf 13624254603) (lf 13624254603)) (node (lf 100617462112403) (lf 981877084186689576) (lf 100617462112403) (lf 100617462112403)) (node (lf 16913244378) (lf 111057050353700) (lf 16913244378) (lf 16913244378)) (node (lf 8658034801) (lf 8707754996888236507156) (lf 8658034801) (lf 8658034801))) (node (node (lf 14161436819) (lf 819734302656217104) (lf 14161436819) (lf 14161436819)) (node (lf 31339772813337) (lf 810743594733699118) (lf 31339772813337) (lf 31339772813337)) (node (lf 15638257831) (lf 107764957872188) (lf 15638257831) (lf 15638257831)) (node (lf 3277107) (lf 1099005860212703268) (lf 3277107) (lf 3277107))) (node (node (lf 990879889489035404) (lf 1080966172666970136) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 11806492703664705601592) (lf 138550948364346) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040943791) (lf 9002677715489687502856) (lf 16040943791) (lf 16040943791)) (node (lf 3211625) (lf 111063828348996) (lf 3211625) (lf 3211625)))) (node (node (node (lf 4630585349) (lf 981877088682983464) (lf 9002956971651933814852) (lf 4630585349)) (node (lf 128105521160329) (lf 1134992876326617116) (lf 128105521160329) (lf 128105521160329)) (node (lf 46734814781461) (lf 105012756037644) (lf 46734814781461) (lf 46734814781461)) (node (lf 2072701) (lf 990868890010124300) (lf 2072701) (lf 2072701))) (node (node (lf 95118293082253) (lf 1597536) (lf 95118293082253) (lf 95118293082253)) (node (lf 64325255864371) (lf 8855247897879028072492) (lf 64325255864371) (lf 64325255864371)) (node (lf 876647) (lf 107758515421226) (lf 876647) (lf 876647)) (node (lf 3293449) (lf 1044926379994693668) (lf 3293449) (lf 3293449))) (node (node (lf 98966046916740) (lf 79171280338960) (lf 98966046916740) (lf 98966046916740)) (node (lf 66524816023577) (lf 837768492375031860) (lf 66524816023577) (lf 66524816023577)) (node (lf 15638257833) (lf 1098986074036666436) (lf 15638257833) (lf 15638257833)) (node (lf 3506497) (lf 801731997163995174) (lf 3506497) (lf 3506497))) (node (node (lf 1564827) (lf 8053751832) (lf 1564827) (lf 1564827)) (node (lf 11953940565910645915652) (lf 131948912312384) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 140753663541484) (lf 101164197019656) (lf 140753663541484) (lf 140753663541484)) (node (lf 3252619) (lf 14764703824) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4765048839) (lf 1135001675037114412) (lf 9003002015344788996178) (lf 4765048839)) (node (lf 59927477723179) (lf 810740297540993064) (lf 59927477723179) (lf 59927477723179)) (node (lf 1794139) (lf 1062926485121916940) (lf 1794139) (lf 1794139)) (node (lf 141304224653533) (lf 101165002326036) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 11745222795) (lf 131952334995552) (lf 11745222795) (lf 11745222795)) (node (lf 64324987297813) (lf 9297996777246626889772) (lf 64324987297813) (lf 64324987297813)) (node (lf 1990851) (lf 13154902084) (lf 1990851) (lf 1990851)) (node (lf 3178773) (lf 828760191729549348) (lf 3178773) (lf 3178773))) (node (node (lf 3959660571) (lf 92363272028184) (lf 3959660571) (lf 3959660571)) (node (lf 137451705688242) (lf 12080578612) (lf 137451705688242) (lf 137451705688242)) (node (lf 1126030764565946570) (lf 127556167467088) (lf 1126030764565946570) (lf 1126030764565946570)) (node (lf 3195211) (lf 120952453562410) (lf 3195211) (lf 3195211))) (node (node (lf 10805805200) (lf 94568469331996) (lf 10805805200) (lf 10805805200)) (node (lf 1908935) (lf 16107044960) (lf 1908935) (lf 1908935)) (node (lf 9224480056519836713138) (lf 1044909887320457224) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 10939531331) (lf 1098976173398392882) (lf 10939531331) (lf 10939531331)))) (node (node (node (lf 9740061028098481635332) (lf 100066497658934) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11142328850567594819598) (lf 92365419708456) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1810525) (lf 945837291984273428) (lf 1810525) (lf 1810525)) (node (lf 2105595) (lf 828743699323617300) (lf 2105595) (lf 2105595))) (node (node (lf 87970662170764) (lf 9297861653864642740240) (lf 87970662170764) (lf 87970662170764)) (node (lf 101717107957927) (lf 927836087681400876) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443580645) (lf 16375513183) (lf 16443580645) (lf 16443580645)) (node (lf 3260709) (lf 990899676335603748) (lf 3260709) (lf 3260709))) (node (node (lf 51131384569869) (lf 810743593928343576) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738221912093) (lf 100062001266742) (lf 35738221912093) (lf 35738221912093)) (node (lf 139104127590573) (lf 76974940848136) (lf 139104127590573) (lf 139104127590573)) (node (lf 3318163) (lf 12348686392) (lf 3318163) (lf 3318163))) (node (node (lf 30239724199943) (lf 8855247889082935050268) (lf 30239724199943) (lf 30239724199943)) (node (lf 1053962173196812426) (lf 8053850196) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1135041812513980596) (lf 9395535884) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 107213926793240) (lf 9002893914660080746552) (lf 107213926793240) (lf 107213926793240)))))) (node (node (node (node (node (lf 90117) (lf 1597464) (lf 9003002001051137835064) (lf 90117)) (node (lf 96218610196615) (lf 819740902141902876) (lf 96218610196615) (lf 96218610196615)) (node (lf 131405532684431) (lf 860264503768612872) (lf 131405532684431) (lf 131405532684431)) (node (lf 2023543) (lf 1044912086343516172) (lf 2023543) (lf 2023543))) (node (node (lf 9731907717) (lf 102265520652346) (lf 9731907717) (lf 9731907717)) (node (lf 1071961176664227982) (lf 11274977320) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51133398294557) (lf 12818137124) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056431) (lf 8560117993903508357140) (lf 2056431) (lf 2056431))) (node (node (lf 5570207763) (lf 774698305040252944) (lf 5570207763) (lf 5570207763)) (node (lf 100617327796375) (lf 1080958476085788716) (lf 100617327796375) (lf 100617327796375)) (node (lf 1099008067021611204) (lf 891817741525762098) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3162411) (lf 1098987168514752548) (lf 3162411) (lf 3162411))) (node (node (lf 86322065875085) (lf 98960341893144) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723570810909) (lf 102260219052090) (lf 68723570810909) (lf 68723570810909)) (node (lf 1135037413930598572) (lf 8117197971152999383048) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3490145) (lf 134152767569976) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1597575) (lf 927831143905607708) (lf 1044956066809086012) (lf 1597575)) (node (lf 57728185999399) (lf 113260167282716) (lf 57728185999399) (lf 57728185999399)) (node (lf 12470512450370236071954) (lf 945830694914506760) (lf 12470512450370236071954) (lf 12470512450370236071954)) (node (lf 8389615675) (lf 828739301277106188) (lf 8389615675) (lf 8389615675))) (node (node (lf 24740957921293) (lf 131952334995520) (lf 24740957921293) (lf 24740957921293)) (node (lf 102816619585683) (lf 95669054717996) (lf 102816619585683) (lf 102816619585683)) (node (lf 794719) (lf 127556167467044) (lf 794719) (lf 794719)) (node (lf 8657838145) (lf 8117513229723985657876) (lf 8657838145) (lf 8657838145))) (node (node (lf 46732801155093) (lf 79170474868752) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339772715033) (lf 113261375242286) (lf 31339772715033) (lf 31339772715033)) (node (lf 15503777959) (lf 127550328922172) (lf 15503777959) (lf 15503777959)) (node (lf 3359035) (lf 97867675353126) (lf 3359035) (lf 3359035))) (node (node (lf 778267) (lf 138546787123224) (lf 778267) (lf 778267)) (node (lf 581699) (lf 688192) (lf 581699) (lf 581699)) (node (lf 1974385) (lf 74770817515528) (lf 1974385) (lf 1974385)) (node (lf 3244397) (lf 129755526299716) (lf 3244397) (lf 3244397)))) (node (node (node (lf 4630683653) (lf 819749701120606252) (lf 9003074065242245660740) (lf 4630683653)) (node (lf 1044936279962468488) (lf 774711499179786280) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 64327135043605) (lf 76972189777932) (lf 64327135043605) (lf 64327135043605)) (node (lf 68726792364093) (lf 882786895388770324) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 774704907479523466) (lf 16912769148) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 64324987412517) (lf 819749696624312364) (lf 64324987412517) (lf 64324987412517)) (node (lf 1925349) (lf 120959097602090) (lf 1925349) (lf 1925349)) (node (lf 3293453) (lf 12348489764) (lf 3293453) (lf 3293453))) (node (node (lf 12282159251) (lf 783712100156669976) (lf 12282159251) (lf 12282159251)) (node (lf 12416630964) (lf 927840484519837748) (lf 12416630964) (lf 12416630964)) (node (lf 1080992019110461608) (lf 990900776048754758) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3227973) (lf 1044926379994873894) (lf 3227973) (lf 3227973))) (node (node (lf 2214830105) (lf 6641584557038233780252) (lf 2214830105) (lf 2214830105)) (node (lf 1468229558381068294) (lf 13825212494) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 7852679219) (lf 9127460872) (lf 7852679219) (lf 7852679219)) (node (lf 3506553) (lf 127557442535506) (lf 3506553) (lf 3506553)))) (node (node (node (lf 11208351879) (lf 98966985769012) (lf 11208351879) (lf 11208351879)) (node (lf 59927477723149) (lf 819747497601056808) (lf 59927477723149) (lf 59927477723149)) (node (lf 121510733439131) (lf 105013292908564) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153060609606910172) (lf 9932767252) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 7600842263877932630150) (lf 131954482544752) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 101167217918100) (lf 94564442964012) (lf 101167217918100) (lf 101167217918100)) (node (lf 7315726437) (lf 1564752) (lf 7315726437) (lf 7315726437)) (node (lf 3424537) (lf 1044932977064558628) (lf 3424537) (lf 3424537))) (node (node (lf 12550643867) (lf 810742494416699416) (lf 12550643867) (lf 12550643867)) (node (lf 35738222026781) (lf 1135006070466052148) (lf 35738222026781) (lf 35738222026781)) (node (lf 110016824881924623630630956) (lf 1044950569250971730) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3244369) (lf 101167015591986) (lf 3244369) (lf 3244369))) (node (node (lf 417827) (lf 774704905868115996) (lf 417827) (lf 417827)) (node (lf 1908873) (lf 16912449656) (lf 1908873) (lf 1908873)) (node (lf 68727597867093) (lf 9002893888271801679880) (lf 68727597867093) (lf 68727597867093)) (node (lf 837759150552727568) (lf 8560280139982768406578) (lf 837759150552727568) (lf 837759150552727568))))) (node (node (node (node (lf 90119) (lf 10939727896) (lf 990899676335603772) (lf 90119)) (node (lf 100617059360903) (lf 837755298235498524) (lf 100617059360903) (lf 100617059360903)) (node (lf 130855776862350) (lf 74773166325768) (lf 130855776862350) (lf 130855776862350)) (node (lf 2023655) (lf 828739301008556044) (lf 2023655) (lf 2023655))) (node (node (lf 1138699) (lf 102265520914490) (lf 1138699) (lf 1138699)) (node (lf 63225878454323) (lf 11275272232) (lf 63225878454323) (lf 63225878454323)) (node (lf 68725987057693) (lf 105015306240036) (lf 68725987057693) (lf 68725987057693)) (node (lf 1958079) (lf 990873288056471572) (lf 1958079) (lf 1958079))) (node (node (lf 10403094675) (lf 774698307187736592) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 9298140892434703007788) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7047274567) (lf 1062954527366152242) (lf 7047274567) (lf 7047274567)) (node (lf 3375405) (lf 120952453726244) (lf 3375405) (lf 3375405))) (node (node (lf 121506840682645) (lf 98964099989528) (lf 121506840682645) (lf 121506840682645)) (node (lf 516155) (lf 102262634971194) (lf 516155) (lf 516155)) (node (lf 7584210991) (lf 81372987424776) (lf 7584210991) (lf 7584210991)) (node (lf 3195235) (lf 655420) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1335443) (lf 1134996726765027356) (lf 8117477227315245695044) (lf 1335443)) (node (lf 57727112224777) (lf 131951865233436) (lf 57727112224777) (lf 57727112224777)) (node (lf 14698569875) (lf 1062954524547579912) (lf 14698569875) (lf 14698569875)) (node (lf 16980599003) (lf 8560117989505461846028) (lf 16980599003) (lf 16980599003))) (node (node (lf 9887652997285959254020) (lf 138549404860480) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8929043885775664726162) (lf 6715425585324827770924) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12986944728738600452128) (lf 134153237332004) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3187075) (lf 9003001981259928535060) (lf 3187075) (lf 3187075))) (node (node (lf 83418980840616371454885892) (lf 9664364560) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35737953542169) (lf 95663954755630) (lf 35737953542169) (lf 35737953542169)) (node (lf 13282196226605860044900) (lf 945863686705791044) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3178813) (lf 108862791794726) (lf 3178813) (lf 3178813))) (node (node (lf 86441664369572614215221262) (lf 786456) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1630403) (lf 983104) (lf 1630403) (lf 1630403)) (node (lf 13577380161132323242064) (lf 1044909887320260616) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3482023) (lf 127556637229126) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221568645) (lf 11544059948) (lf 1098989367538090058) (lf 13221568645)) (node (lf 90068884478223274941366282) (lf 8855211866882985787432) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 2023635) (lf 909832137485139980) (lf 2023635) (lf 2023635)) (node (lf 114852675792889672121417788) (lf 945837291111481364) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3154255887) (lf 1080977171206242382) (lf 3154255887) (lf 3154255887)) (node (lf 64325524332597) (lf 102266124582956) (lf 64325524332597) (lf 64325524332597)) (node (lf 1925351) (lf 129749620613162) (lf 1925351) (lf 1925351)) (node (lf 3440913) (lf 13556596772) (lf 3440913) (lf 3440913))) (node (node (lf 1499287) (lf 85767544340504) (lf 1499287) (lf 1499287)) (node (lf 1531963) (lf 98964100087860) (lf 1531963) (lf 1531963)) (node (lf 7315742763) (lf 1062958370959122502) (lf 7315742763) (lf 7315742763)) (node (lf 3162439) (lf 12348489770) (lf 3162439) (lf 3162439))) (node (node (lf 2214797329) (lf 756690504942682140) (lf 2214797329) (lf 2214797329)) (node (lf 1892551) (lf 14630469716) (lf 1892551) (lf 1892551)) (node (lf 16443662547) (lf 129751499767816) (lf 16443662547) (lf 16443662547)) (node (lf 3391869) (lf 129757136912476) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13356032135) (lf 1135006073083625524) (lf 13356032135) (lf 13356032135)) (node (lf 15839109260) (lf 102265856147496) (lf 15839109260) (lf 15839109260)) (node (lf 120410684874907) (lf 801722103908155412) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056863) (lf 129752305074196) (lf 1056863) (lf 1056863))) (node (node (lf 10035389081661512728588) (lf 79171279847440) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1499191) (lf 11543412780) (lf 1499191) (lf 1499191)) (node (lf 7852630117) (lf 14765514844) (lf 7852630117) (lf 7852630117)) (node (lf 3490077) (lf 1044936275599491108) (lf 3490077) (lf 3490077))) (node (node (lf 12550627467) (lf 11543085080) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860085) (lf 12214337590) (lf 68723570860085) (lf 68723570860085)) (node (lf 13429788193594314358828) (lf 1044956066809110620) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3162451) (lf 120958225186866) (lf 3162451) (lf 3162451))) (node (node (lf 88253503491431971867082756) (lf 95667980976156) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12175328513094792527882) (lf 981897974907617358) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 68727329169461) (lf 8560280116893024223240) (lf 68727329169461) (lf 68727329169461)) (node (lf 927831143100301328) (lf 101160438956088) (lf 927831143100301328) (lf 927831143100301328))))) (node (node (node (node (lf 1106053) (lf 878294296783290396) (lf 1062958370958917692) (lf 1106053)) (node (lf 8486285992611741450374) (lf 9297996768450533867548) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 62127843434513) (lf 860285394489851912) (lf 62127843434513) (lf 62127843434513)) (node (lf 66528306077753) (lf 107761535320076) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 80396297311661228071944203) (lf 1135009371618508858) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 92487031301390908245950482) (lf 1080956277062533160) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12839492374438441861148) (lf 108864469516324) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8658067569) (lf 7748515297854340235284) (lf 8658067569) (lf 8658067569))) (node (node (lf 14161207443) (lf 98965710602256) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 1080958476622889004) (lf 1515577) (lf 1515577)) (node (lf 16040927463) (lf 1044940129259290680) (lf 16040927463) (lf 16040927463)) (node (lf 3457327) (lf 1044956066809085988) (lf 3457327) (lf 3457327))) (node (node (lf 990879889489084564) (lf 1135007169977434136) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1564855) (lf 12483035194) (lf 1564855) (lf 1564855)) (node (lf 16175194319) (lf 8117233999950018412552) (lf 16175194319) (lf 16175194319)) (node (lf 3506535) (lf 15838576700) (lf 3506535) (lf 3506535)))) (node (node (node (lf 872488965) (lf 92369916002344) (lf 1098986069003206724) (lf 872488965)) (node (lf 101716168335497) (lf 1080949679992766492) (lf 101716168335497) (lf 101716168335497)) (node (lf 64327672045651) (lf 666609717040283660) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846250203) (lf 1062926485121630220) (lf 16846250203) (lf 16846250203))) (node (node (lf 95118293049483) (lf 14631067738) (lf 95118293049483) (lf 95118293049483)) (node (lf 33538930286643) (lf 810742496564248620) (lf 33538930286643) (lf 33538930286643)) (node (lf 843877) (lf 105015306240042) (lf 843877) (lf 843877)) (node (lf 3318163) (lf 828753594659684388) (lf 3318163) (lf 3318163))) (node (node (lf 810733704834072708) (lf 138548129792016) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 66524279119897) (lf 819754096281436212) (lf 66524279119897) (lf 66524279119897)) (node (lf 13282196226605860028456) (lf 1044942878508122180) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3408193) (lf 127554489745446) (lf 3408193) (lf 3408193))) (node (node (lf 1564833) (lf 113256140750872) (lf 1564833) (lf 1564833)) (node (lf 1459221260487139394) (lf 8053751872) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1153054011731837160) (lf 747672308961034248) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3277173) (lf 120959835799626) (lf 3277173) (lf 3277173)))) (node (node (node (lf 1105927) (lf 107213927219244) (lf 1044956066809086032) (lf 1105927)) (node (lf 24741897609229) (lf 6715425583125804515368) (lf 24741897609229) (lf 24741897609229)) (node (lf 16577618119) (lf 990868890211549196) (lf 16577618119) (lf 16577618119)) (node (lf 139105067180253) (lf 1098959680723779604) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 9731956871) (lf 119857706958938) (lf 9731956871) (lf 9731956871)) (node (lf 33538661720085) (lf 837764095133827116) (lf 33538661720085) (lf 33538661720085)) (node (lf 1990891) (lf 1564732) (lf 1990891) (lf 1990891)) (node (lf 3358995) (lf 15570108452) (lf 3358995) (lf 3358995))) (node (node (lf 10330428900450345598984) (lf 774711497837576216) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 94905178124558541550665754) (lf 119858847760436) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15906726091) (lf 1062960575552520266) (lf 15906726091) (lf 15906726091)) (node (lf 3293511) (lf 14764703786) (lf 3293511) (lf 3293511))) (node (node (lf 6509830161) (lf 6715389547731715719196) (lf 6509830161) (lf 6509830161)) (node (lf 1630405) (lf 16912449620) (lf 1630405) (lf 1630405)) (node (lf 16846315731) (lf 8560117987306438590472) (lf 16846315731) (lf 16846315731)) (node (lf 3359103) (lf 134156257230956) (lf 3359103) (lf 3359103)))) (node (node (node (lf 22541666230281) (lf 13087719478) (lf 22541666230281) (lf 22541666230281)) (node (lf 25841409253391) (lf 9297996775047603634216) (lf 25841409253391) (lf 25841409253391)) (node (lf 1126020867820241050) (lf 882786897200971796) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 974943) (lf 801722102901522452) (lf 974943) (lf 974943))) (node (node (lf 720655664502898824) (lf 702640711002193936) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 93696104730989123407855654) (lf 11543707692) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7852564517) (lf 15839256684) (lf 7852564517) (lf 7852564517)) (node (lf 3178789) (lf 127550328635428) (lf 3178789) (lf 3178789))) (node (node (lf 33537050976269) (lf 1080958476085461016) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738221977645) (lf 12214599734) (lf 35738221977645) (lf 35738221977645)) (node (lf 139104396091621) (lf 1099008064269221996) (lf 139104396091621) (lf 139104396091621)) (node (lf 3490139) (lf 107764488110136) (lf 3490139) (lf 3490139))) (node (node (lf 88255274414894044026257412) (lf 7600869292068403839004) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1053962173398212802) (lf 119853210615892) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 139104664576181) (lf 666609716033650700) (lf 139104664576181) (lf 139104664576181)) (node (lf 89620666875928) (lf 882806687403638840) (lf 89620666875928) (lf 89620666875928))))) (node (node (node (node (lf 1597573) (lf 837759151358033948) (lf 127550328799292) (lf 1597573)) (node (lf 31338833174565) (lf 85768349941788) (lf 31338833174565) (lf 31338833174565)) (node (lf 1513271052884099088) (lf 891817738707189768) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 13872528070710259417144) (lf 120955675049996) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 13624270987) (lf 113262784528448) (lf 13624270987) (lf 13624270987)) (node (lf 133602945179827) (lf 1080956277062631464) (lf 133602945179827) (lf 133602945179827)) (node (lf 14832844956) (lf 12818448420) (lf 14832844956) (lf 14832844956)) (node (lf 8658034785) (lf 9002902902068126203924) (lf 8658034785) (lf 8658034785))) (node (node (lf 7748434236364146507923) (lf 837748699823554576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136309) (lf 98967723868206) (lf 66524279136309) (lf 66524279136309)) (node (lf 16040911047) (lf 108858027065404) (lf 16040911047) (lf 16040911047)) (node (lf 3359031) (lf 1099008059235991588) (lf 3359031) (lf 3359031))) (node (node (lf 270359) (lf 524312) (lf 270359) (lf 270359)) (node (lf 96718788228421268288241696) (lf 1135009369000935482) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911055) (lf 747672307484622856) (lf 16040911055) (lf 16040911055)) (node (lf 3309929) (lf 13153992772) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1409392645) (lf 107213658783784) (lf 8560280149878373056580) (lf 1409392645)) (node (lf 101166412513416) (lf 1080949680529866780) (lf 101166412513416) (lf 101166412513416)) (node (lf 64327135158293) (lf 12818939916) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727732019261) (lf 8707854071681992327180) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 95118293049477) (lf 16107462768) (lf 95118293049477) (lf 95118293049477)) (node (lf 33538661834789) (lf 9297969755648862617644) (lf 33538661834789) (lf 33538661834789)) (node (lf 942183) (lf 108864469516330) (lf 942183) (lf 942183)) (node (lf 3326217) (lf 344100) (lf 3326217) (lf 3326217))) (node (node (lf 810733704834072708) (lf 1080943082922999824) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 66524279021593) (lf 837768493180338228) (lf 66524279021593) (lf 66524279021593)) (node (lf 16175145189) (lf 909835982755938374) (lf 16175145189) (lf 16175145189)) (node (lf 3522881) (lf 7453286337776762372134) (lf 3522881) (lf 3522881))) (node (node (lf 1237135) (lf 119853210615832) (lf 1237135) (lf 1237135)) (node (lf 125357547602052) (lf 138546787385408) (lf 125357547602052) (lf 125357547602052)) (node (lf 140753663541480) (lf 9127297032) (lf 140753663541480) (lf 140753663541480)) (node (lf 3375481) (lf 15570108496) (lf 3375481) (lf 3375481)))) (node (node (node (lf 9597689991) (lf 11678277678) (lf 9003056058540317540434) (lf 9597689991)) (node (lf 59926403964941) (lf 810740298346299432) (lf 59926403964941) (lf 59926403964941)) (node (lf 51133398278219) (lf 1098983321835044876) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104664527069) (lf 9932603412) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 13892706443) (lf 131954482479200) (lf 13892706443) (lf 13892706443)) (node (lf 101716973740181) (lf 11543248940) (lf 101716973740181) (lf 101716973740181)) (node (lf 1990819) (lf 13154115652) (lf 1990819) (lf 1990819)) (node (lf 3277077) (lf 97860561813540) (lf 3277077) (lf 3277077))) (node (node (lf 6107144219) (lf 11274616856) (lf 6107144219) (lf 6107144219)) (node (lf 1126004372998078618) (lf 138550545711156) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1941613) (lf 134153237332048) (lf 1941613) (lf 1941613)) (node (lf 3244363) (lf 107757508788266) (lf 3244363) (lf 3244363))) (node (node (lf 1335331) (lf 7600833263271384809500) (lf 1335331) (lf 1335331)) (node (lf 1630345) (lf 983136) (lf 1630345) (lf 1630345)) (node (lf 2007157) (lf 1062924286098374664) (lf 2007157) (lf 2007157)) (node (lf 89619861536784) (lf 882803388868755506) (lf 89619861536784) (lf 89619861536784)))) (node (node (node (lf 92918464454791) (lf 1080963977066709046) (lf 92918464454791) (lf 92918464454791)) (node (lf 131403384938639) (lf 1080956277062369320) (lf 131403384938639) (lf 131403384938639)) (node (lf 53332555817045) (lf 990873288258060308) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105591) (lf 7231952420594004721684) (lf 2105591) (lf 2105591))) (node (node (lf 87970662170760) (lf 6346436645261274316816) (lf 87970662170760) (lf 87970662170760)) (node (lf 101717107957911) (lf 8855364991469339918380) (lf 101717107957911) (lf 101717107957911)) (node (lf 15638241477) (lf 860288695843356722) (lf 15638241477) (lf 15638241477)) (node (lf 3309861) (lf 1044942872669356068) (lf 3309861) (lf 3309861))) (node (node (lf 85835946946058649289785356) (lf 11677319192) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723839311917) (lf 981884780768084022) (lf 68723839311917) (lf 68723839311917)) (node (lf 1135039063399416036) (lf 6789032397843495747592) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3375457) (lf 115461069619256) (lf 3375457) (lf 3375457))) (node (node (lf 56628540203047) (lf 9297969746852769595420) (lf 56628540203047) (lf 56628540203047)) (node (lf 1695823) (lf 1080983764853325914) (lf 1695823) (lf 1695823)) (node (lf 138554908754100) (lf 828739301008506892) (lf 138554908754100) (lf 138554908754100)) (node (lf 102265520603160) (lf 945857082321141816) (lf 102265520603160) (lf 102265520603160)))))) (node (node (node (node (node (lf 155653) (lf 113262784528408) (lf 8707908139066776682552) (lf 155653)) (node (lf 127005338443943) (lf 837755296893321244) (lf 127005338443943) (lf 127005338443943)) (node (lf 130855776895174) (lf 630578720997998600) (lf 130855776895174) (lf 130855776895174)) (node (lf 8121147447) (lf 1062926485121433612) (lf 8121147447) (lf 8121147447))) (node (node (lf 11342520453) (lf 12483584058) (lf 11342520453) (lf 11342520453)) (node (lf 1466419) (lf 119858042454056) (lf 1466419) (lf 1466419)) (node (lf 68725718605853) (lf 516132) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056383) (lf 8707691946493453205524) (lf 2056383) (lf 2056383))) (node (node (lf 5570453523) (lf 94567664025616) (lf 5570453523) (lf 5570453523)) (node (lf 135801968418983) (lf 94566053740588) (lf 135801968418983) (lf 135801968418983)) (node (lf 1892455) (lf 945860937054306354) (lf 1892455) (lf 1892455)) (node (lf 3244331) (lf 111056043720740) (lf 3244331) (lf 3244331))) (node (node (lf 121506572230805) (lf 12080021528) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723570745373) (lf 981886979388473402) (lf 68723570745373) (lf 68723570745373)) (node (lf 1135039063399366828) (lf 8559919828922833928200) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3514795) (lf 13153894460) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204363) (lf 981874339434151964) (lf 1062970465587003452) (lf 1204363)) (node (lf 57727112241161) (lf 10469670940) (lf 57727112241161) (lf 57727112241161)) (node (lf 102158438020455122562727954) (lf 990866691188293640) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8255135803) (lf 7231952416195958210572) (lf 8255135803) (lf 8255135803))) (node (node (lf 80999653353768227677749252) (lf 131954482479168) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 133603213631667) (lf 783720899605282860) (lf 133603213631667) (lf 133603213631667)) (node (lf 778331) (lf 127550328922148) (lf 778331) (lf 778331)) (node (lf 17249050865) (lf 9002956945263654748180) (lf 17249050865) (lf 17249050865))) (node (node (lf 46732801187861) (lf 79171280175120) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279136297) (lf 11677630510) (lf 66524279136297) (lf 66524279136297)) (node (lf 9076870068535266164902) (lf 129749620613180) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391803) (lf 101166210285606) (lf 3391803) (lf 3391803))) (node (node (lf 188431) (lf 13825064984) (lf 188431) (lf 188431)) (node (lf 614467) (lf 14630469696) (lf 614467) (lf 614467)) (node (lf 62129722695761) (lf 882780298319003656) (lf 62129722695761) (lf 62129722695761)) (node (lf 3342701) (lf 134153572876356) (lf 3342701) (lf 3342701)))) (node (node (node (lf 4630814725) (lf 837764099630121004) (lf 990900775847329862) (lf 4630814725)) (node (lf 127555698237576) (lf 94569274638376) (lf 127555698237576) (lf 127555698237576)) (node (lf 12544308434414017740820) (lf 882782499154460684) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 114852675792889672658419804) (lf 891794094777729044) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 774704907278172292) (lf 16913031292) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 64324987412501) (lf 819749698234925100) (lf 64324987412501) (lf 64324987412501)) (node (lf 1990885) (lf 127556167467050) (lf 1990885) (lf 1990885)) (node (lf 3326221) (lf 491556) (lf 3326221) (lf 3326221))) (node (node (lf 1237139) (lf 819740897712504856) (lf 1237139) (lf 1237139)) (node (lf 101717040857256) (lf 98961684168756) (lf 101717040857256) (lf 101717040857256)) (node (lf 1925227) (lf 1044943978019749958) (lf 1925227) (lf 1925227)) (node (lf 3260741) (lf 7748542329347709157414) (lf 3260741) (lf 3260741))) (node (node (lf 2214830097) (lf 6862945485923151052828) (lf 2214830097) (lf 2214830097)) (node (lf 1695943) (lf 131955220676686) (lf 1695943) (lf 1695943)) (node (lf 7718199347) (lf 115457848393736) (lf 7718199347) (lf 7718199347)) (node (lf 3539321) (lf 129756465823826) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13355835527) (lf 12080930868) (lf 13355835527) (lf 13355835527)) (node (lf 11068532865973856059404) (lf 819747499211669544) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 138003542139083) (lf 12819005460) (lf 138003542139083) (lf 138003542139083)) (node (lf 1139548161054703836) (lf 115458653700116) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1187857) (lf 138549404860536) (lf 1187857) (lf 1187857)) (node (lf 134152768102578) (lf 94566053576748) (lf 134152768102578) (lf 134152768102578)) (node (lf 7852597349) (lf 778320) (lf 7852597349) (lf 7852597349)) (node (lf 3490073) (lf 1098976173398310948) (lf 3490073) (lf 3490073))) (node (node (lf 14698127515) (lf 819749693805658136) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311931) (lf 981883681256456244) (lf 68723839311931) (lf 68723839311931)) (node (lf 13429734148749317144620) (lf 1062964973599031378) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3260753) (lf 11945869362) (lf 3260753) (lf 3260753))) (node (node (lf 1368227) (lf 9297933718055750565916) (lf 1368227) (lf 1368227)) (node (lf 127556637982856) (lf 981897974504915022) (lf 127556637982856) (lf 127556637982856)) (node (lf 68727597867061) (lf 990866690986868744) (lf 68727597867061) (lf 68727597867061)) (node (lf 89619861864464) (lf 8707854092572713254962) (lf 89619861864464) (lf 89619861864464))))) (node (node (node (node (lf 155655) (lf 13087211544) (lf 1098986069003108412) (lf 155655)) (node (lf 127005875298439) (lf 837755299040804892) (lf 127005875298439) (lf 127005875298439)) (node (lf 1071970524325265550) (lf 105012487602184) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16577781943) (lf 990868890009813004) (lf 16577781943) (lf 16577781943))) (node (node (lf 2885787659) (lf 107214866743354) (lf 2885787659) (lf 2885787659)) (node (lf 63225610002451) (lf 138549740404776) (lf 63225610002451) (lf 63225610002451)) (node (lf 68725718556701) (lf 105015708942372) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153058960071049406) (lf 1062930883168141332) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 12013707411) (lf 8855211853688846254096) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 1080958476085887020) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7047274535) (lf 1098983324385181746) (lf 7047274535) (lf 7047274535)) (node (lf 3457325) (lf 134148203872292) (lf 3457325) (lf 3457325))) (node (node (lf 121506840682637) (lf 100059853537304) (lf 121506840682637) (lf 121506840682637)) (node (lf 516151) (lf 1135009369000771642) (lf 516151) (lf 516151)) (node (lf 7449731119) (lf 6567707497755597504520) (lf 7449731119) (lf 7449731119)) (node (lf 3309923) (lf 14093533244) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1597587) (lf 774711505823563816) (lf 9002920942854914785348) (lf 1597587)) (node (lf 57728185999369) (lf 10469965852) (lf 57728185999369) (lf 57728185999369)) (node (lf 16309182611) (lf 1062924286098661384) (lf 16309182611) (lf 16309182611)) (node (lf 16980598971) (lf 9002839847275296391180) (lf 16980598971) (lf 16980598971))) (node (node (lf 9887652997286160605188) (lf 13826023502) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 8929061900174174208146) (lf 6862999537914772619308) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12987084341976450695200) (lf 12819152934) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3219847) (lf 8707908119275567382548) (lf 3219847) (lf 3219847))) (node (node (lf 83418980840616371656237060) (lf 9664462864) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 66524816023605) (lf 1080959575597514798) (lf 66524816023605) (lf 66524816023605)) (node (lf 13282160193960349040680) (lf 945863680263340100) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3277117) (lf 111061815083046) (lf 3277117) (lf 3277117))) (node (node (lf 1319067) (lf 16107044888) (lf 1319067) (lf 1319067)) (node (lf 1663171) (lf 16912449600) (lf 1663171) (lf 1663171)) (node (lf 13577380161132323209296) (lf 1098953083654012936) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3506545) (lf 129755660517446) (lf 3506545) (lf 3506545)))) (node (node (node (lf 10000375941) (lf 13087637548) (lf 8117513259410799607882) (lf 10000375941)) (node (lf 90068884532266470469812234) (lf 774711502937882664) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1728663) (lf 909804096918732812) (lf 1728663) (lf 1728663)) (node (lf 114852675792886373586534460) (lf 990873288056274964) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 5301739535) (lf 1135020368882270286) (lf 5301739535) (lf 5301739535)) (node (lf 31339638464533) (lf 7600896322462261133356) (lf 31339638464533) (lf 31339638464533)) (node (lf 1990887) (lf 134153237332010) (lf 1990887) (lf 1990887)) (node (lf 3457297) (lf 655396) (lf 3457297) (lf 3457297))) (node (node (lf 31337759285257) (lf 85768349646872) (lf 31337759285257) (lf 31337759285257)) (node (lf 33539064487979) (lf 1135006070465888308) (lf 33539064487979) (lf 33539064487979)) (node (lf 7181262891) (lf 1098987173548294214) (lf 7181262891) (lf 7181262891)) (node (lf 3211591) (lf 491562) (lf 3211591) (lf 3211591))) (node (node (lf 4362346521) (lf 756690505747988508) (lf 4362346521) (lf 4362346521)) (node (lf 1630343) (lf 786516) (lf 1630343) (lf 1630343)) (node (lf 16443662515) (lf 134149546344456) (lf 16443662515) (lf 16443662515)) (node (lf 3416479) (lf 134155183489116) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7305658333200028598407) (lf 837769597188259894) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15839109260) (lf 837761895305265192) (lf 15839109260) (lf 15839109260)) (node (lf 138003407855771) (lf 828743701672427540) (lf 138003407855771) (lf 138003407855771)) (node (lf 1007735) (lf 134150351650836) (lf 1007735) (lf 1007735))) (node (node (lf 10035389081661512728584) (lf 6346382602065745772560) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 31339772796967) (lf 119858310889516) (lf 31339772796967) (lf 31339772796967)) (node (lf 7315693637) (lf 14764728412) (lf 7315693637) (lf 7315693637)) (node (lf 3522845) (lf 1098979471933243428) (lf 3522845) (lf 3522845))) (node (node (lf 14698111115) (lf 94563637493784) (lf 14698111115) (lf 14698111115)) (node (lf 33539064438813) (lf 100063611715638) (lf 33539064438813) (lf 33539064438813)) (node (lf 139104396091627) (lf 1098999268176199772) (lf 139104396091627) (lf 139104396091627)) (node (lf 3277139) (lf 127555295051826) (lf 3277139) (lf 3277139))) (node (node (lf 88255274414894044227608610) (lf 6862999529118679597084) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12175328519691862294538) (lf 1080977167783559246) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 112434528969722038816768052) (lf 9003001974662858768392) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 89619862126608) (lf 945857082320977976) (lf 89619862126608) (lf 89619862126608))))) (node (node (node (node (lf 1138821) (lf 774708756574732316) (lf 111056043720764) (lf 1138821)) (node (lf 8486322021408760414342) (lf 10469507100) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 62128917192721) (lf 860288693024784392) (lf 62128917192721) (lf 62128917192721)) (node (lf 13872528070710259515496) (lf 108861046964236) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 9597722763) (lf 1135014320964337722) (lf 9597722763) (lf 9597722763)) (node (lf 92487031319405306755432466) (lf 92367030485032) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12839492372788973043740) (lf 108858027065380) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8658067553) (lf 8117450179329202356244) (lf 8658067553) (lf 8658067553))) (node (node (lf 12013756563) (lf 810727103401459728) (lf 12013756563) (lf 12013756563)) (node (lf 35737953558581) (lf 9298239971626505338924) (lf 35737953558581) (lf 35737953558581)) (node (lf 16577798375) (lf 1062954527768805432) (lf 16577798375) (lf 16577798375)) (node (lf 3162419) (lf 1098999263142838308) (lf 3162419) (lf 3162419))) (node (node (lf 990879889489084556) (lf 12482723864) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1564847) (lf 131953878499386) (lf 1564847) (lf 1564847)) (node (lf 16175194287) (lf 8559955857719852957704) (lf 16175194287) (lf 16175194287)) (node (lf 3539303) (lf 16375513148) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1409359877) (lf 107213658521640) (lf 8117513256112264724548) (lf 1409359877)) (node (lf 128105521160359) (lf 85769960718364) (lf 128105521160359) (lf 128105521160359)) (node (lf 51132995624981) (lf 105012755988492) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846250171) (lf 882782498147827724) (lf 16846250171) (lf 16846250171))) (node (node (lf 86321394720901) (lf 14631329882) (lf 86321394720901) (lf 86321394720901)) (node (lf 31339638579237) (lf 8043591158634331406380) (lf 31339638579237) (lf 31339638579237)) (node (lf 876645) (lf 12818284586) (lf 876645) (lf 876645)) (node (lf 3326211) (lf 91263491948580) (lf 3326211) (lf 3326211))) (node (node (lf 85771907383428) (lf 927820693713305616) (lf 85771907383428) (lf 85771907383428)) (node (lf 35737953443865) (lf 837768491032854580) (lf 35737953443865) (lf 35737953443865)) (node (lf 16175145191) (lf 1044942872669577284) (lf 16175145191) (lf 16175145191)) (node (lf 3440961) (lf 129753513033766) (lf 3440961) (lf 3440961))) (node (node (lf 1269911) (lf 6443139096) (lf 1269911) (lf 1269911)) (node (lf 1459221259480481796) (lf 138546787287104) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1153054011731837160) (lf 8560036922513145774088) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3309941) (lf 127556905664586) (lf 3309941) (lf 3309941)))) (node (node (node (lf 2617319431) (lf 1080958479508570156) (lf 1098999263142838352) (lf 2617319431)) (node (lf 59926403964965) (lf 810740296198815784) (lf 59926403964965) (lf 59926403964965)) (node (lf 16577519767) (lf 1044940126306500620) (lf 16577519767) (lf 16577519767)) (node (lf 141304224719085) (lf 91269397528596) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 11745239183) (lf 119859854442586) (lf 11745239183) (lf 11745239183)) (node (lf 64325524299813) (lf 8855274919476792344620) (lf 64325524299813) (lf 64325524299813)) (node (lf 1925315) (lf 778300) (lf 1925315) (lf 1925315)) (node (lf 3424531) (lf 15838576676) (lf 3424531) (lf 3424531))) (node (node (lf 10330428900450345582600) (lf 810740295393411096) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 94905178124558541550600218) (lf 12080382004) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16040943819) (lf 1062960569982378058) (lf 16040943819) (lf 16040943819)) (node (lf 3342663) (lf 15570108458) (lf 3342663) (lf 3342663))) (node (node (lf 6510092321) (lf 6862963500321660567580) (lf 6510092321) (lf 6510092321)) (node (lf 15637995717) (lf 14630518874) (lf 15637995717) (lf 15637995717)) (node (lf 16846315699) (lf 74772159889416) (lf 16846315699) (lf 16846315699)) (node (lf 3383707) (lf 828760191998033970) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9739988966106397196292) (lf 927848737836482614) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 61026049810471) (lf 11274813480) (lf 61026049810471) (lf 61026049810471)) (node (lf 1126020867820175514) (lf 891794096455729172) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 909407) (lf 8560090972305744085012) (lf 909407) (lf 909407))) (node (node (lf 720655664502898824) (lf 85771570872336) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 93696104730989123407855638) (lf 138550008840236) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6778560549) (lf 15838576735) (lf 6778560549) (lf 6778560549)) (node (lf 3195173) (lf 134148203708452) (lf 3195173) (lf 3195173))) (node (node (lf 51129237020685) (lf 94566053412888) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738221977629) (lf 131953610063926) (lf 35738221977629) (lf 35738221977629)) (node (lf 132507057823917) (lf 5460866824533992112136) (lf 132507057823917) (lf 132507057823917)) (node (lf 3244381) (lf 108863999754296) (lf 3244381) (lf 3244381))) (node (node (lf 1368103) (lf 810733700471226396) (lf 1368103) (lf 1368103)) (node (lf 981897982089117834) (lf 1080983764853276756) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 139104664461493) (lf 8117234002149041668108) (lf 139104664461493) (lf 139104664461493)) (node (lf 107213658325016) (lf 7748515317645549535288) (lf 107213658325016) (lf 107213658325016))))) (node (node (node (node (lf 1138823) (lf 89620667170844) (lf 134148203872316) (lf 1138823)) (node (lf 22542605918217) (lf 1080949679992602652) (lf 22542605918217) (lf 22542605918217)) (node (lf 12396716473473078771728) (lf 891787499385962504) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 13872528070710125199416) (lf 127552744914956) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 13624369291) (lf 119857706909760) (lf 13624369291) (lf 13624369291)) (node (lf 102816485367955) (lf 92367030583336) (lf 102816485367955) (lf 102816485367955)) (node (lf 138553297944732) (lf 115461539381284) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658034753) (lf 909808493958610964) (lf 8658034753) (lf 8658034753))) (node (node (lf 1220629) (lf 102264245534736) (lf 1220629) (lf 1220629)) (node (lf 35737953558569) (lf 810743596881182766) (lf 35737953558569) (lf 35737953558569)) (node (lf 16040911015) (lf 111057050353724) (lf 16040911015) (lf 16040911015)) (node (lf 3424567) (lf 11140415526) (lf 3424567) (lf 3424567))) (node (node (lf 270351) (lf 5637668888) (lf 270351) (lf 270351)) (node (lf 11806492703664705601568) (lf 1080966172667281466) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040911023) (lf 9127100424) (lf 16040911023) (lf 16040911023)) (node (lf 3342697) (lf 115461874925636) (lf 3342697) (lf 3342697)))) (node (node (node (lf 2483134469) (lf 1080956280485314600) (lf 9003002007648207601732) (lf 2483134469)) (node (lf 127555698237606) (lf 6641602578033813061672) (lf 127555698237606) (lf 127555698237606)) (node (lf 64327672045637) (lf 9396019212) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727329366109) (lf 8707908114877520871436) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6346382602072256233604) (lf 16107724912) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 33538661834773) (lf 819749694476828716) (lf 33538661834773) (lf 33538661834773)) (node (lf 942187) (lf 111063492804650) (lf 942187) (lf 942187)) (node (lf 3358987) (lf 5369053220) (lf 3358987) (lf 3358987))) (node (node (lf 98966516703364) (lf 1134986279256752144) (lf 98966516703364) (lf 98966516703364)) (node (lf 101717107974313) (lf 8855274923874838855732) (lf 101717107974313) (lf 101717107974313)) (node (lf 132506789388457) (lf 108864469598278) (lf 132506789388457) (lf 132506789388457)) (node (lf 3547567) (lf 8560118003799113007142) (lf 3547567) (lf 3547567))) (node (node (lf 1564815) (lf 1080983764853276696) (lf 1564815) (lf 1564815)) (node (lf 1468229558850871362) (lf 138546787582016) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 140753663525096) (lf 107761266884616) (lf 140753663525096) (lf 140753663525096)) (node (lf 3408249) (lf 15838576720) (lf 3408249) (lf 3408249)))) (node (node (node (lf 10134560903) (lf 13087653934) (lf 9003056064037875679324) (lf 10134560903)) (node (lf 33538124849165) (lf 8855247895680004816936) (lf 33538124849165) (lf 33538124849165)) (node (lf 104576584825608357357895706) (lf 105013292859412) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445872513900345131228) (lf 107762072190996) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 11745222791) (lf 10939727968) (lf 11745222791) (lf 11745222791)) (node (lf 134702591025331) (lf 927836086473326636) (lf 134702591025331) (lf 134702591025331)) (node (lf 1597603) (lf 13289119814) (lf 1597603) (lf 1597603)) (node (lf 3293461) (lf 891810587452260388) (lf 3293461) (lf 3293461))) (node (node (lf 6107389979) (lf 92364614205464) (lf 6107389979) (lf 6107389979)) (node (lf 137451705688218) (lf 927840484922605620) (lf 137451705688218) (lf 137451705688218)) (node (lf 62129722712109) (lf 990907379560972370) (lf 62129722712109) (lf 62129722712109)) (node (lf 3293515) (lf 115454224498730) (lf 3293515) (lf 3293515))) (node (node (lf 303139) (lf 774704903452196892) (lf 303139) (lf 303139)) (node (lf 15637995657) (lf 16912449632) (lf 15637995657) (lf 15637995657)) (node (lf 66528306159701) (lf 882780299124572168) (lf 66528306159701) (lf 66528306159701)) (node (lf 774708755769425936) (lf 7748515314347014651954) (lf 774708755769425936) (lf 774708755769425936)))) (node (node (node (lf 9731907719) (lf 100066497855542) (lf 9731907719) (lf 9731907719)) (node (lf 104465350049934) (lf 92367030321192) (lf 104465350049934) (lf 104465350049934)) (node (lf 68725987057755) (lf 1044940126843371540) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105583) (lf 828743700665794580) (lf 2105583) (lf 2105583))) (node (node (lf 87970662154376) (lf 6641584550441164013584) (lf 87970662154376) (lf 87970662154376)) (node (lf 135802102669491) (lf 927836089292013612) (lf 135802102669491) (lf 135802102669491)) (node (lf 16443613413) (lf 105015306321970) (lf 16443613413) (lf 16443613413)) (node (lf 3326245) (lf 1062957271447273508) (lf 3326245) (lf 3326245))) (node (node (lf 85837127537679366701088780) (lf 95663954444312) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 68723839311901) (lf 100063611977782) (lf 68723839311901) (lf 68723839311901)) (node (lf 9298240007368016167084) (lf 630578718649188360) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3408225) (lf 120958627840056) (lf 3408225) (lf 3408225))) (node (node (lf 88859811120682653817520134) (lf 819740898383806492) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535523139655) (lf 119854821277786) (lf 44535523139655) (lf 44535523139655)) (node (lf 134706416615604) (lf 882782497342259212) (lf 134706416615604) (lf 134706416615604)) (node (lf 10939269144) (lf 990893079265935416) (lf 10939269144) (lf 10939269144)))))) (node (node (node (node (node (lf 286725) (lf 10939531288) (lf 107757508788284) (lf 286725)) (node (lf 100616656707719) (lf 102265050841116) (lf 100616656707719) (lf 100616656707719)) (node (lf 113813011087502) (lf 666607518017028104) (lf 113813011087502) (lf 113813011087502)) (node (lf 2023667) (lf 91268860657676) (lf 2023667) (lf 2023667))) (node (node (lf 11342585993) (lf 13087752250) (lf 11342585993) (lf 11342585993)) (node (lf 32439284441139) (lf 11275075624) (lf 32439284441139) (lf 32439284441139)) (node (lf 68725987057749) (lf 1564708) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023663) (lf 9002839851673342902292) (lf 2023663) (lf 2023663))) (node (node (lf 82814444134824463330082835) (lf 7600833256674315042832) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135801968418967) (lf 1135001672419541036) (lf 135801968418967) (lf 135801968418967)) (node (lf 7449944167) (lf 990896933328093234) (lf 7449944167) (lf 7449944167)) (node (lf 3260715) (lf 1098989367538040868) (lf 3260715) (lf 3260715))) (node (node (lf 121506572230797) (lf 98961684070424) (lf 121506572230797) (lf 121506572230797)) (node (lf 95509714816837451367415836) (lf 102261024358458) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1957999) (lf 8707493781512778776584) (lf 1957999) (lf 1957999)) (node (lf 3539297) (lf 13288128572) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1335435) (lf 89620667432988) (lf 1098999263142838332) (lf 1335435)) (node (lf 31338833158153) (lf 119857237147676) (lf 31338833158153) (lf 31338833158153)) (node (lf 12470512453668770955282) (lf 1044940126038065160) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16980599027) (lf 7305739392490930634764) (lf 16980599027) (lf 16980599027))) (node (node (lf 9887652990688889487364) (lf 10939727936) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 6863008549520194945170) (lf 783720901215895596) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 778319) (lf 129755190755364) (lf 778319) (lf 778319)) (node (lf 17249042672) (lf 8560280123490093989908) (lf 17249042672) (lf 17249042672))) (node (node (lf 83418980840616371656237074) (lf 1134986279256588304) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 66524279136281) (lf 11677728814) (lf 66524279136281) (lf 66524279136281)) (node (lf 1908841) (lf 891820484734795844) (lf 1908841) (lf 1908841)) (node (lf 3440955) (lf 11140562982) (lf 3440955) (lf 3440955))) (node (node (lf 778263) (lf 688152) (lf 778263) (lf 778263)) (node (lf 680003) (lf 786496) (lf 680003) (lf 680003)) (node (lf 111225898279995991999184976) (lf 74772159692808) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3285391) (lf 13288210502) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9463472261) (lf 94568939257900) (lf 9003002008747719229510) (lf 9463472261)) (node (lf 32438747504683) (lf 774711500521963560) (lf 32438747504683) (lf 32438747504683)) (node (lf 12544308438262509764628) (lf 891817738975625228) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 114852675792889672658419772) (lf 909808493555646484) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 774704907479523460) (lf 113260637192270) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 33538930286629) (lf 9297978762848117375020) (lf 33538930286629) (lf 33538930286629)) (node (lf 1876163) (lf 127550328922154) (lf 1876163) (lf 1876163)) (node (lf 3375377) (lf 13153894436) (lf 3375377) (lf 3375377))) (node (node (lf 12282159239) (lf 85766202163224) (lf 12282159239) (lf 12282159239)) (node (lf 12416630952) (lf 98962489475124) (lf 12416630952) (lf 12416630952)) (node (lf 7449976939) (lf 1044943972181205062) (lf 7449976939) (lf 7449976939)) (node (lf 3293509) (lf 8707773021182350671910) (lf 3293509) (lf 3293509))) (node (node (lf 4362346525) (lf 756690503600504860) (lf 4362346525) (lf 4362346525)) (node (lf 15503843527) (lf 13825409102) (lf 15503843527) (lf 15503843527)) (node (lf 16577896691) (lf 120955406614536) (lf 16577896691) (lf 16577896691)) (node (lf 3187075) (lf 134154512400466) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208417415) (lf 98966986031156) (lf 11208417415) (lf 11208417415)) (node (lf 1417356) (lf 9297978760649094119464) (lf 1417356) (lf 1417356)) (node (lf 121510733373595) (lf 9932890132) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153060609204256988) (lf 120956211920916) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 44531361882121) (lf 79169132363792) (lf 44531361882121) (lf 44531361882121)) (node (lf 134152566751380) (lf 1135001672419377196) (lf 134152566751380) (lf 134152566751380)) (node (lf 7047258181) (lf 14094426194) (lf 7047258181) (lf 7047258181)) (node (lf 3391773) (lf 101159096746020) (lf 3391773) (lf 3391773))) (node (node (lf 12550627475) (lf 837764092583575576) (lf 12550627475) (lf 12550627475)) (node (lf 33539064504365) (lf 1080962874132398132) (lf 33539064504365) (lf 33539064504365)) (node (lf 13429788193594314407980) (lf 1062964968028889170) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3293521) (lf 107764085456946) (lf 3293521) (lf 3293521))) (node (node (lf 1466531) (lf 6641611578635998052380) (lf 1466531) (lf 1466531)) (node (lf 12175328519692063694914) (lf 113256140800078) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 66528306045013) (lf 8117513223126915891208) (lf 66528306045013) (lf 66528306045013)) (node (lf 10939924496) (lf 9003056040948131495986) (lf 10939924496) (lf 10939924496))))) (node (node (node (node (lf 155659) (lf 138549404860440) (lf 108857020432444) (lf 155659)) (node (lf 6715398561535624495238) (lf 8855274910680699322396) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 62128917192783) (lf 12818907144) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023607) (lf 101164465455116) (lf 2023607) (lf 2023607))) (node (node (lf 5033271307) (lf 1080966176089964602) (lf 5033271307) (lf 5033271307)) (node (lf 63225878437907) (lf 927833887852838952) (lf 63225878437907) (lf 63225878437907)) (node (lf 12839492374438441861204) (lf 12818284580) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2105473) (lf 1098959680723976212) (lf 2105473) (lf 2105473))) (node (node (lf 14161191059) (lf 95667175669776) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 94566053838892) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6912794663) (lf 105015708975160) (lf 6912794663) (lf 6912794663)) (node (lf 3359023) (lf 990907372917112868) (lf 3359023) (lf 3359023))) (node (node (lf 121506572181645) (lf 12214255640) (lf 121506572181645) (lf 121506572181645)) (node (lf 516143) (lf 113262180548666) (lf 516143) (lf 516143)) (node (lf 16175194347) (lf 666607515668217864) (lf 16175194347) (lf 16175194347)) (node (lf 3342691) (lf 14764703804) (lf 3342691) (lf 3342691)))) (node (node (node (lf 7158066364012550996100) (lf 837761900606865448) (lf 945863679390908484) (lf 7158066364012550996100)) (node (lf 10920940896786378440740) (lf 138548935098396) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1089990970752647314) (lf 1098983321566609416) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846315739) (lf 76971183144972) (lf 16846315739) (lf 16846315739))) (node (node (lf 86321394720907) (lf 1335380) (lf 86321394720907) (lf 86321394720907)) (node (lf 8929061901273685835922) (lf 810742495222071340) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 106390194929471084095471648) (lf 1564714) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3285391) (lf 9003056024455457079316) (lf 3285391) (lf 3285391))) (node (node (lf 99516339626131) (lf 131951059927056) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339638497305) (lf 6863008549512073887796) (lf 31339638497305) (lf 31339638497305)) (node (lf 13282196222757368004648) (lf 990899682979577924) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3350935) (lf 11140726822) (lf 3350935) (lf 3350935))) (node (node (lf 1319063) (lf 983064) (lf 1319063) (lf 1319063)) (node (lf 1728707) (lf 113256140750912) (lf 1728707) (lf 1728707)) (node (lf 132507192107241) (lf 91268592222216) (lf 132507192107241) (lf 132507192107241)) (node (lf 3539313) (lf 134153707094086) (lf 3539313) (lf 3539313)))) (node (node (node (lf 13221601413) (lf 981879287706239020) (lf 9002956974950468698186) (lf 13221601413)) (node (lf 1417261) (lf 9297933724652820332584) (lf 1417261) (lf 1417261)) (node (lf 2023623) (lf 945860934504169484) (lf 2023623) (lf 2023623)) (node (lf 139105067245805) (lf 1044916484390027284) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 5301985295) (lf 10939531348) (lf 5301985295) (lf 5301985295)) (node (lf 64325255864357) (lf 837764094328520748) (lf 64325255864357) (lf 64325255864357)) (node (lf 1892547) (lf 12819251250) (lf 1892547) (lf 1892547)) (node (lf 3490065) (lf 14093533220) (lf 3490065) (lf 3490065))) (node (node (lf 10330428900450345598996) (lf 1080949679992307736) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 32439015923739) (lf 113261777895476) (lf 32439015923739) (lf 32439015923739)) (node (lf 16040960235) (lf 1044946177043005514) (lf 16040960235) (lf 16040960235)) (node (lf 3227975) (lf 13153894442) (lf 3227975) (lf 3227975))) (node (node (lf 6509830169) (lf 9297915703657241051164) (lf 6509830169) (lf 6509830169)) (node (lf 15503777927) (lf 16107044948) (lf 15503777927) (lf 15503777927)) (node (lf 16577880275) (lf 9002812823478508863496) (lf 16577880275) (lf 16577880275)) (node (lf 3506557) (lf 129757942218856) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1122313) (lf 100066497396790) (lf 1122313) (lf 1122313)) (node (lf 15839109260) (lf 837761896110571560) (lf 15839109260) (lf 15839109260)) (node (lf 1126020867820241098) (lf 81370236289044) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 1007711) (lf 801722101559345172) (lf 1007711) (lf 1007711))) (node (node (lf 79724190736521) (lf 6641530507245635469328) (lf 79724190736521) (lf 79724190736521)) (node (lf 30239992635415) (lf 11543511084) (lf 30239992635415) (lf 30239992635415)) (node (lf 7315693605) (lf 15570821224) (lf 7315693605) (lf 7315693605)) (node (lf 3359007) (lf 5369200676) (lf 3359007) (lf 3359007))) (node (node (lf 14698373275) (lf 981879282806915096) (lf 14698373275) (lf 14698373275)) (node (lf 68723570860077) (lf 1135007169977516086) (lf 68723570860077) (lf 68723570860077)) (node (lf 132507057873069) (lf 1062977068226936936) (lf 132507057873069) (lf 132507057873069)) (node (lf 3424597) (lf 129754318340146) (lf 3424597) (lf 3424597))) (node (node (lf 88255274378863047984037892) (lf 810733699129049116) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 129207314800843) (lf 113257751511118) (lf 129207314800843) (lf 129207314800843)) (node (lf 112434676543674628493180980) (lf 666609713080860684) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 1080953530431176720) (lf 1044936275599523896) (lf 1080953530431176720) (lf 1080953530431176720))))) (node (node (node (node (lf 1204357) (lf 810737553593761820) (lf 115454224498748) (lf 1204357)) (node (lf 8486322024707295297670) (lf 927827290380304412) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1513271053890756686) (lf 882810539452432392) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 13872528070710259515448) (lf 111060070252556) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10403029131) (lf 1335360) (lf 10403029131) (lf 10403029131)) (node (lf 102816619602099) (lf 1134999473396285480) (lf 102816619602099) (lf 102816619602099)) (node (lf 139103053766813) (lf 111063492804644) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067521) (lf 9002893894868871446548) (lf 8658067521) (lf 8658067521))) (node (node (lf 14161240211) (lf 810727104206766096) (lf 14161240211) (lf 14161240211)) (node (lf 31339772813353) (lf 1135001672419835948) (lf 31339772813353) (lf 31339772813353)) (node (lf 15638257863) (lf 1098983324787834936) (lf 15638257863) (lf 15638257863)) (node (lf 3227955) (lf 1062977062656868388) (lf 3227955) (lf 3227955))) (node (node (lf 990878240020267148) (lf 102261024309272) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11806208975238779568160) (lf 12483231802) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040943823) (lf 8707529810309797806088) (lf 16040943823) (lf 16040943823)) (node (lf 3178857) (lf 108864805060676) (lf 3178857) (lf 3178857)))) (node (node (node (lf 2483101701) (lf 11275624488) (lf 8560235113882099269700) (lf 2483101701)) (node (lf 128104447402121) (lf 1134992876326518812) (lf 128104447402121) (lf 128104447402121)) (node (lf 64327135158341) (lf 76972189581324) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846119099) (lf 8707754992490189996044) (lf 16846119099) (lf 16846119099))) (node (node (lf 95117487743109) (lf 1335392) (lf 95117487743109) (lf 95117487743109)) (node (lf 31339638579221) (lf 810742497369554988) (lf 31339638579221) (lf 31339638579221)) (node (lf 942181) (lf 107764957872170) (lf 942181) (lf 942181)) (node (lf 3211529) (lf 909818389160312868) (lf 3211529) (lf 3211529))) (node (node (lf 98966516703378) (lf 981863889644453904) (lf 98966516703378) (lf 98966516703378)) (node (lf 66524816023593) (lf 102266661453876) (lf 66524816023593) (lf 66524816023593)) (node (lf 132506789404841) (lf 1062957277017636932) (lf 132506789404841) (lf 132506789404841)) (node (lf 3473729) (lf 134151559610406) (lf 3473729) (lf 3473729))) (node (node (lf 1269903) (lf 131948912214040) (lf 1269903) (lf 1269903)) (node (lf 11953940565910645915652) (lf 119853210615872) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 132507124990184) (lf 97865662087176) (lf 132507124990184) (lf 132507124990184)) (node (lf 3342709) (lf 14093533264) (lf 3342709) (lf 3342709)))) (node (node (node (lf 4764803079) (lf 94568939716652) (lf 8560280157574954451026) (lf 4764803079)) (node (lf 33538124898317) (lf 98967321215016) (lf 33538124898317) (lf 33538124898317)) (node (lf 135254024700054) (lf 1044912086343999500) (lf 135254024700054) (lf 135254024700054)) (node (lf 141304224719069) (lf 97866467393556) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 13892722831) (lf 1135026965952036954) (lf 13892722831) (lf 13892722831)) (node (lf 64325524299797) (lf 837764096744439852) (lf 64325524299797) (lf 64325524299797)) (node (lf 1925283) (lf 13153894463) (lf 1925283) (lf 1925283)) (node (lf 3490067) (lf 16375513124) (lf 3490067) (lf 3490067))) (node (node (lf 1269787) (lf 819747494782369816) (lf 1269787) (lf 1269787)) (node (lf 104466155454618) (lf 131953475846196) (lf 104466155454618) (lf 104466155454618)) (node (lf 16846250187) (lf 115461539381328) (lf 16846250187) (lf 16846250187)) (node (lf 3162443) (lf 15838576682) (lf 3162443) (lf 3162443))) (node (node (lf 10805813393) (lf 774704902110019612) (lf 10805813393) (lf 10805813393)) (node (lf 13356277897) (lf 138553095848026) (lf 13356277897) (lf 13356277897)) (node (lf 16309182643) (lf 990866690986704904) (lf 16309182643) (lf 16309182643)) (node (lf 3506559) (lf 9002839868166017318962) (lf 3506559) (lf 3506559)))) (node (node (node (lf 9740061023700435124228) (lf 981884785264377910) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11142328850567594852366) (lf 92364614402088) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1126020317460381850) (lf 909808494965243924) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 115457138689183988937637950) (lf 9002812830075578630164) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 79724123619464) (lf 702640712344371216) (lf 79724123619464) (lf 79724123619464)) (node (lf 93696104730989123407757334) (lf 927836086876094508) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15906709733) (lf 16376127604) (lf 15906709733) (lf 15906709733)) (node (lf 3227941) (lf 945863679390810148) (lf 3227941) (lf 3227941))) (node (node (lf 51131384569877) (lf 1135001672419213336) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723839311925) (lf 12214796342) (lf 68723839311925) (lf 68723839311925)) (node (lf 139104396091565) (lf 630578717038575624) (lf 139104396091565) (lf 139104396091565)) (node (lf 3277149) (lf 111063023042616) (lf 3277149) (lf 3277149))) (node (node (lf 30239724216359) (lf 810733701276532764) (lf 30239724216359) (lf 30239724216359)) (node (lf 1053955576127045770) (lf 131948912312404) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 138554908754148) (lf 8707529812508821061644) (lf 138554908754148) (lf 138554908754148)) (node (lf 94568939094040) (lf 8117450199120411656248) (lf 94568939094040) (lf 94568939094040))))) (node (node (node (node (lf 1204359) (lf 10940022812) (lf 990907372917112892) (lf 1204359)) (node (lf 57727112241189) (lf 85769960554524) (lf 57727112241189) (lf 57727112241189)) (node (lf 1728595) (lf 909832137216704520) (lf 1728595) (lf 1728595)) (node (lf 2056315) (lf 129751768203276) (lf 2056315) (lf 2056315))) (node (node (lf 909811796654784651) (lf 10939531328) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 133603213615283) (lf 9298239969427482083368) (lf 133603213615283) (lf 133603213615283)) (node (lf 138553297944732) (lf 115455096930340) (lf 138553297944732) (lf 138553297944732)) (node (lf 8657969249) (lf 990873288056635412) (lf 8657969249) (lf 8657969249))) (node (node (lf 29139004497941) (lf 9297996761853464100880) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953558553) (lf 837765192497971246) (lf 35737953558553) (lf 35737953558553)) (node (lf 16577781959) (lf 115455096930364) (lf 16577781959) (lf 16577781959)) (node (lf 3506487) (lf 91263491981350) (lf 3506487) (lf 3506487))) (node (node (lf 778273) (lf 6442975256) (lf 778273) (lf 778273)) (node (lf 11806492703664705568800) (lf 1135009369001033786) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040714415) (lf 801715503818375176) (lf 16040714415) (lf 16040714415)) (node (lf 3178861) (lf 120959433146436) (lf 3178861) (lf 3178861)))) (node (node (node (lf 4630618117) (lf 107213658980392) (lf 8707908145663846449220) (lf 4630618117)) (node (lf 127554691580040) (lf 6715389554328785485864) (lf 127554691580040) (lf 127554691580040)) (node (lf 51132995510293) (lf 860285394758287372) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727329366077) (lf 9932406804) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 702640716170477700) (lf 1335416) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 64325524299827) (lf 100067101294636) (lf 64325524299827) (lf 64325524299827)) (node (lf 106994141370981130044981282) (lf 111057050353706) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440907) (lf 120952453414948) (lf 3440907) (lf 3440907))) (node (node (lf 1237015) (lf 981863890047156240) (lf 1237015) (lf 1237015)) (node (lf 101717040857256) (lf 9297996781644673400884) (lf 101717040857256) (lf 101717040857256)) (node (lf 15638241449) (lf 945864786217418822) (lf 15638241449) (lf 15638241449)) (node (lf 3178821) (lf 891803990382575654) (lf 3178821) (lf 3178821))) (node (node (lf 855771900466610318) (lf 8053850136) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1468216364241534982) (lf 13825114190) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 1990771) (lf 108860778528776) (lf 1990771) (lf 1990771)) (node (lf 3424633) (lf 16375513168) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11208302727) (lf 95668451147822) (lf 9003074078436385194076) (lf 11208302727)) (node (lf 59927477723173) (lf 6863008542915004121128) (lf 59927477723173) (lf 59927477723173)) (node (lf 121510733439179) (lf 81370236092436) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060609606975724) (lf 108861583835156) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 13892706439) (lf 13087211616) (lf 13892706439) (lf 13892706439)) (node (lf 134702322573461) (lf 94563637657644) (lf 134702322573461) (lf 134702322573461)) (node (lf 8929278100447367282850) (lf 13288333382) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326229) (lf 909824986230177828) (lf 3326229) (lf 3326229))) (node (node (lf 10537361555) (lf 92367030124568) (lf 10537361555) (lf 10537361555)) (node (lf 35738222026805) (lf 98962489638964) (lf 35738222026805) (lf 35738222026805)) (node (lf 68727060930605) (lf 990907373118521426) (lf 68727060930605) (lf 68727060930605)) (node (lf 3178833) (lf 120952453726250) (lf 3178833) (lf 3178833))) (node (node (lf 319523) (lf 774704904257503260) (lf 319523) (lf 319523)) (node (lf 1908933) (lf 16107110512) (lf 1908933) (lf 1908933)) (node (lf 68727329415221) (lf 7748515291257270468616) (lf 68727329415221) (lf 68727329415221)) (node (lf 810737552788455440) (lf 9002902918560800620594) (lf 810737552788455440) (lf 810737552788455440)))) (node (node (node (lf 11342520455) (lf 1135007172595253302) (lf 11342520455) (lf 11342520455)) (node (lf 130854635823270) (lf 1134999473396121640) (lf 130854635823270) (lf 130854635823270)) (node (lf 53332555816989) (lf 1044916484390510612) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105535) (lf 7748461254658811691028) (lf 2105535) (lf 2105535))) (node (node (lf 1204243) (lf 92368640737296) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 9298086849239174463532) (lf 101717107859607) (lf 101717107859607)) (node (lf 15906676933) (lf 882810542271004722) (lf 15906676933) (lf 15906676933)) (node (lf 3162407) (lf 1098986069003108388) (lf 3162407) (lf 3162407))) (node (node (lf 85837127663781805736280084) (lf 1080959575597105176) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 33538661785629) (lf 12482773050) (lf 33538661785629) (lf 33538661785629)) (node (lf 1080994218402152620) (lf 7231754255613330292744) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3440993) (lf 127555697705016) (lf 3440993) (lf 3440993))) (node (node (lf 88859811120685952352403462) (lf 100066027552796) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 113813078204559) (lf 131949449314400) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135041812513980596) (lf 76971182948364) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 13086752792) (lf 1098979471933440056) (lf 13086752792) (lf 13086752792)))))))
set_option maxRecDepth 524288 in
private def p30017 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9ec0df514783ce18b431382aea28b037406c802e876f0e841db514389461a8c25651419cce3e3c0b98e1aa27f0d8c89c513d8c56125c330513b86f244e62448a7ca26f0e5406a909ea06b10ec81a51358d3612246ca81c90f0e05fc376c73d0dd929f60ea8a7ca26718b41ac44b1894612c282cc5910b1e137a30ac4a30d3612b430a903d8efe1efe3e087be9b2b128c0e48489095926364c68d9512b20c844ab4d9586720c9c530498d86760c9419b898c9b27364c3fa83391069364e19d83370ffd35f64098835107635f44184d859bb236140b98d949b07071c5368a911afb0d8c53e4d759afa360c0bb81791ae9360e6c981731b05363e28c85429afb363c6be81751bad408602f80490111299638a873e94233aac81e843920b126461d080430252379c1db495f9322257a4f1ca65143e28441b089e297171a942bb865e96db3a3c810843920192b5e7d28e6d08723f1a406c83f11520cd44064a7d89461a8c25690e3210929965c58ae506c62b5a4d0c4cf004608521adc39106b526464c88335063e29924c8ca7d06462db24afc99112be0c744d05131821e10ba897d129225544b60b5835ca257017c10a51298a421474346429383c60a4a5c5c36d06f22e2a893c62d06b544965d58a2d06c62e5a86ec6a521b9448e3cd86b98ef21ae2890c1e50a32084288fc0cb04f10d761c8835ca23b0e44316835ca237075c05c80f885070e54141511989ce14ba840c59d0b32137a5a5c1e1011a0932599c4e7076d262e6dc80e71c1d2606840898113162cc419c8b3293170c7c1938b4a930342044c589810642260a359c3a50a9a1acc6f6c1e1012209321dcc4ed07711d1e3bc87468dbb1de436e4de78e921b7e39786de9bc3379c6f684371bc1421e2919086a22f13dc28c90f4a22b035407c439d8d2a0e240ea837b0739444e34b839aa223128c34f8415095d199e05c80b30cce018c017510f874213b41da510d81ce24b2864c4eb006e4322885c08d217d4426275863f0ad1441e38186f28497024412547158f8e1c5207ecaef0abe2f7207bc0fd036203da821d10709e613bc82151079dfa13ac77f51059d8e087479442f5871a0bd235bc6b70e8143861c490e0a20700e41da510185f2421a87fc16502c20fd287ec585005e057c0df50fb882a103c49450f98e621c3e3ea870ea1ef06cc0de80f48dcf1f3437350f58c52189c26f50f39d9a3cbc10e8dc2818f15542d040c381860054063421383ca084a878c09907ed421e0f29086a1df13e42a150ed8c56125c331475781c21d5a875c09907f143a627b85530afd439e06a80f6a1cb128c0ea90e1095e438e39c87838f0a1e0a870c1d5073d437e1c8863521bb163c34650db8bae046415541998b8e17f20cbc197035a066286cc2c50886040409550d789d207c286ac50f00b20f0a869c21d21a33f5c867c077219b1bd435bc7c90d6d432e2ca85b8a1930774863c2d504be07ca862c6a50cb9430e3d186f6a18308ac7eb50bf8066039c05350bd83ba00f413081f2a177077416a825103e542e61da8569216f1d0c3d1c7b90f451abe35787b30bdd42d6307814b061907be01f81e104a613d40f750b389e2010c22183b8a163136426283baa15f16c42d7868ca15b10ec081812aa15713cc16c81f2a15304ac853c6f90db71e9c36d50a58dca1e143e150a38b2616e2850c1b1035e0a0c343830ea13f1654141509d871a050430282f70c36426e38d87d50f7504f63158472826f04f400b81368ad7146411a82ff00ce08522b3c56b096a159a2dec75d026516de2db867d0b7942662a48568a0fb18d41ac5069897214b23aec10b021206fa3abc59f08110a061ca82808ccf060c0c480b3037e04243ab46658cca19e4333475783ca02fc0178183031241a2384c1e705be41f2004c00900061c223a9c7790ea51d2e3e387568d571aac3a54007800e001415f875ca12f1d2c3e387968e2f0ea438b47038f8e1c0a84ac74d0eb11db6357876ca127002400087998a160f02356c6ad0f311d761a685c305291c6635787188e9b1ab43a647098a920faa359c3eb0d661c2238bc501077509f61ca827c8d671acc3ae46ff8f8e1bfa382c7170f721c12848c7810d9b1eac3664585828a052401745818b0a130c2c0508f828e050c017508d8c56422e0b28472a11316e427b85baa10f01ac10a508587120e72841c2db021a0aaa300c07b010200ba2fdc601098a17ea18bc317065a0c541948a64862f420c5b6831714f9420e18d833114c14206840908306660c6c4c65083a1022db418c89a0a1030cb418a832b13212e1670482611ead2b866fc8ed504b63aea568cae106e60d7c5688ad308f62b3a570d081170a0d9c570847b15c52e165c3847b1709420656f907f86ce2e0a83ec10d0b9a0aaa83dc1af036a065283cc16102ca0fe283bc1b1036e065283ac2f906853f5e0ee81ee9dcb079426682a5042d0ae6772906f05723bd415a8fd89dcb3f5c16582b3058e3b92838d07105960b1c76b42b985720b3c76d50739d8a0b0c7b2506fa0de3f5e7eb82bf05aa3b627ebceed05763f5a838cec305aa3e0a837cee71faa0b0c7f8506d9f2616947c8506b80c641a603381bea0cf013c1dd5065809a04ea6f7d06520ce00cc01b8deea0cf41946c4803d1ae9419601a803b008235da831c25904be3aea830c1d50735) (ReplayFast.packedGroup 6 0x65c83b819501ea012403e91e6a41b0f8c2dd520b809e452a86ec04921ba00ba904d0dd0111481e0db80faa40b1b8c901c735073d48062bb85b8a2af072409091571b2947fe2bb9196a3fb130c26985fca3f70f2420551f9824205f28fbd085030247d63758738a3e7033407551f1a3760eda869c589019a434a8f7cfbd23db097c76651eb8d4a15dc865416182be058430050fd816a43f28f4c06f02a5479e0af8161005d47960b1911ca2af455c0aa51e38a0217f28f0c67b0d02198a8efc6c50f4947762a085b4a3b7091c7a651d98c0e1a322e8c5d10d19475e2c68276a3ab14bc8e9c6ad0de9474601f80aaa39f18d41ae51cd8196162c86951cb86fa1a5c84251c9819603aa8e3c68306b9427e2ca80d50b76427c07d51c5817246628e1c6972383421432591bf8f1e1cca84fc237213d46f6258915702a54676350919ca3771bf43a451b9a12212c2040c081016e03da8dbc39b22da054a8dad08f061d46ce31b8476a36316548d7c5410b7546b60439194a35715d426f51a9816e02c401743c3882a0f0a8d3c0cb2345469602680bea34742148bc80eaa343034c07d519f8b1646768c087af0b55466e37687d0a14315048505199810e03da8cbc5410b6d465606b80faa32705743128354a323035488d518f80be084a8c6c3dd01f5462e28c8212a313059423a5187836e03d222ec62108b946162778261217a430c2b4516fa2de16aa8c1c3c5080d46060e3917aa2ff45d48bec7390f0612c28bdc6a1210945e63678738a2ef035414051758d4642121e1c6a3210a438c1e151738f2216b28b8c09901891ebe39d87aea2df4534258516d8dca1ce28a6c7830f5944be06a85950501447e2cf828084f3163413c426b8142156c13546d181da1b442d651178eda1d12889c78f0ef9442e1128ed2a2071ce43c19142a1cb1d1c36a50dd80b601740df50d989ee150a86bc1ab0ced434e07585ab0da31b443d750bb8b26102a85cc01d011117b627885eca15713dc6c750a18b2616ea84ecec709e23b5a830c48b22d1364e21b8e5c9667165413f495f8232175c156480d9b9613b46de47d7814203da333c04d0ccd09ee1ca827a8fab0e8485c47d383ca44ba3e6c03721a51f2e0f2914c895b1a6c25647c9871243923e3c32721391f0601c8b328c5318a486e46b381221aca3dccd9310190eee1d683ba8f670e3c88f4359872a0d623d5c98d12bd1ea60f291168f4f0e2488943b987420ee23ccc3a12205092e2a6824a8f2b096c8854793836642823c2c3a30f311de602090aa8ee713cc85d44af83ba435a1f5c04321b107ae0ee81ea873f0e241cf4277871e09da126c1e104990f0e25184ae877b0e8c1de42f787460f0a0fec38d05ed077e0ef81fc83ff077c0ff4279871e09e21d2c3a507d50bce1c682f283e307740f841ed83ba07b20f9c1dd03e50a560f182948523078c148473d871241821cdc38907350e661c48398872f0e241cb43b587420ed21d9c3a10765108e1d38422877f0e8c1df43c187460f02210c3a70841109e1d3842688bb129422e473b8e7a1cea390c73d0e411b4639e86d083571e140d541078f0a041a3b8c7850ee11bae3c286ea8e5f1e143b946cf8f0a1b3a372c7850dc9004639780108dfb1cbc37e46c58e5e1b1235dc72f0d751ac63bc86b08ecf1de43b346c38ef21b0a3c8c7ab0f511c4e3d587128e1b1eac38647898f821e2235fc7c10d7d1dbe3e0876e8f1f1f343e547258f9a1c923c5c7d50f151b4e3ea86d28d7b1f5435e46b58faa1ad2391c7d50e451c6e3ea871a8f1b1e9c3d947778f4e1dda396c7a70e591dd63dc87748ec71ee43b1475b8f721d6a360c7b90d811d863e487608ddf1f1c37746a98f8e1aa23b5c7c70ed519de3eb86768f171f4c33b45118f2a14423c4c7910a211bc63c98510897f1e2c25f46ef8f1212fa36bc78f097d1b563c684be83571bc40d546d38dde06aa083c6d7020d1afe36a81068d7b1b4c08340938d7e024a35ac6bd0125004635a80108d631ac400846a98d520042863c1dd09d6431a8b5c05122c50d4e1c5835286ab0e2c1aa43e9874a0fa21f6c3a507d90f9e1d283e6884b0e9c2125169894612b2254c4a3095112ae25184aaa2970ea48a5514383aa450a899c391226544ae0f2912aa0cf0ea483351278722449a898c3af226144062919100a223074c88851678d4643826f6c54d1bd943fe1d690fea1d70eb487550b3874242ca85ec4ef217943c61d690f0a1ab0e8c86a50b1809e42c284fc395213d41f61c8907ca11b125c846427f872a09fa8b2c3ad20cd458e1d483ba87eb0eb41fa43f3875a0fca841c1e721050c2e1c9830a861f0e4c187431187260c4283cc39106b10d5e1c88356842b079410a421183ca084210bc1e5042d0a9e0f382a68557079c155420f83ca083a184c39306110c361c9830c855f079c15742a983ce0aa2156c1e705590fde1d683f687f30eb41fc442f875e10ba4d0c3ad20f1137626e89a0a1b7079c86d50b5872642d22b5c1e50ad545860288716a2bf13e42fc515d8b2a16ea8adc0fb00c6084a8acc14f22af1dfc371c7c10dc5037613e80dd01aa0222231c463037d45560958de7076d1c063e087008e3b1f0438e515380c606fa2f6c5ed22a30edc3dac7470f69453e36e87b4a29b018c8a28212a29713fc1dd51498ada15cc26f427b8d1a)) (q (ReplayFast.packedGroup 6 0x7c625428f808a309c0f8428987220e4c1ca8289051e307c1588ccf198a007c02f82af099a17341088d39185e32ac10c8039197607c2662cc1f198a336266ec43923e133161c98395041e08641588c87008a31f661384ae983f333c60dc39107260e543a6c2a9054e133436bc01f042d14161c883931a724a0c67f428f87220e4c6998ca31ae235bc68480452522173415482df1ac20ac463e8d210872097c94d4289851233ba146c26901810a2e04680a685130a346438cd919e60a24022828f04320a2c355873f07690a3e022828f097f309c7eb41e3851201141d0850503c612fc36b874d0dfa0a2c10c828f1fad0a2e9558393072a083c108926500a600742658c1b183e0fdc1fd8784851301141d0850503c615241478cc505120a2c36a4505a5560e4c1ca85050a16085c02f8c1a998b011464bc1f3184f1bec145c74707690a261c8839305160a245b4428f84aa32ba146d2ab07260e5461382190456083c1088c911926329c029801d0996141401c8c83051a325c1fb83fb0f0a1aac39f8798851b152c1d081e307220e4c04883b50e7e1bbc354828f051a2da2613cc27197b4aac66e4c27984e324401c850b00ae0ed417bc2f70e7d32ee37d87470f31309e2858057006e309c65d86f30df61bd435586b90d5a1e1403b852d082634a265dc4af19370aec68c4c278f321ac601b83930e921bf425782b1056a0d0c66843a3995a4aac1c88393072a1ac426084e10986131427d850109fe084410b821900a6007400f805f055e309c1d18d4d1ae232ac6b98c9b19990e8e1c88393055e0e8c6818c8b1a1232cc6858c9b8a1600dc12a8fd70de60bde35582f687471a2c0de8cbb0746328c6b78cc5006e0b0c2a5840b1ab207c41fb86f31a9e1d2c1fe809107490e8e1d185c303c6142c64d86ab0dde34f43c28cc907f615241fb8cbc99371bcc3cb852d1a8a329c2d28c9a9a8b00dc16184ae9a7b142c1d18d529977351469e8c931a9232ec2d280370586152c12a84af255f1bdc3d185649aa71aac37787850a9a152c1fd83f71aa5309e6178c2b1836309c6048c0d1826152c1d1850b03ba09542e182c30dde1bcc0f646b18d620f8460752ad8a9a0e928eac01322c543de4d78c55a3aa2dda358c06f195a4aac1c8868b037a0e4c1ca91630026005400b803100a2013c1ef820f042e102c87b8219099613341fb82af18aa1ac28eac31f064e2eaa62ac68b0cfe16ec62a892d125e43ec6714c5581ce338a625c4cd055d311e2a290f0987f1db43a84c3989d247542574c3589e60b0c0f84c31a19a01e2601c4a7019e06aa358cc551862311c61f8c4b180630d461c83a303c60b040808057012212bc35886faa5570e4c1ca92a98a4601ac10b52a7803a085a952c55321d54a8e27781f321864262950c01d017d4a7e37986fb0dee1d2c36187a3074a029c2098564a53b023c37d86c301554a6e8f881f2877b142c1de529988be43aa94bc50120cd4a562e585f6a5271a443e3529187220e4c947c1190bae0aba946c5530af54a2e3d18562a5131b04053528780060014126870505294a16572831f15894a0e2e682a8a5030d8c59f47d589da1f5293fc34d0a962d2a360c6c10ded49f61c98342a4f7172c93cc4f90bf949de0c79064a4eb196c2fd45ff8b96196c2ff527389fe012a938c9ef13da0d944fd526f8a16015c17b50a7808204a485381f0a233142c88c526d821e04e2935c5010097012c8b152698b9644c2933d267063a0c8c4c1526792aa0c7c52a526587260e54931c05f041d49861c586230f15497e38d8730a3471a840e891a2a4bb01141d991bb1fad496e0f2827e8bab10b422b45d18baa174292cc6230c9539f673e8fff05b23ba292bd1450501495602081eaa4a700dc11384f3059e494603c90cd03e1493e0b7863708e5486e34a921a81a30344069802ea2f345e41cf435382b2188c1a9524d8c1a0c428f9c1d3082247ca925c48b0301492614285db05cd491e1138ed2a48b13d41db52439b723dfc1158ec2a48312c491e87210f0d48fe847802f05320c3208bc327022d48f619381410c0a07f291dce1d04c23b4a91cce0f04c23b0a07ec0fd17b148de0a58456a46b073c0a94117828246f2089c117022606fa919c9b1091625228dec69b039e46f2918c013003a0312917c1cd06ee1a5c195839aa3ff0e440b181bea3f7037c2c991faa38b058c1ae51938cf218c431a908909bd2ca634f855f0c4211f4325426584ca2f6c5949175881e2f1a594cb2917bd427e2cf80e108151c367628e1104a63d321ebc3d707aa08fa385c361048e464a132cb292452075c8d6419d8b160d8412382650e161c34387873704ee06748bd4b298d4a42848ff81d70d4a427c8e291e5172e2f6c5e38b2917562bcc0ea858d019e091c1b0917521f343e413b522d83aa45d28ffc6a517b624c420890a1178d47168ff91c5245348a4498522b82c6449a914cbdb082a2f7a913c5cd0bf946e684880eaa1a71a7c0e990d281db074c8dc80eca44b13f42fc41df80aa077a911c27d03760c42910c6210c95487e5ed848b1459487608682a6a43745a48898648a433058c0c9521785860d4a90ac6790cfa466e23a81b708111c968cd81808e231c943885213809a02f2908c20104fe09f434381bb061d447e070911ea41f1ab43a0419580de07d4293824281eb) (ReplayFast.packedGroup 6 0x103c4d651d78f7e186a8a7d14f0bdd4706186830f0536082426f50f9819e475a870c6a321c2033c2c690f8a2e745cc1cf51bfa29a16b28b9d1730e6d461e8df8648a1cb0be419f509585b207c2849c55307e5193634a864c9dcb18dc0b7835c8c431a5c31091c09b3f079411e4d7f8946121c2f184ad207a185a6b9d20f0a5935c60d691869adf0be477282aa9adb14646974d6984c21de26b2cd6505860b146c44d659b1a0b646cf4d61811e152494f4d5d85aa09740f94d598c5611ba6a9c45b1795353e12e8dba9a9b154c1fb4d4989c634a48e98fd69a8b039c0564d398932128469bc16508ed343e2a485a50ac90e96047854907492d2e2858d0e84b7152c12d8b4a9a5f0be410a4d2b8a1a077a297c50b0a5d348617c82aa9a331a0433d8d118bea197a686c09d06b9342e30792369a1301140f94d07807a00dc6bf4cfb82d60d5a66ec10505760a5464b81f2896f01041a68101049a1c1c38187190de60a5425b81f2999b0b7c913413b809a04ec664c0250189330e88b83b699830b8493e4cb788be44c265ac78b0f76186a659c0250181326e27985c303e20a4c64bc7150de5300e0e391f68dd3060430d87bf0dd119de08285c508490bb61768cd28bff300c33b42ed990e0e8c66c85ff05d9003e00782949923154c2c145ff808a13d415885ff18d31bec3a38c6389ea01141da45ff83e6094465742ed87220bb42ff8c6905762ce41a68c628bff13d4022839105a62ce45a2836125350bb61c982ed0bfe0d0c67d45ff98d2110c686843f1a0e0b4c27a804503c6086c0f886f70f4632cc12885fb0c72196c68585698a9615a2176c2bb05da318c21c8443087e17fc27a80451992097c64b4b2f86ca2aba2ffcccd1982330c27e85fe85db0aec1a6839107262cbc0f182ed24fa3342641c73b0f8931f630b87c50e760e7a638c37d15b1316e8a885ee989f130c625c4d30bed305e1c8839316d327fc5b5836316d1141625d82928747321c948828503c60e8c2708c9109ea13cc2778d2b0a0a34e469b82b105ba0b7c2e68d111a3231c465b821b0082313c12892550df61b7460b8435189634ba60bc129029a0f8c60b4c2f803a03023dbc017004a02fa1d1c3a318ca1edc66c9291185e10e46734c2f83c6011410d82cd185d313e07f8d088f6f33641d187b69883015468247b798ca310416c87b698830e441c98cf719a2173416e82a88f6f01149488c4103e61edc6734c41995e094466947b78b8210ec08186f308471dac21143a398fa33641c98391243a0b6c15881e3008a0e8c3db86fd03e2086c66843a3808a0e4c1c8921d05b60ac4384929103c60e8c6278c5b188210dc6a443a387260e4490e82db0562326c2df810d0e124a44142804d19ba35141d185ef1a4232d43208c83198534866a683e31a41353602291f10ee50e8e02281e30746352610d8c2e9a8b01346a28d690862320c6b64d45809a10dc21e8c831ab933761c98391243a0b6c15887092522337467b843719cd33760228c2f03c6086c10e8c1498fb078c1c88393043e33640228cdd243a0ac463e4cdd98ca33646a2804503c6087c257929119ba339a6a2c39107260ac416c82a90b9a33da69fc2611fad34f637986fb0dea1aac35c86ad1a67142c02b852d00ee104c1e04d0f80ae343a694c50b1a2f16942964d1580ee448c2964d0f87fa0f0267ec34d250d00261fe8009212a424a656c50b0a59306e84a83a487470e4c68b870919f5078e6568393072a0e8c0f19121046e331466c8c1b008a00e46044c1b990e343c15882c7056a306c67e4d0f89ea0e4c1ca9121043208dc0f886fb0e8e1e646074d0982060e441c99291055e17346b44d0580720edc35b80769a0713c41678cff808a30ba662c393072a448411a8cd08dab1d4c36a4cbd864e0ce455e4cbb8996160a655c6b91855078e1d181e3192332ac27484e7192132ae69984f51945078e0f18cee994f132c2bd428985d2326c17241e3995a321c0f18393043208a41159265068e30520f1c1e30511327627e85f709a615ea144c3a319b1078e65683a3190e078c144828e99370e441c98c93821a0aba647d0a5029d322e2a990f09907063c09a4c5d89fa312e32d85f694a7499c5294c0d808a30340f84c2b80ae01e2613c61316b1304e020814d044e4942358c4d30bf10a261588c1b0512324464d8cfe85130a241588c1b19161ac493e8c8c8d630acc647428985621ac414482bb056a304a60fc013003e04e2609d27d1a1d0a2660d8d0d1a120a2410c822b24ca304a144cc1f008a0a247eb4c1f9966094467e428989fa1bec3a383b70bfa17ec2e5865b1a0a10c468341e38512078c64386b18562306c1618cce83c733641448c1f197a33bc0f18ca7008a1ac461592650466086468a81f10c26303637a86ad22311ac6022822b0d620ed20f1ccef190e170c1478219045649940f1854b1819307e1448c27194634240229291183e358410c8c4a984f4aac6138c931a0635240229291183e34fc10c843703e21bec3a383b8984f333c9488c1f0432309c6538d65008a312e21b8c2fa3e207c2613cc1f04324a4428583a107220e4c1ca828f193a170421b8c27042e1334157810d18ba320c02181e10a9643941db4c2787420e441c98053003a007c02f82af1812134c3e0873f1906078469e4c1f87220e4c1ca820f0422))) (q (q (ReplayFast.packedGroup 6 0xc429bed2411a154ac608f837525614dee0268134a50b1a0c33e865e997b32f4942524183ce0ebc2eb84de832b490408b819501591fe63fb87f909bd214e428885309bd4de614d830ca2b3073c09091591b294dde0f2930aa6eb3b8c4b1896d024a2502334c429093518762e585fc8c331874334861881c7038c0df5373890e2bd29b8cbe30bd22d6a9b7c477036a115a4f3c1230242279a9b6c5eb16b10076009801d03ae0312336c7bf0f1e19b2991c339264519b62f2866ca6d74dac19c832d12c54dae4b48333155d4da60818a92a6cf0df44ef53658a7616da8add18f22b5462624b9188a6c7323c30b4b23964e104459153618d3612c2370c6e1029d4c460a58310a573463c99983e496c32d8495c89f896c3047c0908b60a573048c5194ee39dc64c444e84ee3823e04845594e7580de08fa483c415081e241a738ce751ce23b8c78c4e739ce63c3472482c51dc136b602b926f257201da688cd111b5919b6323866d0c2d3b8e16282d91dc54d7e34a848722d14d760eb92dea6b7122c1be9318a6b30cf417445a7881e073c2d35357864202b29aac297224d4d4e14b9351a24e4d3e0da8310a69b050417a534b86f227e29a1c44926854d2634d9241839e49029a3c69f09614d1634f84a89ce339d47274e459ce239129a1c47709361982285c50b18714d0602283b6a62b015c98a8caca67f1814193861a8b4f1a7c2d384b0a67b0f142d052ab839a047c1ba92ab02a14cee08a81bea67305bc0b3842ea66f00dc8608057219d4c6e0a990a50c2d4a2e0a5830ea44301140f84f5d886e3d726e7c6830cfa198a25fc045097d366694586f69acb071c1be87a68e4b056c39292209a2335946cc82c11b9d066e341867d1a21055630e87c30dca05460aa819b02a105fe0d0817ea22b0b64221929a9e07130c26091151e053b7634e8edca36f019c10a4f03a63603e276ec1cd236d39167818e45058a3b7299ac09901814cce0358212a653019c99453178abe2a326d6cd651b59497e34e81cd24bd2a6e54d931714f54cc6371871d0f7e0bd40a782c50c2d4cbe02f805d06214cb634d81cf09614cae1958a42a6530bfc10a525fa47a497c1cd532786422592992c0351b49475e1cd91d70e694c8e0e69316a6431434296531f83aa4c5a98ec1bb01e54c6e06b85a0a633450c871873ca62f1a8c8be873ca62b448c03b40bd804a02f2989c14125b94c4609189dca61f0d7c56540ad8c0a186a054c0ad000602a2986c03926192bee2088afaa61b01dc35bc6b70f3132d63028cb4a617035413e45a78f021e442d34b2f965e2b66985837706be2b62985cac906d62b9a984c0d5260f075c07d5305831e04ea981caf515960d9456d530186ba47140b580c4965f2aec5978aaca5ff011c06052fd83ae06426b9cd7307694bee2a487d4a5f3075c07952f78f76185a97ac01f055d199e0f2866699bb171466e44b7857a12da92bd25b24ad49968408280a3271a0c8c94d1789c6345a64dc2c3193535fe3488d7e9a8b00cc6a24c0d89ce3032609c2cd182548ee91d8fcea1a7104c869524b8392492a8cfc6a1233d469e0e891a68fa749943e94fe78a263f9a8dcc1d323714a6e27a929aa57f13a495f4d3f807a34fa5f4c04117d135a60ee8d689a53138c694509989da4262687c4e31a1d49fe12c927ea39307448e443c383a60f0a256c4a309594bce34d87c69fbf051c7ef518186f24602860c037218134ae1128d2a9a0f011468345d58c0e17521a9c37106a5472e0e391ca8f830e843e0424b83c2092a3bcc1dd0ef11cf6351873c9157035c85d4893835a06dc07c482b91564bcc449836310554bce1b2837d103522ae44188ab06e22072978c4e70f314bbe0279170a5db13d421f929aa15b10ec85652eb9502104454352e988be0fe207ac1d701e94b9e0248138a5cb144c28a868ca5c7173416e85fc85eb181417a5247812a0a027f3c54f09ee137a7f0c065037d3f7e103830e9d5f08b49234e9b83ae034c0df4e739ce60b0416c8fe09ce73a841618e729ce339c416182c11d3539c673882d91fbd39d67578fe705b239d2757c2c305823aba689c1e3043e086c68952e183c6087460752df81ae06fa96ec1cd029d4b6e0f283ab0a4643d296cd2d925b62d1408f899ca5b704940908982a5b3251c4f7812314314b5e1af836313ed4b562dd823f0b22085a969c59709bd46e60658415237244423e4c6a30f914b462e685f6a537011494d52cf839205fa4dfc321063e26fa966c3fd178942b602082d921594b2e23e89b0a5930b7415552c782020b044c850a98b9a17e2549c041215207c2547ca8f1522103c54952c59bce04aa5f4c2cd03e124ee5f48bf7082224ea961c1dd0ef2441c12552c18ea61bea841c2f921054afe11581f0a57b1d0c3d18560a577134c2628582a5731aec3aa4d538862354a95bc2f905514ad63cb92b38d564352958c14f255745b41cd529f85f2083a3e6c0550f994a4612e82d524cd04ce08681328f3f0ff48a743a587fa1e7c3a583a4a18313a486052878c0a1e2a1d3c3a7086e1f02881c1d50d46440c1cf5283821a0ab28a6d14d0b55499e2749255807a07ca33bc45b0ced49462e6810d05be0ab2684c4f51a11453e02c850f078142b62e0914f215948de35787449977130465d521d89e22642907c4ff22d547de2e682aca3e3) (ReplayFast.packedGroup 6 0x1a74a16839e95ab0db45bf4a0f95aa27841b08a0e928b0ce44a254398032009c062541d86c229f25f6cb2d173a2fb458693ff848e43e29f1c1d5114307344034397929a0e5c34e908491373a8c21b8e948fff226c3ff88a50b4e22829a1c6830d0e4f020e0c54f0382165406a93770d0619f49a181d7010e03cc9f180b5015e15fc26385f509ee198411f818f04064ffc01753e98d420e7a9efc4f5097d4d0e9a19198931f0c8419c898ea68707049bb859d0d0e4d0c05b80b12616080c9ef943085e7181417953df87560ebc043939f08ad4d0e0e0854f0b3e43c42ca857f0bea13fc27b80870cfa1a0c0d6934307c9481e7d88f9b1f6e354c7dc517d8202326a2d5c6a10b5507060e085af010e03dc905920707c9364e6c98e6498fb45f48b341c18a9e070463e857f1e0702e41334c7d83ae2e2434586830cfa132459e85f51e06035c33080af030e063c07d81bf0c0204441734513821a04d20e0cb890cfa153c3418687038250e4040808727be4e7c07b85130162168406b88971fce50c42f983c90cc222ee203929908ad07065c4854f0d0e50e42bc8081010e06b49cf80f70a262df405885a1223a035c8d681c127be22ec11d81e527aa3f9c9f4801f283a175c22b48bb8a4e156c2c38313046a502ca188c7d22ce1cdc3c891c1117531f6413888b11b20d8c63e53df8a9e021c28985a101ee4f7c1e4943ba4160f92a1cc54f0afe13dc0439437847e091407b833d24624f528b7c69f22dd12ae8a684aaa3f3070c8fc543583aa45fe351917e95a72b4c506836113bd470635085a898fb1a842d487af22f52b561bc836315a92b4e1bc836315a526fe34e8605137e31f24cbd33d07c925f64be897113761c2c4cb4b7d867a4e4c8e04a3b867a4e4c0a591c0872f25341cb831314764f444f1922d22f62ffa51dc95116fa48b41bc8cbd12e90e5e1cb839f0d4228ea589c37906c6259a51dca3b06f22c4a4a6d3e7039a071c4a64b9f973e0d941be8a0c973f2e7c1b18a3894070284133495194060c7c4a85433855e0b9aa18c6830d0e00bca0d85f305420b9c08785d8a85f1a0c33e865f033617cc8404b7d937e2df28bad17517bd4cf628d933c924f23cc493521b8bc6121c90d522f8bca50b4917532386c64c8aa16cc830c31509620889a4a0c3257c685491b8d224182479d42511e60dc448d542b878a115aa14c5f305cd0dae1b4836b144123c61ba835f11e1509e12282ff047d39c66888e711b5a3912a12c36506fa23c2a11c2d31d4150861e483e4a83f153c2bd536183a64d8273cce791faa0b04773541d826a0b8aa0dc54f27d715e426f51538d164fac8a98216a83311dc24d54178d064f742bb819b20b150563db9064a6fb165c1e2937ca8270f8c11d5411823210ba8ebc6050642475aa07c4151751503600c8027017d502e1e4806ca543004c9505409825e06429b7c6830d0e4dbaa03c53d0aea16da4a2c94706422512a02c8a7063e21f2a01c4fd0af54ffe9ff82e6a80317cc14d82e4a7ff1a2c99dc11126754ff6186823306214fee26884d70b410e6e34e839a97130eac5c453f994362e1c1b88bbaa7eb4fd451793f786ca281a9fad35b06c62e6290fd21f17c54fce0878134a7e313fc1f253ef8b9a0aaa5c4c3ad099e287606b840689ab13545a48b8906d228725dcc69b0d3a2ee28ebc69d23ad4fb6069806ca1a300dc86853eb80ce4f529f4c3ab0d0e08ec9f2806b27a94f9e0ea81c9039e251a9f2cfdf247d4f8e0eb80b901e54c760d7931ca7c3034c0a3806c967b130459e53df847e091419e93d4a7bb17cc5c553db86be0dd41bb8a12a73f06bc9cf53d9933e070c50d45138a26147411f53b797522e9c8fac40f17412cf626185a093f3071c1ba93b723ea05ea26ac4d513f20d8c59e44d586ea0d7c50744cf899e13529eac68b0d0619f49ea53d7812e02540df52eba5d623fa9ead129042d4f4e289851d04854b560c180c4a40f150433e83cd048a0cf496a41ad835a481a9e8c297224e06d418653cfa462085a9e6c04d279703149e4c02502694f1e0db835aa07b06bc81e53c586724ea29e1c13f0621323e647861a9387270c0908a58815b149c05653c18be6176289ac12122691cf619381cf0d364cc41b987350e7906561938194a66305043029330a77f149c11f522383ca079c91153bd85ea1c7c38d87830dca1eec256814f0882185a9ddc68702964eec68583ab210207940f38310a77716642ce8687075e490484081e506214ee64239058a137426c05653b7838e0dd41cd53b58cb6160a9d9c1e504754ec62a08244a75f074c20884b0a75b3b9424d53ab899a134c2d0417f838605fc1cd53a9824207341be848d0f4e05fe39a87390dc61bac0bf5363828218149b153a786562d629d2c6830cfa19829d1c429211927564ea89d106c62ab24eac37506be27529d0c5f905710c2e186830b028e084a9cfc1bb01f540f60dd80f8832b073c9b0903d03294e76860939ba58249ba0cac69b0329135626a85a0a7331a0c8e24d7f839e35fa9cbc163052e0d6a9cac08704854e4e0f281e706154e4681e861882ff05fc0a7538f8a26150a9c6c08704894e2e2a7857ea5a7166c9695389853e0d6a9c3c6910bc6185a9bfc14b26fe342a9c2c01b005203129c1c68b0eba04d2958c32b25614e061c189d6a5630734958537f8bae)) (q (ReplayFast.packedGroup 6 0x13c478c419b83362124634c57704d12fb64ad8a8b067229d24a8ce7b1d0e10dc73f484992a2031c9cf82b101ca1a1c634884917da0c3c3d54853844e36ba424c19b12a24d942c8858f0626373c23c92850be6133c429910310924ee2634c0c703364e7c0d6859518d250724a8c19b0b2a164406382b101ca1a1c2d781ad273e31a46be941d075225426bed39f0b5e16542c880c70562039434392b907ca0eac4a8c94d12a20d1c3d58f7f09d23b0a634c68b132f3a6c9184951868e1eac6dc8f251b223b0a4a6c31103ce0a6c8a445a198d2342226ecd7d1076075441a419b92a209a4063819b129a4e3c4a880b722c602c426e930b0a9e265a26ec0c7271e17cc0f2851d283616849dd84dc929b25444a68daa8b432e242a785a1284250c26d5d30b171202e405b8dab1b630ba428982e49b571a0c33e865f017202c405b80c70d0e44d41a3908f259a0a6c14c941b2352146c9f0494d8d0619f432f920b0336031c9c7894c9b430ba417c82e680eb00dc03a90cd03e5366e2798fd29b07360c6d88dab1b36088c6d04db19b6208a410d8db49b6336c46e94d839b0608b411082271d71253628e83e5129a4ae26c1cd831d6608947754d838456087479e49518336419c84093c1286e4e144a8818f030e42040eb80c703364e3c15883e51b0644fc73083ab015e02d40b883cd089200bc07f8d9d1b7a37244068d8b1b8a4fec21c8a92a27f135c4cb4e61818e0eac05780b5056203941e6844908a200bc08d84cf1cc20b7414c8a4d131a2fb26c1c68b01aa11440df49518336031c8409437270a11e49c784cf12a2360c6d98e6113c6283c2948dc89b07360c52189c1149244fc5204f1789da139c78b503f89d213bc27a903ea70b031c28e938503ae03ec06a915aa70b07949c29231285e5072a1bd0811b9d507628e8212a7834204942509d9fa6110c735508183364e2a6d8c21f1b6117b601c85eca003427427984f51f4925360f286830d0e0eac843908108920a6c9e0419b929a15e40cd4ff59fea110c21c90009feb3fe421d8ff4a83310e47884d839396360c53b4d91843a36429ffc5a51b95481e76a8ed31d963b244be8ecca217170c2f7494d929a066a7e1c04d27e525362fa80c709fe13dc4a693fe9f6b39846e493fb1b393986730910b1d613986115821d1e652a3e6e482291b390fb639f874b07d92536261859f21e21a0c0d683e51f86075c22493cd129a11c49038fb51cc23994547941904563b447638ecb1aa63b3aa0ccdc71b7a37046a98dc49ccb506456b4e619cc2399c72e8d531cc9506621d84431f394ffe27b84ff0986265a664c01719914fee115821f1b5d283e5078ba8a7cf29bc9ecd10314e93d0e2e085ee9b673d0c6ec8da3043e36ca7a1cf431de6089475a4f43843a08ac7a153d39dee390c21d8efe97db3e047928db91d8608745f653bf9e4a36e410e8ec2a7333ef412a8f50a64f14a4a1653079eaa3e441288ed2a59b0b948ddc311068d44d601581e7026a0b9a7e1d39f035a1a2c07d92df01aa2cf27dacfb51f423f246a98fc2a19f17d486750f98d0619f432f819b219f17cc82c4a6f94f227341b18a6e9eaf165c8758a1c9b2301545964bed80aa2e5e2778b2d806e433c0f84b278086110c2f64b2180ae01547954b138bae50424dec0411b21266627781f092df13b482148bb80724bc48dd92be838325bc50d40c7818e07048cb40c78cfa070434180c70b32167c9bb88bb04de50bc33180b921e20ebc043894c911b0d8c44648bb810e22ea4bfcecd04c238624bec5a5259925360d694189177031c06a93071299133e45d84ce929b031c9bb859f0b32070407b81ad270a43c46e78683093611dc214819b2101031e04380c69177418c7ab82511da918464a693d8899f3d347c982551d890e2619c89aa818f031c0eb81c1235a4fec267867d0d06198c23c92850bb643b434585870d0e03dc0d6939f016a02bc05c8e9b273218441c4826512fa4f949ea82430a4e263c45d497d8cfa1a0c3318479250a176c876858706260cf445d93d5277d18469db861091770e24132942d0c3207540e687bb0e4625f2385ccbd12d1031e0e08269035a03dc5c4897f0cfa070434194391176198c23c93d3018e2cf44a886830cfa126c833847708920f94293865f0bb61c2ca1e89bd283a0ce45898a7d135522ee9cf80f703821a0c33e80d71176266432e48bb8b2e1a1c1e288ba92ff070413483130cfa0704341895112fe176c331943708f2149c38589bd929a50b4a1e49998bea17cc969497f83824a124b9c69f237d25be5c3836d15c5259e23f8bca92a31a0c33e8ee50936198a385cbab15b628545d38b7f06da1c2a4a2ccbd264e25d2394c12103861c4e19393628e2325144a8470b93362e8c50a8b7f02b244d21cbc687072e1cc43918a7d15de2f545c9870b164d18465d58ba90d322e9c254877b0e1e2b6c5908ba127fe2dfa1c4c38917b629f45798361172d0e261c4869d0e221c4c2518a7d22861f243bd878106721e442d686110f161ca41b089948e5325bc31289668e272bbc5ea8b9317862c9c38582470e521c4c87c47118e22450c3e4877b06721c8c4b9899912fe1c2c4de471197f62e745868b2d17da1c4438553d9a7ce4f62a1fc36306f22b2a231c68b0296118c685543d93c629f45ed541d9452281ca0e89d8a85b) (ReplayFast.packedGroup 6 0x32ce00b8cb2a6db41ac10b5107a20e07ca9a6c5e326d9173e2e985cf0d194d1e303868d0ba6115a77bc4331ded4cce21e8f0f886e3c3a991cbd316a217945e852cd9a9a4afe06c8280a573318c9558416a55b146410a52ab8ec61d0a945c5c90b8e1a32903c37b210945160978131228909e60e883612109033e0678278a3bf15dc2db51c18d46074c902814ea2db15c49f546d183a20334350858908261b42338d16d27d112c634f84b08b5b19c42d644b183a6105425851a38672459a054c56723be02a23bac02707f1125622090b30eea12523dcc32b2555118e23187b90452088c758451f8a3e1a328cecf7d1f0218f47c1505b886210f482d519183ca0a0a2f5c5eb0902409a8c4c1d12859312e27e8c4b0af941fe7cd8fb9087e398a567d07f23122acc1af8acea3130dcc1b08b38a0ff2b7c83f8b44a2a33cf47cf8fcd0886399a8a6c4132345118e7bf84631d8544fe7cf8fc10872399a89ac1b1036e02e497e940902620342866c5510af942b634186790b69429e3418679025a16d2840c5350a7643d27eed06d1f1531f60ea8c7c8a7b1a0c33c85b8825b14dc29e90f4824f13d421c8103214d00160968005024d3f0e27b84cb0a853c5e08181011fb927161b289c49dd705d40bc8e5a9d73271c53f837114d12e7e5cf93f89cf713cc8564e6589ea3c5a725c18f1f8525be2ad896e97731a645dc4d3f8c4e4f725f6c60926f12e26193934c970b183c9bf4a6f806e4afa4bec4ef1a7d25ce3159188929b183c94545d58a464cca0a2c1450ba91f4e4b993468f733ccc10d8ed28b33196c1744463843e3c921cbc335066e26e20cdcbed0336118c5d5419b866e0cec4cd40c783360f6c1f187d3072e020c03e80c70d0e16dc2cc897d0bea17cc53787ab0f724e4c187923f25a640f44a68099240e133c73f822904363cca537c59903360f8c1f08397170925363e982688b33066c3e983e307b60e5c03e80c703ca1474a0e85990b3e25f42fa85f309be0eb43dc894c92fb1a0c33e87d30cbd25362db8f811ef23dfc7ba897d1eed1f4e537819b072e01f406386870fa64a2c3d580c7033629bc03e87d3072e020c4a6857922c615dc9c78b8585622e12537c397129a0ba4172810d03ce15dc0cd8083026a464488d8b8901a125360cd83970106031c1588687129a16542d78573139a29bc8b18b850f561ee49c990ce94df25342b985910336153c1cb80830d0e0f6c9d282e505d204349208135031e40f422b494d8a9e29bc4a64b859efe3b0c7928e4b1ee525360cd83db129a020c1cb903d0d0e115c341867d271613143308ad705d125361cb93a505d2063c9e64463866a26ba1cbc39718d2118c1cb819b10630f8c2db44638336031c1cb8595139a1a1c418846289bb440c56d44638d0619f433084790336031c1cb85af0b2a27342c883130d0e0d1c9a98463112640f4188894d05b64bf426e8a7b0382440c44c4ae195c239ec5c282531c3d394e5748aef081e2bc26c9cd9313912e565d48b9506c628aa725c21f051d364e535836314e92e762aa83f290272b6ca1f89d88fa71a0c33e88130fa50e5e5ce80c7033627341cb86830cfa1a1c418865e973b1a0c33e8397018e0d1c75c865e97273b3494d8f9a967b13dc2bf4ad7a262125c9f94a6f8bea15fa4e6c05f28392296341868708ae06d423947758eea1d0a147c4f5051d22365d183791449204e75c941c8fff1ffca0c8e528fff10dc2218e4a872f031c343881310620e5a2f8c4f10086110c8a885f08feb39946c98ad6872f204c0cd8463207a224c041807d07c6156c18980c70d0619f42c38687068e4d4c18881e705b60a6414d92fd0cc2184423c87f51712034401783970af24b4c4e68a7b1e324edc8818a2906c62e4c5ce439788f2027c9c58b3d07e20e5c53d81c1141e278c8818529260e2b6a1cbd3d927ce0e5c5d347f58c220a6c0f3868726a6156c06385870b3a167c452941b0fea1ffc53d9103111a29ba452c59f0d0e4d4c2ad8587139a29ec0e08a0f220647d44524a7b9dd63e42409c19b08c640f444983db010601f406386830cfa1a1c3e9941d05f209ec75c81d714f51fd63fa8a9d102529ee17393f314f53cf679e8e6d087a397279ec441087e3e9278ccecd1f76087c7974eeb9d8a087c7934463818e066c07780f100fa0f6c775834702961a1c1a388310d0619f4188829b08c61982775c0470d161a0c33e87d30a3a4ca4a0e82f9037e3ae4173818327053ae62fa85f327753ace36287a50acd2e4e3d78529224929be5158a6f039a2522537c7af115314a451648a58d3e45349a2483f81aa03ca41dc363172520d628e82108f5f1ebc9f447ff91521ffc29488a489571a7c2554463868e1a1c5378a7b08c65042418c2dd14dd204e41f88351076204c99188309bd337a49f44a7b9a160d1a537d311068d273654e89cd14de45bc8818a7a953b2a745444e8789d2015c596417f824205fa73fca4312a60ce45264e7b95c209545c24e619f9e2b4e6e5822b1da92a76543840f1501070656981c08f5f1ebc8e04a799bd245ea531ca7914c60c8454e4a9b967a4e2a4e6c9cd153537a63d785aa9ba702449564db595be27741b18ace9b5f10f42188de8939b36bc8b789cc9b5f45bc8ce8a788337066c07b4dab89fe4e2a6c8cb031602103c57b4d7d979e2f342078bbe9093)))) (q (q (q (ReplayFast.packedGroup 6 0x4e20d4c3e107a630b46a58037045636b20d1c4ff0346169467a41a389fe138425384a3082e1d7c35583bd03460f4c6a541a3894e128c20b875f0d560ef40d181810351068e61b81a305aa310a0d4c3d31929068e1f08c05006e08ac4cc86f30d560ef41e98c488303129c25185a504c2105c3b487610ece1bf43d0879b217a15942b384b90bca14aa083c00109f633c2045c25f221100060008cda800b4b041de400199f20004002808a8127129c25185a5082d022e27080930e7e1aac1de808a8127318c1d9843d1941022e66f84e10892024c999808b193d024e022911719d101c616c8a6e800b000467c84e1000a01c401f9117076a1cfc35583bd283101c667c84e100e210dc045c4210eda1d141d940718002001461b84c309c2129c2528c9f253232642248c95077a1d3c355875b0e7e0fa400183b480230f6c61140058002149c67c8503000a11e49dd92b901ca168c00884e1008a0ed43a486fd0ab619bc0cf81a90cd6128c12785792182342407482d50d921e3c3258bdc8023160400880c31879004625284a3092e2f52002c4e1008a445c1da873f0e921aac3a586fd077a4a440028ce1094e129468f8d1b08be0f145e04005894e12949f0400199f21314261800119e213dc0f7873f0e9206043a586fd000a30b460583e7008a0ee46108c2308be4a648988c051ad2301a002c7410ec21cfc3a584c309c2129c2518039222e33d41f38419082e039c0028c37193e4a6464c400581ca1cfc3a583e709c200e488b84c50986001403884bf051e093c12a82d9002231442488c328023041c63b929918f1001601c87490dfa431c23c86df09c219cc0d1819f0cd6004416c877918260a3c2af80730be21ba400240118e7e1aac25383bf01ca1d2c1f384e10072445c3a486fd0d761314008808b24a601e410c821d012612ec2e18231091e09dc12785a9020f0a4404c8cbe81271c9c35584a7077e1bf486381dd0e2a0e8427086750ce619bc0d181a701260b0c68482550aba0d5437781ff0a221c840fe40938d56129c1df86fd0e960f9c2709117074209dc0ee86750ce6068c0d381a904aa157404986ef0d52041c378408b83ba1d2c1f38039222e0e840d1819f034e06a403984bf051e095416782c301261aa435e86e0802303940cf81a70dc60044039828f059e053a008c6ab094e0efc0ee874b07ce138401c91170dfa1aec1d084c50cea19cc0d181a724a601e410c821d0f1209dc127855d0dde170c35f80110116123c14885a998a2124665b8c4c891f31d46368c6b22023182148c18f242509de27091171a121eb4158827718a211246244277831e04da118c1dd0e921bf439f83a10a9609543778d090bbe1f52002c44305b200120ffc5c305860a420f7c4e10f3230b46058045221d06063a2877703de30b4612843d030107be39f86ab09c2129c01c911703de10f46af844927b2350a0f7c7450eee33d40c08cec801b129c252845f1aa21e6439f874b07d20244663400199f233c40f784c509c2129c000805300c207fc1d9873f0e8a1aac3a5876b0eee0efc1f384210302350469d8d43196e00320ffc00100c2014c0f784a7087a110c21b81ff0e7e1aac1df8c951ac235020ffcc63221e328462f8c9f007e392c61b400183de0004118873f221e00c40ff42318002003402481ff8a7e0222006c00d1911060625284a3281100360f7874b07ce01bc0d1819f03524eec63192b90e921bf424880e90f5a1b1c12a86b5008a318c3a486fd218e1d143bb878d0dbe1bfc381806f09c219d425281a3033e06a4251849101d21b2c36386c90e021c7438787230dce16a413b87ad0abe32041478c67088617c424785ef030212ec2e1812b000a2e24006833b03fe08c2640c2d918cd1eb663187490dfa1de463345a9808a431c33781a30a96095412692171a1112466b48c6683df000403784e10cea067c0d4866b2822011488b93bb18c64ae439f87490e961bf4355849109ee359c69181ef19021de42d487ad0d9e03a412e8d2483df132426384a7094a0124087802f01160fa46aa809918b2332c0f782190111348e253805300c20efc6a54491a822318c39f86ab0e921bf403784a71a4631fc248805300c20efc6a3449189c2011488b8d630092318c3a287770e7e1d2c25284a3255635ac21e849102e24fca691c675033e06a433587790b521eb436780e904ba348a955c4c9098e131425384a50092043c898802f08be022c1f48d50a22f10dc88b400181ca129c25192ab086e4ee49dd84190ebe1d843558741221e00041df9419992a112464f53b981ca138425384a328324ee41da52ab81ca13849555117876e445c210c4a50b821082a0cc045282333c427b8ca8a557129c251841925560eca9f5c099005d0ee625284370b824fac1dc4d61808a131426184e12822312413094191a124a6c6b0843d088634ec6a18cb718e9506615882d918ea043c9735411894a128c9fc83b90e7e1d143a5877707ce34ec94c8d43281318f424753f9887a110c6a18e4b18e94fae88b8420a6ff039c9bf53e7812a026420443e7894e12942a483e6877b129c1de4be984522fa29f0c08f07d14f76087802ea7b3015c1df53c18dfa43029ddc4a70946318c9dcd2ab08314ae625384a325714e162e28292a70710c494d537f806601da9bcc63f09d6158a8d5c56f2355) (ReplayFast.packedGroup 6 0x26ec1dd8b7b137e2eda1ddc5db1a16172c58985fd216a0c4c19e931b00e62a620fec8d311aa176c28084f907ca01bc4dd931b064e0ccc189833b16f62d9454c860f010a48fa049c0fd07760f9c22583bb01fa0f9c049840507de0eb4305860f0d0206f4000928b01ae06dc251847318ba07f445b84de83fb00042ed8673033e069c33584a30a0213e42d983e5245201bc5b981fd1355024e340845301250f9e0de81bb0d1a0f1422b846908090eee34380fd0376100c22b842b0002172c1d780df01b6035c2c985970b360004339819f034e19ac251922903b7176c45b89ab09be00bc28084f907ca01bc042931b06762a1a07ec0010bb619cc337819f034e19ac25183bb03b60f1420390bb08160eb41f783f10d0e22dc4d58bdb01fa172c26f850109f20f94037931b06260cec1938333150e2dcc5aa808527c903f645b8687075a342c452845716e611e423381af0b0a0c9c9b18617023a04843de8a290f1e42345ee864501fa02ec0c843d1835e06421aac4c909b617da0fec3272635076e8c183550002176c33984a5033e069c33584a3075a0f140ed88d317fa26ec2058b1325a6140427c83e500de07f498d43bf89f217da1ddc59b07a2102a1aac0010bb619cc252819f0cd6128c2e581db878a26ec5fe90bb1a162fec5bd83270c2e1f1439d93e9176d068e1d684fd06a905a60b4802e812706dc1ff8476800b1dd426f4001800a129c25284a3012600045f581a3089210142c98bfb13762ff41248bb68347024c25384a5094600045f581a3035310142038687001b06ec22b40018126001467c81a90002076c20284070d0606dc23b40018352024c006840503520ebc00084a3085222dc969400d8776001467c83d907a60f6c69a8c2909e210f40068d6a877b18ac23b41a9877633e425384a303522fc42f18bee85eb05bc8d941a9800a024c1dd84a3094e25cc51884a3094e26cc0908bef03520bd21ddc0930002129c25284a317ce233c5f988d1078a0eec9b7842925a50eee202840908920f440db8477077318bc31984de8127024c0028cf909460ee46b583bb1a6a10f45e643bb812600141dc8d6b000233e42518bcd22c611040288c7e87730f7c00083ad0946024c67c8cdb07720ef425384a3178612945ea83f1116e024c1d6800119f21124215846b08522f3496983bb087a102c63d8c0118a606c406b910d21ba30921dcc4a709462f0c2528bd5116e0efc224842b08522f341dc83bb087a013463d43bf89460ef65e68437087a357a1ddc443088234c217ac673033e069c3358c8e849319cc0cf866b0672186c64193e88463035c20541db87a60f6c1ec8c291a6a358c01c84f1222d024e0ed809283ff02741fc41fd862607ee19390b516f5076e0c083f119f2000400281fd03b6117c13b8443086e31e46b1823118a20eb425188b703fe09241e283e303f50926251910d07c6308a118c18f009a128405f80d7078a04dc063840a83f300549e441db8302076c67c8001000a117c0fc824903fa0eb41f88230849345ac1ef8d63087631fa118c3c5000a000467c84a7094a34d46968d2707c6170421d8c1918e6015c1df87550ea21aec3b68427020a34040f381ff08ae06ec2c2840b009a4e3c622821926fd07ee98e845683b707e40fe8005000233e40c0846708ca117c1d6866b09460f14685909f217606ec22b86070c16137c00c81db03ce23743ec880710be21e41dd835b0bce17743e38cb91a4e222c0fd90d504921b520fcc45f03f107fe28a860709bd07e625384a317ce00140008cf9033e069c3358bf9078a26d4685909f16f22cac3e3933f064e07dc0fc87c30f761b9438d814f02a60bd416281ff20ce0f7c6528c5709e6039c59641ff9a5a349c2108c3f21a907f604983ef030106a619c8bae8303129c2518bc2812712942518bd480231a9432f4005800a33e40d4801119b500161e98cf90352004427280010126349c00281811929024e0d485a5094e128c1de874f0ec6105a002d16b0096419c002401189ca024c3af87610d561d041de910f0f3200fc0fe83b3086e1e640ff8449002107fe21b93f91a8106a611881ff03510ee696984050816026406f802e86ab154c26f41ff800233e4905920f00960f4c0ff8005986630146248c37000a01c20ffc3d30002012c25384a303fe302c64a80e7077a10643b1874e83ff483c000804b22c600c41e9835519f2129c25182d907720ef40ff807101ce1bec3b3841887731d5437e8a6f18210d566038c5f18ea08ac0738dac835308c40009067009632a40d48c5901ce30b2118c23119b509de2518bcc846308c40228c88846333e427283b50e921bf466a8c890ee632c20fecc4907b630120d1c4a7094a128c1e28bea820f132c2bf4001800233e40838231191213840d181fd04ee16941aa822b077229bc86090c905b2093c68e92ef031e31ba1dcc1fd0b4a0d540d1804f09c2129c25186f30df61bdc37a86ab0ed61d9c3d186ad077a1074299852d01ca12e41dc83d31a750ee626184e101324a64060824f0ac64de42f184211a3d09de13b8cec86ab129c25183e7082e0a463b0875884ef169425384a5094618f420b875f0eca1d843b3874b0eee1e843cd83e7092615842b381710972093c68b92ef04563262118c00107c230420ffc3d3183907f627f8cf483df007c09a41dd821a)) (q (ReplayFast.packedGroup 6 0x22d43f484d9098e17dc46083ab075a0ebc243904707fa06a41c54805913212621c5c8cd119221d41c588048fd3136426385f711820ea41d687e9115a40b23f4c029075a0ebc42684d9098e17dc1d688b5075e413c21884990fd10e2e302838a916b2304456c5e31189226601483ad075e213617a88868fd30ea41d683af2056413421b90508ef7181419086168d6f0c8444c46258d0219821e1c337264d0ef606385b884f323ac88991428053230401488b1117209e444c438b864e35fa13cc62303aa26ea014c8c504f20e2c57d8479077a055c460862500520e2c44983bc84f30e2c1d7908d104100a61c583af211a2084014838b00360ebc84680bf15f611e446088b111721fa434d8d950f0e1cec44c836304f20f0c42688bd0aee09ba0bfc69d067205fa312c89901421a741b18c02871722d435b88b9113222b431284a50d4a0e2c46083ab075e342c439860506421dec98c857706c22132456c47b11611dee34d91430efe1dec3df878b26ae161c59846b791b60e2c46083ab075e22b445888b9117a1adc45a87e9094611ec3128bf9222122b659588ad094e236c1c588c107560ebc45888b9117a1adc45a847b081e18949a28bf99a161dec943887297e7425c2974283818e0a0a41fc1d7017220fa5f8cf4b1d8609547c04bef8e760e625f5cf4b1d86094c7074bc1891629f25dbc33726b521d61d583af1a1621d2011c02d004600a400d855c8bff1a6c1d583af0c2e1814440458d8b1a17fa5d7c33911311aee2c486ba8e0b3b0c9ef8f72820b17140824677808a13d46618676852b13d49104105820a0d3414a87051bd90ece91b83b29383058c1ab49bf938226fa5bdc03709de4abc7eb4b65818e45da54cc4ed0f31217627a8fd68d6f162c2c4885d153222b203cc6b700f12cc629385b49103342c4404b2b87560eb450e43bd875a0ebc1de40eb814203aa471c3010429237e848911089531a6c25448db91b6237c34f88e291b71a6434d88da961b3dac7e682c31da12bee1d683af1ab12a662cf83ab075a03842064a79836a06bc0c94a618b2610120afc15f025e064a518cea91fca0b1482f4945928a2a1a4e0c37d0d7d26fe35f93db250112362468a2893770d9490d49b39ffe3c34163901c93331a34234894e93131964329868c92a313f4932494f8b9e10ba4a2c9c926b62a3249fc297069124363528cba91d70d9492c431986560c6453048d58a9e154434648d382820c9c91a48d1890e2a32467d3d701c522962608ca690bf13d492e48538b2a1d6a424cb61129e04944c4480385c20d223ecd1e703ae06fc07c80af211d1ef62a791768f5b292452189c126b6293a3d0c90d15f62c32358c4c30d611e2609782e68eef172c2174775a07e399477e84e31df51db61c18b8c8ed30b8409b4767a5a20b8a3b2c04307691d8e01f875f89ce14346b9475b8d4a16ea3acc12f017d1d5605981f88ea313f4968474f8cf61a1c2dd400f869a003c126474b89ea33fa141c0d505051c9e06b859308110c961928b308e4b183c9884721878a08c2385d11f07e91bc610a912100c60a02377ccab0df51ba622f842e8dc30b0c16a82d91cdd1b7e36f82c105a63f6236fce8f057639da36ad0270886402a365c4850e491b2683090b48d8f08ac99b46c1a52e064235fd27127b60dac5024287850e3f5235ec4c50af51aee2098a788d6b13f42bf46758296183c85a831104020d22339c4f31ab919be7a58f63069a3dc2336c1d70325186e02493dc8b5b1a6439a87370f7e1e442d6861a8cd726ac8f889a482b71a5c0ad848518050336066914c8c8b1824187831105360d22319c631271118be1628ed68c0f20d489085ba8be30cdc8b345e7843608746dc45df90a63c922eed2e521dd16a62c5869f096210548df459d9fea25422b1d323269a4dc22b0cb131a1515764018801005d14ae29593a7135d14ae1968339130905460a881cd2409144608293848a07041464b9384897f1a1c4e6830e8977135c26485828927124c57a83651595124e1bd836117311246589926905c9123e4a2870a88d7139c42440a5807a07cc36080a488cf13dc2bd84cb0986150a232c4d10992150a229c4d7099215ea213cadb15e602ae19c896a807700ec0b980aa884313bc957897c883b0dc45bf44178eba4b9a201c1cd03a223aa1ffc31d03ee3c921f4ceeb1be205dc7084249944a2f4c2458bcc83fb1a5c19687a70e6a19b439941fb89fe4a320edc4b121c64fa20d3c3950b3a1a320cfd0590b7505b689a911a82d305b40b44181808e4faa049c3b9034611d2000c0010301003635285f680030004049800d07fe19f433d85db033e128c45c8bdb03f6112420283ef034e17dc2fe86a5174e2f644d589bf04922dcc2948a3b150d069e049867d094607ec224840b01be003420283f107de10ac0008bdb11720ffc339819f034e19ac26081da83f70fa4049400d812607f420184a509460c4c33e867b078a00344dd8b1303f5100e0fe80010bb619cc252819f0cd6128c30b87c50e760e7c5db43ff812600042e583e98cfa19ec13bc3c5001b00342054093812609da1f3c3b909be0fbc23a43bb8b92172c84540fd8c6e0d6a049c09301fa07f625284a317f903f6251866b034e067c2528673000203f406d80df01260f140fe80d7127e00042ed8673094a067c0d3866b0946) (ReplayFast.packedGroup 6 0x23940e6869d073605be443873482b709a42ad82670d2e056c0bd87a70e6a1ccc12d878f02de191a12dc1e70c3e188c83c87fb10da221c448416f84ce056c0b7817b83a207343ed80b90fe505be0bd816f10f905ee3d387350dc6079c2ed82e7023a05bc989880a82df178c457415b8d2e09a42ad82670142079c0e38d650e721ccc375878f022e191c2ed82e7023a05ec0ab815906ae221208bc1e70c3e188c83c888481bb17947ca402b83ce3d92013d3e3113e073c3fe4007918a211a002c005000e211c42c882d108a214434b83650946075491687390e6202b41c781e703ca3c9c7a68f6503ee09d4139834f108649840d580238c064f0a003c005000e225c46183651109001e44b88c3000e02b40f2869700461ce4367883704ce028440f80b9004e1fb406581d101d23c9c10e8ec4804f02b40158021004e00640ea87e7019603a4039855c8047421491688a0800f00140b8882b1186001c0ac88831782222a003c00502e220ac46180dd000e1ce43e791cb113e008c441889f0c461a54925826b0bcd001e375800502e220ac46180dd000e227c501924a800f1bac06e81e723961ccc3c780071116122c92592cf01420474136855b0c9a176c17388610dc205bc76d4007800e122c45b40dd83ce211c42288510d2e472c311815909161ce439887330dd61c8c3c792cf06a6192408e82c50bb60b9c4204007a3961ccc3c7869702b223ac1358c02800b230c0f3835702c603741a580ad03ca045c0ad825b03ee0e6440e8377102e117400283ff1d623c747918ded0a9a024425b87070e06395438c86f305c2001c79b400580360ddc05680fd03ee136c26484d703ca1344253800501fa0d2c26d81e7005607947a38eb71e423cec277854b05e210bc7a244a7a54a3cb222ec1e706ae058c1cc82671029001e0038772873302b40f3835702c6045c0ad80dd04b607dc07e837d113a121407e81e5093a3cc2178c5c519fa337212dc86f06fa20620adc83306fa204208bc0ad02b6045c0fb82f11059056e0f3835702c641e430f80dd01fa21bc42188771032071c242815a822f079475a81e71e723c7c1ab816320f2187c07e834b022e096c178c1e706ae058c07e88331072204434b81c70d95056e0ad826b2385096e1a580fd03ce0d5c0b181e51e3e055c056825b103a209434b831d07321ce4398872f0e1e033c17886b308b90bc623e882684b707940f3835702c603f412d849d1e81096e07e84851165045e423882d109e205418e8485038e056c35b8621007a0b0c279910704b503760f381e520f20d5c340934e8193156c1c540ad90b6032405693770fd6129c20888d70fdd02b642d80ad26ee1f9a056c2f101ba20cc42d82f124b61a1c911886f10b6032417881e51666228c34f80ad03ca08ec03787fd022e229a056c1e506261ff44538117265a01bc3bf823f0f7e02b2178c0c903a645fc17881e70ddb3da41a68f5085e3216c06482f103ce079492d8b3304fa1a0c9e3888e894f1bb40f28b3311950bc60e9917f0dda22f444482f1108a099c13480a10ab6434a178c2f123da434a178c25704ba3af2064c85b0dda231c46b88d90b12129c0f381e526ee496c13e87ed0fd61a1c34180c9036e488c1ad88791116227c1c681e703ca1a840e88f691ea23cbc1a782ef86a20bbc17890d691af079459940dd90b6079459980dc8da3180c18840dd90b61bb49bb86d101ba1fac3f78411119503760f2885b0432006406e90f28da3216c9bb86ed03ca231c46c87ed0fd643cc7668f2f00de087c368889e8fd7216c37688d70fd61fb246bc85b0dda105420988c6919b1f7420a88508fd7103c3f548c983aa103c25548c586ca2112460c8c1102a0d8c42248c186c20de440d48bd83ce0d5c83c81b70d064642435c86310d60d9443046bb83a21aea376c0e10b3e4642365c26904ce156c05086ca80471bb4011416f823a0b140b748b983ce270245ac1e51e4d22c6229826882df079c36f8ef4804707242458787004503f60b780fc90e714a443948ad8242048c4f8416d803605b244cc1d5067a2dd45ef8895a406221e30281410dc61c743df814f1712185c08e9248910345d45ed48758a3208dc895487383aa103c2c484a8909b063c04c91a4904312e495e480589ea139c76947e9882a2412389c1b1036e064a35bc697230e0e62338c377145d192e8398f948c5b0fa48a045ff9c5e40640ba8e88838b07240e381c5124903f60f380fc8bcf122c32545df88ee11c431584a089b313641bb8375146d13665b1837d13e9131e54889cb14ee4d6c54b44a98d4245ca1d7c4f70af50eb60e6867125b90eae27883b68753074c1c5c415239906a63518c7c805b179c2ef402986fa29f2011c69522d1006e4608023175e006c41088b1005206a49158285004622e4460838b0752136401683ab075e342c15543a9805206a4316939710e50e2e0e7869b0c0a05049de40298052221a00dc029110e00b4011801b02e204d445c81cf11821a6c1d483ab075a0ebc17a88b1093604842448ea31d2a10dc685871310e501e601c8078835322e40d483ab075e342a0d4c8c1035222c4263848709521dfc3df838b10e5131e26388c1035222c41d783ad0052225417a88d708f612a43bf87bf0bfe0eac35b8880898f230445688b08717181435b9386835322c445c8805118a))) (q (q (ReplayFast.packedGroup 6 0x14ce27c85cb05c217f2298c045044e30c414a44258206109228fc62b0cbd025e04b92d4896714cc25985308a37146c28f401b80361f62311c01b12a1188600d916c8c37006c30d40938036024a0c0c01b03010f9e00d83e68773006c1dc4169803605a20cfc01b033d187e00d90a68c0b006c87e46018036479a096c01b0259179e00d91448b8b006c8da45ad803642022d5c01b2355169e00d90ce8b37006c87c458d80362df22c2c01b1475157600d941682c3006c0b044df80364f9226dc01b25a503d600d80f489a3006c7f344b78036495a068c01b01a112c600d92648953006c8c944a780364372252c01b2351128e00d87ca88d7006c8a4445d80364162229c01b0ccd100e00d87a887ff006c87a43a98036423a1cdc01b0b090e6600d8600805f006c017438f8036137a1c5c70b173a4afa1b5c62f1d810d5629485ac86a71c941a3422383c6328c1118c8c86a31a0c2dd434f83721a3213cc69704f10c6e19b887285df10c433b41db83aa076a143c04510b909d69708c8684e700f4339426b89ea11aa12dc4e917d109060ea84028003000467241c786364cc20d5cf57046105ee2cd937c82df16242d3415d86723b720adc251096d055e1158e86822f070c48d40fd86be0daa06ec51d22a5032e06f940a805b0c7c92f402b8d3a4d5a011c02d1d623b0c1108d9c80434e647664005815a008407e91db00460014634884a804700ac01181171e06212a015c023022e3c0c26484d701b9008e06582690ab6099c3f3802303a6074444f402383ca00847938f4d00563354050802302ae1a7c350889e82af228c35188d8804702b413980fd06a209d41a78021071e0bbc0ab88a310f6008c46c4157815a0e2c45b40cb804200ac0ab80fd015a0e3c0f381e50fba215442380cb0b160744350917b1e9a3c9c66a8731069e0d4436982ef0f1604fc368884282af03f401091db015903762bf84ce8043008400281e7226622141b088968043212c0108f03022d032606b84088043008407e80c9112e0d8406e84a502ba056c0e880ad01960e3c0f381e50fee215c34e8339073e1ce40d581410e4a210a06ec0fd112e0d8400280210d4a045c06e90ed0aee212a06ec15b109d032607e800500421f941b08c690fb9009e70482511bf1008601380210192009c01081e7000a44cc05687e3111e218444581d10b160dcc20a884501ba4fa41968890819302b41b0835f10ce1f7c420886904b60322075c69f0751009e01088a303ce0014899888310c60d9c42387e5113e074c056858b01961054258916f0f02156c36680eb04d9008601080271145008608b81e7000a44cc05681e502de008440582650fe2238444881cb0b160d8442b80dd27d21c94a02402182ae008441b416f82ae079c002913302de008441e817b105d008601081e5003202247da417b838e14a441b416f8d3a079c0f2816f02f61f6c0e6833927d21cd444387250fc105ee0b781d102f6076c45b417b8626367a013c027113e1f943fe88a704b610540e4817b10dd07269968327110e1dfa064c1d504ce09a405080c882df236435181e703ca20240b7824105c601bc08e88e1067205420b7c80903aa1a8c189833d22ce23840b7887a838f079c7b6834d1ea9055e29380ad03ce119401381c905ca0c4c0e3815717720a1c2c5826a850f079c172831311b2226440441c98a4e071c2ed80270a4e0722135c7af0952156c8318269119907260568157285a0ce440387db0b5220220e3c0ad113e1f942d488a282af02b446e87f10b52238208bc897103e079c0029133022e0d8c442411782f621c407e88b5022e055c0e381c9005602b41398275094600141c7834f05de31a412d41c983aa072440e425b8d461a7c45141c782f6055c08b81e7000a44cc056838f03ca222c413887902b200ac134815b0ab6227c46c919f038e1a842c580011e4e09cc177417b83ce0794392415b98d200120abc11703ce001489980ad03ca055c422881510a205640e4815b00563c9c1a8827504e605ec4218023108d05ee056827304ea128c1c782ef0d46211a0adc1e7000a44cc46088468047128c056838f03ce0794351922d0e721cc40d580230f15055e08b81e7000a44cc05682471036055c1bc888282af50e4386411781fa225c7a68363103d03f60f3800522662212002c005049e12ec26740dd8e6e1e4439c86cf015a16ac13591c8800f0d7c18a8286800b079c44b80dd10b20014003837d06ae058c40a400581fa037442c8897000a136c26484d709a2045c3fc833d1086215c1898697039a05bc3d3411781ba136c26488410bf2045c7ca40fd81ba079c0ab884106aa0b9206ec897000a037407e8d9e82af136c0f384c905624e8207ec5411161037646180fd01ba22e40ab837710d5055e06e869701fa0c4c134855b10ca045c0ab86230c8e2fbc3e841579172221208bc1e720e5037607e831302ae0374432826903ce41cc6b287330f1e1a5c2ad81170c8d037607e8157102e136c26485f901ba20a20abc37706fa205a07ec31304d2099c056838f03ce0cf40ad83530d2e0df40bd839910561fcc414881901fa41e41ab81410c0a4a94412861f02ae12942c6825b10450e66133835306fa05ec1b2869711721fec436889511210d4e43f880f11ca07341a5c69d1129096ea06872708a5056e0ad887f101e) (ReplayFast.packedGroup 6 0x1442510d3090039284e2a6809107fa306c3cf4a039406284c502836f14412a3e02b80551e7d2a16002802e95030e4c1c7860d0ba20c2a533cb5522062d023fbca75150e2a048708a50864b1fdc5ac83370649294e4ad8a871516207c53a49bb9d8a3e446dd822b137528ee7628f91045636ea509c36106f6284a513cfc91efa184c7e64493849e124c5bf836f1759280e1bc838506da2e324fac20912b1279e8cc91972416021c2a083e506a206b44f39197047e268410c824f089244bc1ae885d25520cf44fa8acf1d8e3b3c21b84311dae49d476849f584a23d3c14782bb1e91279e2a0808701ca168c10c89bb07a6086404391990a82465c2d180e51376268443285930e41272e72d82d91f2921967c2823f1d8a08646458f89089221941478f8d067a0be47b2907305de3e5493a8f8e93773b147c88dbb1f0e13a401b9314936f3b147938dbb1f0a015427a930c9343021c9d84823870a208a4c7ccaf04a2321a4bfd28b0ba20b9a4bccec304a23d2a4b7cecd12cf09447a8470d86e60dfc1c08a20804f1c34013825d04ae3aea4acc56d0ae60ffc4664957851e3dca1dec6a50779254635280c70b75250e3528573033d24e627384e31f4524d60218e3e92470c3447b867b0d0e422248dcbcd0f922e8a472c4ef1b35209687b8825131e266a412c82518a921ce07888e4908321cc42082cf1d4123de306830c91d713dc2c148db91b608ea473c07d23412396077875d0731238e4f38943024a25e2470c4f109ea25bc78d48dd89f24a2c2fc48a191423a0246dc51926d9234e46a857e812f013404b4127829a049a45ac3910d1a437c45a46058d02234a25dc0af0976181246cc0af0c09234e2ac860c8b6b1a942da457d89fa1ac42be4849a7ae03121a8c67906a11b5e5b08849136d0aae36b82aa919b183434648cb872a09fc14080631181231e0eb80f8918b37fc3a58e3491870c7c53348c1a252085245ec43f101122e64048443142122de2a888b58c620e3a305d1d90c160e3a448c891177922ce47b892312724d6c49e48b188222e82453c1cf11cd228e49a840f12712096412832716d52286450843f08823fe2450cff70886400a306c60d0c120e3a2abc5570d19227e0d981bd01f5189e2c18627071d227609780d0913711441f2489988920f9244ac0050d4a16b432f489196de0c9c4d1488f8a42238a445c0050d4a166c2da430583ea078c2e8830511aa0e3a444c5df093522160d8819290ff013c2ca924710fd220e0c68187037d21fe0609309018921e643c837b06f228da433c8670f7a1c6243ed34b169121ee06a80b5073647fa43ccbb5070a286243bc2351b1d21ce4208e4890e30a74017486f926224ac2f1893290db13f49da486b88860b643a5446d88da4072434c6552515219e02780c090cb0a3c15883428953001425448638466463a430c4e71ae5217617c92a890b701542868d14895312a41ae4859a7ae030242bc10d005d1b7e31e86431f290dae36f836a90ab215470284e31c05215627484ef1c7921461ff865c909f0b341688ed690970b34766484792fe3ef204fc09f005d21161dc846e908719ec34385b890830b341688f0c8dbf0b6436f483d9ea609547e5483989e6010484a4833a4723e02417ce191d9a094c7a8446d85b23a221a7c46d069d20ae1dc847490530b4c16a8e6c904f209c7b882d31cb1209e16382b51ec9209618f833916ed050e0a1811a90470de45a6481fa65a438c8d1481d9dca2c4a0b5c16b238e0a0240dc4ff0961206627a9340902f06dc87f89a10b2e102a408c1190bae3482149c44300820eac3a2878d0e7e1c5408085c310221f2c9498292902b08ac3a547e58fca1e6a408c4f5258d203e221874a87d7110c1f58de70755202e01281388b7b01242de48099012202c752843d1d25202e21884331d2d202644d8eaa81c3038485d48078d364cfc85288d289bf0cf426f47fd87ee0fd42ab84728ff706fc30085bc880713dc20190cc8ff313bc0f647f7862e294a3f9ceaf151d1fc619b91028fdf4b1492247ed80be08dc8c547eb978e24c42088bda8fcf4a2493340a582e609740524769831e1da2359c5c10d651f96022874724891f8e37a86ad19591f8626285428fbf00dc61c47dd85d60d123edc26127bd1f6611a8d6c862b255c18a89588fa30124099456984aa15a2178c34d05e11f3e16d90e48f9713cc161910a8f630b5412f81ed0df21bdc3c687a30f5317bc25e91088d9b1b345f347a7890e11ec5854791839a26aa295c52b1756266c1998b4088fb2e9423e8bac8f032a3423e8a8489031cdc5ea8bdd09022f3239bc737090e11ec5eb473797a611f45e5472fa59626a223fc47f17ba2f542428a2888ff11fc517847d144d11fe23f848b17ad1c9e393848912cd1c9e513847b14491c8e26984c50afd1c6627f857e8e17004c61746eb81ae463420546e1866648ba0aec1cd005a475c0a081f50a4e39d40ae46d3a80e11740cf85b90a6e16aa368c6a52401088e68982228d9f005485c46cd8822104c5fb46cb808e482200ed15b003a084a007c5c309d618fc2a585ef0f621c0c38a800e8d6f49bc1168bf28d6713d4022843718b51a7e77282ae8cef13e485446738e4a0d0a333cf691f7e0b0c766464d9cda395c1618e3e80d301a47f0464981be00ba323c0b525f918be05d80b30735)) (q (ReplayFast.packedGroup 6 0xd1a46cc8d912e127360d48a42936f0cf4522487f90fe08fc3fb497795b22aec1b28aac928326dc9c08ae691572b8c58788ab162123664b4897726b62502455c37703f921fe04387f6909f3b847848f051d7a0414777480795c62c3c561870102b91fde10f802d1489198e35286628fcf172c08d4701951e2b8a2c8c595106908be8358212805b08bc10c802d0e0203dc3fb85950b220074016822f0e024e7c3f387f78d4a0e4c2dd85b90a6a00144ac4701843208bc38080c70b2a27341f182190692118a380c22f0d4a4832117c22f0b2a1c0407b939f0b2200b410c801d0fcf16442c7868704320c4432281e71f6a1c7e29d838e8dd70a641a44559815e02d4017422f8e02087c11793090dd508be38f853d108608bc29a853b0e024e7c07b802d072606b44cb8219043e084c322830f06220d240028299071e156404c802f016a1baa38fc22f0a7600b411785b10726160c30788d48c0f181c762429185222c02380c3e3045d1bae5798aef15b62bd45db89d8845f08bc0168393043216dc07b81ad273e3ed437583e510fe32ec4cb82128dd708641178fb5225e1752117c5b7197608ba303d29b1f0913767c88e111d8a3d3404687e6845f001410c822f225e463a25dc14b27ad08be041807d0e9e00b41c9822f01e203bc3fb832582962122117c21908c60d2410f87ed0e9e00b481e8893127e0c4416d92fd14f62e7c26e83e913b1083e56d8af526b6276208bd0711ee2213c72d402d822e08643d5802d043e25a455e834715ca149c10f8ec315c6201c10e92f2822f00b410c821f12d22af41a38ae5045e118c57381f5041e48f44eb871f0f06045c57141f782922362016c02d04320d1c10f81f7045e086429a83e301ee4efc5108324845f1a9410c88530c0e118a016c21f03ee2a9410c834713ca1844016913703ea087c1cf87350e0212ec455852707be1bac11748ab843e3b0c92183e10dd716847b944bb936e3dc2016c02d154a184410f89e504320d1c0fb839f22061cd439887bf0e1e2b1c45586eb09752b1e10c908707b2118a016caa5043e2a3c0164aa584320d1c10f81f7041e118c4b2c3e3277d083e0eb88e7225e083a0fbc335063a2592016c21f12e22c3c561802d03ea07dc89b8aa4958b0dc45644abfa51649e2554c5d507c92a9e194833716b12a8e1b18c7093a30df44e849d3866a06a24c1c1a9161d1bae37589d315522bfc4c18ac693a70df4320877b13a51bae5538ac503ee1baa547d3671621279e0978131005d279634e8697162d26de1bb837513c9243648689b71de6089c6ec49b7845208b46d1490d9fde3b9c1158dd08443110c21d90088437078c486822104363022486c1e3182a087464647e7807a1f9a3f6c7ed15ca0cd44ba47ed866e0cec4b446eb954e033c57e44bb95462b6c5798abf161625aa254c1f50422106e0f1912887bb1c942ea8d0a85234dcc575421f8522133c10f86a5000a279c44f83dd09520f741278291273e009c267821f113e06b44cb85730d4a00144f3915d033e24343228bd487bb0a4444f84cf043e1a94013800513ce093c0728ec51b760f742d78535225e26dc235801d251617447938a8f1f2a0874279907316590f76148821f0d4a279c2d180e522ba106c7c84291843e1a9400284cf13ce0a444c783dd095316bc29a895917a90f761f089e7043e01f4013912f121a25442d18b7c852344bc01380f1099e2f2c2d787ed07ba1bac64589ba843f087c25d81ad0a6a12a424984cf004e087c25d912f13ce168c0728f4d1f1626dc4558f8719160a447c449b79b763b141ea85d5136e08747934bd58f560d1c4bc44bb843e44bc3f68027099e03bc07880470b5e13dc03e83dd0dd6322c4dd898f049e160c2a893010976280a4ddcf4d1f163c9c7c38a131f11087e10f81ad06a2279c2d180e5225e4c1c1ae849308373b146dd89bb09d200dc2ea841b1e4d087e03e8027225e24345e5807d004e1d3c1a880ef01e2011c00284cf049e2f543fb8cbb07c20f6c10f4bd5849e4c045014bcba60e44bc03e8027121a3b1427480271f16133c2d18f2714f6143429687970d560f6c4558f8719161e7c7c4416982d211c25e3cef11bae08ac81142579c02095c75f49fb84ba094470649ef8e1a27bc1bd89fa94d70db44f74a5186c20de450347f7815e02d45de424794a229ac12387f68f031e045434bc189fa17da4f6c36106f227b2129cf591c62094c7784bbd87260ea401781bf022a0c425b7c37906f628ba0ffc16903fd29fe97e81970372196c2cc898905ce0bf41a3432394fe0c8c5b74baf974650d45e6498383ee033a393c72717aa2f342418a288fe71fcc921490d899e279c127941d003a24342dd43b396b20cec19b898284d709ac1d94b9d8b2a2732177cf731eee3df47b18f7b05de3b0a3b1ce0f1efe3dcc23187631e492df61a4852b15f73c947bf8ec315f63dca10fc9e70b461eac89583471e4a3dd47bf8ec31ee6143c10f4945928a29d2263cbd3098e2e8c5128bd1176e2f325bbcec71f4a0b0c7b34b75965a3b1a5b5c391037d2d868828dbc96633d2c7bc8f251eee284c7ba4325a4624ab218bc31706492cae01a841a961707dc016493f861e24fc188421f808a087a57dc0450a1a087e10f886090b70ea41a3441b844a216a1fec4c1099a17da148c3fd08360a446e94a6594ca) (ReplayFast.packedGroup 6 0x5aa33bc69b1b29117e16e867687f3117c26183f9004a13142174951810a01fc54249238ae615b4002838e883707d420d48c98b122322210c261084103d600280f48b3700142cd40e19cb23dcc76191151f0500ae322801d0d9e4bfc07083130c8a00740158593106100ae01580e10c8a00741898027061e0f6c2024831804e0c3a3b1c92111622e9a015c0e106260f8c418801d0d9e01bc6a6859323f616ec04486a500920f6c85d81b70362064401540e187c20f8c2d180e1173a066c3b140e1906219141f185bb0d4a32ec00e83db01c2066c5f5830f95de241456d8ae9082206a2070c74f0b4647ec85d80e10376084c18746cb831a061c3654645803a0f8c13380470112017c418805d00c21d3c2928645068e118c3d591fb25d63de2292c575000a16ac22e852491ef0a6c171430f861e1eac3b148e79d8e3e8c1308e1290cb011c61780888fdb1fb473f4841979a2efc208892a8fcf3b247658eb11d9a284c75d43179f4a3b1c16c8e5c841f210473e420da03a401c2218e8880f717343f3401d80f6219400e88e7225e0c5c05b80b1000a0ea4106856f0aea183418885d5041e50ec106801d10ca239c058807b225e0c5c05b8005075215bc2ba860d06220ecc1a480b9072616bc2d88535231616ac00f937b12fd122e5d6848b142922f618693930751083e18b839310ca03bc078801d016e02c400283a9037e083403d88310ade15d4491860d225e0d249978bbd231e00bc10784cd021600346d043b391ee0794184402b8fee00b4881802a86630ecc198832d154e2a2a198ca7506622eaa1d9c3b314ad10d621a88bd2071083610688e784d2007240dca9514ee0ce44ae420d90ca007418b81e70aea15bc306881b05320a6c25285ab08ba083429a83cf0a49206e00e8865225e0c5c05881e7016e0ea42ba856f0c1a01ec1a4830f103623662d785b10a322a0240dc01d062e0e4c43280b103ce02dc1d485750ade183403d8349061e206c05c85770fe622aa40dc1e701e203bc02f881b037d22ae0cd8944906f3ba442f8ff2905b2ed41c18a1880f70c5c00e9199016e02c400283a90172268419e8541010e465c0d6874f00f60c4410482070b56129429bc42d026e050a03dc01d0aea15bc30680b1016e0cf41c9907500f608fc29b85af0b6217442d5407b81e203bc03d8bbc8b8b4e4c2e2481b822a1292368c33317650ffe196832b13710c5e18b8541062e0ffc9c643bd863e2de218bc81b003a15dc36883bd062d1b4600e88ab105a206c46c9121016e02c42bb83ff0a6a4d941f183d90da24e7c2c793ed277e20dc1c78145005d23668f5801c915703dc1f1882d803a477c40dd12f0f5620b440d912107fe2592416c01d105a02e445548c3853e41e2416c0f707c6206e416886511860d4440d48c3803a0d44002907906ba045403e84a4905b230c00e886501720ffc3f9882c9187007443280b907fe44bc9318463105b20b43d58f7090cb099c00e4285973e4fd4142482d90ca20b245cca6914be0c8453848ab8f562512191c323134521fe461896090eb21d443f8b4706d22e1a43fd2d706ea2cea43aca1b25ae2832432ceb906fa0d8c539482d939e27144e3416782ce129240dc1ad06b91fde4d58ba70f5b2f7451493a917991db6332851f8a3e126a372c2ed12fd0ffe1a3919707fe1b941a3912f0a8229ec11f40fd81fa1db238dc02d26311b961ff80f68d2b073c4cd43ff810e0d1a142cb7f142a0dc45d6421f9b8e3cc410e8ed083fb284445c9035101100b61248487091228ba015cbad133628545d1869522ad0076016821f07fe00742a08e7e803b0ffc2a0802d043e00ac51f8953149a07f452181cd105a0ffc293801d144228f4761942d0bd20f7c42f8f728057087c0168953149a07f452181cd07fe149c0a0802b23ae1f0c3dd86e50e36053c5c4811d050a0af41718a3c88d74dac4ba93a715c90ffe0fe938d0fed020e2b986a508d60ffc8ec401d803a44dc016821f0106123c1008e7e8107007489b802d043e020c1008a4481070074041913710ea0074016821f0a824c243d64083803a44dc06a9377072a00b410f85b7257632ec40d88650402082c04187ac90cb007489b81fd10ca0f94043912a90cb0f6c12290868bc31174346401d936e07f49c685b70bc2219407b8cbb003921962db85e11976463a2f0c1fd272a00b410f8a4312a6293c52689e5043e07f40168a43067207343a785a301ca3c941cf8f7f0e6a1b8c3df8865061e178451f4865827e47a49cf45e1867207340a0877b02a6053c2f08b2a900f1a940fa81e303ca27d2305c60b0d1907f643f880703fa08d44a8907506a208cc0d6919701ee0d6c10f86a52142482c1f2886515b64c3c558480790fe07f40f2834912a228841a3420f83ea078c8ad918b06a244a20fec87f041e0d2411a919706a2156c83a9079043e25ac0fe8ab715c6073445541fd95e62b6c0e78977156207f457a420f90fe0c4c10f88e704660cf4547930911b2201c189821f041d2a3e43f8235046603dc8cb833d14f74aa4a1d48e790fe07d40f181e5062600b410f83470f5a075c4738a7b01aa020e9848083003529ee43f918b22b632ec2db49b78a821fda43fc87f0a8226da4e8cabb13a22aba1b5c11d06d526de4db834894430e4c06386a50a6a25641de49b7843e00b44db887f0a82))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c940308f7519a21b3c05f805d0d9639647be8043087e0edc39f86ab12ca0fec8a7401b80360e4c175805b0056044403e80f101de02e42de834906623dfc7b98e5909ce010c0028f71094a044c99d8a191ef63d8c1db82bd14c9044602d8111003514a67c582d31d99118e54a8e3e822300ac0238089049e0e4c1a483311ee64a8401580470112017c02e86cb1cb23df421f846310be3b0a00dc11100b6202403e800500560cc47618f7f01de03c400e8393008e006c2de8e591ee212ee1698b591d863dcc14789770a5221f2088c34900b712ec02d807d022225043d58005005603c40778cd10eba011c2ac813492830d1c25dc111000a00ac02d80ef01e201f402383930eba12ec0174865808645523c9c39b07b6115a183c01d0b010446015805b01de03c403e82b10222093c1838865000a129408987930f563dcc50c929b1d851e4e00284a505320b8a183c05b0056044407780f100fa0d1c1c98005094a044c25f411180b601f408883070f563dc4158897912ed0c1e432802b01e20074023830703363dfc5f88940860f001400e82e905c60a6401793d7060e0c9646985808223016c03e8111005603c419244bf87b6342a192c347072600ac0238324822300ac07780f1008e02bc25f8865000a00bc30081bf02220b8a25fc3470726001400d405b80b600ac02380890f2612fc432c3930f5633423c9c05b0056011c0448347072612fe950805d808e060c0c4920880b7297c1588809049e016c3d5897680b700ac023808900c2219452f880900b6017c02e8793097e102c3228a5703363de252fc865101219141278347036600ac023808900be076439286cb05ba45445098a8e90cb00ac023808900be21944a687ab0056011c044805f00c23c9472c8f7f1eea3dcc02184e7076a4acc39f48658056011c044805b00ba0d1c1c981bf00be01843928d0b16260594950480990ca00aa21ac74b1d990cbe3ae813883fb07f4404844108690c66197831893ab391c78382c51dbd0fce2aa83f28dd329540d48a5a89a74ba426986e8866b2abc4b1833514790aa69f785cd022a04445b582a88f0b1434795451f85a6147a194c32f065225a228fc2c11ec91376762828b90be3e12015c3e1005500ee28f84a080570f8c01d802b1f363b347dd8229105e4f7a01dc02b09ba0d247bc402b87c20f8c01d802b155a0a2c81e83db213e08c425f87aa80570a2c0158a5e851700ec0728aad1ee620144ea83b50e921b141458e0e80772ab456483db07f613741988f731c1e3dfc7ba803f09ce0ed439f87490d561b143c2914f00163c948108e5917d600ec7b84ac98056295a145cf4b17d60a2a553cec31cb20b047b14557a7564a2a2aac5550aad295e5538a56958f2d7c8818b44955b13741a446b18d62500a553d0fb125e10445e24aa5969e2d5c2078b54952b0b5c76b4953a656254a425c84b1cc52a461678fbe95032a047694a8f9f363b347df91151cc5069e0d3932904f5259619889649397272c7624a859cc60b647df4a819cd20b647e84a7f91d226b420a89aa8c9b2d5c489841516a90dae1b5864c94f73b0c3598f82919b0e4c466409f8c02027a4c9d0191c7205cc74f431d866a0c744c94a77a5824352539c5710c1a29b2538d02f086640ca536c0c7131129a624b819690ff21fc19149d5808a2752054c64302f202a24b2cf7912ca3dfa52fc66b276e0cd454e4a57925a2f0c2098bd88fd32bc43f48aee949f211c4f6497f95e625ac56d881f15dd13761f084dd04de25fa526cf951cb6110c7c2497f89ba0ac401583e315c2250491d897e8fc313343f04a21944229dc98f8a90946f3e0c72c84431ee528865368a7706ca2a5a50ccf731cb210e47bd4a13979a24ac20a8bce9423031ca0f4a0b941628dc1b28a18941b3f0c59e47518ea20b8a4fac4db081527b676685a11f35279670e8ed304ba3e424eac03f1bf1273e762828f1f09271654488ff082a2a1a4b2d22925d625942948bc508222f624baca2b1446103c51448a98f7a45dc063857a89bb13744ba489394562ea45ec935b17c120c64548a2a89bb0d1c4e284dd049e001441882b100560f841f1897f138e224c81e816d12c20a5c1ad8681127d13764e2834710620394158802b07c20f6c1f18893207a160406393550462009c3f389cf10060b6c188867b0d02198426e84972125273e06380e5056229fc26e49c584ce27124e3cec50b423e124e2c34706020e4c4e28831018e26241f0802b07c603d41a3889326aa039415884dd804e13744b0897e91a713f432a88d2938b00ac2c049b7a23e1752418c83112eb0f840cd897487d73e6c7b48fbf07d6398a3f3c7e70b423e5c7cc8f291f36284c7a749a397a22a0c2948bce9343009c4ec483184ce20c24bfcfa10b423b4a418c83107c600ac0138a4515e22bbc3f48f189063099c418486389424542418c02b1062218c083c4c1020d20c618983db213e20c24bac9751ee525de7b985a11d8525d61588ec317d6168235ec4d30d7925964978529126125868928b950a52364a4a0caf1148a14a457948d7852e41e2052c2d301491f7e11587de801f0afc0074623800a188a461c8c313a91c36386894091870dcc4f643eb80860faa2b4c4ef0ad11dee34e877a8c3f235c30f45858c1e1612258c005096118c631888c282d7173496440d981b2) (ReplayFast.packedGroup 6 0x128436a8b3a976b3e1472d8f950886137229bc537139308fc1a4453797e6099c83a8bb52266272429b83e49393156c18989c897cf2fa45f34bf597ea3b422abc6550aae17f25fac2d510be3e9229bc00500d64aa442e8523035a129429b86208dab2c3c36a4bb597d20d225bccbb516f12fce1278ec51f2236ec7c2822b27bd29ce539834697df3c046d68f12974b19cc5d2834281bf101c20280df28392fa6100834297cf0f948808675210d2f9695483e497c30f141f24bd7a7be3e5a5eaced727be3e92071d06b05fe038a26cc4d901fa174c0fe4bcb8812295a5e3c33d25512f167668bc3a7be3e6a5dfc201047d2ef652b8a8e939313544e44bb1836e06c40c8493797ca24dc5d886bb17e92eee7668fbb0456370a5c3ced127be3e7a4dfced11f9208ac6e346bf813635321b8c80b02720ea4086831081fb0dc435f89bf01f92d9e6d3929b1bb92c7e3338b86963b3a4442f8e488c93503c49040db81b61922478cb41142a0da45bf487582f22c2a26ac64d10ea135420a88f112412c2e818885f1e15272630889c893d306a45b38b0b1639272626a8875035245bc2c58b19163e0da44f4483190622722312c67b0c492ede0b98e4e976b407c745843920152ece20d8620975b13f43928d0b0b964a5431085710a3a01f25d4c18b030a06fa405c01510152e9656a8d0a94e70e4c2bc8a72973f0b6c1a94b9d99b2356c21b8d5697374b9486c4b99930e2d1440f8b5e97132e9c23d8ba49707158c5c14b879dde4a6c8034b839dea4f7c8064b538ce22cee1248b7893d72cec4f58b52962f08ac58b4b2b9bc22cec1158b2a96fb007c6974b79978e2dae778885f20152d3e82d8b4e96a73bdc77f4b4fa06e10cc8204b3b9e2a3c3c77c4b2ba0ba40ec21b905696473bc42d0900a962f36bc6ef84331bc52c465a9847b16a90d965e98ba306ca2e422e9cee51626174a587cb55091227c22e9d07906ae174c99c46d58daa3a2a585c58b1bd12bfe0b2847094e329c45e641ef802607ba538cbcf1746076c49544bb8976049453846818d021a1c3054ae985b61b3c0fe4ad596263b944af49eb887a10c4788437196b627c41b88b36906320c44f588f5145616a4514481d8a361882082d0071eb63f6c8148105205d1a2634086870d12182a367c81d251d11b623686cf1e1a0b5c724483b974e20ec5144aab8c6a235a543c56121692946061813110b3062442c48cf831a061c467456595d215920cacb59156e2aac0ca896291a32a1c4688a829473294456a8a148e033fcc21b8ffa870b0e143804a1b925a028c514438594722eec1c28a1a94730dec1bc8a38891b00b42468bdc95f73e047b98ec30fb6383a524c3ef0935166e352859b0b71287e671806893fb124c4dd49b99eb63d747b0499d8ace430c3fc40bd802e02f239bc73717990cb64dc899d065a261a4e6cadb12d6276457a8aeb278a2bca4ccc44b133125de22e85b8928f2734524479f9f2a3e4c31e8f8e8197052406542439b863b347dd88151f3502a63cf8243033602a23cfc0a90dc315040cd40a98152168c57d40a98a8202a49df85270f3e093c2bb8a8b12b629d454686e112ed1e7e9df85411ee225e4522479d8f3a32b2054c5b70f3e27744a3824f003a168c7b88921125a3e0470780a922051e7e4a3824f0b460f647b98db91e4a3e047bc8f7509da00e4590910f0a1e1cfc3a186ab0f460f043cf856507f6311c7bb49478a824efc5f88a448e231c444fe8947064e287a57ec9030352242a574d0b7076916ce00286a50b6522461c2837911210e265d3838917b52b265778ae908222412249c493260520861da882110c122d600288b50d024712438d12d10e241e23ced3c10f392ab605d80b30b892a565128ba306c62e4240dc81b072e267419d8bb294cb4a2c1df4a5f85ca324c1744a43825e114a520c41116bd28fe6cc8fd690ff3fa49ef8ee686472414522807312d50c76191831d10fd08be20d822e945f25e47b84007948628fc51e8007148121e65178d7a905b41c441688791f2928be715822b1bf5286620580df2315282e7668dc3044e3de24eec98b1ef12596972838e92a71d2c6ce46f18a321bc24a0cdcb1b3a09846bc44e789ce13b4802431985aa3faa18ac3190629243e26d80c890fb162c8b74879859e3b1219ad33b05590ca619a832912a520b68388f70904f4c5c544480989b610123ffce0502e639423f7d3e9073e2ee45ff44d989b220b45a247c997322eb41b18a2e8ce319c45058bb506e22e0a3d6d1470cc11d769758a7503522a1a367c2d5284511b62368eee8d971eb44d5467194160df41b18b9a8c8b1ffc9e945b38aee15742d946059646243a2dec8d5075d12ee81885a11e150f46024818b030a48221c1cadf0f922c021a2c6ab229d04962d08f09086e3c32091c12502462522089c113168227c41be8b5a8227044c5d683831429044e1ba8670822321e45838adf06fa2772044c29b285101f632a864f119901860da83d080370f8c00d405da6760b9a02dca5719c5011e1698d0880370f8400d402b8d0e181200dc05b066200ac02e801b068a3dfc66880ef01e201f400e80471d863dc403085bd09763962030c0051ee6011466881710c0215640df80ff0212044c99d8e591432209c3f7405d80b60cc400d83451ee620243228f7f09ce00ac023808900be)) (q (ReplayFast.packedGroup 6 0x23e61748db111e70134133445b924e23cc48f836311f110ce80c901d202a405c219845b126d2fa600b805128652f9e9f986cf05cd2f867458ef105b2409a5e3c39305fa23525e1c4a109321b3c69b4bbda38a4eb25d2ce7b1f6d02fe92382810e2602fa06fc7570baa037a5cec0db09b610225c2ce5505b23ac25b3c03522f917fe1f0823e8197032c2ff4b49a0923c2c7af905525863a7a58ecdc701ce386a58dcfc11cce10ec7e64b0f80fa2ba6905826694e30b6c0ee47e787be01f2375c4b7042d1a066e18ecd1f4e4e747dd44dd8472006a1f8c80914ad0d961f8895082bb2f444d38ba302ba2dc20c0c6a70d02115a04dc0db081501f603e801b0466026c3758ba48137026c64e807d00360cf453882e71766093c03e801b0432137404d8267056201fc11980050dd60d9414e81810fcd29c603e801b056208cc3c486eb049e099c3ac80990fcd22167d0885f1da5216e7318fb7109f10e47cd47fb8726052c3fd4759810a1d644a848319f424f7c7694817827a1c9a20bc4170321026e04d86eb00fa006c03f80850f1200142bc824f04ce07fc52b84db028a186e06d8181080d026e375807d049e1e2400d81ff0136295a0ffc01b046608647cd8f2f1f4e3b3453b8286813701fc0428789000a15c4202840b04ce07fc0d8809b01b61edc952908d092e186c0c94789810e006a375c3db00f918c671f929b1cb90dc624e823e824b0dc41a14105824a04122dec84f04973efc7cd86b31f6d01f6318824b00fa1a9c1a183930c1e16f2318c2b1049601f427b928d049e119c11a8ae88a2f0f1452b44d5970a0d0a065c17702f237ca03ec4d500fa092c06580b1016e001485590d910b6145c9f686310949177632786550bb918c61a386eb24991356125853901960014310823500fa0f649cf93ed028a1292065c0f700fb092c06590d90a2a1f8427b938f21560f6403e8005049e099c26a86cb0c62295c76690f3178518c6404840b102e221226ac0a11312063c17640cb849608d413383d9174a092c1ec807d017602cc00285390c4208d412782b109aa00bc0658c8b0fcd13562f982a10f110a9615889ec82f70d0c2b0867280fb05ec03e824b21b21454855834926a60d1a10fc21f1f1505ee125823500fa00142b884f70a7218840bd86310685087e7df82d51d9905ee30682a526a101f60bd8349056205ec0028571049613dc12784d507261834855938f00fa2624133827f14e2271452b821f27ce46948a88b61253638fc7628177106129c63588a8e89ab0d1c0bdca71161e0ac41339415049608d410c84f7049e05ec26a895fa5c619ca26ac2b106d611b44af84d503fa13720bdc0050ae213dc30683930cb626241b5846d02f6295a587ca71067a193454981371f721934127865b151d29c61a18005049614e43108a7104cd2ba61ec87e694e317cc18987b726f62ecc53849b7938a295c4db8fb495272c3c5a84a73a10e0ff42fb9295236e171c22b41c9839e072243ecb5516ae21f458d4a219b160b046db4a1f87260cfa4e0c6c7202126e67ce8fa508663e7a454c0390086362238dca6d0cb21a2236ccbef1b511b5643e8b488d972e7c1a4469f897629c2311cec71f4208ac6de45218b423e92270cb5712260fae5a081db16a90f3e29084568497099c1e7824b01720fac11f8fb508470c4c4a243eb879e099c12586bd01720fac1278423035a0f9424e917701aa188c2248683094207f41ae8b5288470f3c133824b017202dc1f582b1049e0c4c17082db09424fcc0d683e506ae127488f8b5309764edc142871b0d95092e1e7824f0496108c7da823f138a3274547442384ce092c7da823f079e0fac1f282db05c201340028313138a112435880b313821e240c48183144200bc5ce806884970f3c1f5826703ea078c45483e50d4e112422788d52806127488f827100d60b9c6d0910104320b9c64582b1000a093c35e8a570af6138434f8171016602ec01780ff084619144dc81ed0de61c0c12590292096445474e442396ce2c7401a8a9302563c3478486d90b82108a34fc7b709421a7c57486d49153099c1f5881d94861ac21e7c3eb04ce001405085790ae220740638a1f05da0f3c32786550c150f3e13383eb115208fc40e8a1f07ca0b9c1a3800501120a6431083cf0949287e1f5881d115208fc00282e105b64e7c53986252375207613388a91f6a08fc1f580050142093c4e28bbd016602ec1f28a1f05da2a3c32786550be6207250fc189025e060c50f802e977b099c454823f1f6a27141f5824f0d622a3c16e835297670b9c585c6cf0fe922a62bc83eb161622a424e83e49617099c00283eb16762c2c05980bb14860b9c1f2852300d61884150802e9677193c32a85f31765290e0fa81e314852c2e1f58267000a093c35883e50a461274310911f0be62ef236ac72716151ac63db937a893b2f1c2ea43eb9392099c24e80b902e22cec35886d507ca2f9c42e836b0c9a0faa59dc267093a02ec059800516760f945f3852300d64aa442e86210c0200bc21681428e9b0be43a64b3b84ce127436ac0b903ea078c05984530312042c1f28be725522f840714537857a147c76044d98c96271a24ec9c904ce14dc35886d501fa3b9424e84d9009a4194099810b06ad1b5629b86bd114a1b5417c8d21003e2f9c10b46d5849e14dc358813706d6) (ReplayFast.packedGroup 6 0x250c2db461b97122e8a236c93b08da228a2dec4f70a720e3a099c11702660ae2291c53907ca148c11f4517891e224438844bb97ca08fa253c7a1120e242c2098af887a30f948438fb486ff0f9424e8fb484af192c4f64253894e095c129426b84d60dfc1e889e488db10543664433879a1124300802f053204bc0a143d18456353c6bc43819d9a0a3c7cd437f84d60a3c7c2825d1c2509ae7628ec71dae3b447608641087a170c135436787b605ea17ac9eb051e26e2152c37f11860d9c502424b86e60d9c1c08b8c8197032c4c9417b87b2091208ac1051375026e1e8889b175101a60bd920f00d2026c50681150562160431c801b07ca112428b81ff84963b32082ca391025026e082817b009201a42c0800503fe189404d93f303f21e4a04dc0690b0207fc9d2810507b605ec024807f241e0454391855b000a04bc4a8809b14ae0a9423682f52262424c219446d8726052c5288026854b00142c093a5009204bc04d8a5705490bd64b9862b1a1a186c52f41ff820a0f6c0bd804900fe483c08a806903fe186c6d841ff80d21604391817b020a012456b84bf07b6483c0c7802704321fa424781ff0511041603485bd018605ec08a8723000a041426890e907b2101452b882f054b483c15241058b7a01a40bd920f043204541f2846d05ea0412204c0db08110bd606183c514ae20ba082c06902f61124061920f022a0ac43f4848f05120b6c43e81050976231443a8b1e820b01a43f4817b0892483c08a82b10ab6126c34f82f5078a041435d487d93ae277c4f081db11d91a7e0fc83c51a9916f60bd811500d21c8c2c0855b000a04c409785bd0d3e13dc8748b9d12e6295c898882f031e10ca34fc5bd022a05ec09880690b02483c391855b000a0f94236889b08920f1422783cd211a295c84986010d3e21f4219c96f08651a7e8f28a5e8b7b04540bd812f00d2160490782b10c721c8c3f4869f21d20f644b991e52262342c15785bc8d3f01a43f4811502f604c42c0920f04320ac400283e508da226c224844f079a123c14486010d3e21f632c8653031608fc13d849c902f27ac5958b17169d1fee4b481a912e119d655e81a9158511b619e824482f701a42368a0d02f6045433a84ff07c20f4c2bf938b0aa6101452b8313068e3b347dd8da127f61d7233ac06908da283400d83e5136e19d235dc6bb12111c0665980c323ca0aba35dcaf715be2c0c6da86ba88db05ec034846d00fe02141f083db0c37186c52b86e88c37001437487e9004e32cc30d46e98c9607fa236c0690e46001423684f721d20f641ef88090dd111b608a817b067a01a42c08723000a1c0427f83d30afe154c4048a570ff6030c417846c8ff747945f491628eb3113c4c44701822a05ec19e823f17ca447c374ca570ceb2a3c325c96f1f1505ee1748115822a05ec09b446d94ae25fa08ac069022a19d2200cb851e6d06565808ac126922c1208ac069022a05ec0618401004e0652200c06909fe15fc2a98723000a0f4c1f8846c866b230c59a8a6b155d04560348115032a05ec0ecc0c3004d04560bd8069022e0d0c08b836b04321c8c2c081d9066a0dac391858115aa07f420082ad159e045440b8be08803030c772872717c2009c5fa433585fa0e4c24d865913122f1c56a8ee5055a0cd401281150bbe10041fb460996222d420bdc60900d21c8c2c0817b23ca4a0c32691e50c9505ee0bd860900d21c8c2c091e525060ae40c4804d0182025438580050ff60d0a33aca0d00360d2419881170fe6295447e8a5d03b6296a304c17b00d21604304922b06d61934325c6ed166d182665987230b02479415644e1804e2ac20bdc06902f6283400d834906623dc4707882d0fe63b0c12e8a3c82f701a4304867502f6138410c858124562c343258027241e2b3c5bb843d17a90afe15f8ec08c1301a42c0817b0e46182233ac0690b0205ec39181850316125c898880b0dd2009c0ca82b90cea0d0a0cacb590c9a065233ac393057219cc33a860f029650ac07146e98e461604304d1e52505129e4fd8252832b258c55b881f155d05ee0bd834302f601a408b864d0c12045c326898100d22fac0ca417b894e0d2403484a70b02065c5348bb1004e47940bd86d5840209f20bdc06906261c8c2c0855b02f619344808aaf03a21b520bdc3930cb20dac95b8bc705fa05ec99e89888c13283437444a7822e1934034802708d63de2034cb0f00d10c2e26686090615119e3d5828880d32e0c5fc846700d215e400d8bf3138a483c158824f13d9119e5c18bf910fa099c52180b30eb208ea144c8370e023ffa034c6bd10fa2e0c5fc828904ce483c0978131000a290c0c480b30306129c017823b00d2119c1f24bf985d22e0e5878b828ddb1bb47c544e18a561382229c1f503c6114a5c1c52b17052fde2b18eed27be3fe258cc1f513d3504c11e46d593d22c6436a8b46936702ec05f4689866248444c043198cf61a22165c31913660b2c1678eee8dd31ba4549c01b0fe5249e54984a1144d1ba619886e890fb249c43e8b0f06622e0a5f9c7f31b1e008a18cc9b306323ba243ec87d161e20b25f7c8b706b921f63088927161e2fbc908864d0ab621f25f7c92713022c3c5c1c82d0c9a3de249bc3df07c20912493cb0f11f11636306858c8227044c5c1491f855e036410b46b39fe23fa477386b31fd9))) (q (q (ReplayFast.packedGroup 6 0x26c1a086a50be616ec29a89228683026c0188301a5762f0204dc09b069102fe35285bb0a6a1b341a0409b8036026c00280bf0a6a16bc3668346817f026c352831310a616ec2c980be8137006c04d424793e627dc20888ee822b1fd456340bf86fe1d7204dc34901360f6405f809b022a16bc2d8853509ee00c44758553116a27f208ac0bf013600c44758553068e2aac08a40bf813616c42d780bf006223aa05fc1f503c6235418086f081370d241f283130062001415883470726026c1ca824705b604c41a982ff0baa01ac1e285e70c0206fc0c480be848f026c1f28031078a11240fe834706260b9c6d082971f6a2ccc1238a46872b026c18983e50892131c40b88aa81370d1c1c980311976128404d82e71b420bec1f28031078a0f341ca8b33119d0e567da80271489026e1a38393025e04c45cf84a301350d6622788d4861f00c42c0426b80620d1c1c980690453183c46941998c5a065c4d040bf84d60c3a03fcfbb1d9a08a47bc403195d200141e580bf09fa00c403f845b0ade1a241ca85fd10d2167c2e582190aee196c1278a57033220da09cc04d0271066652b835880ff001405f80310796116c2b8807f033216f42e690b4833313f42b782450bfa172c25f407f817e0014018845b0c9e19541e5807f0a7215bc4c0857707c608ec662821700ce066203fc245047a01fc2d5c41b042d15be2b888750be616f411e445b80620f2c05f8ae90aee006c27e8bf30cb6093c22d856f06623b0c7be8f7310be10c430e8f7a8adf21d44a6445b8f561c12219cecd1f160b4c73143cb806215dc58743599ffa3fcc2188ffa81670d9c54340318062327405f4031817e13f401880b30a8216c42d785fb25a2299405d8395072644840a2c3e3015102ce05f85fb016600c42b780bf09fa0914042823d00fe0d9c2fb83fd0b0a051410b85950dd502ce05f80b30bf502ee90782e2816700c405f80b309fa483c3b340b3806202fc05982df003602a427e90b514e502ce0188751017d00c605f80bb0866001405f80b30bf613f42fb85c705624a5497185410626093c018823f010a0f6c1f0879308ae33ec53c862f050a2c8a018c0b3017e17ec21984fd0bee171c94a854104320c4c127823306b20f4c8b1920b08ae00c40cb81b50c5e18cc144845b0db2408c4e08dd686b302cc11980bf0bf610cc00284fd0bee172419e929507fa4b8c2a083130ade12ec2ca8359223e09e442283cb1366065a1e5c24f08fe0f2a219c0bf016613f494a85410ade10ca2bac85b1725149611993d523aa12ea219c575094102ce05f80b301770b842fd40b3869202fc00280b30a6a16c42d785ab2516172c2e481b9036602ec13386c101421b9205dc1b9094211cc23f8cea8167006c29280bf05ba15bc27e8005252a15d40cb80b3241602ec1f283530866421a2bac3510e9e126469b82790b2609da292c0bf05ba14941a890788a4b02fc16e8353094202fc16e831309fa093c0028a730c5e4a545d683d307970a145bc4279a1e2099a05fc0bf0aee01a2089d28f04124902074c1d122f203a205fc0bf0226006c03f808504f20b9417482670eaa1ec213cc0bf0226006c03483e306a21d3c1ed82330a4a006c4098313010a01fc10c83db07c2093c002826710e205144a880b30eaa12843178be703fa19c45b540bf822609e417382e900d2001405f85410a6a16ac14d8346817f044c13c8069000a02fc17382e90ade15d41a383191b420a6c4508524817f044c13c82e700d2001405f829f0b560f2c358d43b04cd18be01687f6817f01a405f84a10aea15bc0028113063209e49ac82e906260b9c127928f0c5e0f4c22b8351036a11cc393920b09420a2458d88b28c5f12840fe8b52817f044c11f827926b20b9c17480690d9e099c2ba856f000a0c6405d862f2856115c645885d06a216545e180be84f31ac403482790a82483c089826714861b2c054427984f21ac6358826684f3483c127881d11460d1c3d582789147207403485750ade0014089831904ce290c5cf8aac903b044c11f881d04cd22861e585aa8bb3065c23c8a6685132c747dc411382260d24034854102261d3c144823307b613542924289800a01a40898ae90a8208fc1a8874f0a460f942d5844920ea1762089c06902260cc400d88a100360a22450d20b241e0f7c4ee81170fe623f2144c5750ade001418c824f015207d40f18279215e14d42d883d90b5e16ac45b86c9236e4d1a13cc7f307ca11241e292eb0511044e0348219049e156c49b88a3022615041a8874f048a021449b8367000a02cc8e2895111221e4c36481170856260413c860909322282451c0691146150412280850266249c5ac48a380d215043a78245010a08f449b83670432093c0028891032e018424c8457085216ac104898117ed2246405926d0f25221e7e084371f9909e613c8b5516a2121c5ad427984f22d7a2abc90d10fd066627e85fd0332155c2e5942a878f0f1c4fa487d87ca1754054406d80da027e0cb9077025e027a13ccb63167209e45a246cd87261b3243dc9970e151aee31f86ba85e30944178487583ca2cea42bc01d1421003e12c800e8497092c56c46978d2e481a409c33d00351ec60f3885685270b1414947a1864e221a388c0af10f51b363528958860b079c18246bb89d61ec2178c2bb05e1024e27e80928d3f) (ReplayFast.packedGroup 6 0x1ba432593b7154a0dcc2008317149a31046dd416d800a0074391890f0b0218e4158833d05ce4a3c9058bb31afa07fa0a1c01d0fcd00ee004826902da00ec134800907be050c2678219003a394c8d681d709aa2ed201dc269001200ec0b6d28507be050c267801d0e42394a0a1cecd1f7a3e2c12f8a8e8077002417382b104d2001411a8219003a1a9c0d6939f10f60f7c36581430076075c2ac91ad0232133c7298574828703948a883d906822c8425f8b7480a715fc2a9890e801303dc00480b903ae014c0d6939f25be19b423c801d047e0c4c28f834320ea2a940f3896f06fd0026004818100a608fc0d690750686449c1b5833503cd00260c08053047e07940d6808104320d0c83a82eb040e08242528143085a188444c80ff01ca0f4c8b184c3085606ac24d872721d605b43198a311ce634447388e45006e00244ea418180a608fc83a8180850b130426282aa830300740c082850b010606029818104d213540f3c2eb04323d946dd8e5b1f2a2d9c762418180a60d0a0b6c01d01ca2a941e986d880a7007419e82e700a605b40eb8157017206040af92190cca1c8c1574181815e02d40f3833d030e125c589839b1d3608fc984849d079e085a0b6c16d01ed05fe1bc93b682db0b9c029816d0302031c19e8313003a08fc142923119921c8c08393cf123e219c1f2875922a2447c446817e850b0074905807c8303031c19e8269246208fc8bb84bb042e013c360416d80a60b9c19e82b102da060400e81070e4633249188219047e247c10b8867139d060600e80810af2458c03e416d80a6031c33284790e4205b20bfc01d1ca619d20b6c01d1f164edc3358a7d02fd055e0eb816c80a70b9c150805302ad05b66b8819082af00742c081e7067a0ac4072823f01ee06b49cf849d10f64f5410b82310982132c2678e530d120e142ac81190301014e19e8313003a08fc1b881ad00a61af44528767042e14b497a405381ee079c0b682b10432007407286a70eba0a1414e84a500a6160c01d862f1b8e3b440ab8fa88ebb007407287850d110a86189801d26120a8488f8793070a4edc5b78e52870b0e143ae84a11f711e4e00e85811f161e168368892854303dc11f820301aa079c00e84a5054212c4134876789fe01f23aec48b2466207c90f417f91022f340bf8a288eab3eec7668dc302ae3e9a33ac01d0cea1d545dc87fb03921d740e68ae28ebb1d545dc81c90f422b8c39a87ee8eab260c572475397c6157c5ef448393b22bac2418aec8c6741747f18deb1d4e3c4c01a8c9a86db103c319836d14120d8450b436d86da0de45c046df8c821b7c7e947519f9618fc7e64731958a2b9a2efc9890936112c2ef470f8fc249e2148c2910f4e2bba22dc9bf227e116a386c0570b611bae46d82448dd3394c54746e59f1a3e3c7c28d531f111b668298de5208a055c785432196e22f441908ba28d97238482146c18982458a344ceef203637540ab900e8cf300145f743f7911a2eba04ec09d07ed18ce56e89db06c62b32302c31908ad135638684d513a117e61688c268b9313c491b42a5854a0cd22d8c4f321a1160e6e48fcf172e3b4a2b7c8e51daa138c76942f18a960bc2296c0050c6644748e788a5071d074e12081d2852b090414a81cb1249003e7c78fcd1f963dac0078f528a4b16b485640e3800a0ea4071831089472efc1a142958482074c4cf41a39242440c49640bf95c225fa04dc239013602fc119803107b60a5427e8c4b25c619cc2f981a2852b01a411cc09b017e021411c80050e9e160c44882390a4a168c119821907b60a542b784a309fa257a251c52d008a100425187970f361aac3a390d5076e3ebc2218e5e8b07026c05f82390a4a08cc2d1821905620f6c14a4525900a3b1c2748fa0852b15bc29682950de61bd435586ad0a4a3eac86a8f328a5b14b4769456f9f2e3ca486a87530f3632b47d0456394ee0a52296cec91d624ad465643f18cb601a20d1c4fd000a041c0d183f10dd114962968cad0f09128e2009321150111be4c78cd2819f0aec72b40bf8062033c25184fd08de02fa291c4fd017d135641189ee85ff13541a182ff08ad147e83a836a897f2c84682446f800a026c25184fd08de17cc29181a3097e0f1440444bf819e0ac452b82568947033c034446f819e0c3a0e9c1d3114d0bd66598138833f396c28f8ec4819f026c2a0823f01360bd42ca8587033e1a948508031062607d423786050fd61d8c120869d073e1cc438780cf0f6624a2237cecd1f16259c4bf42f58136150411f809b033e0bd4403834285eb026c0cf86a50ae6150419e823f0b7615042ca8524833f00c495d809b0a82067c33c867d05ea489411f907520f2158c2498f9485eb0f9401892bb1976026c10c82b1067a0f14224823f09462f0469c846f05ea1cdc22dc45b1f3d0d064a98dbc833f00c495d809b0a82086400290a107ca067c2dd84fd0d16165411f84bb10ba112424e9427068211c42b1802717a90d061b587f516b20d045cc44a3a59a154c95383f6832b06544b644718186013442c445b8e963b421e5c7fd08e10e5621e84311f8d0dfe5579103156d0d4e4889103122d0d065ae8a41122909ae1a88660817f1c8c2fe409b817e026c13540bf861e026e1a4809b017e00c42a784fd000a169c2c140bf813600c40028341017e13f495d85f88683)) (q (ReplayFast.packedGroup 6 0x16e111868b234a4f9c02d431587be078c0fa85fe84471a2c33f85bb0a82078c0fa839307c60f7c1a380a88437086c29f834d0446078c1c98cd10036321c6778c0f131a0c5428687de869b0b8450f421b8a7e0e4c384839107c6330410d8cd1195e333c669834d117114fe6608b1903c51076905809a86df3b4470d82611f950d860bb866c8497092c1b78b4d15760d8459f436f8c722cbc1b7837b1669103e004824487af2a7452943c389e217ba1d6c01d0cd60da69db83391101014e00e805286c7227c004431b8f1207261a4927d001105be2a9871882b3346430641559086115a082cf71010f0f5c0828363010e266a09fc3d7020a0d8c0b74105932a021e1eb808706c60412043c08706be04fc19e815503922e52082c10502b2021c1af813f062610743e4800516fe247441d81db172a1a9469f86d282b3021c1af813f067a2da489285b307ae00745ca81c906c620ec0a0831322b22e4209fcd93224a04fc41d83d706c616cc043831306be10743e48159123a00740638b9506361c845c7415980e605440bb9102827f10743e4835f027e031c0aa816f12c2449441d8721276e14fc2ed8368827f021c89285b31b260c4c1eb892100e620ec8ab8a94810f04140ac808707ae0d8c5c89125083a1f2408281590aee2e541eb81c3027e364c1e185db081d04fe1eb8121224a0ce420e87c9020a05642bb8b95075a041420e87c90ae215e41af8005027e05042c68b6882b344942d983d703860d7c20e87c90b12176c2fa8a9502421ca460b8b690aba056419c85850c1e42d43149251172a3a1441d942d0b4a207a0acc10507ae449454a85b30242070c5bf8159107612246ca877d0dce05f4050826e8b671a6434e8155172915766c983d7083a1f241af91250bea176c0e18105000a0e4c2d983c3172a1a942ae860f216a052c4a6868d0c520a6431592db0eee18122d9c19b07ae10743e4835f152a04842fa815512c242d44a692511b1e3a0a207c3d706c6103a2c4c35f0b120412207c35f020a103c2c4c2e905ca09bc086937a881f103c08280310f1209143f98d92881f44945bf8339020a00c4293841d0f920d7c0638577172a156c5bf83d703860f641188b8f0b121eba1ebc35f083a1f2408283d70aee166a1ebca15172a28a4892894906be10743e4833903b623d4063881f0672076c47a840f0e42288a1afc8f107ae281c1af89f087af0d8c1ba8b3686d30a8441d841d0f92199423c9125095a1e1c39d877d0dce0da48d1894906c626521b4c41d0f92199423c8a9516fe28544cd815923f20284137810482ab449454a8a1502420074490841d0f921a94082857716fe0da45a0883b0eda1a6c35f85b30bb6364c0cd852700e605520e4cb69224a1a640a08825142a20ec8ac8a9482df0414043c031224a10743e481050aee2e5434c8a1516fe0da45a080c713361b0403e816f067a2da441d81c923ea021c11883d703ea21d40f180088d8305bc0439125020a266c20e87c90aee2e5434c85710af228545bf836916820014122823b273e149c0fa858d0f8e2da20b7c41d0f9204142bb8961133628545bf83691682031c5ca855b107605bc3908ba08d7f041420e87c9142a2dfc1b48b410aee1504445453f9336066c29f441d883a4fdc50a441d86fa107235ec2e905ca01340c785128d6b1c2c46780c2866f1fac3b1833725d5189e2a88626824f089c166812683e313cc01b82cf044e07c234ac04927e51a26274822b0f3919d636190be8ce70074018456582da01f2276c4ed0ac9118e4e5882908c508e600e83df0471127693f834d0e0e1cb41c343ff94ae1272196c32d0ce60ffc368467396b20ce45a2466d887e2192319c39b0e0917ae05c80f68b074a142da4575846a19ca29fd391265914e63248ba68a3f12fc134424184820e7a25fcf03006112ee0188268893b3e6c7de8e631f62010c97d442d8cae19449728542802314f4008440189de28fa156ccb305590e564dc8395110d07de00281f720f50f3e343868b274a234c6e743cb807a4a740f3439b84322a4a1c2c4c509822df469043718d4a13e4327856d0b5e21a44b2436d8ada15cc2c640ed834a03b21b5c5530d690d068cc801b01ed0cd600d80fa862f034407d42af80fa1602155c3930f550a861508791174d0a860ea8694853b0e4c4128cd084671e248ca42098466006a0f3c03d1fad05b600e809a82871eb4173413b9eda36dc1158ec0824b37e46bc822b1c39025e4138a4480ef42747d1403b80ee448c297402b941e0db40e0400981ee002400e804d000a00ec04b82350056050c09d8581031e1894092402b812e4e7c0d68235001200ec002804d02da04ec43d81d7015e063c3d8855925be043c3fe853f068600ac188409780760014004804d003a079c0b6813b012e16040eb818f0c724e7c11f80fb25be41d435f80d106ae25cc087920b04122a945868ad10dc9082633381fe83cf00ec0028009009a05b409d809703ae02bc0c7939f01f621ec96f80d10f62043c1ab83cb0cca00742678b2f0cca3f7455c8b03161217ac58a416d8076002405c813680770014004804d02da060401d81d72795060600e8b0e82db002413480050076075c9e6403b809a4e7c07d889d1091002607b8005001208d410c801d01ca14fc29c803b028643a4391890f035a19e40b683df2002) (ReplayFast.packedGroup 6 0x2c921dec3bd1369057636a815c8e1f0dcc7b846c18d661b0236ac0d50da9185630886148dcb1c3c35286e48d133dd47c08f791b723dfc76185a50d111bbe53780370ddd128e25182448a1b380c5db8ef280b7016c286400980b60022153c05b054d1c4602d935c865f016c197440f80b6103a35ac05b0d690dc602d8370885b016c21641f780b607da2efc05b0bbd1bae02d86ea86b3016c1ac40e380b6038a384c05b1735105e02d84168bbb016c2ee470780b61c6a381c05b17511ba602d89988dcb016c55f46df80b6220a117c05b045d1b4e02d933a8aab016c2aa46d180b629b21f9c05b07e50c9602d83248107016c041460b80b6182a366c05b11b91b0602d88c08d7f016c43446b380b641aa28dc05b0a351a7602d88d48d1b016c4a7468b80b62622319c05b27ad173e02d85ce8bff016c96f45f980b63a6a2e8c05b25c9150e02d85d08a1f016c85744b580b61a320dfc05b037d11ee7b889790c6511c65f88632874738fc72f8e691b1606f41d1446f80b6234a218ca0313b22a8c39843ed9da6097c7e743b7933601cc53a439388e2006a1c8c23502250d360e781c314510aee018919682cf17cc2fa838e824703540028166823f05c408f89a70246261208fc11f02422d42078c11f25621ee40d0806f0fae27e202ec05b000a11c407780f100ba0e62151c6a523b9005e00b82a3117905ae32a86571b9636ec0b5834d1b7a203415d8dc71b1610fc02183b70e921bf46dd80471b390d361a686571b8e36ec0b58d8b02ee19546e58391057627621c8c50120ce065a1a6c6571b8e36ec0b58d8b02ee19546e586a50a3e0f7c6e48dc30b4a28aa0b5cdbb0caa372c15d916102d50bde5598ab7091211ec4ec908d15690aee12f8d9c82d7195c6e38dbd05ee36ec33d8d9d069a36746de84c509f20e446e2810f0b42367416382bb1b7236dc0b592511a420bec11f893e87233674218938310be0aec10c87f305da43946db434d8bfa33342e58db71b8a0aec9c142f79b7619546e582b11b3a097c8b085a11b79023e047854907d90bb610c801b1f6909362db8a5683d7086400d40038e561cb438186f903da07ac25a800304990b2615d92548567164c84f8a1885570d348e9897c80b3143c02c82f718c50a1e2d28a4a84fb0b1c15982c91c81059e140827d04061a0c133816706b9078e7dd8f791f7e17e473141bd89de13a47e741b987a63eb20d9d1e307c9023632d8c9c80b706cc0468cd100b6078c0fa83930bfe0d1a046c08d19de06ce1ef805a811b078c293831303ea08f4155405b995e016c0d981b905da11bc050819104ce150a02dccd900b606f42378c8718760a1c04686fb0d8647440b883908a8727642a18c648d0b079422e859506161642297c5d7210508b6309822d0a5d0a760a6829c880f036c203467f9c3e039c7de417582ea3a346fb81791d5119b60808f6e871b0e3465a465d95fa01cc4a346418086110c2e446298b4a3acc6a24225844a1d7a0bac17502ee05cc71d41759c6605d4812422184422db22f7c63f09d61ea21c8c391010e334a2e4c5c90755150e0b98cd28077015c01d407d8a8601f408345e18bde1ed43e044d385f205aa1fcc3f922c6005400b84d285e313bc17845bd9ca6007456445b384d2030a2c4c49716250a9e0da81af03764cec17d911d054d11c602d887285a3075c16842a580b611c214ac24f0549074e0e982948abb00140fa81e30d4a1782291c1e511b10f4610c83d08813138c410433fa2ce1fba182c21917e50b460f28710853b0b4490e421782c235c2004c009067d06667c28ec51b7622ec7c8413f9386255205dc217027e04142a08b3d09ae13dc9c590e9043201a4291819920fa02ec15882e3139e021c098812f081208a652b8380833304fc2a0821700d2195408285230cb613dc9c581070e460b7c0cc8701060a27a409f42178f1204fc11d81050a822cf43de829d01ca041c10c939f035a03dc905887b042e08a4800855d1b3a3b1c986805707b23b222aed20b0aba14ac158828f1b7a0a3c8008b2d00ae0f647cb455da41614fe5178704827f041409f8a0d0c721a9429a85af07be001449186cd07c602a40fa81e306e2173c2e887ab1ef641bc53d8f72827f0414089c239141904162bb8b0f006212fc3c485790ae218e409f93b30aba16f408282b1047650042f982e50a7e20941748113010e483c3594105806204fc2958219097e15e41278105016e458c38241058f1235c488e81048abb00c43c48245027f12fc0cd8f71027e44740188789035914fe43a851905ca0a7c310450d800a15e42b88031271a215c05c80b70b7a21a46d844219b92039c7dd433389fe324203cc33300f10d1601b8fd70f9a1bcc2098344874708ac01b939b1fad0d3627485a520d2108219ac6a50a8209aa18ad0b5060a253213ac3df0151088e3cf86df0ea1003e3328aff072a1cdc007421b831e199202dc22300b6336410d827519ee10dc7258ce684eb321c10d8cf70142016c1d18ccf0446063c02d8cd9008a06f461a86f90f1a1f2c31c84a08447028402d83a319b2086c0de8c87008a33dc6678ceb087a30d437c878d0f96190466941bd8432006c13a405b862a088c10d81e30d0a19fc1ef920b037a016c00d8ce319e633dc6078cef031e08942d28ceb0cba334c3208a9e837b0c540de81b30669)))) (q (q (q (ReplayFast.packedGroup 6 0x226088809515c209bc044819700aa18e40b887e901f60b9c2c480d281f70444044809504de2b841898114812b015403481110112065c23c83130aee025401380fa812b01942a085770222022404a4111822204b402a8089028e057c17385890c7205c450980d282bf01540c94147811204b41738065067a01540af8146832701a433241478112051c173415f8a3e42c43804147855e4542096c12d0cca11e4044831304d2133c07d412d80aa01a4088c11100aa1072088c6a500ca00142c1812d0cbd0226044821b04de022410d806500aa04442a08ae10285044602a80890b06086c0888089043602fa0a1c7e912fd022602a920f013501960a18089241e050c0328055013501960a380650a3e20b45584147828e019428f808900aa064c0dd82a502bd064e04480650326069e0268189065d064e0a3806502bf0cc45f5415b84f608ba0a3c0650691050e03283490112086c032851f15c2199423c8329105a0dfa091c6b30429046e46584a8822b065c23c80fa81130194198811b00ca045423180550112482c3048f3d227a261c52c8b4516be1a9450989d28113046c28f80551966006c032811508c6482c044812322a22b1a091d20b092e1964589842f0d1a1c8c1a481a68113482c044411b80ca118c2ec41198fd2034208ac51f00ca118c089c4cf156103ee231837e81df1fa44a3408988c60452032c51f01de0224002801b01f6019435285830ada15cc18c920f015209ac352818b030a194c3458595045d03ee04482e881df022400d80650d4a0f7c17280a90a3222542d7854312450196044806500aa038c57087e90fda3de2071c05500d1022607184bf0226038c25f801b0626019407780890d4a16ec01385930b7903be41780ee8113038c02a8065097e0222077cecd1b863eec115894681c7006c189806500aa09bc570928501c6048c3fd894715fa01cc6e140e380ca2b84137801b00aa22543f483231b85025635282e7032e162402a863902e216ec2c980d3004e2b22044c0270fd1019603280550112025417380e3083a1a9402a92850a86147c38040e380ca022404a82e701c60154077831304d211e417384cf0e021fa48588bb30705038e04a82e70112019402a866501c603be58787230e01038e2bb86a51966050a069cecd1cc62e947df409581120154077408980ca0154174818f025e086c17291470cc21a940344065800a0224069806505d202540c789e70c4a018c2e2406581a6022404a81b1036e01540028065031e04bc16d85e70c4a036c071406581a6022404a81b1036e001417381930532125c01780650ac1034e04481bb036206dc02a804f009a0b9c6d0819305d20bf42c4849701a60bb41ec856081a70ba4158809b2856166c11440898112034c02682e881a7001406980890c02052c0df818905d1022602a808901df107410d408985ce022417d86df0cca015400280690d4a1a7c2d6866081a701540a386df0cca12fc38540d1956225ac5778adb065606a202ac0550681024641786ed1595015607d80550122482c267815f01de370c05c906709f63b347dd840f04562912048c055016a1c5a02ad1e501f6034c05a815f0172080c00280d1015e08cc14180551f620fd46a68497099e41fc575405582be02e407d80b5000a03440db91e501a603bc11982831ea207846e18f9b01aa06ec0b8854d0122015408c8f691d9a398c0ad8f8a80ab398c01c83a101fe3edc08d84391d9a13d440c812710ca1cfc7bc82b10d521d3402a8f2e85074944376864b159508ce7cd80ff015e02d40b882331cc6063c3d8810f0dda0e545c842339f7e13c4221886505b23b3207dc1d70f1203ea101c1d70465057e0eb823303ae0d0405a80b9003a080c3c485bd01f6133c00280d105062a94097815f0cb6452c6be82e7055f16243fa42838172007439185bd0cd61e24158837306563dc476281e9153a0d8c10bc4fd0bf9080e11993b684030e243b187eb0672509447441f588fa2e9a0d3c595061620d40544195803a0aba0a4c10f009a4fcc0028183031215640688149037d058e026810f234a114c060404784be011a0b0cb3d11d614d435289230b5e173a0aec5cf2262112c23084b4828b20cc4ee8f811b723b0c57d84ef07aa434402b8f74824716d4088cae10fd1036644781a681630bcc348909a815b0f641ef82b30289017602e8a831746017405880ad003a206c19f8bd106aa007406c8b24816f00742c084ce816300745e740ad83aa07344da405d97462c9402e80ad003a4c2c0fa820122ee167c05880c7189602da058d30b0f1202c411a84a2816f133c6c8819481631e24058824507be3b0c10c8f730e961c3c42f40b18daa0c82056c0ad17462c9402e878901620d8c9858201016e007406cd11f1af902de7bc9435077902c698580d503ea080410180b1016e2b3c06c80af118d03664f3811105d205841b140b783ea0804058820301aa03640b180b70222048c1b9837b16c5048e5838377156504460eb89e70c8e0b9c369802e816f075c06a82d124564be4369839881630444058837906ea2d9455940b1803a28cc4a58a010d42073418f839f0e6a1c7491e8a3480bb2c94056815d042e048c06a8f030ce2099c14180b1016e0d7c6d8805d046a103a1afc5f50be612c210bc12306be03540eb883f0172085c20b415d82ba) (ReplayFast.packedGroup 6 0x28a4016916882bf317432d80312575056e1d28d0e828f457c27c86a506e225da093cf791b86398c7cd81271f6d050e00180c2825b1be425e86ae823700dc4de41158dbe45c2069c0d30c61044e374868d1056112c1a74111822e3dcc7618f83101e396207dc3b908e610a41f340ef809a04342298512817b02f49bd40ed9f6e398c8f7884f1725037620a869b00e60cec07691bc81b30b7497184f90f1241d44e440cfa1d60322048c245155101b65f8868880cb106c1094055a7be3b52003c00508b9000e032800300da0d2400d80070a3e01541988bf11b72033c04884f907be49e42e687e10dca1a1405440919f021fcc7bf85b7050d001e03680030692019432d8091032e000c28f84fd00da001406c8331199a0e6c5f590b52456001a048c00300ca01b4002809101b20cc4905847a8123000c1a4806d80aa0014032800301220364036920b0c9e17d42f9851f083a11ec3d5894d0c1e157423740d98c9e19541b887088123000c00d806d00ca17d428f8055000a02440c7880305be42d43d58bf101a20c1407740d18a4a198a048c0030a3e0344048806d00ca17d41588639099e006c3f68db91f023df47618e59006a4bb49518f7322ca3dda068c0910e26373c001806d00ca147c02a82dd068e0344876828107ba32cc34640d180ca0b740488a7923c2000c1a383110626373c00d806d0bea147c02a86a502d6419c6c7801b099e0342069ce3f1cd6097c72d40d1819e129c44c8276819f19743fd4091800601b4032851f00aa195c328818d030e1c2c04882dd068e1c9406c822e812301b40c3818d00ca194432b80030122033c4a6860f02b5033e036818700ca4a5c0c686510cae000c00d85f50f561b04238809f815210b2048c0650a3e0b8c03685f300aa052c38040899da23f047e58f531f1e0bc47b5406d80ca17d42f980030a3e0154002801b0112196c32a864f032e200c16f90b50f562fac03684db09a2169c253839b128d01b60cb813120ee41ec25a860b0236113c2a9806c8113000c03282b10a3e18e40b88ae10fda022440182df15c2383c7c08f711ec612747a54089832e11e428f800315c229145798adb0fe22bba001c09f01a2000c0d38003019e0194044851f09fa17f423585cb0b9a0242001c09f00ca022432d851f00aa482c0018a790136195427e85f3000a0b8c380858d0996153c18a4003813e0194067851f056203448f281710312060c92882e1037e052c00140d1813e0194044865b0a3e01540dd82a50e25027e00280650112196c27e819720f603448f29251019e147c0b880d305620b84098800307660c242a98207013d000e10c8639091e19bc7a58f711d86000c1c340d38b8e085a068c0650112196c83d805501a2172c22b836707a6026a068c0650112193c32a84b50d3a196c0cb91e524a241ec27e8005071e134428e823d249a0b841a140cf804e019404484fd0a3e015400280cf009a4cd415280c10376034c22a8687063210342b680d081a7193c32a8325096a169c40540d194ae192a067c065011213f432d851f00aa1c4c067938b06d62f2c32540cfa3ca019404486550a3e015400285411966482c06880cf0b4e16ea068c0890ada1504032865b14f213f4002836d0c1a17f48fb93fd0b960eec041860908b5033e1a18981145d02fe7b78ed5058239aa000c001071902ce000878a8113022415184cf0a3e01540a140898a3e019402a80050112169c05f8a571ea23e2c7de825912fd0226044851f099e16f406840898166019427c80050b26136c2e6808915c2147c02a81188167033c059806500aa001428f80bf15c2164c08c40cf8166033c26280890a3e479402a800500ca02fc15640cf800a019426d85cd01130014032851f017e373c2678479031e11ac04440bf8be617d426d40b3816609141f080bf0cfa1a1c02a8639019e222c6e790ed031e0fcc26783fe819f02cc28f8219019e11ac38240cf816614ac5f840b3816602fe02a824d0a3e02fa059c3130a3e019402a8dcf08f2125c3b4929719661ddc06786b50166222c15380830225033e2ca80b394ae3e6c7db8e630872246a04ac095126a3b1a04ac04500823972048c08305ee02261bf8083833e14dc0678e3e80cb147c04a8091031e03ec570805500d2025432c865301a6024405981850316125c041808900ca00142b9856d2142424c305858501ba02a441283db166103ee04a806500aa03ec32c8111214216f44bf411180aa019403480fb81f6050a069c089126e0192059c0b3011220b2059c0950122063c2704091812a125c04480550c7205c40598111022a1c8c08b864d01a61624217922b1966024208ac11100aa02cc04481170c9a078c02a8089010602cc08881170a4e133c55b8aa1120216a455c411181120ba2059c08900ca1a9404a8497010603ec3298541047a091402f80b30b55025604a866481c71ec445e409581c60cd40324083812a4e9404a80650222020c30f90c481070444032800504fe0814041411182be025608882b1012a125c044806500aa18e43ab811514ae04b494282e90922483c0ff412d8222022400282e90bce0a02088c0650222045635291b0822302543ab851f092e022402a863902e2295c1658f8b1d9a2ac4417825f260a32cc7de80d30e4610ba04ac497223e0e2a044c065012a022407dc5410b05)) (q (ReplayFast.packedGroup 6 0x61409b421b87c60f847cd801b043201fc04d8021178901fe7bc807f042f3b3414782c71f15083e04d8fbc841b065c01641ff9c3205cc7c540ed87c602c427c8f9b1f6e10e408e8ecd0a521d2c10c90f31b1e08e407640b1823a3efc76682d9016213dc076c0ed1f1502c67df8fb707c6370c7cd84f1041a3b3416c83130b8210e408185270e9607fc2f689910432087403990f30526363c7b480b1003a0be448c420d9f363edc21c81031b860a747bc420787a63e9a0e3c4d7099215fa0b7c64f038d052e0cb8d75005902460a5809107e1052e02d80050cb2194c2b9856d119a1174a00852a8123041405d8789003a000c048920b02de36ac6b885de81231e2407b878907ca00743918653177a016c00180050cb64f3408b844f00a61b44552814b065a0a54106405b8ca6196402d8091040e15c42bc8005042e147c32d87070c1604dc3c486b10f120f4c107933c842f00c4103420f84e2085c02e42078006081c10d8e2300b638ac32d820f241e49cc1e98e591af637ec08b859910f2389c70582511dc61bba107c65b040e086c716805b1c56024431c8e25045238a410785c1086e396403484e50f1204dc6bd82b10bc108a6103821b1c46174c043421b80b6030c90587891132196c664937b24161674664937b022e11e435e8ac6841f38b47118e251c520b5c2e08640840f196c048805b000601a4002872300a6083c138805d040e1e240508d71042e05bc6d585de842f22642ce40538f12014c1e293f0841f000c32d809100d21c8c103878901422a6c345844b1ae222240b7859d1afa3de2103c653177a196c09b86d10c1e297a048c01d0cb6194c5c580030186016c048927313ba24dc5f587f311f5024602d80050d3e007432d86531716000c061805b040e16547b88e0f005a021c0b990791cb20a7c3e880911b062fac382420780b619642dd405b8cb2194c32d86390ba2016c1ef8b8b0b5e15b449183e302c216fc2a18db91ee63e0c7bd906f007210dc2e4405b8cb601a400186590ca6174486c820722ee149c2ad820f042e016c1a042178ab6149c10391770b32083e09b820f1cb21b5c10b858b11c6017202dc05b2799083e09b92d91cb1081e293865b0ab6161c1038069018e083a10bc6110f5d083e30881371cb24b643d786d6840f13dc28f938a829704dc0a541b59daa0b0c7b7414ba6ea11ac72c414581664bda09cc0670a32150409c40f380ce03cc28c813982960852079c0f30ad63b0c10c83df12ad03ce10b83030ad6081c11b83df07b206bc0dd86d3056206d437582a921b61504079939f213e04e42ce846d041d03ce07982a90a8208640348144842f081c11b854104320ac42b581bb035e06d410d80f3042e0f7c114814513ba15f42018beb06b6000c48188c310fd08a610c80310289086e2b5821b02122a9a10dc56b154e0ac409c42078a32081c0338215060615ac55342178ad60ae2103c5190562019c10a83030ad604dc00185fb20dd03364cd89ad11d203344d241c9808a22a2020c04300824c920d5c031066502de43788410bc62f242088bdc812f00c40b78dab080901b601d83e101ed013e0cb803b87c2085c90580b7009e1c5c1ef83d3081e00ec001806d049e36c4198868880db1fcc207801d01ca4bbc50e806d153a1d545488ecc807702dc1ef87f3009e1c5c207920b003a03941e981ab012e15bc7c0819f1daa3f3c7d68dcb006e00ea0d5c0b707be1fcc0278717081e02e445540b7809e1c5c10b80e507be0f4c0e4939f035a06ac25080b9031e1c4405b84630b7a1d520d5c217009e1c5c1b18349009e085c0d5862b0006419c26181ad24161c5c1b1801d06260f7c1e980c7046243c41a3847727e636841768a9d004209a44a341c9809e1c5c11481c9009e1c5c10b836306260f7c4a2862f137d07260d5804f0e2e085c1b183df017205949cf80b70e2216f45dd82068357085c1e983df009e1c5c1b181c9043606ac1588229045e1e0423f8bbb017202dc2de422f803a039436c89bf153908a690586648437126c00184988393085c02787170391085e02783df07a6482c1468005004a0264203824d00421a02103c8d11f7108169758a611389080e130818c83cf000c187413f9cb636cc09f41e387e20c3a0f0c0871f1d077e37f87150a0a077a0edc8330b79073627782610795050e0a18580838f195425a41b384560aaa0d3c2d5057d00fe01f8039008a35da0c9c5c3058a2c9a0c6c0e709de079c86886fb001619d20c5c0ab0282066a055c18715b6062c0c380aa83172bcc0c3c1870dc2066c41280030626062c0c9818c833f3f4c3098fce8327007411e82e905ca0c0c1528026831b0c4c1258f951f22184c4168b58831720943708351272e14aa0c3c825030a061c18982df2169061e3708313030a000c47b8bc10b6d061600185fa82d708e40564141803a0aea016ca2d005a23d45148a1512920ce440f81db220610445158a23078a29840b5814113fd05ae1e285930c1e342c393862f08d21a9425a4141805a23d45148a15145a25248d187350f7e0ce488181410ef647042208a24805b05ac516801d14561a644a4878914520d344ba8721078a285419c802d2206468c063873513e2071c4ff8d0b144a1c9c09b85e9115a10a47369279036505ae4a48a2d1452207c50a402d839a0ce49f487390f06) (ReplayFast.packedGroup 6 0x176c23c885082831a9407dc9ab13362004881847924661cbc0b280fa82570f7c080412994fe48a419c86490711040600a800d0b6e01b41f082450201047e26d823081bf123412440b1823e3962034c0030c5a00b2032c62d0419005603280e5002a057c8b083e100760a241f4820c802b01a403280e500620f7c2d1800d09fe0f8401d83d322c600540588593080a16ec3528332816303943f58d4d159202c405180e7005a373400180b68163385c6bc8e1d1c2a388409284e5195a425c5a5406980ca0394034408f832e02c2032c06515d21604001806d03b22412032c0650282168c04784ff20ce009a032c01d00ca24cc339833307be168c047801d11fe003417680df0ec624b40ea839d0e721e0c9af892a80cb007447f86a509fe0f7c1a882ed10a6475403240ab800602ac2c0412787c609d208ec50125c5040e16682c71cb504063f989c4807f14d438f4033807e341c6d280331bf903b600e85270a820cdc065d42d0fd502c6065802c813f000c016408f95e20074482407f87da3e42028ce5b1cf20b3415b8eda801b003410c808f07be3e6c02882171ef1014610d807f011e0f7c0068051016214cc1b18e4b043e026c527408f824e01fc006821b048a061410f80ec80ff086c6e180b11cc6023c7bc84491f4e015c0a68ecd109601fc2988f9a811f398c0588051001a0864766808f07f23ec404f8fbf0b96317494b8fbd1c3207fc0e6409f9d9a0b641ef83d301d9023e7318ecd011e14a40068219046a3cbc1ec811c811f10cc09380ec80a301440068219011e3e6c83f84330869023e028807f87be0f4c03f40519f720034058821b00a2091411f81850a5e3efc33380ed07a63e6c21e810080a30f7c0588257056249ec10f400d8162086c010805107b20f7c7cd8103011e3ee421e8fbf030a49ec0068ecd14160ac408e8f2e811f040c0588e4b00a2040c0478ecd043602c41ef809f1f7e03dc04d8f7914160b3c1c0408f811e014409487e0811f3ef4081805107be3e6c058821b1b8644c465b84591f62392c54c808f1c3104a610d80b100a20f7c081809f021e04a42eb812b24ee199c527412b8562040c02883df0162392c5274129800a014429d85350b463ef410d80b107be040c6e18f9b00720e3c2a28e4b108e13b204fc5cb09f206141df800d013d040e02883df1f3600840588e6320fe110c7df85cb09f2040a08ecfa70ac63e6a028c12700a201fe21980ec80a33eec01080b1083e086c6e1811d1d9a2eec01b84e900a23de403f8f9b07a63e9c0948fbf088a140430e876f0896113416f877f0d6e36b4186936114c504a616786130a150146766821b177604a402680511c3203dc7cd87db041d04a6058926d05621124076c21b1b863eec7668a6f0de61aac9378fa68043008473180ed02023eec058821b1d9a2eec0948f7902563efc280861d0896113416f830d0f5504ae27480b10436370c0f886f50d5a08b42248fa68253008473180ed02020144058810f030a3efc09a8f8b00062a5c31f914b1f79040610d82430452061410f40ed81da008473183df1ef23e6c10d8ecd141609346818fbe81db086c6e180211cc60f7c7cd8039016214cc7df8ecd10321d2437e8f8b0ee63d42010c21b1b8604040a68f7902523b341ef8f9b0a521d2c87980ed1d9a008494d400d8a3207942e583bf21de13e4006892312ed04a610d8dc31f763b340938fa7025204ac9cd8a6e825704741258a848253086c1f24127889202c2080c0b10436370c01a81270db63b3408e812b150a04a40808f6912ba43cc50582f90d9d04ae10d811d0256140427c8433048504ae09386db0436370c01a8237025204047b492e314162572093c7450df2086c6e18ecd024e3efc0958501046e29bc119412b90323e6a093cecd0e8a1be410d8dc3006a20e45dd83df07563e6a081d2790bee31742cd842c81db05b485540b19f6e086c6e180ed1f7e1704766803709e6049c7318a85020610ec05886f30df61be43b586dd0f1a10940958f4308b205c42428639093e3ee2058c1271cc63b340768fbf043620e40588bba824f086c6e18ecd01da049c7dd8207043e29ba103c1271f7603b47df8fb70436370c37d8747040e0e9c7cd4207824e086c9078f8b23de0f4c340412784363b340768fbf1f6e0f7c7cd8437024e199c10390f30e95081e10d8fb701da3efc1ef8127040e3e6c21b86671d9a4a6c12783910041081e7cd8437045e3b32093cfb701da3efc1ef8f9b086e086c103812704321f3c505422f9ef2282c68142079f7e0f7c7cd8437043643cc1ef81279f363b3410f874a81630f7c05840ed81da3de47db821b1416049c731820707be085c7cd42078436370c766803714163de47dd807f1f3614041e98fa7199a3da415a84af0a16096437741278436370c766803701da282c7bc811d029a049c1ef8fbb04b61bec35c8c2b040d03b60768fb70436370c0c28e63006a10e47cd850107be419c9718fbb1f1620bc7b48ecd09d21bb466e40ed843608bc12881851cc62eec1ef80ec84a308bc10d8a0a845f08bc1288e6284b30c9c2814251a2c209367cd8435030a3de4158832c845f14a4117424b8a0208de08e8ecd10960b047bc92e31ed108be7db84351f3608bc119c3df1f7508be21a8f9b1d9a13a49b4929703fd08a603f8f9a84371e2410d418585c2))) (q (q (ReplayFast.packedGroup 6 0x1c846be407b8d1e2f44541801d0d4a24ac5e68ba303a217c404d87390f0606a4420801b005201cc8b48db908f212040af921500f616da018c053006102de09080cc813b4ffc6e4409b872e2a0a049c4f9085a03ea03dc0930a8201ec0564093908614f429d80930b7215541f98007013a10a42394093803a1fac35281d30ec602dc076408d803a0c4c29385db03a6003406587628103021c4e3407d847201ee13480118472133c008807d1399004611c852700f6004203ec2390a7a133c1ef854100060d1c1a4939700fa061416d849309b101f62a08349068e0f6429d800300fa08e426783d9001a000c002803f0b7a42ec53083ef09321c4a03ec29b05ce4a54685400180f605f422f85410b4613e40368313252a02544e3807d1d8e39747b38f171f4636f45b08f29133a1fe45bd8a8b0d2218ec37985470002077a03ec5a11daa13b42a58eba80f7001403680d10d4a000c00e800500da176c23c807b030a003485181470b9a020c1238b5906260714a168353168e10445a1407b8b3601b600a809b00a701b4040807d0f1200741f2808d00a6001407a8c9d0caa193c2b8851b0c42059c35f813711364cf41e690e7094a06b403d408181021e2400e80bb012613fca0f917700fa0914452920f22c6482c0ab811705d2004c6b882130cf203f409f40bb8176007403e87890102091404980d5283e45dc45280d90422039206cc6a70629035603e80530102130c05d801d0126229406c80d481cb360c1eb40d98f120f94122824f003a0f3485a894d042617ac13890e70942037c13c839b01de2a745a440d580a6007405d807d0f120f940408245049e421c6c18a9d0892119a05dc093078a01f43c4801d143a07ec1f24093820a014e00e81c700a6020403e938c80a70074391807d00a60f5c040807d0735020606c80d500fa020418d878906c6024c6d080651f6a482c8a88a82812700740c081070f1202041b180bb03de024c06a831b05b61c945b2821281b3024c06a80810636031c307868a81ab1e2404080f88177000c049c181060d02060408ae90ac9020604080050cb6000c27e807d0f12007407281070afe0f3c391836b019202ec1e9803b23fa35c415880930e4e1b6412985bc8177020400e84fd0afe195403e878906b20f92040c01d193901f604084f70f12007405d836307be01f205dc3df0102065405d808105c20b742ed82b1000a149c00e80c70caa000c32d864f0bba17cc899816f0ba20864310860301aa019490589ce81ab278c0e080d50c2902ee0408149017603642ba414981021e241b180bb8692020605d8080826716f40bf897480bb162c02e4081860e052427b8789003a039412781050326062c33d851521b21b3410c808104ce06b42bd928d0172473c064813301fa113c552900f203a37543868eee8327041427b801d283d062e082801d03161a9c34e40f5817203d20c5c105003a0eba0a4c0bb003a160427b8789003a05241a080b9035a15ec946852d0aa211d423f81e0829300740468f0311f103ee1fe90ee819f033c07b40d58e4e3b94043400f80760f92004c185000a063c0c18189009a29c400780fb029202bc1c981bf0bf20d8c06a89e707ba0022007c18b009a29c420e8185031e013401d80c1054a0264226800e831702e401d809b04d1061e52b800c82fb020c22f8462808b00e40228d9c82db088c57a416b834e41ca0b2c24f030d05662a082b2829f097416441418072089207dc1af01f5017e260805e8237011408d413d8a8205aa00bc025002d04d6291912082170a4c0c94109800a056207dc1bb03ed017e26683c6805f042402f8695005e03ec93980490036086425d80bd004e04d46d8810b061e196c09e8483170d042602f802f01f6001493980490036086425d853f021202f401341098a821d3c24781f909bd017e07d9273003608640f3818b0a7d00be09b83e31016006c02480fb047a017c1ed8005005e04249368003061e1d3c22b40fba4e6026a07cc363068d03ae3a98af2819b1dfc3be86e30dce053c0d0817c805305944d889ab133603340169233005103364d58165136205040b681d701d603344cd89ab01f626b446489a501ae03e20b6c0eb0542266c4d580fb135a29fc0cb84ab1192162c0b689a4832f05944d88141135503ae0b289b101f626b42af896b0ab609b4066c99b01f626b40b289b10d260284075855f12d602e44748a7f019a065c8d3816c832f02840758165136203ec4d6855f12d602e406688e91356190c8dc816c819b23a44d58165136203ec4d689a5019a47cc32188de81d7266c4d58165136203ec4d680eb134a050446440eb81420a844cd89ab02ca26c407d89ad223e25ec07588e9017225ac1bd819d0d2e2654399878f16523b944d4416da23e25ea0b2c9af000600b44d5816d12d6266c07d89ad23021ce43c18164816300b409b80b082db041413441658cee269a0afc015013503ee0af89ab1336269c07d89b1090e29f41be818b005903ee4d389ab01f6266c00e8003005a44ec89c896b06ea00c4445898482bf266c4d586a301f6007447491670e721e0c9d789a50b261d6c4d5899b220626c40a0c487134d03ee4cd89ab0d4615044ad801d11d226bc2f887390f0603ec9d789a481f7266c2a0801d11d226ac4d7819b0a4e200429a853b02d605048c4910301f6) (ReplayFast.packedGroup 6 0xd241588080815f01b476a8fa301763f2a03dc25500f615a2048cb652315023e17685d501210186029806d001a1e24030406b801a00740358a9d151a014c1a480c70e4101ae31c842300a501a63c483e480c34e7c0d684cf0bfe16f2029c0bd00c2014c00180690052009c2678cbc80d3033405e8053011e00143c4806902ae02d405784df075201ac343871104620f24300406983ae1e24098812f062d014e06280cd019e014c9e8808f1fbe031c00280bd00c21e240358029010e36ec0a683411cb64f9c0344053818a03340638053019e04248f080cb14920322067c825017903163c480c51b7602f4014814d1cb601843c493cd01ed033629580bc819701ac05e40c580c2003400e813300c210c426a80bd018a235c28b40c580c210c43c486830c6a18dc067402b801a007401540bd8f12023c12283df00a62fc404782190e09023e0478053099d023e3c480f700c2032c04783d9001a16f450e80bd00020f7c04c80c5009a0382065c1d700c21e2400691950b7902f603087ec811f1e2407b801d07361e240068a9d001f0f14007406180a609a2027c1150191006602784a10e2e006401d83d322c20184065404f809e00b42809295002e02f401d8001009645840a58175011e0484014408f811e396c066847f249e021a066cea71bea06cc726404fa2c2013a065c501252a313c30240bd802a327205dc06d01763f4c40c87450f1a0ac427a847904463e4c1e18f4302ee0d842df8fc5092a03fc22c842e81770ac43a5821909ea4a6c03682dd0002034c03f88150176097c33683608177006c6dd40b180020b9a055c02f1511029e1f080a7036636ea053c03f07c2376c07380a70d8e0f4c80940a7807e0284570409b801202f204bc7c30c3102160428d8681231e24007406b875a0032034c9e7279901767698eb11daa3b1c2d2875e80b71994267816c807f00540298096805f00542db40278b02005600a803f0062017400e806d00b6009c29d83e5014e00bc10c80ab0221009e018803f000632ec95d806d000a189c00380270a82049c287860f0de1009e0068031004e016c00a803f00ba007403683e5108200bc0558a3680b700c401f8003060100fe00a801d001a017401f85af07ca00bc33e809b0062163c061805b257601ac436806880d71fd4334915080b70074006805d007e16bc1f2802f0cfa026c002869f1782218a01fc00d007e46bc352801d004e1fac2a0803100da0c0425080df144d00fe013800d003a01b400d803f0fe64baa01fc031007e0034013801d0186017403688eb0aa600a42de87eb040a0cec5f5403f801a00c4013801d000a01b42b986a50ada16ec1ef803f024e04d40b08543259a0cdc02d82ee804f00c402e801d0b262984205813d0b7606dc0d883510d4a06ac1f280a7005e0d740588219032210c40138f8527be3b1202ec031001a01b402e806b07b60f4c05d84a108f24aec5e084510892007442085bd0fea059415280908177017495d806b07a62f04224801d001a0e54420406b87b601aa048c9dd034501ae035806d02f501ae03683d307b2447c43e405d87a601b402e83db015101761e9856d0d4a15cc002806d00d6113c96d855d0892182c2288595000617549ea858d216a024409b85cd00b902c69f392fe814f006c1f2409794ae0f4c04b405180a209f472c82d3057a3b62049c2211cb502360008362810b38141158e3c80e7138c834840080cb046c0f9401180da004202fc00b014d01060208e4280030f8c1ec800d0002017c03283130052150427c852b104a0da411886870b2e4e4c9cf858c80cb017c0008541001a0f6427c85db0a4e0a840328bab174e4edc44b86190462047c3e186870b9617343c184ad00e64d0c17f861b274602c2039c479174e122c1dd81f480cb017c15080010a8200341ec84f90bb6149c19f942d0e722f7c44088bf17b61e0c118811f01ae450c2c385cb0b9a1ebc032921f223603aa032c265268615d4058405f8002150400685db0a4e017c91486190f8a1cec29c918922ce24b202fc0010a8204a40064001833600341ec84f90bb6149c000801d271e08c402f8880800300041f18db90bb6149c01482a100ca01cc1db942d15150196498942d1241017e150942d276d00061ef852700be061403683e307b2133c00081590119017e0c2806d001a0f8c1ec84f91b1e43bc9c7809308ca1454032834905ba017c52b939f2375017e02f82310e2616ca03dd0c303e501760fe8016802309bc0084017802e00860188268802f017403d8a1300f60174420859317462f34351892b03a2005c09580210a822bac04d83510d4a2f4c34b87390f0645a423c80df0902422c8cd842b06ca226200bc021002e2d4403d892b06260cf40148ba317a22dc40e5834a802f01ec01080bb179e150400b815f0b6d005e05d8bcf0256008402e807b10822e8c5e6854105622bac457802917a21cf41e28b7121760f94364860f002e021406d40bb80f601742d18a1280f7014c2678aea80bb2e8c57583f700062f4c1bd8bae8043008402e807b013700744208593214604f42dd405d97a22a0c5e7869900ba284c6be809b00364e7c0d680290e220cec01684c7174603c40638b5080bb2f3c4d1805d150501ee541807b179e268c05d805d979a2f4401480dd039e1f4c02e892a817701ec33e809b9426)) (q (ReplayFast.packedGroup 6 0x1e8c111866521323ecc04c800901aa3df42e2823b0639003e76a802d001e372c02480351fa606147c0804305620ad40ee8f6e8087003c6e5926b00363e8c10c828f1da900d60078dcb01463b542ed800f1b9600b400d82190092149c01a819f1f0229c40da83e1051e3e8a01ac00f1b96006c10c83db1f5a3b5401a8fc507c23e8c88c84370fc900d60078dcb005a006c10c83db1f5a3b54024926d05623034052400f80c600d4007806f1cc2010c7d683d315c20152021c0431f02003c0cf8ed5037a01bc730805700be3e8c03c828e80c701bc0078043048a3984545405fa2c200b2021c03515c200b40c28fd3006a387c76a8037001e01bc7308fcf21821bec361867f00be16c201ac00f00de398401d802f899e0152007c3df1f4600e40008fd309e20ed43a486fd0a4e00bc76a82271f02003c70f82731f25003e76a802d009a003c538824f036a3422016c07d1f9e3b5401a80011fa63e8c735911515c200140218dcb006a00b403e8fcf00023f4c7d18e6b06263b54435821d1e6a03cc88a824f043201dc0858f6f10ee1f641c2806324621b7c05740978fba34aa03ece6b1daa01f401a8fa31daa010c569828e806b010c76a83df1cc206f47e78e6b1b9600d404b84af0de61bec37a800d0d561ae43568d330371025e76a802d1cd60b6405f811d1fa500b673580431b963e040a68ed5059a027c7e7825b005a3eb41e98043012e372a04fc0431b9639ac0a680011fa6494c02b83d91f59010e1f18e6b07c23e8c021809f1daa3f3c00d82191cd61d2437e807d095d02961f08fa281470f8c7e7409f9f4639ac02190b31fa600047e789390769025e37d874725e23e8a03ec2d31f2500be7e780011fa63e8c76a828f05aa3e4a002c00500fa00ba048ced51d8a18fc76b40098012036a043c219106102167b983e11b7100ae31e82d9088200aa029c2450fe602aa008c053174e00344588011018901ce06480110b79019e004937a802b005406c404b843a0d12016c22b0ddd00ae27790bd025a4612012c031004e00940018031010e00ac016809f002e122489d8e1b0146014a016c0030062021c01280c300da0e24707402b802a035a012c031002a032400640199b424482002c02f07be1b840008015000a00440068a3701950046017854100fa02b2002c0050022001e004809126f500161f183df0152019c0028843009500161ef80670dc2150405683e3015214ec29a8001001a001c002867b0d4a00944c580630032467401540058a8214d429d83e307be02a400383d9000a01ca003c02d000d0016087815d000901ce09c815480cf15041f183df015214d403381ef2196084a033c3df00e6150405683e301520f6429a800d0cf619f4012801300ce4fcc22b40258426085401280dd03b5009647984b7004a038a039c54107c60f7c0548535009a01cc33d867d016a084c10a924701c501ce2a083e307be02a486580b52315012e02685190a8206240c18139024618cc35980e2805b16442ca868506062fb460f8212803304e4381400b80760f7c0058e1d22c200fc01d83df07a61404025800b005a37bc00c8073128236046bb81251a9101ce6fc85a50c722b84035c22b2182474c039402d90aa37bc7028df71c6e38f46c38e33010a0b4c69e8a6e80171404025803b007e4584016800b128236ec0358d968017025c01683d3007e458407380eb0456029c274825d21a21b1c00580a51d31025e01683df007600fc8b08f911d5a48ec035c17301c900b6280804b07be00ec01f91610762176c00b80b71f2248ec070802d0a1a05cc0bc8d85031a111c07382270ee2025c03540b7803218e41ef803f0b4a03b407381b300c23b142da826300a602dc314837500d103b62d284e3003218e4280804b007600fc8b089411b7603842b3802d0f4a05cc37e8d8924ce053c15892271b1903ae94b803f22c23b1457087ff01cb00b4070c3d322c2147c5d880c9217616f2020c1c90236010206fc003010d026e6b7874c80ab01547d1400f801e026a06ec00f0401036e00785b281b3003c0a140d7801e078a002c00502250356007816281a7003c08c40d1801e0bd2067c00f0481033600782a48197003c42040c9801e1fa2063c00502d1031600786488187003c50d40c1801e1c2a05ec00f14ad02ee00789c48173003c42640b7800a169a05ac00f2541024600787b6811f003c914408d801e0302043c00f01850206007893c80d7003c4984069801e244a030c00f125d014e0078920809f003c482402b801e24ca00ec187001f1e2407b800f03ae02e4030400f80a601b4189800d0f1200741a0802b06c602342ed804f001e0d340168bd9252e005c034812117b60f1434c8729276e2dcca16833d0b4a04dc735400f803a0034335878900a600ac046800f0681013e0298789005602341b1834101420c4c006801d252e01a41e289750cd622046be81c30cee122405b402b80d60d04040808f00a601b4134805300020d241ef82b1068e01b426789c700560a5c043402b8f1206b49cf805306920d04036835705ce0134218802b018e199406b804e8103014c1a3930b05f202043c481ad06ad020602983472616082c1a4806b0102024404380b48103014c1a482b100d601b43c48081086228ec26783df138d0206035824f010e02d41ef8080816b1e2451d408180a6) (q (ReplayFast.packedGroup 6 0x6010800700da003c013801b00220034005800307be00040098095000a443c22187450e8600243c687a30bdd001e0038021004e109a00ac2b100b1000e0018ed28027000c7634011800638fa004c0031d89001e0018ec2800b3b5c001c01b000a000c01740058036001400180b100490016008801b0106000e00183df0202000c00483df000d000e004802700060044009806d002a0614000800504320bb451d910105a60e8a002c031002a000400240158006007c00840138046000c013801b0075000e01a800307b2427c00e400580120052001c005002200a40028003002e006400980328033001400880190053000400fc01b08c5006600d8027000600140088017001201042318039253e007c2694003800a004400b806d00120064009823f000200a40868067000500a6004823f0002118c00840138022204417c8285244e00a408681dd0026026a00cc01b004e0864002801110be00ac1698e5c800b00b4004801705b601b416e86cb0562009c03286fb0e8e010401a801907b2003401b8b611b7a3e5c0028f28806b005c016834705f200ca016c01700da0b7416d833d04320ac45858027006900ae013828a802f009c00b801b0076008e000802a802f006c0168023002d00b60048245000200b201dc0090022040c72c82d30aad008e004803100461fcc27c8042806f443c00740358e96003c7d286bb0c0d00ce1768031809e294a016c01b05d100ae00d8016800b012c00240258012001a00dc009004a006c003800d00a61fcc0168ed3006a00ec015402d804a00b2017c2e300a20042014c6451052024a00bc11705d20046034852b07d600f2005c027005a016a004c00d004a0024137802700e50026006800b07b60f841f18011041207ac0278027001200bc01b809500ba3524043401180920f8c037802900aa0fec00580a100220a840268339019e054404284e70e6a1ce43b286e30f061d040a980170ec2069421f84ad01d21062013c24f0062009c267401b87c6006a018c02515c2093c06f402b802a0094007800d000a16947698fa100fe4f7a00ac0070489002e0188014800f01b4007800d001600ac0038d9d1d8e3b4c02285a502823ac4019803f043244040b5821922023b5c0c28082807f3b4c036800f1d8e443c3a086ad0b4a102401f84b30bca061476b4033800e0034036800f00163b1c76985a5008a443c3a086ad0066102443084b30a12141c02385db0121011e3488c8500da003c18986170f7602cc31d8ec4806700ac003800d00da003c0058ec71b3a3b4c2d281411d620114887873f0e2a08641e8910105d604ec28884491d9d001e005806d001e001c0208033008e015c12f819880af01b4007800d0b4a1dd418981f30df61bd43a386ad221e36f466b862300d612cc68b86910a12141c7c2863b0c7e0512023c033000e00ac005804700ae4f7c10c82ed045644045104057800e39741698f84808f01b4007800d0066002c003804104be07a47c2803f856201b400785a5081218e42fd84628067002c003804100da003c7d08e69221e1d2437e80471f2100ae1f2800b801a002c00683d300da003c01d80331b9235e46ce89411b7e373400b803502b600ac6c58dc108760fe46e2403380da00ec00683d30066001c6fc8ed301ce00fa019c56f0076003402b8df91c3a38540928e211be200cc3f1807080af003407380571da600fe019803e80af0034073856f001e09840d98fab1fa22a0473480570ef201d437d86c31a8a048400b402b9b16371c6ce802b1af100160028a8880b700145784059800a034a02ac0050179013e00280ba809b00145dc4049800a023a021c0051b1d00fe0028060807b00145ab403980da1dd41768fd70de61bfc42f823f110a36f404b8f28806f2f5c7644033807e00b62d2800e8007000c23182b1026d000e016826f15c2000c57a402d88c620b40038090803b001400e401b804a00b400d93cd031e00da00dc24f005a00341ec802507be00040198007105a006a019c00f1b3a3b5c7638ec9012200e488780570faa1cfc3a184b90a921aac3d183c11d96159c20980b90cca3b4421e8080805b0094007800d07be00d40198d9d1d8e37e488787490d8a1e5475d401b849e148400784ef049e00b400d821903da1bd435683db001a16847cb8d2907c63e8201bc04d04d24f34068808d019a030400184cf00b6026416f844d018e0a440444007806e0f84003820907b601b4007803d04c2239c70a80591c0d00f601b81eb07c2001c26e83db00da003c9ef8e131f423e5c01e8d49001900de0368009006b2b84021803505aa38440218ae1006a0b546dd800d15c2039c01b404395c2003c2778043009237340278fa5001a1e643a485a10d8a0ac46a28171026d013e6e683df1fa206cc0064049830a001400087f3048a2a24007800d04060272021c005001e38840008185024a38741228a890b4a003201ac02d001a0f7c00780350b4a3874210803784de013a01ac00504de2bc2016c00f005a00d47cf863d1b7a00dc275807b1e9d00d6007802d1b7a00d470990bd0df61b0c00687951e9d00d601b800f09d6063c05c93cd1f32093c2a481f30dee1e8c0458f84805b00b401a818f279a093c2d0403595c21682016c017005a10f41b785a0805b011400784eb0bb6013400b843d072a112c41e81f30dee) (ReplayFast.packedGroup 0 0x8400080270029)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30017 : (runProg 6 (evenMask 217) (s30017,get4 s30017 0) p30017).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h76 h82 h85 h88 h94 h96 h100 h102 h104 h106 h108 h112 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u107 := (R (R (R u108 (R (R Z2291 u76 76) u106 106) 108) u112 112) u124 124)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u43 := (R u107 Z2189 107)
  have u111 := (R u127 (R u107 (R u79 Z2446 79) 107) 127)
  have good : Claims4 f s30017 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4086 u38 38) u76 76) u102 102),Z7677,(R u1 Z3 1)⟩,⟨Z948,(R Z5120 u106 106),Z948,Z948⟩,⟨Z2019,Z5939,Z2019,Z2019⟩,⟨(R (R Z3017 u106 106) u124 124),(R Z6913 u82 82),(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨Z179,Z4468,Z179,Z179⟩,⟨(R (R Z1179 u85 85) u88 88),(R (R Z5277 u38 38) u102 102),(R (R Z1179 u85 85) u88 88),(R (R Z1179 u85 85) u88 88)⟩,⟨Z2354,Z6163,Z2354,Z2354⟩,⟨(R u127 Z3253 127),Z7114,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4785,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1376,(R (R Z5399 u106 106) u112 112),Z1376,Z1376⟩,⟨(R u113 Z2575 113),Z6411,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3510,(R Z7261 u82 82),Z3510,Z3510⟩⟩,⟨⟨Z695,(R Z4966 u76 76),Z695,Z695⟩,⟨Z1518,(R Z5655 u96 96),Z1518,Z1518⟩,⟨(R Z2803 u102 102),Z6722,(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3761,(R (R Z7510 u24 24) u88 88),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4156 u38 38) u102 102),(R Z7722 u94 94),(R u65 Z26 65)⟩,⟨Z978,(R Z5147 u96 96),Z978,Z978⟩,⟨(R Z2104 u43 43),Z5999,(R Z2104 u43 43),(R Z2104 u43 43)⟩,⟨(R u63 Z3127 63),(R (R Z6958 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z247,(R (R Z4540 u96 96) u112 112),Z247,Z247⟩,⟨Z1271,Z5313,Z1271,Z1271⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),(R Z6219 u82 82),(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3273 63),(R Z7157 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z472,(R (R (R Z4850 u38 38) u96 96) u102 102),Z472,Z472⟩,⟨Z1401,(R (R (R Z5455 u38 38) u96 96) u102 102),Z1401,Z1401⟩,⟨(R u113 Z2635 113),(R Z6522 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3579,(R Z7299 u85 85),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5010 u76 76) u96 96) u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5717 u38 38) u96 96) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2855,(R Z6752 u82 82),Z2855,Z2855⟩,⟨Z3811,(R (R Z7528 u24 24) u88 88),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4258,Z7767,(R u1 Z43 1)⟩,⟨(R Z1020 u82 82),Z5196,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2155,Z6054,Z2155,Z2155⟩,⟨Z3196,(R Z7040 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R Z296 u102 102),(R (R (R Z4616 u38 38) u102 102) u124 124),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1296,(R Z5345 u106 106),Z1296,Z1296⟩,⟨(R u113 Z2525 113),(R Z6326 u85 85),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3375,(R (R (R Z7202 u24 24) u82 82) u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z518 15),(R Z4905 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1442 u96 96) u124 124),(R (R (R Z5533 u38 38) u96 96) u102 102),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u100 Z2692 100),Z6579,(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3633,(R Z7349 u94 94),Z3633,Z3633⟩⟩,⟨⟨Z758,Z5057,Z758,Z758⟩,⟨(R Z1788 u36 36),(R (R Z5791 u38 38) u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2920 49),(R (R Z6798 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3861,(R (R Z7553 u24 24) u88 88),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4374,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1095,(R Z5236 u96 96),Z1095,Z1095⟩,⟨Z2327,Z6107,Z2327,Z2327⟩,⟨(R Z3226 u94 94),(R (R Z7087 u24 24) u88 88),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4722 u124 124),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1330,(R Z5368 u96 96),Z1330,Z1330⟩,⟨Z2541,(R (R Z6371 u24 24) u88 88),Z2541,Z2541⟩,⟨Z3432,(R (R Z7220 u82 82) u104 104),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z646 79),(R Z4936 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1502,(R Z5569 u106 106),Z1502,Z1502⟩,⟨(R Z2774 u38 38),Z6662,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3690,(R (R Z7473 u85 85) u104 104),Z3690,Z3690⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5085,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R Z5815 u38 38) u102 102),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2976,Z6844,Z2976,Z2976⟩,⟨Z3998,(R Z7617 u104 104),Z3998,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4110 u76 76),(R Z7691 u94 94),(R u1 Z7 1)⟩,⟨Z952,Z5130,Z952,Z952⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z5962 u82 82),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u127 Z3057 127),(R (R (R Z6932 u24 24) u85 85) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z188 u76 76),Z4482,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1239,(R (R Z5282 u38 38) u102 102),Z1239,Z1239⟩,⟨Z2361,(R (R (R Z6179 u24 24) u82 82) u88 88),Z2361,Z2361⟩,⟨(R u127 Z3259 127),(R (R Z7121 u94 94) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4792 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1388,Z5409,Z1388,Z1388⟩,⟨(R u49 Z2596 49),Z6438,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3524,(R (R Z7272 u82 82) u104 104),Z3524,Z3524⟩⟩,⟨⟨Z708,(R Z4976 u76 76),Z708,Z708⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5660 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 Z2814 63),(R Z6731 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3765,(R (R (R Z7514 u24 24) u88 88) u94 94),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4182 u124 124),(R Z7741 u104 104),(R u65 Z30 65)⟩,⟨Z985,(R (R (R Z5161 u38 38) u102 102) u112 112),Z985,Z985⟩,⟨(R u107 Z2121 107),Z6019,(R u107 Z2121 107),(R u107 Z2121 107)⟩,⟨(R u127 Z3152 127),Z6976,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z271 u38 38),(R (R Z4548 u96 96) u124 124),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1283,Z5326,Z1283,Z1283⟩,⟨(R Z2475 u44 44),(R Z6227 u82 82),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3317,Z7168,Z3317,Z3317⟩⟩,⟨⟨Z483,(R (R Z4868 u38 38) u102 102),Z483,Z483⟩,⟨Z1405,(R (R (R Z5479 u38 38) u102 102) u124 124),Z1405,Z1405⟩,⟨Z2665,(R Z6542 u104 104),Z2665,Z2665⟩,⟨Z3594,(R (R Z7310 u24 24) u88 88),Z3594,Z3594⟩⟩,⟨⟨(R u15 Z739 15),(R (R (R Z5024 u38 38) u76 76) u102 102),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5722 u38 38) u96 96) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2881 u24 24),(R Z6760 u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3829,(R (R Z7535 u24 24) u88 88),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4272 u96 96),(R Z7799 u104 104),(R u65 Z63 65)⟩,⟨Z1038,(R Z5204 u112 112),Z1038,Z1038⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6067,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3200,(R (R Z7046 u82 82) u104 104),Z3200,Z3200⟩⟩,⟨⟨Z300,(R Z4636 u112 112),Z300,Z300⟩,⟨Z1300,(R Z5352 u96 96),Z1300,Z1300⟩,⟨(R u113 Z2529 113),(R Z6342 u85 85),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3393,(R (R (R Z7206 u24 24) u82 82) u88 88),Z3393,Z3393⟩⟩,⟨⟨(R u107 (R u79 Z556 79) 107),(R (R (R Z4912 u38 38) u76 76) u102 102),(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨(R (R (R Z1446 u76 76) u96 96) u124 124),(R Z5539 u96 96),(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R (R Z1446 u76 76) u96 96) u124 124)⟩,⟨(R u49 Z2706 49),Z6594,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3641,(R (R (R Z7398 u24 24) u85 85) u88 88),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5064 u38 38) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u100 Z1798 100),(R (R Z5795 u38 38) u102 102),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2943 113),(R (R Z6803 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3868,(R (R Z7561 u24 24) u88 88),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4410,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R (R (R Z1124 u82 82) u85 85) u88 88) u94 94),(R Z5247 u96 96),(R (R (R (R Z1124 u82 82) u85 85) u88 88) u94 94),(R (R (R (R Z1124 u82 82) u85 85) u88 88) u94 94)⟩,⟨Z2338,Z6118,Z2338,Z2338⟩,⟨(R u63 Z3233 63),(R (R Z7092 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z374 u24 24),(R (R (R Z4742 u38 38) u76 76) u102 102),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R Z5382 u38 38) u102 102),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u49 Z2545 49),(R (R Z6379 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3454,(R (R Z7231 u82 82) u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4941 u76 76) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1506,(R (R Z5589 u38 38) u102 102),Z1506,Z1506⟩,⟨(R Z2778 u38 38),Z6670,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3696,(R (R (R Z7494 u24 24) u88 88) u104 104),Z3696,Z3696⟩⟩,⟨⟨Z875,(R Z5091 u96 96),Z875,Z875⟩,⟨(R Z1893 u38 38),(R Z5820 u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2981,Z6873,Z2981,Z2981⟩,⟨(R (R Z4016 u38 38) u102 102),(R Z7633 u94 94),(R (R Z4016 u38 38) u102 102),(R (R Z4016 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4122,(R Z7701 u94 94),(R u1 Z18 1)⟩,⟨Z965,(R Z5136 u124 124),Z965,Z965⟩,⟨Z2039,(R (R Z5975 u24 24) u88 88),Z2039,Z2039⟩,⟨Z3080,(R (R (R Z6948 u24 24) u88 88) u94 94),Z3080,Z3080⟩⟩,⟨⟨(R u1 Z213 1),(R Z4506 u124 124),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1257,(R (R Z5294 u106 106) u112 112),Z1257,Z1257⟩,⟨(R Z2370 u38 38),(R Z6194 u82 82),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3265 63),(R Z7130 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4815 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1393,(R Z5414 u112 112),Z1393,Z1393⟩,⟨Z2619,Z6454,Z2619,Z2619⟩,⟨Z3538,(R Z7282 u82 82),Z3538,Z3538⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z4989 u76 76) u124 124),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5673 u38 38) u102 102) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 Z2837 127),Z6738,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3787,(R (R (R Z7519 u24 24) u88 88) u94 94),Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z35,Z4208,(R Z7750 u104 104),Z35⟩,⟨(R Z995 u24 24),(R Z5168 u112 112),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2141,Z6030,Z2141,Z2141⟩,⟨(R u127 Z3163 127),(R Z6988 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z276,(R (R (R Z4596 u38 38) u102 102) u106 106),Z276,Z276⟩,⟨Z1288,(R (R Z5331 u38 38) u102 102),Z1288,Z1288⟩,⟨(R Z2479 u44 44),(R (R (R Z6295 u24 24) u85 85) u88 88),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3325,(R (R (R Z7174 u24 24) u82 82) u88 88),Z3325,Z3325⟩⟩,⟨⟨Z502,(R (R (R Z4874 u38 38) u102 102) u124 124),Z502,Z502⟩,⟨Z1409,(R Z5510 u96 96),Z1409,Z1409⟩,⟨(R Z2672 u36 36),Z6555,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3614,(R (R Z7316 u24 24) u88 88),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5028 u38 38) u76 76) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1712,(R (R Z5733 u96 96) u106 106),Z1712,Z1712⟩,⟨Z2896,Z6767,Z2896,Z2896⟩,⟨Z3842,(R (R (R Z7539 u24 24) u88 88) u104 104),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4298 u112 112),Z7814,(R u65 Z70 65)⟩,⟨Z1081,(R (R Z5213 u38 38) u102 102),Z1081,Z1081⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6079,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3209,(R Z7051 u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4660 u106 106) u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1304,Z5358,Z1304,Z1304⟩,⟨(R u113 Z2533 113),(R (R Z6354 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3399,(R (R (R Z7211 u24 24) u82 82) u88 88),Z3399,Z3399⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4919 u76 76) u124 124),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1465,(R (R (R Z5552 u38 38) u102 102) u106 106),Z1465,Z1465⟩,⟨(R u113 Z2731 113),Z6619,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3647,(R (R (R (R Z7404 u24 24) u85 85) u88 88) u104 104),Z3647,Z3647⟩⟩,⟨⟨(R u15 Z766 15),Z5074,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u107 Z1808 107),(R (R (R (R Z5800 u38 38) u102 102) u106 106) u124 124),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u113 Z2953 113),(R Z6818 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3879,(R (R Z7565 u24 24) u88 88),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z147,(R (R Z4434 u38 38) u102 102),Z147,Z147⟩,⟨Z1129,(R Z5256 u124 124),Z1129,Z1129⟩,⟨(R Z2343 u111 111),Z6130,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u63 Z3241 63),Z7098,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z390,Z4756,Z390,Z390⟩,⟨Z1356,(R (R Z5387 u38 38) u102 102),Z1356,Z1356⟩,⟨(R u49 Z2549 49),(R (R Z6391 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3465,(R (R Z7244 u82 82) u94 94),Z3465,Z3465⟩⟩,⟨⟨Z671,(R (R Z4948 u76 76) u112 112),Z671,Z671⟩,⟨Z1510,(R (R (R Z5618 u38 38) u102 102) u106 106),Z1510,Z1510⟩,⟨Z2788,Z6706,Z2788,Z2788⟩,⟨Z3713,(R (R (R Z7501 u24 24) u88 88) u94 94),Z3713,Z3713⟩⟩,⟨⟨Z888,(R (R Z5106 u38 38) u102 102),Z888,Z888⟩,⟨Z1912,(R Z5834 u112 112),Z1912,Z1912⟩,⟨Z2991,(R (R Z6887 u24 24) u88 88),Z2991,Z2991⟩,⟨(R Z4042 u124 124),(R Z7642 u94 94),(R Z4042 u124 124),(R Z4042 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4138,(R (R Z7714 u94 94) u104 104),(R u65 Z22 65)⟩,⟨Z970,(R (R Z5141 u96 96) u106 106),Z970,Z970⟩,⟨(R (R Z2052 u36 36) u38 38),Z5991,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R Z3095 u44 44),(R (R (R Z6952 u24 24) u88 88) u104 104),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4520 u38 38) u96 96) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1264,(R Z5303 u112 112),Z1264,Z1264⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),(R Z6203 u82 82),(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3269 63),Z7143,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4831 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1397,(R Z5420 u96 96),Z1397,Z1397⟩,⟨(R u113 Z2624 113),(R Z6494 u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3559,(R Z7291 u82 82),Z3559,Z3559⟩⟩,⟨⟨(R Z723 u94 94),(R Z4999 u76 76),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1628 u24 24),(R (R Z5679 u38 38) u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u127 Z2847 127),Z6747,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3794,(R (R Z7523 u24 24) u88 88),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4234,Z7758,(R u1 Z39 1)⟩,⟨Z1016,(R Z5189 u112 112),Z1016,Z1016⟩,⟨Z2145,(R Z6042 u85 85),Z2145,Z2145⟩,⟨Z3177,(R Z7018 u104 104),Z3177,Z3177⟩⟩,⟨⟨Z287,(R (R (R Z4608 u38 38) u102 102) u112 112),Z287,Z287⟩,⟨Z1292,Z5337,Z1292,Z1292⟩,⟨(R u49 Z2514 49),(R Z6311 u85 85),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3357,(R Z7185 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4885 u106 106) u112 112),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1413,(R Z5525 u106 106),Z1413,Z1413⟩,⟨(R u100 Z2683 100),Z6566,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3618,(R Z7321 u94 94),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5040 u76 76) u106 106) u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1737 u38 38),(R (R Z5747 u96 96) u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z6794 u24 24) u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,⟨Z3854,(R (R (R Z7548 u24 24) u88 88) u104 104),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4310,Z7839,(R u1 Z104 1)⟩,⟨Z1085,(R Z5228 u106 106),Z1085,Z1085⟩,⟨Z2295,Z6095,Z2295,Z2295⟩,⟨Z3217,(R (R Z7083 u24 24) u88 88),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z340 79),(R Z4710 u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1308,Z5362,Z1308,Z1308⟩,⟨(R u113 Z2537 113),(R (R Z6362 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3412,(R Z7215 u82 82),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4926 u76 76) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1495 u85 85) u94 94),(R (R (R Z5557 u38 38) u102 102) u124 124),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R Z2750 u85 85),(R Z6642 u104 104),(R Z2750 u85 85),(R Z2750 u85 85)⟩,⟨Z3663,(R (R Z7440 u85 85) u94 94),Z3663,Z3663⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R (R Z5079 u38 38) u102 102),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R (R Z5811 u38 38) u102 102) u112 112),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2961,(R Z6836 u94 94),Z2961,Z2961⟩,⟨(R Z3959 u112 112),(R Z7587 u94 94),(R Z3959 u112 112),(R Z3959 u112 112)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4454 u112 112),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1154 u24 24),(R (R Z5264 u96 96) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2348,Z6147,Z2348,Z2348⟩,⟨(R u127 Z3248 127),(R Z7107 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4767,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1369,(R Z5393 u112 112),Z1369,Z1369⟩,⟨(R u113 Z2569 113),(R (R Z6399 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3493,(R Z7253 u82 82),Z3493,Z3493⟩⟩,⟨⟨Z691,(R Z4952 u76 76),Z691,Z691⟩,⟨Z1514,(R (R Z5634 u106 106) u112 112),Z1514,Z1514⟩,⟨Z2797,(R (R Z6717 u24 24) u88 88),Z2797,Z2797⟩,⟨Z3756,(R (R (R Z7505 u24 24) u88 88) u104 104),Z3756,Z3756⟩⟩,⟨⟨Z934,Z5112,Z934,Z934⟩,⟨(R Z1922 u102 102),(R (R (R Z5848 u106 106) u112 112) u124 124),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z3013 u124 124),(R (R (R Z6903 u24 24) u82 82) u88 88),(R Z3013 u124 124),(R Z3013 u124 124)⟩,⟨(R Z4060 u76 76),Z7651,(R Z4060 u76 76),(R Z4060 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4088 u38 38) u76 76) u102 102),Z7684,(R u1 Z4 1)⟩,⟨Z949,(R Z5125 u124 124),Z949,Z949⟩,⟨Z2022,Z5954,Z2022,Z2022⟩,⟨Z3018,(R Z6914 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u100 Z180 100),(R Z4470 u96 96),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R Z1180 u88 88),(R (R (R Z5278 u38 38) u102 102) u106 106),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2355,(R (R Z6174 u82 82) u85 85),Z2355,Z2355⟩,⟨(R u127 Z3254 127),Z7115,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4788 u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1381,(R Z5400 u106 106),Z1381,Z1381⟩,⟨(R Z2593 u82 82),Z6414,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3517,(R Z7264 u82 82),Z3517,Z3517⟩⟩,⟨⟨Z702,(R (R Z4968 u76 76) u96 96),Z702,Z702⟩,⟨Z1519,(R (R Z5656 u96 96) u106 106),Z1519,Z1519⟩,⟨(R Z2804 u102 102),Z6727,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3762,(R (R Z7511 u24 24) u88 88),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4158,(R Z7727 u94 94),(R u65 Z27 65)⟩,⟨Z979,(R (R Z5157 u38 38) u102 102),Z979,Z979⟩,⟨(R Z2107 u43 43),Z6007,(R Z2107 u43 43),(R Z2107 u43 43)⟩,⟨(R u63 Z3128 63),(R Z6971 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z261,(R Z4542 u96 96),Z261,Z261⟩,⟨Z1273,(R (R Z5318 u38 38) u102 102),Z1273,Z1273⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6222 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3274 63),Z7159,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z475,(R (R Z4852 u96 96) u106 106),Z475,Z475⟩,⟨Z1402,(R (R Z5473 u38 38) u102 102),Z1402,Z1402⟩,⟨(R u113 Z2636 113),(R Z6523 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3589,(R (R Z7307 u24 24) u88 88),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5011 u76 76) u96 96),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R (R Z5718 u38 38) u96 96) u102 102) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2859,(R (R Z6753 u82 82) u94 94),Z2859,Z2859⟩,⟨Z3813,(R (R Z7529 u24 24) u88 88),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4262,Z7768,(R u1 Z44 1)⟩,⟨(R Z1021 u88 88),(R Z5197 u96 96),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2156,(R Z6059 u94 94),Z2156,Z2156⟩,⟨Z3197,(R Z7043 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4618 u38 38) u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1297,(R Z5348 u112 112),Z1297,Z1297⟩,⟨(R u113 Z2526 113),(R Z6334 u85 85),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3378,(R (R (R Z7203 u24 24) u82 82) u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z550 79),(R Z4906 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),(R Z5534 u96 96),(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨(R Z2695 u124 124),Z6587,(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3635,(R Z7350 u94 94),Z3635,Z3635⟩⟩,⟨⟨(R u15 Z759 15),Z5059,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1789 u36 36) u43 43),(R (R (R Z5792 u38 38) u102 102) u112 112),(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨(R u49 Z2921 49),(R (R (R Z6799 u24 24) u88 88) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3863,(R (R Z7554 u24 24) u88 88),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4378 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1096,(R Z5243 u112 112),Z1096,Z1096⟩,⟨Z2328,(R Z6110 u85 85),Z2328,Z2328⟩,⟨(R Z3227 u94 94),(R (R (R Z7088 u24 24) u88 88) u104 104),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z349,(R Z4724 u124 124),Z349,Z349⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z5369 u96 96) u112 112),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u49 Z2542 49),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3434,(R Z7224 u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z647 79),(R Z4938 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1503,(R Z5571 u106 106),Z1503,Z1503⟩,⟨Z2775,Z6663,Z2775,Z2775⟩,⟨Z3691,(R (R Z7489 u24 24) u88 88),Z3691,Z3691⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5086 u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R (R (R Z5816 u38 38) u102 102) u124 124),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2977,Z6847,Z2977,Z2977⟩,⟨Z4002,Z7627,Z4002,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4114 u76 76) u124 124),(R Z7693 u94 94),(R u1 Z8 1)⟩,⟨Z960,(R Z5131 u106 106),Z960,Z960⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z5963 u82 82),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u127 (R u107 Z3061 107) 127),(R Z6934 u85 85),(R u127 (R u107 Z3061 107) 127),(R u127 (R u107 Z3061 107) 127)⟩⟩,⟨⟨Z194,(R Z4498 u112 112),Z194,Z194⟩,⟨Z1242,(R (R (R Z5283 u38 38) u102 102) u124 124),Z1242,Z1242⟩,⟨Z2364,(R Z6182 u82 82),Z2364,Z2364⟩,⟨(R u127 Z3261 127),(R Z7124 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4795 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1389,Z5411,Z1389,Z1389⟩,⟨(R u49 Z2597 49),Z6442,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3527,(R (R Z7274 u82 82) u104 104),Z3527,Z3527⟩⟩,⟨⟨Z710,(R (R Z4977 u76 76) u124 124),Z710,Z710⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5661 u96 96) u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 Z2815 63),(R (R Z6734 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3767,(R (R (R (R Z7515 u24 24) u88 88) u94 94) u104 104),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4186,Z7744,(R u65 Z31 65)⟩,⟨Z986,(R (R Z5162 u38 38) u102 102),Z986,Z986⟩,⟨(R u107 Z2122 107),Z6022,(R u107 Z2122 107),(R u107 Z2122 107)⟩,⟨(R u127 Z3153 127),Z6979,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4550 u96 96),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1285,Z5327,Z1285,Z1285⟩,⟨(R Z2476 u44 44),(R Z6230 u82 82),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3318,Z7169,Z3318,Z3318⟩⟩,⟨⟨Z484,(R (R (R Z4869 u38 38) u102 102) u106 106),Z484,Z484⟩,⟨Z1406,(R (R Z5490 u106 106) u112 112),Z1406,Z1406⟩,⟨(R Z2668 u36 36),Z6546,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3598,(R (R Z7311 u24 24) u88 88),Z3598,Z3598⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R (R Z5025 u38 38) u76 76) u102 102) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R (R Z5723 u38 38) u96 96) u102 102) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2883 u24 24),(R Z6761 u82 82),(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3830,(R (R Z7536 u24 24) u88 88),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4278 u38 38) u102 102),(R Z7802 u104 104),(R u65 Z65 65)⟩,⟨Z1046,Z5205,Z1046,Z1046⟩,⟨(R u108 (R u107 Z2218 107) 108),Z6070,(R u108 (R u107 Z2218 107) 108),(R u108 (R u107 Z2218 107) 108)⟩,⟨Z3201,(R Z7047 u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z308 15),Z4638,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1301,(R (R Z5354 u38 38) u102 102),Z1301,Z1301⟩,⟨(R u113 Z2530 113),(R Z6343 u85 85),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3394,(R (R (R Z7207 u24 24) u82 82) u88 88),Z3394,Z3394⟩⟩,⟨⟨(R u107 (R u79 Z557 79) 107),(R (R Z4914 u76 76) u106 106),(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,⟨Z1447,(R (R Z5540 u96 96) u124 124),Z1447,Z1447⟩,⟨(R u49 Z2707 49),Z6595,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3642,(R (R (R Z7399 u24 24) u85 85) u88 88),Z3642,Z3642⟩⟩,⟨⟨(R u15 Z763 15),(R Z5066 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u107 (R u100 Z1799 100) 107),(R (R (R Z5797 u38 38) u102 102) u106 106),(R u107 (R u100 Z1799 100) 107),(R u107 (R u100 Z1799 100) 107)⟩,⟨(R u113 Z2946 113),(R (R Z6804 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3874,(R (R Z7562 u24 24) u88 88),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4418,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z1125 u82 82) u85 85) u88 88),(R (R Z5249 u38 38) u102 102),(R (R (R Z1125 u82 82) u85 85) u88 88),(R (R (R Z1125 u82 82) u85 85) u88 88)⟩,⟨Z2339,Z6119,Z2339,Z2339⟩,⟨(R u63 Z3235 63),(R (R Z7093 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4747 u76 76) u112 112),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1341,(R (R (R Z5383 u38 38) u102 102) u106 106),Z1341,Z1341⟩,⟨(R u49 Z2546 49),(R (R Z6386 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3456,(R Z7235 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4943 u38 38) u76 76) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1507,(R (R (R Z5599 u38 38) u96 96) u102 102),Z1507,Z1507⟩,⟨(R Z2779 u38 38),Z6691,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3697,(R (R Z7497 u24 24) u88 88),Z3697,Z3697⟩⟩,⟨⟨Z885,(R (R Z5093 u38 38) u102 102),Z885,Z885⟩,⟨(R Z1894 u38 38),(R Z5828 u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2984,Z6878,Z2984,Z2984⟩,⟨Z4018,(R (R Z7636 u94 94) u104 104),Z4018,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4124,(R Z7703 u94 94),(R u65 Z19 65)⟩,⟨Z966,Z5137,Z966,Z966⟩,⟨Z2040,Z5978,Z2040,Z2040⟩,⟨Z3086,(R (R Z6949 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨Z218,Z4510,Z218,Z218⟩,⟨Z1259,(R Z5295 u106 106),Z1259,Z1259⟩,⟨(R Z2372 u38 38),(R Z6198 u82 82),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3266 63),Z7131,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4817 u38 38) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1394,(R Z5415 u124 124),Z1394,Z1394⟩,⟨(R u113 Z2621 113),Z6482,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3540,(R Z7287 u82 82),Z3540,Z3540⟩⟩,⟨⟨(R Z720 u94 94),(R Z4990 u76 76),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5676 u38 38) u102 102) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 Z2840 127),Z6744,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3791,(R (R (R Z7520 u24 24) u88 88) u94 94),Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4210 u96 96),(R Z7753 u104 104),(R u1 Z36 1)⟩,⟨Z1004,(R Z5175 u106 106),Z1004,Z1004⟩,⟨Z2142,Z6031,Z2142,Z2142⟩,⟨(R u127 Z3164 127),(R Z6990 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z281,(R (R Z4602 u38 38) u102 102),Z281,Z281⟩,⟨Z1289,(R Z5333 u106 106),Z1289,Z1289⟩,⟨(R u49 Z2509 49),(R Z6298 u85 85),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3326,(R Z7176 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4875 u38 38) u102 102),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1410,(R Z5519 u124 124),Z1410,Z1410⟩,⟨(R Z2673 u36 36),Z6558,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3615,(R (R Z7317 u24 24) u88 88),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5032 u76 76) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R (R Z5736 u96 96) u106 106) u124 124),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2906 u104 104),(R Z6768 u94 94),(R Z2906 u104 104),(R Z2906 u104 104)⟩,⟨Z3847,(R (R Z7542 u24 24) u88 88),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z88,(R Z4300 u112 112),(R Z7827 u104 104),Z88⟩,⟨Z1082,Z5222,Z1082,Z1082⟩,⟨(R u107 Z2229 107),Z6087,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3211,(R Z7052 u82 82),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z331 79),(R Z4694 u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1305,(R Z5359 u112 112),Z1305,Z1305⟩,⟨(R u113 Z2534 113),(R (R (R Z6358 u24 24) u88 88) u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3401,(R (R (R Z7212 u24 24) u82 82) u88 88),Z3401,Z3401⟩⟩,⟨⟨(R Z590 u44 44),(R Z4921 u76 76),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1470,(R (R Z5554 u38 38) u102 102),Z1470,Z1470⟩,⟨(R u113 Z2732 113),Z6622,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3649,(R (R (R Z7407 u24 24) u85 85) u88 88),Z3649,Z3649⟩⟩,⟨⟨(R u15 Z767 15),Z5075,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R (R (R Z5801 u38 38) u102 102) u106 106),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u113 Z2955 113),Z6826,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3880,(R (R Z7566 u24 24) u88 88),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4436 u38 38) u102 102),Z158,Z158⟩,⟨Z1141,Z5257,Z1141,Z1141⟩,⟨(R Z2344 u111 111),Z6131,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u63 Z3242 63),(R Z7100 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4757 u96 96),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1363,(R (R (R Z5388 u38 38) u102 102) u124 124),Z1363,Z1363⟩,⟨(R u49 Z2550 49),(R (R Z6394 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3488,(R (R Z7245 u82 82) u94 94),Z3488,Z3488⟩⟩,⟨⟨Z688,(R Z4949 u76 76),Z688,Z688⟩,⟨Z1511,(R (R (R Z5621 u38 38) u102 102) u112 112),Z1511,Z1511⟩,⟨Z2790,Z6710,Z2790,Z2790⟩,⟨Z3739,(R (R Z7502 u24 24) u88 88),Z3739,Z3739⟩⟩,⟨⟨Z889,Z5107,Z889,Z889⟩,⟨(R Z1918 u102 102),(R (R Z5843 u106 106) u112 112),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2998,(R Z6894 u104 104),Z2998,Z2998⟩,⟨(R Z4050 u76 76),(R Z7645 u104 104),(R Z4050 u76 76),(R Z4050 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4142,(R (R Z7715 u94 94) u104 104),(R u65 Z23 65)⟩,⟨Z972,(R (R Z5144 u96 96) u112 112),Z972,Z972⟩,⟨(R (R Z2053 u36 36) u38 38),Z5994,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R Z3096 u44 44),(R (R Z6955 u24 24) u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4524 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1265,(R Z5307 u112 112),Z1265,Z1265⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R Z6206 u82 82) u104 104),(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3270 63),Z7144,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z455,(R Z4838 u96 96),Z455,Z455⟩,⟨Z1398,(R (R Z5422 u38 38) u102 102),Z1398,Z1398⟩,⟨(R u113 Z2632 113),(R Z6499 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3572,(R Z7292 u82 82),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R (R Z5003 u38 38) u76 76) u96 96) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1629,(R Z5692 u106 106),Z1629,Z1629⟩,⟨(R u127 Z2849 127),(R Z6748 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3799,(R (R (R Z7524 u24 24) u88 88) u104 104),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4240 u112 112),Z7763,(R u1 Z40 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5190 u124 124),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2146,(R (R Z6046 u24 24) u88 88),Z2146,Z2146⟩,⟨Z3186,Z7032,Z3186,Z3186⟩⟩,⟨⟨Z290,(R (R Z4610 u38 38) u102 102),Z290,Z290⟩,⟨Z1293,Z5339,Z1293,Z1293⟩,⟨(R u49 Z2515 49),(R Z6314 u85 85),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3359,(R (R (R (R Z7188 u24 24) u82 82) u85 85) u88 88),Z3359,Z3359⟩⟩,⟨⟨(R Z510 u106 106),(R Z4886 u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1414,(R Z5528 u112 112),Z1414,Z1414⟩,⟨(R u100 Z2685 100),Z6571,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3619,Z7324,Z3619,Z3619⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5047 u76 76) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5749 u96 96) u112 112),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R (R Z6795 u24 24) u88 88) u94 94),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,⟨Z3858,(R (R (R Z7549 u24 24) u88 88) u104 104),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4334 u38 38) u102 102),Z7841,(R u65 Z115 65)⟩,⟨Z1086,(R Z5231 u112 112),Z1086,Z1086⟩,⟨Z2300,Z6098,Z2300,Z2300⟩,⟨Z3220,(R (R (R Z7084 u24 24) u88 88) u94 94),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z341 79),(R Z4712 u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1317,(R (R (R Z5364 u38 38) u96 96) u102 102),Z1317,Z1317⟩,⟨(R u113 Z2538 113),(R (R Z6363 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3417,(R (R Z7216 u82 82) u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4928 u38 38) u76 76) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1496 u94 94),(R (R Z5558 u38 38) u102 102),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2753,(R Z6650 u104 104),Z2753,Z2753⟩,⟨Z3665,(R (R Z7446 u85 85) u104 104),Z3665,Z3665⟩⟩,⟨⟨Z811,Z5080,Z811,Z811⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R (R (R Z5812 u38 38) u102 102) u112 112) u124 124),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2965,(R Z6837 u94 94),Z2965,Z2965⟩,⟨(R Z3974 u76 76),(R Z7590 u104 104),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨Z173,Z4458,Z173,Z173⟩,⟨Z1174,(R Z5265 u96 96),Z1174,Z1174⟩,⟨Z2349,Z6155,Z2349,Z2349⟩,⟨(R u127 Z3249 127),Z7108,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4768,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1370,Z5394,Z1370,Z1370⟩,⟨(R u113 Z2570 113),Z6402,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3495,(R Z7254 u82 82),Z3495,Z3495⟩⟩,⟨⟨Z692,(R (R (R Z4957 u38 38) u76 76) u102 102),Z692,Z692⟩,⟨Z1515,(R Z5643 u112 112),Z1515,Z1515⟩,⟨(R Z2800 u102 102),Z6719,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3758,(R (R Z7506 u24 24) u88 88),Z3758,Z3758⟩⟩,⟨⟨Z935,Z5114,Z935,Z935⟩,⟨Z1977,(R Z5863 u112 112),Z1977,Z1977⟩,⟨(R (R Z3014 u106 106) u124 124),(R Z6905 u82 82),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩,⟨(R Z4074 u76 76),(R Z7667 u104 104),(R Z4074 u76 76),(R Z4074 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4092 u76 76),Z7685,(R u1 Z5 1)⟩,⟨Z950,(R Z5127 u96 96),Z950,Z950⟩,⟨(R (R Z2024 u104 104) u111 111),Z5955,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u63 Z3025 63),(R Z6915 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u100 Z183 100),(R (R Z4478 u38 38) u102 102),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1235,(R (R Z5280 u38 38) u102 102),Z1235,Z1235⟩,⟨Z2358,(R (R (R Z6177 u24 24) u82 82) u88 88),Z2358,Z2358⟩,⟨(R u127 Z3256 127),Z7116,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4790 u38 38) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1382,(R (R Z5401 u106 106) u124 124),Z1382,Z1382⟩,⟨Z2594,Z6426,Z2594,Z2594⟩,⟨Z3521,(R (R Z7265 u82 82) u104 104),Z3521,Z3521⟩⟩,⟨⟨Z704,(R (R (R Z4970 u38 38) u76 76) u102 102),Z704,Z704⟩,⟨Z1520,(R Z5658 u96 96),Z1520,Z1520⟩,⟨(R Z2805 u102 102),Z6728,(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3763,(R (R (R Z7512 u24 24) u88 88) u94 94),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4170,(R Z7728 u94 94),(R u65 Z28 65)⟩,⟨Z980,(R (R (R Z5158 u38 38) u102 102) u106 106),Z980,Z980⟩,⟨Z2108,Z6015,Z2108,Z2108⟩,⟨(R u63 Z3140 63),Z6972,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z268,(R Z4544 u96 96),Z268,Z268⟩,⟨Z1274,(R Z5323 u112 112),Z1274,Z1274⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6223 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3292 127),Z7162,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z478,(R (R Z4855 u96 96) u112 112),Z478,Z478⟩,⟨Z1403,(R (R (R Z5474 u38 38) u102 102) u106 106),Z1403,Z1403⟩,⟨Z2645,(R Z6527 u94 94),Z2645,Z2645⟩,⟨Z3591,(R (R Z7308 u24 24) u88 88),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5021 u38 38) u76 76) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5720 u38 38) u96 96) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2871,(R Z6754 u82 82),Z2871,Z2871⟩,⟨Z3817,(R (R Z7530 u24 24) u88 88),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4266,(R Z7778 u104 104),(R u1 Z45 1)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z5199 u38 38) u102 102),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R Z2160 u44 44),Z6063,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z3198,(R Z7044 u82 82),Z3198,Z3198⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4620 u38 38) u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1298,(R Z5350 u124 124),Z1298,Z1298⟩,⟨(R u113 Z2527 113),(R Z6338 u85 85),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3380,(R (R (R (R Z7204 u24 24) u82 82) u88 88) u94 94),Z3380,Z3380⟩⟩,⟨⟨(R u107 (R u79 Z551 79) 107),(R Z4908 u76 76),(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨(R (R Z1444 u76 76) u124 124),(R (R Z5535 u96 96) u106 106),(R (R Z1444 u76 76) u124 124),(R (R Z1444 u76 76) u124 124)⟩,⟨Z2700,Z6590,Z2700,Z2700⟩,⟨Z3637,Z7371,Z3637,Z3637⟩⟩,⟨⟨(R u15 Z760 15),Z5061,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u107 (R u100 Z1796 100) 107),(R (R Z5793 u38 38) u102 102),(R u107 (R u100 Z1796 100) 107),(R u107 (R u100 Z1796 100) 107)⟩,⟨(R u49 Z2932 49),(R (R Z6800 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3864,(R (R Z7555 u24 24) u88 88),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4386 u38 38) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1100 u24 24),(R Z5245 u124 124),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2329,(R (R Z6114 u24 24) u88 88),Z2329,Z2329⟩,⟨(R Z3228 u94 94),(R (R Z7089 u24 24) u88 88),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z353,(R Z4730 u124 124),Z353,Z353⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z5371 u96 96) u124 124),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u49 Z2543 49),(R (R (R Z6375 u24 24) u88 88) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3437,(R Z7226 u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z648 79),(R Z4939 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1504,(R Z5577 u112 112),Z1504,Z1504⟩,⟨(R Z2776 u38 38),Z6666,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3692,(R (R (R Z7490 u24 24) u88 88) u94 94),Z3692,Z3692⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5087,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5818 u106 106),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2978,(R Z6865 u104 104),Z2978,Z2978⟩,⟨(R Z4006 u96 96),Z7628,(R Z4006 u96 96),(R Z4006 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4116 u76 76) u124 124),(R Z7696 u94 94),(R u1 Z9 1)⟩,⟨Z963,(R Z5134 u112 112),Z963,Z963⟩,⟨(R Z2029 u111 111),(R Z5970 u85 85),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u127 Z3062 127),(R Z6942 u85 85),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4500 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1251,(R (R Z5284 u38 38) u102 102),Z1251,Z1251⟩,⟨Z2367,(R Z6186 u82 82),Z2367,Z2367⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7126 u94 94),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4796,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1390,(R Z5412 u112 112),Z1390,Z1390⟩,⟨(R u49 Z2598 49),Z6446,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3531,(R (R Z7277 u82 82) u104 104),Z3531,Z3531⟩⟩,⟨⟨Z712,(R (R Z4980 u76 76) u96 96),Z712,Z712⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5662 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 Z2826 63),Z6735,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3773,(R (R (R Z7516 u24 24) u88 88) u94 94),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4190,Z7747,(R u65 Z32 65)⟩,⟨Z990,(R (R (R Z5163 u38 38) u102 102) u124 124),Z990,Z990⟩,⟨(R u107 Z2125 107),Z6023,(R u107 Z2125 107),(R u107 Z2125 107)⟩,⟨(R u127 Z3154 127),Z6981,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z273 u38 38),(R (R Z4592 u38 38) u102 102),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1286,Z5328,Z1286,Z1286⟩,⟨(R Z2477 u44 44),(R (R Z6238 u24 24) u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3320,Z7170,Z3320,Z3320⟩⟩,⟨⟨Z485,(R (R (R Z4872 u38 38) u102 102) u112 112),Z485,Z485⟩,⟨Z1407,(R Z5503 u112 112),Z1407,Z1407⟩,⟨(R Z2670 u36 36),Z6547,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3602,(R (R Z7312 u24 24) u88 88),Z3602,Z3602⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5026 u38 38) u76 76) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5724 u38 38) u96 96) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2884 u24 24),(R Z6763 u82 82),(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3831,(R (R Z7537 u24 24) u88 88),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4280 u38 38) u102 102),Z7804,(R u65 Z66 65)⟩,⟨Z1048,(R Z5206 u124 124),Z1048,Z1048⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6071,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3203,(R Z7049 u82 82),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z309 15),Z4648,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1302,Z5355,Z1302,Z1302⟩,⟨(R u113 Z2531 113),(R Z6346 u85 85),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3395,(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),Z3395,Z3395⟩⟩,⟨⟨Z579,(R (R Z4917 u76 76) u112 112),Z579,Z579⟩,⟨Z1452,(R Z5541 u96 96),Z1452,Z1452⟩,⟨(R u49 Z2719 49),Z6598,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3644,(R (R (R (R Z7400 u24 24) u85 85) u88 88) u94 94),Z3644,Z3644⟩⟩,⟨⟨(R u15 Z764 15),(R Z5069 u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u107 (R u100 Z1800 100) 107),(R (R (R (R Z5798 u38 38) u102 102) u106 106) u112 112),(R u107 (R u100 Z1800 100) 107),(R u107 (R u100 Z1800 100) 107)⟩,⟨(R u113 Z2947 113),(R (R Z6805 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3875,(R (R Z7563 u24 24) u88 88),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z139,Z4422,Z139,Z139⟩,⟨(R (R (R Z1127 u82 82) u85 85) u94 94),(R Z5251 u106 106),(R (R (R Z1127 u82 82) u85 85) u94 94),(R (R (R Z1127 u82 82) u85 85) u94 94)⟩,⟨Z2340,Z6123,Z2340,Z2340⟩,⟨(R u63 Z3237 63),(R (R Z7094 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z378 u24 24),Z4752,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1343,(R (R Z5385 u38 38) u102 102),Z1343,Z1343⟩,⟨(R u49 Z2547 49),(R (R Z6387 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3458,(R Z7237 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4945 u76 76) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1508,(R (R Z5606 u96 96) u124 124),Z1508,Z1508⟩,⟨Z2781,Z6698,Z2781,Z2781⟩,⟨Z3703,(R (R Z7498 u24 24) u88 88),Z3703,Z3703⟩⟩,⟨⟨Z886,Z5103,Z886,Z886⟩,⟨(R Z1896 u38 38),(R Z5832 u112 112),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2989,Z6880,Z2989,Z2989⟩,⟨(R Z4034 u112 112),(R Z7637 u94 94),(R Z4034 u112 112),(R Z4034 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4126,(R (R Z7705 u94 94) u104 104),(R u65 Z20 65)⟩,⟨Z967,(R (R (R Z5139 u38 38) u96 96) u102 102),Z967,Z967⟩,⟨Z2050,Z5982,Z2050,Z2050⟩,⟨(R Z3092 u44 44),(R (R Z6950 u24 24) u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z221 65),Z4512,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1260,(R (R Z5296 u106 106) u124 124),Z1260,Z1260⟩,⟨(R Z2373 u38 38),(R Z6199 u82 82),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3267 63),Z7133,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4819 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1395,Z5416,Z1395,Z1395⟩,⟨(R u113 Z2622 113),Z6486,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3553,(R Z7289 u82 82),Z3553,Z3553⟩⟩,⟨⟨(R Z721 u94 94),(R (R (R Z4993 u38 38) u76 76) u102 102),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5677 u38 38) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z2841 127),Z6745,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3792,(R (R (R Z7521 u24 24) u88 88) u94 94),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4212 u96 96),Z7755,(R u1 Z37 1)⟩,⟨Z1005,(R (R Z5176 u106 106) u124 124),Z1005,Z1005⟩,⟨Z2143,(R Z6034 u82 82),Z2143,Z2143⟩,⟨(R u127 Z3165 127),(R Z6994 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z284,(R (R Z4604 u38 38) u102 102),Z284,Z284⟩,⟨Z1290,Z5335,Z1290,Z1290⟩,⟨(R u49 Z2510 49),(R (R Z6306 u85 85) u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3327,(R (R Z7177 u82 82) u94 94),Z3327,Z3327⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4876 u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1411,(R Z5521 u96 96),Z1411,Z1411⟩,⟨(R u100 Z2679 100),Z6559,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3616,(R (R Z7318 u24 24) u88 88),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5038 u76 76) u106 106) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5737 u96 96) u106 106),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2907 u88 88),Z6776,(R Z2907 u88 88),(R Z2907 u88 88)⟩,⟨Z3848,(R (R Z7543 u24 24) u88 88),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4302,(R Z7829 u104 104),(R u1 Z91 1)⟩,⟨Z1083,(R Z5224 u96 96),Z1083,Z1083⟩,⟨(R u107 Z2235 107),Z6090,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3214,(R (R Z7054 u24 24) u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z334 79),(R Z4696 u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1306,Z5360,Z1306,Z1306⟩,⟨(R u113 Z2535 113),(R (R (R Z6359 u24 24) u88 88) u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3405,(R (R (R Z7213 u24 24) u82 82) u88 88),Z3405,Z3405⟩⟩,⟨⟨(R Z591 u44 44),(R Z4923 u76 76),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1471,(R (R (R Z5555 u38 38) u102 102) u112 112),Z1471,Z1471⟩,⟨(R u113 Z2738 113),Z6623,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3651,(R (R (R Z7408 u24 24) u85 85) u88 88),Z3651,Z3651⟩⟩,⟨⟨(R u15 Z768 15),Z5076,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u100 Z1847 100),(R (R (R Z5807 u38 38) u102 102) u112 112),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2956 113),(R (R Z6832 u94 94) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3881,(R Z7567 u94 94),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4440,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1142,(R (R (R Z5259 u38 38) u96 96) u102 102),Z1142,Z1142⟩,⟨(R Z2345 u111 111),Z6135,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u63 Z3244 63),Z7104,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4759 u38 38) u102 102),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1364,(R (R Z5389 u38 38) u102 102),Z1364,Z1364⟩,⟨(R u49 Z2551 49),(R (R Z6395 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3489,(R (R Z7247 u82 82) u94 94),Z3489,Z3489⟩⟩,⟨⟨Z689,(R (R Z4950 u76 76) u124 124),Z689,Z689⟩,⟨Z1512,(R (R Z5622 u38 38) u102 102),Z1512,Z1512⟩,⟨Z2792,Z6713,Z2792,Z2792⟩,⟨Z3745,(R (R Z7503 u24 24) u88 88),Z3745,Z3745⟩⟩,⟨⟨Z917,(R Z5108 u106 106),Z917,Z917⟩,⟨(R Z1919 u102 102),(R Z5844 u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z3009,Z6897,Z3009,Z3009⟩,⟨(R Z4056 u76 76),Z7646,(R Z4056 u76 76),(R Z4056 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4146 u96 96),(R (R Z7717 u94 94) u104 104),(R u65 Z24 65)⟩,⟨Z973,(R Z5145 u96 96),Z973,Z973⟩,⟨(R Z2055 u36 36),Z5995,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R Z3097 u44 44),(R (R Z6956 u24 24) u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4534 u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1267,(R (R Z5308 u112 112) u124 124),Z1267,Z1267⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6210 u82 82),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3271 63),(R Z7145 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z459,(R (R Z4840 u38 38) u102 102),Z459,Z459⟩,⟨Z1399,(R Z5427 u112 112),Z1399,Z1399⟩,⟨(R u113 Z2633 113),(R Z6503 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3575,(R (R (R Z7293 u24 24) u85 85) u88 88),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5005 u76 76) u96 96) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1630 u24 24),(R Z5702 u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u127 Z2850 127),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3800,(R (R Z7525 u24 24) u88 88),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4242,Z7765,(R u1 Z41 1)⟩,⟨(R (R Z1018 u82 82) u88 88),Z5194,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2153,(R (R Z6047 u24 24) u88 88),Z2153,Z2153⟩,⟨Z3194,Z7034,Z3194,Z3194⟩⟩,⟨⟨Z294,(R (R Z4612 u38 38) u102 102),Z294,Z294⟩,⟨Z1294,(R Z5341 u96 96),Z1294,Z1294⟩,⟨(R u49 Z2518 49),(R Z6318 u85 85),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3361,(R (R (R Z7195 u82 82) u85 85) u104 104),Z3361,Z3361⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4888 u106 106),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1422,Z5529,Z1422,Z1422⟩,⟨Z2686,(R Z6574 u104 104),Z2686,Z2686⟩,⟨Z3620,Z7340,Z3620,Z3620⟩⟩,⟨⟨(R u79 Z754 79),(R Z5048 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1786 u36 36) u43 43),(R (R Z5752 u96 96) u124 124),(R (R Z1786 u36 36) u43 43),(R (R Z1786 u36 36) u43 43)⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z6796 u24 24) u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,⟨Z3859,(R (R (R Z7550 u24 24) u88 88) u104 104),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4336 u38 38) u102 102),Z7850,(R u65 Z116 65)⟩,⟨Z1093,Z5232,Z1093,Z1093⟩,⟨Z2319,(R Z6102 u82 82),Z2319,Z2319⟩,⟨Z3224,(R (R Z7085 u24 24) u88 88),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4714 u112 112) u124 124),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1318,(R Z5365 u96 96),Z1318,Z1318⟩,⟨(R u113 Z2539 113),(R (R Z6366 u24 24) u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3418,(R Z7218 u82 82),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4930 u76 76) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z5559 u106 106),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨Z2757,Z6658,Z2757,Z2757⟩,⟨Z3668,(R (R Z7468 u85 85) u104 104),Z3668,Z3668⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5081 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u100 Z1854 100),(R (R (R Z5813 u38 38) u102 102) u112 112),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2968,(R Z6841 u104 104),Z2968,Z2968⟩,⟨Z3986,Z7591,Z3986,Z3986⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4462 u124 124),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R (R Z1176 u85 85) u88 88),(R (R Z5266 u96 96) u124 124),(R (R Z1176 u85 85) u88 88),(R (R Z1176 u85 85) u88 88)⟩,⟨Z2351,Z6158,Z2351,Z2351⟩,⟨(R u127 Z3250 127),(R Z7111 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4770,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1371,(R Z5395 u124 124),Z1371,Z1371⟩,⟨(R u113 Z2572 113),(R Z6406 u94 94),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3496,(R Z7255 u82 82),Z3496,Z3496⟩⟩,⟨⟨Z693,(R (R Z4962 u76 76) u112 112),Z693,Z693⟩,⟨Z1516,(R (R Z5648 u112 112) u124 124),Z1516,Z1516⟩,⟨Z2801,(R Z6720 u94 94),Z2801,Z2801⟩,⟨Z3759,(R (R Z7508 u24 24) u88 88),Z3759,Z3759⟩⟩,⟨⟨Z941,(R Z5116 u96 96),Z941,Z941⟩,⟨Z1978,(R (R Z5864 u112 112) u124 124),Z1978,Z1978⟩,⟨(R (R Z3015 u106 106) u124 124),(R Z6907 u82 82),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩,⟨(R (R Z4078 u76 76) u96 96),(R Z7669 u104 104),(R (R Z4078 u76 76) u96 96),(R (R Z4078 u76 76) u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4106 u76 76) u112 112),(R (R Z7690 u94 94) u104 104),(R u1 Z6 1)⟩,⟨Z951,(R (R Z5129 u38 38) u102 102),Z951,Z951⟩,⟨(R (R Z2025 u104 104) u111 111),Z5959,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u127 (R u107 Z3056 107) 127),(R (R Z6918 u24 24) u88 88),(R u127 (R u107 Z3056 107) 127),(R u127 (R u107 Z3056 107) 127)⟩⟩,⟨⟨(R u100 Z186 100),(R (R Z4480 u38 38) u102 102),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1236,(R (R (R Z5281 u38 38) u102 102) u112 112),Z1236,Z1236⟩,⟨Z2360,(R (R (R Z6178 u24 24) u82 82) u88 88),Z2360,Z2360⟩,⟨(R u127 Z3257 127),Z7117,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z429,Z4791,Z429,Z429⟩,⟨Z1383,(R Z5402 u106 106),Z1383,Z1383⟩,⟨(R u49 Z2595 49),Z6434,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3522,(R Z7271 u82 82),Z3522,Z3522⟩⟩,⟨⟨Z706,(R (R Z4972 u76 76) u106 106),Z706,Z706⟩,⟨Z1525,(R (R Z5659 u96 96) u112 112),Z1525,Z1525⟩,⟨Z2806,Z6729,Z2806,Z2806⟩,⟨Z3764,(R (R (R Z7513 u24 24) u88 88) u94 94),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4174 u112 112),(R Z7729 u94 94),(R u65 Z29 65)⟩,⟨Z984,(R (R Z5160 u38 38) u102 102),Z984,Z984⟩,⟨(R Z2109 u43 43),Z6018,(R Z2109 u43 43),(R Z2109 u43 43)⟩,⟨(R u127 Z3151 127),Z6973,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4546 u96 96) u124 124),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1282,(R Z5325 u124 124),Z1282,Z1282⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6226 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),Z7167,(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z482,(R Z4858 u96 96),Z482,Z482⟩,⟨Z1404,(R (R (R Z5477 u38 38) u102 102) u112 112),Z1404,Z1404⟩,⟨Z2647,Z6535,Z2647,Z2647⟩,⟨Z3593,(R (R (R Z7309 u24 24) u88 88) u94 94),Z3593,Z3593⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R (R Z5022 u38 38) u76 76) u102 102) u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R (R Z5721 u38 38) u96 96) u102 102) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2880,(R (R Z6757 u82 82) u104 104),Z2880,Z2880⟩,⟨Z3823,(R (R (R Z7532 u24 24) u88 88) u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4270 u96 96),Z7793,(R u65 Z62 65)⟩,⟨Z1025,(R Z5201 u106 106),Z1025,Z1025⟩,⟨(R Z2162 u44 44),Z6066,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3199,(R Z7045 u82 82),Z3199,Z3199⟩⟩,⟨⟨(R Z299 u102 102),(R Z4634 u112 112),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1299,Z5351,Z1299,Z1299⟩,⟨(R u113 Z2528 113),(R Z6339 u85 85),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3392,(R (R (R Z7205 u24 24) u82 82) u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4910 u76 76) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R Z5538 u96 96) u112 112),(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨(R u49 Z2701 49),Z6591,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3639,Z7375,Z3639,Z3639⟩⟩,⟨⟨(R u15 Z761 15),(R Z5062 u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1797 100),(R (R (R Z5794 u38 38) u102 102) u124 124),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2940 113),(R (R Z6802 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3866,(R (R Z7556 u24 24) u88 88),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4406 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R (R Z1123 u82 82) u85 85) u88 88) u94 94),Z5246,(R (R (R (R Z1123 u82 82) u85 85) u88 88) u94 94),(R (R (R (R Z1123 u82 82) u85 85) u88 88) u94 94)⟩,⟨Z2330,(R (R Z6115 u24 24) u88 88),Z2330,Z2330⟩,⟨(R Z3229 u94 94),(R (R Z7091 u24 24) u88 88),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z366,(R (R Z4740 u76 76) u96 96),Z366,Z366⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5372 u96 96),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u49 Z2544 49),(R (R Z6378 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3452,(R (R Z7227 u82 82) u94 94),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z656 79),(R Z4940 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1505,(R Z5581 u112 112),Z1505,Z1505⟩,⟨(R Z2777 u38 38),Z6667,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3694,(R (R Z7491 u24 24) u88 88),Z3694,Z3694⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5088,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1892 u38 38),(R (R Z5819 u106 106) u112 112),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2979,Z6870,Z2979,Z2979⟩,⟨(R (R Z4014 u38 38) u102 102),Z7631,(R (R Z4014 u38 38) u102 102),(R (R Z4014 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4118 u76 76),(R (R Z7698 u94 94) u104 104),(R u1 Z12 1)⟩,⟨Z964,Z5135,Z964,Z964⟩,⟨Z2038,(R (R Z5974 u24 24) u88 88),Z2038,Z2038⟩,⟨(R u127 (R u107 Z3063 107) 127),(R (R Z6947 u24 24) u88 88),(R u127 (R u107 Z3063 107) 127),(R u127 (R u107 Z3063 107) 127)⟩⟩,⟨⟨(R u1 Z201 1),Z4502,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1254,(R Z5285 u106 106),Z1254,Z1254⟩,⟨(R Z2369 u38 38),(R (R Z6190 u82 82) u94 94),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3264,(R Z7127 u94 94),Z3264,Z3264⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4804 u38 38) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1392,(R (R Z5413 u112 112) u124 124),Z1392,Z1392⟩,⟨(R u49 Z2610 49),(R Z6450 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3536,(R Z7279 u82 82),Z3536,Z3536⟩⟩,⟨⟨Z715,(R (R (R Z4982 u38 38) u76 76) u102 102),Z715,Z715⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5672 u38 38) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 Z2834 127),(R Z6737 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3774,(R (R (R Z7518 u24 24) u88 88) u94 94),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4206,(R Z7748 u104 104),(R u65 Z34 65)⟩,⟨(R Z992 u24 24),(R (R Z5164 u38 38) u102 102),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R Z2134 u106 106),Z6026,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3162 127),(R (R Z6985 u94 94) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z275,(R (R (R Z4594 u38 38) u102 102) u106 106),Z275,Z275⟩,⟨Z1287,(R Z5329 u96 96),Z1287,Z1287⟩,⟨Z2478,(R (R (R Z6294 u24 24) u85 85) u88 88),Z2478,Z2478⟩,⟨Z3324,Z7171,Z3324,Z3324⟩⟩,⟨⟨Z491,(R (R Z4873 u38 38) u102 102),Z491,Z491⟩,⟨Z1408,Z5509,Z1408,Z1408⟩,⟨(R Z2671 u36 36),Z6554,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3613,(R (R (R Z7313 u24 24) u88 88) u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R (R Z5027 u38 38) u76 76) u102 102) u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5728 u96 96) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2886,(R (R Z6765 u24 24) u88 88),Z2886,Z2886⟩,⟨Z3832,(R (R Z7538 u24 24) u88 88),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4294,Z7807,(R u65 Z68 65)⟩,⟨Z1076,Z5207,Z1076,Z1076⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6078,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3208,(R Z7050 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4658 u106 106) u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1303,(R Z5356 u106 106),Z1303,Z1303⟩,⟨(R u113 Z2532 113),(R (R Z6350 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3397,(R (R (R Z7209 u24 24) u82 82) u88 88),Z3397,Z3397⟩⟩,⟨⟨(R Z588 u44 44),(R Z4918 u76 76),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1464,(R (R Z5551 u38 38) u102 102),Z1464,Z1464⟩,⟨(R u113 Z2727 113),Z6618,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3645,(R (R (R Z7401 u24 24) u85 85) u88 88),Z3645,Z3645⟩⟩,⟨⟨(R u15 Z765 15),Z5072,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u100 Z1801 100),(R (R (R Z5799 u38 38) u102 102) u106 106),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u113 Z2952 113),Z6817,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3878,(R (R Z7564 u24 24) u88 88),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z141,(R Z4426 u96 96),Z141,Z141⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),(R Z5254 u112 112),(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨(R Z2342 u111 111),(R Z6127 u94 94),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u63 Z3239 63),(R Z7096 u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z380,Z4754,Z380,Z380⟩,⟨Z1355,(R (R (R Z5386 u38 38) u102 102) u112 112),Z1355,Z1355⟩,⟨(R u49 Z2548 49),(R (R Z6390 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3460,(R (R (R Z7241 u82 82) u94 94) u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z660 79),(R Z4947 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1509,(R Z5607 u96 96),Z1509,Z1509⟩,⟨Z2783,Z6702,Z2783,Z2783⟩,⟨Z3710,(R (R Z7499 u24 24) u88 88),Z3710,Z3710⟩⟩,⟨⟨Z887,(R Z5104 u96 96),Z887,Z887⟩,⟨Z1911,(R (R Z5833 u112 112) u124 124),Z1911,Z1911⟩,⟨Z2990,(R Z6884 u82 82),Z2990,Z2990⟩,⟨Z4038,(R Z7640 u94 94),Z4038,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4134,(R (R Z7712 u94 94) u104 104),(R u65 Z21 65)⟩,⟨Z969,(R Z5140 u96 96),Z969,Z969⟩,⟨(R (R Z2051 u36 36) u38 38),Z5990,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R Z3094 u44 44),(R (R Z6951 u24 24) u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4518 u38 38) u96 96) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1262,(R Z5297 u106 106),Z1262,Z1262⟩,⟨Z2384,(R Z6202 u82 82),Z2384,Z2384⟩,⟨(R u63 Z3268 63),Z7136,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4822 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1396,(R Z5417 u124 124),Z1396,Z1396⟩,⟨(R u113 Z2623 113),Z6490,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3557,(R Z7290 u82 82),Z3557,Z3557⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z4998 u76 76) u112 112),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1627 u24 24),(R (R (R Z5678 u38 38) u102 102) u124 124),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u127 Z2846 127),Z6746,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3793,(R (R Z7522 u24 24) u88 88),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4218 u38 38) u102 102),Z7756,(R u1 Z38 1)⟩,⟨Z1006,(R Z5177 u106 106),Z1006,Z1006⟩,⟨Z2144,(R Z6035 u82 82),Z2144,Z2144⟩,⟨(R u127 Z3166 127),Z7007,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z285,(R (R (R Z4606 u38 38) u102 102) u112 112),Z285,Z285⟩,⟨Z1291,(R Z5336 u112 112),Z1291,Z1291⟩,⟨(R u49 Z2511 49),(R Z6310 u85 85),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3352,(R Z7180 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4884 u106 106),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1412,(R (R Z5523 u38 38) u102 102),Z1412,Z1412⟩,⟨Z2680,Z6562,Z2680,Z2680⟩,⟨Z3617,(R (R Z7319 u24 24) u88 88),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5039 u76 76) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1736 u36 36),(R (R Z5743 u96 96) u112 112),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R Z6793 u24 24) u88 88),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,⟨Z3849,(R (R (R Z7546 u24 24) u88 88) u104 104),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4306 u124 124),Z7837,(R u1 Z92 1)⟩,⟨Z1084,(R (R Z5226 u38 38) u102 102),Z1084,Z1084⟩,⟨(R (R u107 Z2241 107) u111 111),Z6091,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3215,(R (R Z7082 u24 24) u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z335 79),Z4708,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1307,(R Z5361 u124 124),Z1307,Z1307⟩,⟨(R u113 Z2536 113),(R (R Z6361 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3408,(R (R (R Z7214 u24 24) u82 82) u88 88),Z3408,Z3408⟩⟩,⟨⟨Z618,(R Z4924 u76 76),Z618,Z618⟩,⟨(R (R Z1494 u85 85) u94 94),(R (R Z5556 u38 38) u102 102),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u113 Z2743 113),(R Z6630 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3661,(R (R (R Z7409 u24 24) u85 85) u88 88),Z3661,Z3661⟩⟩,⟨⟨(R u79 Z786 79),(R Z5077 u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u100 Z1848 100),(R (R Z5810 u38 38) u102 102),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2958 113),(R Z6835 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3885,Z7577,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4450,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1153 u24 24),(R (R Z5261 u96 96) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2347 u111 111),Z6139,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 Z3247 63),Z7106,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4761 u106 106),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1366,(R Z5390 u106 106),Z1366,Z1366⟩,⟨(R u113 Z2568 113),(R (R Z6398 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3491,(R Z7251 u82 82),Z3491,Z3491⟩⟩,⟨⟨Z690,(R Z4951 u76 76),Z690,Z690⟩,⟨Z1513,(R (R (R Z5623 u38 38) u102 102) u124 124),Z1513,Z1513⟩,⟨Z2794,(R Z6714 u82 82),Z2794,Z2794⟩,⟨Z3746,(R (R Z7504 u24 24) u88 88),Z3746,Z3746⟩⟩,⟨⟨Z922,(R Z5111 u112 112),Z922,Z922⟩,⟨(R Z1920 u102 102),(R (R Z5847 u106 106) u112 112),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z3012 u106 106) u124 124),Z6899,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩,⟨(R Z4058 u76 76),Z7648,(R Z4058 u76 76),(R Z4058 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4154 u38 38) u102 102),(R Z7719 u94 94),(R u65 Z25 65)⟩,⟨Z974,(R (R Z5146 u96 96) u124 124),Z974,Z974⟩,⟨Z2083,Z5998,Z2083,Z2083⟩,⟨Z3124,(R (R Z6957 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R Z244 u85 85),(R (R Z4538 u96 96) u112 112),(R Z244 u85 85),(R Z244 u85 85)⟩,⟨Z1268,Z5311,Z1268,Z1268⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6211 u82 82),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3272 63),(R Z7154 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z471,Z4848,Z471,Z471⟩,⟨Z1400,(R Z5443 u96 96),Z1400,Z1400⟩,⟨(R u113 Z2634 113),(R Z6511 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3578,(R (R Z7296 u85 85) u94 94),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5008 u76 76) u96 96) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1631 u24 24),(R Z5704 u112 112),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u127 Z2852 127),(R Z6751 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3810,(R (R Z7527 u24 24) u88 88),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4248 u124 124),Z7766,(R u1 Z42 1)⟩,⟨(R (R Z1019 u82 82) u88 88),Z5195,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2154,Z6050,Z2154,Z2154⟩,⟨Z3195,(R (R (R Z7039 u24 24) u82 82) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R Z295 u102 102),(R (R (R Z4614 u38 38) u102 102) u124 124),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1295,(R (R Z5343 u38 38) u102 102),Z1295,Z1295⟩,⟨(R u49 Z2524 49),(R Z6319 u85 85),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3365,(R (R Z7198 u82 82) u85 85),Z3365,Z3365⟩⟩,⟨⟨Z512,(R Z4894 u112 112),Z512,Z512⟩,⟨(R (R Z1441 u76 76) u96 96),Z5531,(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩,⟨(R u100 Z2689 100),Z6578,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3632,(R Z7344 u94 94),Z3632,Z3632⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R (R Z5052 u76 76) u112 112) u124 124),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R (R Z1787 u36 36) u43 43),(R (R (R Z5789 u38 38) u102 102) u106 106),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨Z2912,(R (R Z6797 u24 24) u88 88),Z2912,Z2912⟩,⟨Z3860,(R (R (R Z7551 u24 24) u88 88) u104 104),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4354 u112 112),Z7851,(R u65 Z117 65)⟩,⟨Z1094,Z5235,Z1094,Z1094⟩,⟨Z2326,(R Z6103 u82 82),Z2326,Z2326⟩,⟨(R Z3225 u94 94),(R (R Z7086 u24 24) u88 88),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4716 u112 112) u124 124),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1324,(R (R Z5366 u96 96) u106 106),Z1324,Z1324⟩,⟨(R u113 Z2540 113),(R (R Z6367 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3420,(R Z7219 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4935 u76 76) u124 124),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1501,(R (R Z5568 u106 106) u112 112),Z1501,Z1501⟩,⟨Z2768,Z6659,Z2768,Z2768⟩,⟨Z3689,(R (R Z7470 u85 85) u104 104),Z3689,Z3689⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5084 u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R (R Z5814 u38 38) u102 102) u124 124),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2972,Z6842,Z2972,Z2972⟩,⟨Z3994,Z7604,Z3994,Z3994⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4466,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R (R Z1177 u85 85) u88 88),(R Z5267 u96 96),(R (R Z1177 u85 85) u88 88),(R (R Z1177 u85 85) u88 88)⟩,⟨Z2352,Z6159,Z2352,Z2352⟩,⟨(R u127 Z3252 127),Z7112,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z406,(R (R Z4775 u38 38) u102 102),Z406,Z406⟩,⟨Z1375,Z5396,Z1375,Z1375⟩,⟨(R u113 Z2573 113),Z6410,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3498,(R Z7256 u82 82),Z3498,Z3498⟩⟩,⟨⟨Z694,(R Z4963 u76 76),Z694,Z694⟩,⟨Z1517,(R (R (R Z5654 u38 38) u96 96) u102 102),Z1517,Z1517⟩,⟨(R Z2802 u102 102),Z6721,(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3760,(R (R Z7509 u24 24) u88 88),Z3760,Z3760⟩⟩,⟨⟨Z943,(R (R Z5118 u38 38) u102 102),Z943,Z943⟩,⟨Z2016,(R (R Z5869 u112 112) u124 124),Z2016,Z2016⟩,⟨(R Z3016 u106 106),(R (R Z6910 u82 82) u104 104),(R Z3016 u106 106),(R Z3016 u106 106)⟩,⟨(R (R Z4080 u76 76) u96 96),(R Z7672 u104 104),(R (R Z4080 u76 76) u96 96),(R (R Z4080 u76 76) u96 96)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30017 ok30017)
