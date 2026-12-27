import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s28394 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 57349) (lf 57349)) (node (lf 1315106070263562244) (lf 13422297128) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 8634058123378647646346) (lf 122606955888682) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7718199347) (lf 1098969576328790054) (lf 7718199347) (lf 7718199347))) (node (node (lf 900799099506311300) (lf 12215148598) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 32439284441139) (lf 14362968150) (lf 32439284441139) (lf 32439284441139)) (node (lf 1108007568553951430) (lf 945863680263340100) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846119099) (lf 7453376419664914595896) (lf 16846119099) (lf 16846119099))) (node (node (lf 10805715085) (lf 123154966773776) (lf 10805715085) (lf 10805715085)) (node (lf 35737953542169) (lf 117661436018774) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332555800657) (lf 127556167467096) (lf 53332555800657) (lf 53332555800657)) (node (lf 3178765) (lf 115454627168336) (lf 3178765) (lf 3178765))) (node (node (lf 51131384569869) (lf 1135026961187029016) (lf 51131384569869) (lf 51131384569869)) (node (lf 680003) (lf 860278797688422412) (lf 680003) (lf 680003)) (node (lf 1908841) (lf 990866690986868744) (lf 1908841) (lf 1908841)) (lf 3342661))) (node (node (node (lf 1335431) (lf 3391869) (lf 1335431) (lf 1335431)) (node (lf 1035927981061849222) (lf 1135026961187029032) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 131405532717255) (lf 97863783407666) (lf 131405532717255) (lf 131405532717255)) (node (lf 13724936101522781798452) (lf 882798990822244394) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 13624369291) (lf 16912769148) (lf 13624369291) (lf 13624369291)) (node (lf 8929061901273753084066) (lf 131956428636256) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 138003407855819) (lf 945864779774967878) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153060609606975676) (lf 990893079266000952) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14161240211) (lf 981870486713761816) (lf 14161240211) (lf 14161240211)) (node (lf 138001394393259) (lf 1080987069293920352) (lf 138001394393259) (lf 138001394393259)) (node (lf 942187) (lf 1099005867393450088) (lf 942187) (lf 942187)) (lf 3490077)) (node (node (lf 14832345229) (lf 123155772080156) (lf 14832345229) (lf 14832345229)) (node (lf 13758931077) (lf 1004423672578670604) (lf 13758931077) (lf 13758931077)) (node (lf 7315742795) (lf 7231952416195958210572) (lf 7315742795) (lf 7315742795)) (lf 3178833))) (node (node (node (lf 1122437) (lf 13691543576) (lf 1122437) (lf 1122437)) (node (lf 1342130966160039946) (lf 123157382692916) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 1513271053890756624) (lf 1044957721445335096) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 2023639) (lf 9002857882564526833714) (lf 2023639) (lf 2023639))) (node (node (lf 702640716170477700) (lf 138552156905596) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12685058227) (lf 981894682009878580) (lf 12685058227) (lf 12685058227)) (node (lf 1567320846489067548) (lf 122609103208522) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 2023663) (lf 990895278289190972) (lf 2023663) (lf 2023663))) (node (node (lf 12282159251) (lf 14630469656) (lf 12282159251) (lf 12282159251)) (node (lf 68723570860061) (lf 8265105228598277226574) (lf 68723570860061) (lf 68723570860061)) (node (lf 8929278100447367282850) (lf 747672310303211528) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162411)) (node (node (lf 1826977) (lf 981896879422521372) (lf 1826977) (lf 1826977)) (node (lf 8486466157489772093634) (lf 1004411579695415334) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1639378441399517284) (lf 990868890010124300) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3342681))) (node (node (node (lf 13355901063) (lf 1008913529384468508) (lf 13355901063) (lf 13355901063)) (node (lf 11745452199) (lf 138550948364346) (lf 11745452199) (lf 11745452199)) (node (lf 16443482323) (lf 1044957721713770556) (lf 16443482323) (lf 16443482323)) (node (lf 140753999134904) (lf 1098976173398622258) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 11745222791) (lf 702640708586242064) (lf 11745222791) (lf 11745222791)) (node (lf 101717107859607) (lf 8265069188806141919290) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103322218653) (lf 134148203995216) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105585) (lf 909834882237677636) (lf 2105585) (lf 2105585))) (node (node (lf 1269787) (lf 138546787123224) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 860290892048072712) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 828737105475076104) (lf 1892455) (lf 1892455)) (lf 3391803)) (node (node (lf 4362346521) (lf 14630469672) (lf 4362346521) (lf 4362346521)) (node (lf 12175328519692063694914) (lf 122606687453222) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8855513644349823500462) (lf 828753596807315494) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3514795)))) (node (node (node (node (lf 90119) (lf 3506545) (lf 90119) (lf 90119)) (node (lf 30239724199943) (lf 117661166649384) (lf 30239724199943) (lf 30239724199943)) (node (lf 121509793849485) (lf 1004406082942500914) (lf 121509793849485) (lf 121509793849485)) (node (lf 16443662515) (lf 6936777505910978658346) (lf 16443662515) (lf 16443662515))) (node (node (lf 1138699) (lf 1638563) (lf 1138699) (lf 1138699)) (node (lf 63225878470707) (lf 16913105020) (lf 63225878470707) (lf 63225878470707)) (node (lf 9076798001593970114710) (lf 990899676537126980) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926889558125) (lf 891813888537444408) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 3422740499) (lf 112163608985616) (lf 3422740499) (lf 3422740499)) (node (lf 12416639157) (lf 963883583377424462) (lf 12416639157) (lf 12416639157)) (node (lf 106390194929471083827036192) (lf 14966161496) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3326221) (lf 120952453791824) (lf 3326221) (lf 3326221))) (node (node (lf 10478164998020038606860) (lf 981870486713860124) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1728707) (lf 1004406080392364044) (lf 1728707) (lf 1728707)) (node (lf 1621353597059760168) (lf 74774039166984) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3260743))) (node (node (node (lf 1597579) (lf 3408255) (lf 1597579) (lf 1597579)) (node (lf 7046766631) (lf 100067235512366) (lf 7046766631) (lf 7046766631)) (node (lf 999912930287337614) (lf 1099000916571226162) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16443662517) (lf 93465736773674) (lf 16443662517) (lf 16443662517))) (node (node (lf 9887580933094851559428) (lf 963877534721294388) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1482805) (lf 837768491032854580) (lf 1482805) (lf 1482805)) (node (lf 8191345281055680184474) (lf 990900776048754758) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609204125884) (lf 1044936275868319800) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1482899) (lf 98959536488472) (lf 1482899) (lf 1482899)) (node (lf 138001260044443) (lf 981897982155374670) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990885) (lf 6936606350433440595976) (lf 1990885) (lf 1990885)) (lf 3522847)) (node (node (lf 270363) (lf 900818891990007836) (lf 270363) (lf 270363)) (node (lf 56630687948871) (lf 1099000914021089292) (lf 56630687948871) (lf 56630687948871)) (node (lf 7181262891) (lf 828739303156154380) (lf 7181262891) (lf 7181262891)) (lf 3293521))) (node (node (node (lf 1613957) (lf 117660831105048) (lf 1613957) (lf 1613957)) (node (lf 129205167055019) (lf 12214337590) (lf 129205167055019) (lf 129205167055019)) (node (lf 12470512453668972421186) (lf 882810542942093372) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577781975) (lf 9002902918560800620594) (lf 16577781975) (lf 16577781975))) (node (node (lf 918820095354028164) (lf 981902379597906006) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 134702859493557) (lf 963882482523619380) (lf 134702859493557) (lf 134702859493557)) (node (lf 123709890977949) (lf 122609103372362) (lf 123709890977949) (lf 123709890977949)) (node (lf 1958079) (lf 945859281747066940) (lf 1958079) (lf 1958079))) (node (node (lf 14429905047) (lf 98960341893144) (lf 14429905047) (lf 14429905047)) (node (lf 68723570810909) (lf 9298167937122211463254) (lf 68723570810909) (lf 68723570810909)) (node (lf 7047258181) (lf 747672312182259720) (lf 7047258181) (lf 7047258181)) (lf 3326251)) (node (node (lf 1826971) (lf 9298122869240100470812) (lf 1826971) (lf 1826971)) (node (lf 8486466157489704943750) (lf 122606687223846) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584210991) (lf 1044912086343942156) (lf 7584210991) (lf 7584210991)) (lf 3490139))) (node (node (node (lf 13745036271621) (lf 1335336) (lf 13745036271621) (lf 13745036271621)) (node (lf 16040452263) (lf 14362001472) (lf 16040452263) (lf 16040452263)) (node (lf 2007251) (lf 1098983325056270396) (lf 2007251) (lf 2007251)) (node (lf 2056315) (lf 7231970454783723536440) (lf 2056315) (lf 2056315))) (node (node (lf 1187857) (lf 85771570872336) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925158) (lf 13691846720) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103053652125) (lf 122609640079442) (lf 139103053652125) (lf 139103053652125)) (node (lf 3187075) (lf 990899676335702084) (lf 3187075) (lf 3187075))) (node (node (lf 6107389979) (lf 123158724870168) (lf 6107389979) (lf 6107389979)) (node (lf 516143) (lf 1004410478170505224) (lf 516143) (lf 516143)) (node (lf 7986798663) (lf 846751502105542664) (lf 7986798663) (lf 7986798663)) (lf 3375425)) (node (node (lf 6510092321) (lf 819754091852234792) (lf 6510092321) (lf 6510092321)) (node (lf 120410416455883) (lf 1004400584847409194) (lf 120410416455883) (lf 120410416455883)) (node (lf 70926084186193) (lf 846767994779959334) (lf 70926084186193) (lf 70926084186193)) (lf 3178857)))) (node (node (node (node (lf 9518817189505810874372) (lf 3228021) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 10847144912193109426215) (lf 113263388508200) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 112713499443340) (lf 1004411580500721714) (lf 112713499443340) (lf 112713499443340)) (node (lf 16846315699) (lf 7231952432688632627242) (lf 16846315699) (lf 16846315699))) (node (node (lf 2885902347) (lf 13825761358) (lf 2885902347) (lf 2885902347)) (node (lf 11289920815357093109778) (lf 138552290541646) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 1794139) (lf 107764958199876) (lf 1794139) (lf 1794139)) (node (lf 68726792364093) (lf 909828287046959160) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10109185075051814371347) (lf 1008916277358231568) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 33539064422427) (lf 1135020369217814606) (lf 33539064422427) (lf 33539064422427)) (node (lf 1153045214564941984) (lf 1044957723861254236) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3490065) (lf 1044956066809086032) (lf 3490065) (lf 3490065))) (node (node (lf 14832345243) (lf 98966515908636) (lf 14832345243) (lf 14832345243)) (node (lf 1459221259480481796) (lf 1004411577950584844) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 132506789404873) (lf 6789149493632830849036) (lf 132506789404873) (lf 132506789404873)) (lf 3195211))) (node (node (node (lf 1089541) (lf 963877532305375248) (lf 1089541) (lf 1089541)) (node (lf 3825541129) (lf 123156980039726) (lf 3825541129) (lf 3825541129)) (node (lf 62128917192783) (lf 909832140437930040) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007269) (lf 828760193340211250) (lf 2007269) (lf 2007269))) (node (node (lf 1206980094170578948) (lf 13691846851) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 64325524299827) (lf 927840484519837748) (lf 64325524299827) (lf 64325524299827)) (node (lf 1810525) (lf 108858899685446) (lf 1810525) (lf 1810525)) (node (lf 2105591) (lf 8560172059089269456956) (lf 2105591) (lf 2105591))) (node (node (lf 1482885) (lf 12080021528) (lf 1482885) (lf 1482885)) (node (lf 9224227824150619963546) (lf 1008923977966157910) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990887) (lf 7748263089678137262088) (lf 1990887) (lf 1990887)) (lf 3260709)) (node (node (lf 221207) (lf 9297996768450533867548) (lf 221207) (lf 221207)) (node (lf 12027736550504384708614) (lf 1004400584578973734) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846250155) (lf 846753701665669132) (lf 16846250155) (lf 16846250155)) (lf 3227987))) (node (node (node (lf 4765048839) (lf 138551552344088) (lf 4765048839) (lf 4765048839)) (node (lf 1053937981793255562) (lf 123157516910646) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 102158438020456222074355730) (lf 1004413780195098684) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577896633) (lf 97862441107506) (lf 16577896633) (lf 16577896633))) (node (node (lf 5301739535) (lf 1135024766928781398) (lf 5301739535) (lf 5301739535)) (node (lf 1499191) (lf 7896134304032744914996) (lf 1499191) (lf 1499191)) (node (lf 139103053766861) (lf 122609640030288) (lf 139103053766861) (lf 139103053766861)) (node (lf 8658067553) (lf 103361341489212) (lf 8658067553) (lf 8658067553))) (node (node (lf 48930482233353) (lf 981883680853491736) (lf 48930482233353) (lf 48930482233353)) (node (lf 139100906021045) (lf 122608163479612) (lf 139100906021045) (lf 139100906021045)) (node (lf 893029) (lf 801715505831755784) (lf 893029) (lf 893029)) (lf 3522863)) (node (node (lf 1564815) (lf 12080021544) (lf 1564815) (lf 1564815)) (node (lf 128106595131529) (lf 122606687289382) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175194343) (lf 6789203551122010554406) (lf 16175194343) (lf 16175194343)) (lf 3277149))) (node (node (node (lf 9739988966106397196292) (lf 13423108136) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16174669969) (lf 1671368) (lf 16174669969) (lf 16174669969)) (node (lf 2007237) (lf 1004411581708681284) (lf 2007237) (lf 2007237)) (node (lf 16980599027) (lf 846777890921480248) (lf 16980599027) (lf 16980599027))) (node (node (lf 10035389073414974177288) (lf 927820693310341136) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1515577) (lf 131954818023488) (lf 1515577) (lf 1515577)) (node (lf 778331) (lf 1044957723190165586) (lf 778331) (lf 778331)) (node (lf 3285391) (lf 945863679793578052) (lf 3285391) (lf 3285391))) (node (node (lf 14698127515) (lf 119860458373144) (lf 14698127515) (lf 14698127515)) (node (lf 11806208975238779568160) (lf 74773166751752) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15638257863) (lf 8560136001704948105224) (lf 15638257863) (lf 15638257863)) (lf 3506497)) (node (node (lf 123156108116112) (lf 927840484519739432) (lf 123156108116112) (lf 123156108116112)) (node (lf 129206375243915) (lf 1004410480452206634) (lf 129206375243915) (lf 129206375243915)) (node (lf 16175194345) (lf 9002857875967457067046) (lf 16175194345) (lf 16175194345)) (lf 3309929)))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (node (lf 127005875364007) (lf 138552156323880) (lf 127005875364007) (lf 127005875364007)) (node (lf 1695823) (lf 105015306551346) (lf 1695823) (lf 1695823)) (node (lf 1675407238955417700) (lf 828755797172748330) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 11476770955) (lf 14631329882) (lf 11476770955) (lf 11476770955)) (node (lf 133603213615283) (lf 138552827412566) (lf 133603213615283) (lf 133603213615283)) (node (lf 104576584825608357357961242) (lf 1098986069003329604) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245757) (lf 101162318168120) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1728659) (lf 8265105194513416765456) (lf 1728659) (lf 1728659)) (node (lf 94905178124558541550600218) (lf 1135024767264325718) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942181) (lf 1099000919389798492) (lf 942181) (lf 942181)) (node (lf 3424537) (lf 1099005860212703312) (lf 3424537) (lf 3424537))) (node (node (lf 12684894365) (lf 13691486236) (lf 12684894365) (lf 12684894365)) (node (lf 125907840344261) (lf 1004418175020449804) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241481) (lf 6936777489418304241676) (lf 15638241481) (lf 15638241481)) (lf 3342667))) (node (node (node (lf 106501) (lf 1335320) (lf 106501) (lf 106501)) (node (lf 1400875) (lf 13423247412) (lf 1400875) (lf 1400875)) (node (lf 1513271053890756686) (lf 105015709204536) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2023543) (lf 7231970451485188653106) (lf 2023543) (lf 2023543))) (node (node (lf 112710479093899) (lf 123158725419104) (lf 112710479093899) (lf 112710479093899)) (node (lf 7852236853) (lf 1080962874132135988) (lf 7852236853) (lf 7852236853)) (node (lf 68725987057693) (lf 122609103142986) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056439) (lf 8560181066288524214332) (lf 2056439) (lf 2056439))) (node (node (lf 5838675991) (lf 1638424) (lf 5838675991) (lf 5838675991)) (node (lf 35738222026781) (lf 1080983771027472474) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925315) (lf 630578721870413832) (lf 1925315) (lf 1925315)) (lf 3211559)) (node (node (lf 1319067) (lf 981894680399265820) (lf 1319067) (lf 1319067)) (node (lf 127008023060679) (lf 1004406082137194534) (lf 127008023060679) (lf 127008023060679)) (node (lf 13429788193594314408036) (lf 882782498147827724) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3211609))) (node (node (node (lf 13355786375) (lf 837759151358033948) (lf 13355786375) (lf 13355786375)) (node (lf 25841409253391) (lf 13691732026) (lf 25841409253391) (lf 25841409253391)) (node (lf 16309248211) (lf 122608163684412) (lf 16309248211) (lf 16309248211)) (node (lf 16443580601) (lf 1098976173398556722) (lf 16443580601) (lf 16443580601))) (node (node (lf 11745239183) (lf 1135026963804553306) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730989123407757334) (lf 963880283634581558) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980386013) (lf 122610311200848) (lf 16980386013) (lf 16980386013)) (node (lf 8657838145) (lf 9003056046445689634876) (lf 8657838145) (lf 8657838145))) (node (node (lf 10330573028833030774806) (lf 109963377033240) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 138551150198964) (lf 1004396184519131144) (lf 138551150198964) (lf 138551150198964)) (node (lf 16443580645) (lf 828737103596027912) (lf 16443580645) (lf 16443580645)) (lf 3359031)) (node (node (lf 2214830097) (lf 1638440) (lf 2214830097) (lf 2214830097)) (node (lf 1044945627757707400) (lf 1044926379995160614) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943791) (lf 7231952430489609371686) (lf 16040943791) (lf 16040943791)) (lf 3408225))) (node (node (node (lf 110510650499207) (lf 11678277678) (lf 110510650499207) (lf 110510650499207)) (node (lf 16107552912) (lf 15034024032) (lf 16107552912) (lf 16107552912)) (node (lf 65426915254343) (lf 107757508788287) (lf 65426915254343) (lf 65426915254343)) (node (lf 16846315739) (lf 882806687403638840) (lf 16846315739) (lf 16846315739))) (node (node (lf 9731956877) (lf 13422952464) (lf 9731956877) (lf 9731956877)) (node (lf 35737953558569) (lf 131955086458944) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827035) (lf 1099000918718709842) (lf 1827035) (lf 1827035)) (node (lf 3178761) (lf 945864778902536262) (lf 3178761) (lf 3178761))) (node (node (lf 14698111115) (lf 1008923970718318616) (lf 14698111115) (lf 14698111115)) (node (lf 11806492703664705568800) (lf 74774039224328) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577781959) (lf 882780299661443080) (lf 16577781959) (lf 16577781959)) (lf 3195205)) (node (node (lf 6778429481) (lf 1080962874132037672) (lf 6778429481) (lf 6778429481)) (node (lf 129207314768011) (lf 105014769680426) (lf 129207314768011) (lf 129207314768011)) (node (lf 7986913395) (lf 91265371340838) (lf 7986913395) (lf 7986913395)) (lf 3244397))))) (node (node (node (node (node (lf 90117) (lf 3375473) (lf 90117) (lf 90117)) (node (lf 160535408967684) (lf 13690732584) (lf 160535408967684) (lf 160535408967684)) (node (lf 8634058124478159274122) (lf 1099000916034355242) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577896691) (lf 8560280133385698639910) (lf 16577896691) (lf 16577896691))) (node (node (lf 109960357789828) (lf 12483584058) (lf 109960357789828) (lf 109960357789828)) (node (lf 32439150206995) (lf 14631403610) (lf 32439150206995) (lf 32439150206995)) (node (lf 999917328870719638) (lf 1004418178778546244) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9298289549712696230074) (lf 891813886658396216) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10805715081) (lf 131951059927056) (lf 10805715081) (lf 10805715081)) (node (lf 31339638497305) (lf 119860459274330) (lf 31339638497305) (lf 31339638497305)) (node (lf 70925010280529) (lf 127558314950744) (lf 70925010280529) (lf 70925010280529)) (node (lf 3195149) (lf 990907372917112912) (lf 3195149) (lf 3195149))) (node (node (lf 10478020867438799962124) (lf 1135030259721961496) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1614019) (lf 1004393985764278284) (lf 1614019) (lf 1614019)) (node (lf 62129454243881) (lf 1044909887320621064) (lf 62129454243881) (lf 62129454243881)) (lf 3162439))) (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 1080987063388209192) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113813078204559) (lf 122607492759602) (lf 113813078204559) (lf 113813078204559)) (node (lf 1675407238955302964) (lf 93464394596394) (lf 1675407238955302964) (lf 1675407238955302964))) (node (node (lf 13624500363) (lf 98966985769012) (lf 13624500363) (lf 13624500363)) (node (lf 8929043885775664726162) (lf 138553498501216) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 120410684874907) (lf 1004418178912763974) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445872513900345000124) (lf 1044936275599753272) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14161436819) (lf 1008892084880637976) (lf 14161436819) (lf 14161436819)) (node (lf 138001394393243) (lf 1135030264822464608) (lf 138001394393243) (lf 138001394393243)) (node (lf 13060808272824844976194) (lf 134148204101727) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3359007)) (node (node (lf 14832607389) (lf 131951865233436) (lf 14832607389) (lf 14832607389)) (node (lf 125907840311429) (lf 1044957718492545036) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315742763) (lf 7305739392490930634764) (lf 7315742763) (lf 7315742763)) (lf 3211601))) (node (node (node (lf 13221568645) (lf 13691805720) (lf 13221568645) (lf 13221568645)) (node (lf 1342130966965346314) (lf 131953475846196) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 1728595) (lf 101162318291000) (lf 1728595) (lf 1728595)) (node (lf 2023607) (lf 882803388868755506) (lf 2023607) (lf 2023607))) (node (node (lf 7526974222789667537028) (lf 963883583041880142) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 134702859460787) (lf 1008916279774150708) (lf 134702859460787) (lf 134702859460787)) (node (lf 15101305051) (lf 990902975072010314) (lf 15101305051) (lf 15101305051)) (node (lf 2023647) (lf 1044938474622943292) (lf 2023647) (lf 2023647))) (node (node (lf 14429642899) (lf 15033171992) (lf 14429642899) (lf 14429642899)) (node (lf 35738221977629) (lf 8265123242996786741326) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876069) (lf 747672310840082440) (lf 1876069) (lf 1876069)) (lf 3195179)) (node (node (lf 1269911) (lf 1008918477186793500) (lf 1269911) (lf 1269911)) (node (lf 7896134315035445444742) (lf 909832139229970470) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1639378441600868452) (lf 1044912086343876620) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3359067))) (node (node (node (lf 13356032135) (lf 1080953531236483100) (lf 13356032135) (lf 13356032135)) (node (lf 11745452175) (lf 1638464) (lf 11745452175) (lf 11745452175)) (node (lf 1810643) (lf 105015977803836) (lf 1810643) (lf 1810643)) (node (lf 135256306679992) (lf 9003001997752602951730) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 13892706439) (lf 9663873040) (lf 13892706439) (lf 13892706439)) (node (lf 135802102669479) (lf 9298140900131284402234) (lf 135802102669479) (lf 135802102669479)) (node (lf 16980353229) (lf 134155384815696) (lf 16980353229) (lf 16980353229)) (node (lf 2105569) (lf 909834882774548548) (lf 2105569) (lf 2105569))) (node (node (lf 3959660571) (lf 13691846680) (lf 3959660571) (lf 3959660571)) (node (lf 532543) (lf 1004406080123928584) (lf 532543) (lf 532543)) (node (lf 7047274567) (lf 9002839845076273135624) (lf 7047274567) (lf 7047274567)) (lf 3506491)) (node (node (lf 6509830169) (lf 15033172008) (lf 6509830169) (lf 6509830169)) (node (lf 12175256455500754599946) (lf 1098983323579875366) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1974385) (lf 8560118003799113007142) (lf 1974385) (lf 1974385)) (lf 3539297)))) (node (node (node (node (lf 155655) (lf 3539313) (lf 155655) (lf 155655)) (node (lf 56628540203047) (lf 123158724870184) (lf 56628540203047) (lf 56628540203047)) (node (lf 121509793800333) (lf 882810542271004722) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577880275) (lf 801734197529428010) (lf 16577880275) (lf 16577880275))) (node (node (lf 2885787659) (lf 1638595) (lf 2885787659) (lf 2885787659)) (node (lf 11289668611578937106450) (lf 117661569302606) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 53332287348761) (lf 1004423676336767044) (lf 53332287348761) (lf 53332287348761)) (node (lf 68727329366109) (lf 909828285167910968) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5570224147) (lf 927851484065415184) (lf 5570224147) (lf 5570224147)) (node (lf 12416630964) (lf 981897981886939214) (lf 12416630964) (lf 12416630964)) (node (lf 140752589668572) (lf 134153237332056) (lf 140752589668572) (lf 140752589668572)) (node (lf 3375377) (lf 127550328864848) (lf 3375377) (lf 3375377))) (node (node (lf 10478164998020239958028) (lf 1008892084880736284) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1613893) (lf 882810539720867852) (lf 1613893) (lf 1613893)) (node (lf 1621357445551800360) (lf 8560280116893024223240) (lf 1621357445551800360) (lf 1621357445551800360)) (lf 3293511))) (node (node (node (lf 1335443) (lf 3506559) (lf 1335443) (lf 1335443)) (node (lf 31338833174537) (lf 102266258800686) (lf 31338833174537) (lf 31338833174537)) (node (lf 1071978770998050958) (lf 882810542673657912) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16980549861) (lf 1098971775352045610) (lf 16980549861) (lf 16980549861))) (node (node (lf 9887580933094851559428) (lf 102265520652346) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3825639475) (lf 9297996781644673400884) (lf 3825639475) (lf 3825639475)) (node (lf 9224371956933029675162) (lf 1004423676470984774) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056879) (lf 9003056044246666379320) (lf 1056879) (lf 1056879))) (node (node (lf 12147990661) (lf 13422100504) (lf 12147990661) (lf 12147990661)) (node (lf 7010609527555859234970) (lf 1008919579919646798) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876163) (lf 7231754255613330292744) (lf 1876163) (lf 1876163)) (lf 3178789)) (node (node (lf 270359) (lf 9297969746852769595420) (lf 270359) (lf 270359)) (node (lf 12027736550504854511682) (lf 860280998456541222) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040943819) (lf 8560117989505461846028) (lf 16040943819) (lf 16040943819)) (lf 3342673))) (node (node (node (lf 1105927) (lf 119859854393368) (lf 1105927) (lf 1105927)) (node (lf 129204361715851) (lf 13423263798) (lf 129204361715851) (lf 129204361715851)) (node (lf 12470404365078690807826) (lf 882808887433527356) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577781943) (lf 909824987169898546) (lf 16577781943) (lf 16577781943))) (node (node (lf 918820095555379332) (lf 1008923975214694486) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16443187381) (lf 1008918478797406260) (lf 16443187381) (lf 16443187381)) (node (lf 14832853197) (lf 1098989367538212938) (lf 14832853197) (lf 14832853197)) (node (lf 9445859000902036996286) (lf 8560235109484052758588) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 963870385950048390) (lf 109963242799128) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11658900736126696767540) (lf 8855446081551400173658) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 860261) (lf 6936741458422261956616) (lf 860261) (lf 860261)) (lf 3359023)) (node (node (lf 1237135) (lf 9298167905236374257692) (lf 1237135) (lf 1237135)) (node (lf 128106595147973) (lf 945860936248999974) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927727) (lf 6789167522324991524902) (lf 7449927727) (lf 7449927727)) (lf 3178845))) (node (node (node (lf 22541666164741) (lf 98966985670696) (lf 22541666164741) (lf 22541666164741)) (node (lf 16040452239) (lf 15033172032) (lf 16040452239) (lf 16040452239)) (node (lf 16443482309) (lf 1098981670956818492) (lf 16443482309) (lf 16443482309)) (node (lf 8389615707) (lf 7305757431078695960632) (lf 8389615707) (lf 8389615707))) (node (node (lf 44531361898509) (lf 702640711002193936) (lf 44531361898509) (lf 44531361898509)) (node (lf 9076653869361651925142) (lf 113263120072768) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9298167940976811278492) (lf 990907373118521426) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 3219847) (lf 1044942872669454404) (lf 3219847) (lf 3219847))) (node (node (lf 10537361555) (lf 131954818023448) (lf 10537361555) (lf 10537361555)) (node (lf 1564859) (lf 1004411577682149384) (lf 1564859) (lf 1564859)) (node (lf 6912794663) (lf 7748479262460251439112) (lf 6912794663) (lf 6912794663)) (lf 3408193)) (node (node (lf 10805813393) (lf 98960341893160) (lf 10805813393) (lf 10805813393)) (node (lf 129206509478091) (lf 860288695306485802) (lf 129206509478091) (lf 129206509478091)) (node (lf 111225898279995991999184976) (lf 846767995316830246) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3211625)))) (node (node (node (node (lf 1106053) (lf 3277173) (lf 1106053) (lf 1106053)) (node (lf 10847144907794660253702) (lf 117661435084840) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 120960038027404) (lf 1004413779524010034) (lf 120960038027404) (lf 120960038027404)) (node (lf 16309182643) (lf 828755795293700138) (lf 16309182643) (lf 16309182643))) (node (node (lf 5033517067) (lf 13826023502) (lf 5033517067) (lf 5033517067)) (node (lf 102816619602099) (lf 119861129461846) (lf 102816619602099) (lf 102816619602099)) (node (lf 51133398278219) (lf 107759388057668) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658288700) (lf 101160975990840) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1237139) (lf 1080973871396290576) (lf 1237139) (lf 1237139)) (node (lf 32439015923739) (lf 981902379933450326) (lf 32439015923739) (lf 32439015923739)) (node (lf 140752589668512) (lf 120953527591004) (lf 140752589668512) (lf 140752589668512)) (node (lf 3522833) (lf 120953527566416) (lf 3522833) (lf 3522833))) (node (node (lf 103914386186381) (lf 100066027552796) (lf 103914386186381) (lf 103914386186381)) (node (lf 1459221259480481796) (lf 1004413776973873164) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15638257865) (lf 747674509326467084) (lf 15638257865) (lf 15638257865)) (lf 3244363))) (node (node (node (lf 872488965) (lf 107212852920344) (lf 872488965) (lf 872488965)) (node (lf 7046897705) (lf 100067638165556) (lf 7046897705) (lf 7046897705)) (node (lf 53331750412305) (lf 1004413779926663224) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443547829) (lf 828760193877082162) (lf 16443547829) (lf 16443547829))) (node (node (lf 1206980094371930116) (lf 117661167280214) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 7852171315) (lf 963869282075672628) (lf 7852171315) (lf 7852171315)) (node (lf 68725987057755) (lf 122608834936902) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105583) (lf 882808888305942588) (lf 2105583) (lf 2105583))) (node (node (lf 98966516678788) (lf 12214255640) (lf 98966516678788) (lf 98966516678788)) (node (lf 9224227823600260169882) (lf 1080981572004216918) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892547) (lf 630578720528236552) (lf 1892547) (lf 1892547)) (lf 3309861)) (node (node (lf 221199) (lf 109961632284700) (lf 221199) (lf 221199)) (node (lf 118211393167559) (lf 860288695038050342) (lf 118211393167559) (lf 118211393167559)) (node (lf 15772246187) (lf 8560136003903971360780) (lf 15772246187) (lf 15772246187)) (lf 3277139))) (node (node (node (lf 9597689991) (lf 10940022812) (lf 9597689991) (lf 9597689991)) (node (lf 1053944578863022218) (lf 131953610063926) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14698602707) (lf 122608163618876) (lf 14698602707) (lf 14698602707)) (node (lf 16577798329) (lf 990889780731052082) (lf 16577798329) (lf 16577798329))) (node (node (lf 5301985295) (lf 1008926174237950042) (lf 5301985295) (lf 5301985295)) (node (lf 31339772796967) (lf 8265069185507607035956) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733389981) (lf 6376063056) (lf 121510733389981) (lf 121510733389981)) (node (lf 8658067521) (lf 1098981670956761148) (lf 8658067521) (lf 8658067521))) (node (node (lf 48932092846089) (lf 1008905279020367896) (lf 48932092846089) (lf 48932092846089)) (node (lf 139100906021021) (lf 107764958093380) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852564549) (lf 9002812823478508863496) (lf 7852564549) (lf 7852564549)) (lf 3162419)) (node (node (lf 1826959) (lf 12214255656) (lf 1826959) (lf 1826959)) (node (lf 127556839325892) (lf 990896932522786854) (lf 127556839325892) (lf 127556839325892)) (node (lf 16175194319) (lf 6936777503711955402790) (lf 16175194319) (lf 16175194319)) (lf 3293533))) (node (node (node (lf 9740061023700435124228) (lf 13691543592) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1425552) (lf 13826064462) (lf 1425552) (lf 1425552)) (node (lf 134155184259268) (lf 909834889686761540) (lf 134155184259268) (lf 134155184259268)) (node (lf 16980599019) (lf 8560136028093227171896) (lf 16980599019) (lf 16980599019))) (node (node (lf 10035389081661512728588) (lf 1008885487810969616) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 35737953558581) (lf 138551887888448) (lf 35737953558581) (lf 35737953558581)) (node (lf 778327) (lf 115455969452114) (lf 778327) (lf 778327)) (node (lf 3293443) (lf 990899676335767620) (lf 3293443) (lf 3293443))) (node (node (lf 12550627475) (lf 123158993305624) (lf 12550627475) (lf 12550627475)) (node (lf 11806492703664705601592) (lf 122604674023432) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15638257831) (lf 846751503984590856) (lf 15638257831) (lf 15638257831)) (lf 3522881)) (node (node (lf 1368227) (lf 963869282075574312) (lf 1368227) (lf 1368227)) (node (lf 129207314800843) (lf 1004411579963850794) (lf 129207314800843) (lf 129207314800843)) (node (lf 17248952553) (lf 882796791798988838) (lf 17248952553) (lf 17248952553)) (lf 3342697)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 819750800901554310) (lf 1008919572671741992) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535523139655) (lf 122607492595762) (lf 44535523139655) (lf 44535523139655)) (node (lf 13724936101522781798452) (lf 8560136020396645777450) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 13624254603) (lf 15033720928) (lf 13624254603) (lf 13624254603)) (node (lf 102816619585683) (lf 123159932829786) (lf 102816619585683) (lf 102816619585683)) (node (lf 104576584825608357357895706) (lf 1099000917779185732) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067049149) (lf 1098979471933440056) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12013723795) (lf 8265123208911926280208) (lf 12013723795) (lf 12013723795)) (node (lf 103916399648939) (lf 1008926176720978010) (lf 103916399648939) (lf 103916399648939)) (node (lf 876647) (lf 127550597431391) (lf 876647) (lf 876647)) (node (lf 3490073) (lf 134148204101712) (lf 3490073) (lf 3490073))) (node (node (lf 14832378013) (lf 113260167282716) (lf 14832378013) (lf 14832378013)) (node (lf 15369576645) (lf 105012756414476) (lf 15369576645) (lf 15369576645)) (node (lf 16175145161) (lf 801717704855011340) (lf 16175145161) (lf 16175145161)) (lf 3359055))) (node (node (node (lf 4630618117) (lf 1597464) (lf 4630618117) (lf 4630618117)) (node (lf 58827831894059) (lf 13691682868) (lf 58827831894059) (lf 58827831894059)) (node (lf 1513262256791076880) (lf 122607895248952) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 7986667575) (lf 846774591849726002) (lf 7986667575) (lf 7986667575))) (node (node (lf 86321394720901) (lf 117661435977814) (lf 86321394720901) (lf 86321394720901)) (node (lf 11363716799950966136882) (lf 1135006070465888308) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1567320846489067610) (lf 1004418179181199434) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 2056431) (lf 909830484728037436) (lf 2056431) (lf 2056431))) (node (node (lf 3691175955) (lf 1671192) (lf 3691175955) (lf 3691175955)) (node (lf 68723839311931) (lf 1135026966556016730) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925283) (lf 9002641686692668473352) (lf 1925283) (lf 1925283)) (lf 3309863)) (node (node (lf 1319063) (lf 1008916278163537948) (lf 1319063) (lf 1319063)) (node (lf 118210990497927) (lf 882810541465698342) (lf 118210990497927) (lf 118210990497927)) (node (lf 13429788193594314408036) (lf 891789697402585100) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3227993))) (node (node (node (lf 11208351879) (lf 89620667170844) (lf 11208351879) (lf 11208351879)) (node (lf 61026049810471) (lf 113262180548666) (lf 61026049810471) (lf 61026049810471)) (node (lf 14698569875) (lf 990896933999181884) (lf 14698569875) (lf 14698569875)) (node (lf 17248886969) (lf 945853784188928050) (lf 17248886969) (lf 17248886969))) (node (node (lf 13892722831) (lf 1135026965952036954) (lf 13892722831) (lf 13892722831)) (node (lf 101717107957927) (lf 1008916279908368438) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101304989) (lf 127558314950736) (lf 15101304989) (lf 15101304989)) (node (lf 2105597) (lf 1098981670956924988) (lf 2105597) (lf 2105597))) (node (node (lf 10330573028832560988168) (lf 13422297112) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1135011022429913244) (lf 1004400582565707784) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 15638241477) (lf 828737104132898824) (lf 15638241477) (lf 15638241477)) (lf 3424567)) (node (node (lf 4362346525) (lf 1671208) (lf 4362346525) (lf 4362346525)) (node (lf 127556839325832) (lf 1044957720237375526) (lf 127556839325832) (lf 127556839325832)) (node (lf 16040911055) (lf 7305739406784581795878) (lf 16040911055) (lf 16040911055)) (lf 3440993))) (node (node (node (lf 110510650499205) (lf 12080930868) (lf 110510650499205) (lf 110510650499205)) (node (lf 16107552912) (lf 16107765872) (lf 16107552912) (lf 16107552912)) (node (lf 48934106488855) (lf 107758515519556) (lf 48934106488855) (lf 48934106488855)) (node (lf 16846315707) (lf 882806687940509752) (lf 16846315707) (lf 16846315707))) (node (node (lf 9731956873) (lf 13691387920) (lf 9731956873) (lf 9731956873)) (node (lf 35737953558553) (lf 1135024762163740736) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827031) (lf 120959097602136) (lf 1827031) (lf 1827031)) (node (lf 3211529) (lf 108857557385286) (lf 3211529) (lf 3211529))) (node (node (lf 14698373275) (lf 1080981565829988376) (lf 14698373275) (lf 14698373275)) (node (lf 565315) (lf 122604674187272) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 891787498379329544) (lf 16577781927) (lf 16577781927)) (lf 3227973)) (node (node (lf 160532187643908) (lf 1135006070465789992) (lf 160532187643908) (lf 160532187643908)) (node (lf 8634058124478226456770) (lf 122606955724842) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7852679251) (lf 990883183661285414) (lf 7852679251) (lf 7852679251)) (lf 3260781))))) (node (node (node (node (node (lf 155653) (lf 3457393) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 13691846696) (lf 1368103) (lf 1368103)) (node (lf 121509793849541) (lf 860288695843356722) (lf 121509793849541) (lf 121509793849541)) (node (lf 16846332147) (lf 1044926380263669798) (lf 16846332147) (lf 16846332147))) (node (node (lf 109960827576454) (lf 1335360) (lf 109960827576454) (lf 109960827576454)) (node (lf 63225878454323) (lf 15034056800) (lf 63225878454323) (lf 63225878454323)) (node (lf 1108007568553951382) (lf 107758515585092) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2072701) (lf 891813887195267128) (lf 2072701) (lf 2072701))) (node (node (lf 720655664502898824) (lf 138548129792016) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 35737953443865) (lf 123158994157664) (lf 35737953443865) (lf 35737953443865)) (node (lf 106390194929471084095537184) (lf 12818677848) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3244301) (lf 1044950569250865232) (lf 3244301) (lf 3244301))) (node (node (lf 10478164998020239958042) (lf 10469310492) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1630403) (lf 1004400582834143244) (lf 1630403) (lf 1630403)) (node (lf 1621357445551800420) (lf 74774039101448) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3211591))) (node (node (node (lf 1204363) (lf 3359103) (lf 1204363) (lf 1204363)) (node (lf 3825541159) (lf 1135030259721961512) (lf 3825541159) (lf 3825541159)) (node (lf 131405532717199) (lf 1098983324385181746) (lf 131405532717199) (lf 131405532717199)) (node (lf 16980549875) (lf 990885382684540970) (lf 16980549875) (lf 16980549875))) (node (node (lf 7453250302387237781643) (lf 107214463828020) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8929061900174174208146) (lf 138554572243056) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 138003407790235) (lf 108858027212870) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153060609606779068) (lf 101162318233656) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 12147990675) (lf 1134992876326060056) (lf 12147990675) (lf 12147990675)) (node (lf 102816351084699) (lf 1135039060915486832) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892581) (lf 134155384815724) (lf 1892581) (lf 1892581)) (lf 3408159)) (node (node (lf 121508719730829) (lf 138548935098396) (lf 121508719730829) (lf 121508719730829)) (node (lf 8412634141899923931268) (lf 76973062479884) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449960523) (lf 7453313345080875483148) (lf 7449960523) (lf 7449960523)) (lf 3244369))) (node (node (node (lf 1155205) (lf 113262784528408) (lf 1155205) (lf 1155205)) (node (lf 10994736881380318601226) (lf 138550545711156) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 63228026216531) (lf 1098983324787834936) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880279) (lf 9002893911361545863218) (lf 16577880279) (lf 16577880279))) (node (node (lf 918813498284261508) (lf 1008919577168183374) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16443154611) (lf 1135017069340753972) (lf 16443154611) (lf 16443154611)) (node (lf 123709890977997) (lf 1004423676739420234) (lf 123709890977997) (lf 123709890977997)) (node (lf 2023615) (lf 103361341423676) (lf 2023615) (lf 2023615))) (node (node (lf 12282159239) (lf 16107044888) (lf 12282159239) (lf 12282159239)) (node (lf 68723839311925) (lf 9298167932724164952142) (lf 68723839311925) (lf 68723839311925)) (node (lf 7315726437) (lf 8117315064743311228936) (lf 7315726437) (lf 7315726437)) (lf 3244331)) (node (node (lf 1269903) (lf 1135019266753396764) (lf 1269903) (lf 1269903)) (node (lf 8486430125394151096454) (lf 1004413778718703654) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1957999) (lf 76973062357004) (lf 1957999) (lf 1957999)) (lf 3391835))) (node (node (node (lf 7305658333200028598407) (lf 1134996726765027356) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16040452267) (lf 1671232) (lf 16040452267) (lf 16040452267)) (node (lf 16443400389) (lf 103361341546556) (lf 16443400389) (lf 16443400389)) (node (lf 140753999036600) (lf 9003056040948131495986) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 13892968591) (lf 79169132363792) (lf 13892968591) (lf 13892968591)) (node (lf 100617327796375) (lf 9298167921729048674362) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832738461) (lf 115461539430482) (lf 14832738461) (lf 14832738461)) (node (lf 17248952545) (lf 945863679390908484) (lf 17248952545) (lf 17248952545))) (node (node (lf 6107144219) (lf 113263120072728) (lf 6107144219) (lf 6107144219)) (node (lf 516155) (lf 882810539452432392) (lf 516155) (lf 516155)) (node (lf 7047274535) (lf 7231970428395444469768) (lf 7047274535) (lf 7047274535)) (lf 3277117)) (node (node (lf 4362346513) (lf 16107044904) (lf 4362346513) (lf 4362346513)) (node (lf 12175328513094792527882) (lf 1098969576328912934) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 62129856946257) (lf 828753598149492774) (lf 62129856946257) (lf 62129856946257)) (lf 3162467)))) (node (node (node (node (lf 155659) (lf 3178869) (lf 155659) (lf 155659)) (node (lf 56628003266567) (lf 131954818023464) (lf 56628003266567) (lf 56628003266567)) (node (lf 120960038027460) (lf 882803389875388466) (lf 120960038027460) (lf 120960038027460)) (node (lf 16577880243) (lf 9002812842170206535722) (lf 16577880243) (lf 16577880243))) (node (node (lf 5033271307) (lf 1671331) (lf 5033271307) (lf 5033271307)) (node (lf 11289920815357227335731) (lf 123159127523406) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 189122443157590) (lf 1044942872669577284) (lf 189122443157590) (lf 189122443157590)) (node (lf 68727329366077) (lf 909828285704781880) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5570256915) (lf 963880281084444688) (lf 5570256915) (lf 5570256915)) (node (lf 1531963) (lf 1008919579651211342) (lf 1531963) (lf 1531963)) (node (lf 123709958095008) (lf 134155384815704) (lf 123709958095008) (lf 123709958095008)) (node (lf 3408145) (lf 7248478288) (lf 3408145) (lf 3408145))) (node (node (lf 10537361549) (lf 1134992876326158364) (lf 10537361549) (lf 10537361549)) (node (lf 178127595151426) (lf 882782499154460684) (lf 178127595151426) (lf 178127595151426)) (node (lf 1621357445551783976) (lf 1044909887589253128) (lf 1621357445551783976) (lf 1621357445551783976)) (lf 3342663))) (node (node (node (lf 1597587) (lf 3539327) (lf 1597587) (lf 1597587)) (node (lf 57728185999399) (lf 11677466670) (lf 57728185999399) (lf 57728185999399)) (node (lf 1071978770998018190) (lf 1004410481391730744) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2072821) (lf 6936804531906789441586) (lf 2072821) (lf 2072821))) (node (node (lf 1206973497100812292) (lf 1135009371618508858) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 64325255864371) (lf 109963242897460) (lf 64325255864371) (lf 64325255864371)) (node (lf 9224371956933029609626) (lf 1044943972181205062) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 115457138689183988937637950) (lf 882808886426894396) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1286277) (lf 13690535960) (lf 1286277) (lf 1286277)) (node (lf 9224227824150620029098) (lf 1080977173957705806) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876131) (lf 7305541231908302716936) (lf 1876131) (lf 1876131)) (lf 3195173)) (node (node (lf 270351) (lf 8264979100320919928860) (lf 270351) (lf 270351)) (node (lf 12027664488512300269574) (lf 1004396186532397094) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040943787) (lf 828739304498331660) (lf 16040943787) (lf 16040943787)) (lf 3162451))) (node (node (node (lf 2617319431) (lf 123156241842200) (lf 2617319431) (lf 2617319431)) (node (lf 837765199679471754) (lf 13691699254) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12470512451469747699730) (lf 1004410481660166204) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577650871) (lf 9002920932959310135346) (lf 16577650871) (lf 16577650871))) (node (node (lf 1171471) (lf 1008923977362178134) (lf 1171471) (lf 1171471)) (node (lf 16443220149) (lf 1080976072835465268) (lf 16443220149) (lf 16443220149)) (node (lf 16980353243) (lf 1099000918181838922) (lf 16980353243) (lf 16980353243)) (node (lf 2105473) (lf 990895278289256508) (lf 2105473) (lf 2105473))) (node (node (lf 31337759301641) (lf 112162266054680) (lf 31337759301641) (lf 31337759301641)) (node (lf 11658900734477227950108) (lf 122606687084582) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 7852630117) (lf 765686708812726280) (lf 7852630117) (lf 7852630117)) (lf 3408175)) (node (node (lf 1564823) (lf 9298239962830412316700) (lf 1564823) (lf 1564823)) (node (lf 110514274869385) (lf 1004418176765280294) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449731119) (lf 6936741474914936373286) (lf 7449731119) (lf 7449731119)) (lf 3195229))) (node (node (node (lf 22541666230281) (lf 100066497314856) (lf 22541666230281) (lf 22541666230281)) (node (lf 131403384971407) (lf 16107044928) (lf 131403384971407) (lf 131403384971407)) (node (lf 1810629) (lf 1099000917242314812) (lf 1810629) (lf 1810629)) (node (lf 8389615675) (lf 7453331383668640809016) (lf 8389615675) (lf 8389615675))) (node (node (lf 44531361882121) (lf 9664004112) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653869361651826838) (lf 117661166649408) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826911) (lf 1004423677276291154) (lf 1826911) (lf 1826911)) (node (lf 3227907) (lf 107759387934788) (lf 3227907) (lf 3227907))) (node (node (lf 10537361547) (lf 138551887888408) (lf 10537361547) (lf 10537361547)) (node (lf 1564855) (lf 122604673957896) (lf 1564855) (lf 1564855)) (node (lf 16040927463) (lf 846751502642413576) (lf 16040927463) (lf 16040927463)) (lf 3440961)) (node (node (lf 15100813469) (lf 109963242799144) (lf 15100813469) (lf 15100813469)) (node (lf 113813212455051) (lf 882810541734133802) (lf 113813212455051) (lf 113813212455051)) (node (lf 13577380161132323242064) (lf 8560136018197622521894) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3228009)))) (node (node (node (node (lf 1138821) (lf 3309941) (lf 1138821) (lf 1138821)) (node (lf 10847144912192706764806) (lf 123158993305640) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 990904631520952460) (lf 122607492530226) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9224480056519836713138) (lf 828755795830571050) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9597722763) (lf 14362632278) (lf 9597722763) (lf 9597722763)) (node (lf 100617462112403) (lf 123159664394326) (lf 100617462112403) (lf 100617462112403)) (node (lf 67626072694859) (lf 122608700719172) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792889672121417788) (lf 990893079265935416) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1269907) (lf 927853683088670736) (lf 1269907) (lf 1269907)) (node (lf 67623924949035) (lf 1008923977697722454) (lf 67623924949035) (lf 67623924949035)) (node (lf 843877) (lf 122610311331932) (lf 843877) (lf 843877)) (node (lf 3424531) (lf 1098999263142838352) (lf 3424531) (lf 3424531))) (node (node (lf 121506572230797) (lf 10469507100) (lf 121506572230797) (lf 121506572230797)) (node (lf 1459221259480481796) (lf 122604942393356) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175145189) (lf 8560036924712169029644) (lf 16175145189) (lf 16175145189)) (lf 3260747))) (node (node (node (lf 73733) (lf 10939072536) (lf 73733) (lf 73733)) (node (lf 7046766601) (lf 102266661453876) (lf 7046766601) (lf 7046766601)) (node (lf 62127843434513) (lf 122607895183416) (lf 62127843434513) (lf 62127843434513)) (node (lf 2007221) (lf 8560118010396182773810) (lf 2007221) (lf 2007221))) (node (node (lf 86321394720907) (lf 117661167542358) (lf 86321394720907) (lf 86321394720907)) (node (lf 4094107701) (lf 981883680853590068) (lf 4094107701) (lf 4094107701)) (node (lf 53332555816989) (lf 1098987168514957382) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105567) (lf 9002893916859104002108) (lf 2105567) (lf 2105567))) (node (node (lf 1237015) (lf 12482723864) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 1135024767532761174) (lf 1548349) (lf 1548349)) (node (lf 1892515) (lf 8117197971152999383048) (lf 1892515) (lf 1892515)) (lf 3326245)) (node (node (lf 188431) (lf 1008892084880932892) (lf 188431) (lf 188431)) (node (lf 127007486189767) (lf 1004403883113906214) (lf 127007486189767) (lf 127007486189767)) (node (lf 1126030764498567338) (lf 846753703007846412) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3342675))) (node (node (node (lf 10134560903) (lf 10469531676) (lf 10134560903) (lf 10134560903)) (node (lf 8633913991695749628042) (lf 12482773050) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16309215443) (lf 1004418178241675324) (lf 16309215443) (lf 16309215443)) (node (lf 17248985321) (lf 1044932977064804402) (lf 17248985321) (lf 17248985321))) (node (node (lf 9731956875) (lf 1008926176385433690) (lf 9731956875) (lf 9731956875)) (node (lf 65424767508531) (lf 8855446060660679245876) (lf 65424767508531) (lf 65424767508531)) (node (lf 139103053766813) (lf 14965997648) (lf 139103053766813) (lf 139103053766813)) (node (lf 8657969249) (lf 8560280145480326545468) (lf 8657969249) (lf 8657969249))) (node (node (lf 10330428900450345598984) (lf 1135006070465789976) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 139100905971869) (lf 122610311200831) (lf 139100905971869) (lf 139100905971869)) (node (lf 958565) (lf 6936804508817045258248) (lf 958565) (lf 958565)) (lf 3227955)) (node (node (lf 8191210140627507527822) (lf 12482723880) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 110514207752328) (lf 1004423674323501094) (lf 110514207752328) (lf 110514207752328)) (node (lf 16175194287) (lf 9002812839971183280166) (lf 16175194287) (lf 16175194287)) (lf 3318163))) (node (node (node (lf 9740061028098481635332) (lf 117658683621416) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1966254) (lf 14362935382) (lf 1966254) (lf 1966254)) (node (lf 1761367) (lf 909834883244310596) (lf 1761367) (lf 1761367)) (node (lf 16980599003) (lf 846777892263657528) (lf 16980599003) (lf 16980599003))) (node (node (lf 10035389081661512728584) (lf 1080943082922639376) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 31339772813353) (lf 113263388508224) (lf 31339772813353) (lf 31339772813353)) (node (lf 778319) (lf 122609640243282) (lf 778319) (lf 778319)) (node (lf 3318163) (lf 1044942872938086468) (lf 3318163) (lf 3318163))) (node (node (lf 14698111123) (lf 131955086458904) (lf 14698111123) (lf 14698111123)) (node (lf 96718788228421268288241696) (lf 1004423672310235144) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911047) (lf 9002857859474782650376) (lf 16040911047) (lf 16040911047)) (lf 3547567)) (node (node (lf 1400995) (lf 981883680853491752) (lf 1400995) (lf 1400995)) (node (lf 120410416439435) (lf 122606955659306) (lf 120410416439435) (lf 120410416439435)) (node (lf 140753663541480) (lf 891803991053746214) (lf 140753663541480) (lf 140753663541480)) (lf 3178861)))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 1138823) (lf 1138823)) (node (lf 1035927981531652258) (lf 1080977167783411752) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 100949364644900102929465358) (lf 1004423675128807474) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1675407238955417652) (lf 846770195682263082) (lf 1675407238955417652) (lf 1675407238955417652))) (node (node (lf 11476787339) (lf 15033983072) (lf 11476787339) (lf 11476787339)) (node (lf 133603213631667) (lf 131956025983066) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510733439179) (lf 1004413780866187334) (lf 121510733439179) (lf 121510733439179)) (node (lf 139104664395965) (lf 945857082723811384) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14161207443) (lf 10469212184) (lf 14161207443) (lf 14161207443)) (node (lf 103916399648923) (lf 1080983770759037018) (lf 103916399648923) (lf 103916399648923)) (node (lf 942183) (lf 127558314983528) (lf 942183) (lf 942183)) (node (lf 3375389) (lf 1098993765584666706) (lf 3375389) (lf 3375389))) (node (node (lf 103914654638221) (lf 117658213859356) (lf 103914654638221) (lf 103914654638221)) (node (lf 13490495621) (lf 76972190007308) (lf 13490495621) (lf 13490495621)) (node (lf 1080992019110461640) (lf 9002812825677532119052) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3457359))) (node (node (node (lf 565253) (lf 107214463729688) (lf 565253) (lf 565253)) (node (lf 1342104577880973322) (lf 113261777895476) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 1513271052884099088) (lf 1004423675531460664) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 2023667) (lf 846774592386596914) (lf 2023667) (lf 2023667))) (node (node (lf 112709673787525) (lf 119860459233370) (lf 112709673787525) (lf 112709673787525)) (node (lf 103916265447603) (lf 112163609280564) (lf 103916265447603) (lf 103916265447603)) (node (lf 1567305453124927516) (lf 111063492919370) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 2056415) (lf 8560199080687033729084) (lf 2056415) (lf 2056415))) (node (node (lf 5838659603) (lf 13825064984) (lf 5838659603) (lf 5838659603)) (node (lf 33539064504349) (lf 1135030265090900064) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990851) (lf 6789149491433807593480) (lf 1990851) (lf 1990851)) (lf 3326247)) (node (node (lf 1319055) (lf 1080973872201596956) (lf 1319055) (lf 1319055)) (node (lf 127008023109831) (lf 1004410480183771174) (lf 127008023109831) (lf 127008023109831)) (node (lf 1639371844329750628) (lf 945832893065330700) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3277145))) (node (node (node (lf 13355835527) (lf 963877533110681628) (lf 13355835527) (lf 13355835527)) (node (lf 11142328850567594852366) (lf 123157785346106) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8929206034056095482002) (lf 990895278490615868) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 140753999134952) (lf 9002956961756329164850) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 11745222795) (lf 1135030264486920288) (lf 11745222795) (lf 11745222795)) (node (lf 101717107957911) (lf 8265069186607118663734) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103322218701) (lf 7248535632) (lf 139103322218701) (lf 139103322218701)) (node (lf 17249050865) (lf 891820483728162884) (lf 17249050865) (lf 17249050865))) (node (node (lf 84628054252200188107210760) (lf 13690732568) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 138551150198940) (lf 860288693024784392) (lf 138551150198940) (lf 138551150198940)) (node (lf 16443547845) (lf 8117396129536604045320) (lf 16443547845) (lf 16443547845)) (lf 3178809)) (node (node (lf 6509830173) (lf 13825065000) (lf 6509830173) (lf 6509830173)) (node (lf 127556839309448) (lf 105014501408806) (lf 127556839309448) (lf 127556839309448)) (node (lf 16040911023) (lf 7453313359374526644262) (lf 16040911023) (lf 16040911023)) (lf 3473761))) (node (node (node (lf 79174032212100) (lf 12080144436) (lf 79174032212100) (lf 79174032212100)) (node (lf 1966224) (lf 16913072252) (lf 1966224) (lf 1966224)) (node (lf 135804116164807) (lf 122608700489796) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846250203) (lf 8560172056890246201400) (lf 16846250203) (lf 16846250203))) (node (node (lf 88520417976457) (lf 113259361976336) (lf 88520417976457) (lf 88520417976457)) (node (lf 31339772715033) (lf 1135030259721961536) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827023) (lf 120952655151192) (lf 1827023) (lf 1827023)) (node (lf 3293449) (lf 990900775847329862) (lf 3293449) (lf 3293449))) (node (node (lf 8043618171440365453450) (lf 1135024762163740696) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 581699) (lf 1098953083654496264) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 945830694042075144) (lf 15503777959) (lf 15503777959)) (lf 3260741)) (node (node (lf 160535408967720) (lf 100059853537320) (lf 160535408967720) (lf 160535408967720)) (node (lf 8043708269824413548682) (lf 1004423674591936554) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7852679219) (lf 1044926379995037734) (lf 7852679219) (lf 7852679219)) (lf 3309933))))) (node (node (node (node (node (lf 548869) (lf 3482023) (lf 548869) (lf 548869)) (node (lf 30239724216359) (lf 113263120072744) (lf 30239724216359) (lf 30239724216359)) (node (lf 112713566560397) (lf 1004403883919212594) (lf 112713566560397) (lf 112713566560397)) (node (lf 16443662547) (lf 9003056034351061729318) (lf 16443662547) (lf 16443662547))) (node (node (lf 109960827576452) (lf 1597504) (lf 109960827576452) (lf 109960827576452)) (node (lf 32439284424723) (lf 16107798640) (lf 32439284424723) (lf 32439284424723)) (node (lf 1108007568553853078) (lf 122608700555332) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727732084845) (lf 8560181064089500958776) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1204243) (lf 900818891184701456) (lf 1204243) (lf 1204243)) (node (lf 11511025036863824265240) (lf 131955087179888) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 106390194929471084095471648) (lf 7248535640) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3293453) (lf 1098993765584617552) (lf 3293453) (lf 3293453))) (node (node (lf 85837127663781805736280076) (lf 112160655343644) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1663171) (lf 860288693293219852) (lf 1663171) (lf 1663171)) (node (lf 13282160193960349040680) (lf 1098953083654373384) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3227975))) (node (node (node (lf 1335435) (lf 3383707) (lf 1335435) (lf 1335435)) (node (lf 2751782921) (lf 98967723868206) (lf 2751782921) (lf 2751782921)) (node (lf 1071978770998051014) (lf 1098976173398679602) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2007283) (lf 1044928579018293290) (lf 2007283) (lf 2007283))) (node (node (lf 1155085) (lf 112163273736244) (lf 1155085) (lf 1155085)) (node (lf 8929061901273685835922) (lf 819754092523339828) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029675210) (lf 122608834773062) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1139548161054572732) (lf 1098979471933505592) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1286291) (lf 327704) (lf 1286291) (lf 1286291)) (node (lf 138001260109995) (lf 963883583645859918) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925349) (lf 6124949611188743929864) (lf 1925349) (lf 1925349)) (lf 3490079)) (node (node (lf 8117414157133615939724) (lf 810733699129049116) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1630279) (lf 1098955282677751820) (lf 1630279) (lf 1630279)) (node (lf 8255266891) (lf 828739302619283468) (lf 8255266891) (lf 8255266891)) (lf 3260753))) (node (node (node (lf 13221601413) (lf 117658683621400) (lf 13221601413) (lf 13221601413)) (node (lf 102816082649227) (lf 102266795671606) (lf 102816082649227) (lf 102816082649227)) (node (lf 50033618214931) (lf 1099000916973879352) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880247) (lf 891810588123512882) (lf 16577880247) (lf 16577880247))) (node (node (lf 918820095555379338) (lf 1008919579315667022) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12685090997) (lf 927853685504589876) (lf 12685090997) (lf 12685090997)) (node (lf 139103322218715) (lf 1044957722653294666) (lf 139103322218715) (lf 139103322218715)) (node (lf 1958111) (lf 1098981670956695612) (lf 1958111) (lf 1958111))) (node (node (lf 14429642887) (lf 16912449560) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311901) (lf 8265123247394833252438) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852597349) (lf 8560036922513145774088) (lf 7852597349) (lf 7852597349)) (lf 3309867)) (node (node (lf 1564827) (lf 8265069172313467502620) (lf 1564827) (lf 1564827)) (node (lf 8486466154191170060422) (lf 105014501179430) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584211023) (lf 1098955282677628940) (lf 7584211023) (lf 7584211023)) (lf 3440987))) (node (node (node (lf 1122313) (lf 1135014318951071772) (lf 1122313) (lf 1122313)) (node (lf 11745419407) (lf 13825065024) (lf 11745419407) (lf 11745419407)) (node (lf 1728709) (lf 122608163848252) (lf 1728709) (lf 1728709)) (node (lf 140753864818872) (lf 1098976173398786098) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 7600842263877932630150) (lf 109960826650640) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7010591510958326464662) (lf 9298239979323086733370) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980353181) (lf 115455096979538) (lf 16980353181) (lf 16980353181)) (node (lf 3162371) (lf 107758045757508) (lf 3162371) (lf 3162371))) (node (node (lf 3959644179) (lf 119860189937688) (lf 3959644179) (lf 3959644179)) (node (lf 516151) (lf 882780300131205128) (lf 516151) (lf 516151)) (node (lf 7449927751) (lf 7305757404690416893960) (lf 7449927751) (lf 7449927751)) (lf 3350935)) (node (node (lf 6509830161) (lf 16912449576) (lf 6509830161) (lf 6509830161)) (node (lf 12175328519691862294538) (lf 1099000915765919782) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 62129722695761) (lf 7231970444888118886438) (lf 62129722695761) (lf 62129722695761)) (lf 3342691)))) (node (node (node (node (lf 548875) (lf 3195253) (lf 548875) (lf 548875)) (node (lf 10846928735012546469894) (lf 138551887888424) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 990904631520952460) (lf 1004410480989077554) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16846315731) (lf 6936804527508742930474) (lf 16846315731) (lf 16846315731))) (node (node (lf 2885804043) (lf 1671363) (lf 2885804043) (lf 2885804043)) (node (lf 11289920813158069854226) (lf 131955220676686) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 189121973370904) (lf 1044957722250641476) (lf 189121973370904) (lf 189121973370904)) (node (lf 68727329235005) (lf 8560199078488010473528) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5570453523) (lf 981894679593959440) (lf 5570453523) (lf 5570453523)) (node (lf 33539064487979) (lf 1080977173689270350) (lf 33539064487979) (lf 33539064487979)) (node (lf 1153045214564941984) (lf 1044956066809110620) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3457297) (lf 134148203937872) (lf 3457297) (lf 3457297))) (node (node (lf 12684861595) (lf 95667980976156) (lf 12684861595) (lf 12684861595)) (node (lf 178125514752004) (lf 1004410478438940684) (lf 178125514752004) (lf 178125514752004)) (node (lf 16175145191) (lf 9003056017858387312648) (lf 16175145191) (lf 16175145191)) (lf 3162443))) (node (node (node (lf 7158066364012550996100) (lf 10939924496) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 13423198254) (lf 57727112241161) (lf 57727112241161)) (node (lf 8781650092016033906830) (lf 1004411580903374904) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980549813) (lf 7305739413381651562546) (lf 16980549813) (lf 16980549813))) (node (node (lf 1206980094371930122) (lf 138549404860480) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 4094074931) (lf 112162266153012) (lf 4094074931) (lf 4094074931)) (node (lf 9224371956382669815962) (lf 1044957722384859206) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105595) (lf 882808886963765308) (lf 2105595) (lf 2105595))) (node (node (lf 1482909) (lf 11677319192) (lf 1482909) (lf 1482909)) (node (lf 9224227824150620029082) (lf 981902380201885782) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925351) (lf 630578719991365640) (lf 1925351) (lf 1925351)) (lf 3227941)) (node (node (lf 778273) (lf 8855274910680699322396) (lf 778273) (lf 778273)) (node (lf 12027736546106338197510) (lf 860285396503117862) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846250187) (lf 846753701128798220) (lf 16846250187) (lf 16846250187)) (lf 3195219))) (node (node (node (lf 4764803079) (lf 131954482479128) (lf 4764803079) (lf 4764803079)) (node (lf 1053944579064422562) (lf 117659958689846) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12470512453668770955282) (lf 1004411581171810364) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577896681) (lf 945853783786258482) (lf 16577896681) (lf 16577896681))) (node (node (lf 3154255887) (lf 1080981571400237142) (lf 3154255887) (lf 3154255887)) (node (lf 1098981675520925874) (lf 1135019268364009524) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14832853149) (lf 115455096930384) (lf 14832853149) (lf 14832853149)) (node (lf 8658067569) (lf 1044938474623008828) (lf 8658067569) (lf 8658067569))) (node (node (lf 31338296188937) (lf 927840484519739416) (lf 31338296188937) (lf 31338296188937)) (node (lf 103916399665309) (lf 122607492390962) (lf 103916399665309) (lf 103916399665309)) (node (lf 7315693637) (lf 6936777487219280986120) (lf 7315693637) (lf 7315693637)) (lf 3506479)) (node (node (lf 1826967) (lf 11677319208) (lf 1826967) (lf 1826967)) (node (lf 128106595147913) (lf 105014501244966) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175194347) (lf 765703201487142950) (lf 16175194347) (lf 16175194347)) (lf 3244381))) (node (node (node (lf 79790579942186610048679940) (lf 10939269160) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8781505959233624260750) (lf 16912449600) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 2007261) (lf 891820484734795844) (lf 2007261) (lf 2007261)) (node (lf 8255135803) (lf 846777890384609336) (lf 8255135803) (lf 8255135803))) (node (node (lf 44532435656717) (lf 810727101253877776) (lf 44532435656717) (lf 44532435656717)) (node (lf 9076653868811560468630) (lf 123158724870208) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794719) (lf 1044950569250971730) (lf 794719) (lf 794719)) (node (lf 3252619) (lf 1098986069003206724) (lf 3252619) (lf 3252619))) (node (node (lf 12550643867) (lf 113263388508184) (lf 12550643867) (lf 12550643867)) (node (lf 1564847) (lf 1004418174752014344) (lf 1564847) (lf 1564847)) (node (lf 16577798375) (lf 8117414143935113560072) (lf 16577798375) (lf 16577798375)) (lf 3473729)) (node (node (lf 15100813457) (lf 112162266054696) (lf 15100813457) (lf 15100813457)) (node (lf 129207314784459) (lf 882798991828877354) (lf 129207314784459) (lf 129207314784459)) (node (lf 13577380161132323209296) (lf 846767996659007526) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3260777)))) (node (node (node (node (lf 1204357) (lf 3342709) (lf 1204357) (lf 1204357)) (node (lf 100617059360903) (lf 131955086458920) (lf 100617059360903) (lf 100617059360903)) (node (lf 120960037978252) (lf 1004418177570586674) (lf 120960037978252) (lf 120960037978252)) (node (lf 2007157) (lf 8560118005998136262698) (lf 2007157) (lf 2007157))) (node (node (lf 10403029131) (lf 14631067738) (lf 10403029131) (lf 10403029131)) (node (lf 133602945179827) (lf 131955757547606) (lf 133602945179827) (lf 133602945179827)) (node (lf 104576584825608357357961290) (lf 1098986074036666436) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 114852675792886373586534460) (lf 1044936275599687736) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1466515) (lf 963882480107700240) (lf 1466515) (lf 1466515)) (node (lf 94905178124558541550665754) (lf 1080981571735781462) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 876645) (lf 1098999263142862940) (lf 876645) (lf 876645)) (node (lf 3375385) (lf 127550597431376) (lf 3375385) (lf 3375385))) (node (node (lf 10805813389) (lf 13423050780) (lf 10805813389) (lf 10805813389)) (node (lf 13758963909) (lf 945832893937762316) (lf 13758963909) (lf 13758963909)) (node (lf 132506789388489) (lf 6789167508031340363788) (lf 132506789388489) (lf 132506789388489)) (lf 3293515))) (node (node (node (lf 4630585349) (lf 13086556184) (lf 4630585349) (lf 4630585349)) (node (lf 10920940896786378440712) (lf 12080119860) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 62128917192721) (lf 1004418177973239864) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980549813) (lf 9002839868166017318962) (lf 16980549813) (lf 16980549813))) (node (node (lf 112709673787531) (lf 119860190535770) (lf 112709673787531) (lf 112709673787531)) (node (lf 7852204085) (lf 1008905279020466228) (lf 7852204085) (lf 7852204085)) (node (lf 68725718605853) (lf 1099000917913403462) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105535) (lf 891816086218522684) (lf 2105535) (lf 2105535))) (node (node (lf 3691192343) (lf 524312) (lf 3691192343) (lf 3691192343)) (node (lf 35738222026805) (lf 1008926176989413466) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990891) (lf 8559919828922833928200) (lf 1990891) (lf 1990891)) (lf 3162407)) (node (node (lf 86441664369572614215221262) (lf 927851484870721564) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 113812943986823) (lf 860290894061338662) (lf 113812943986823) (lf 113812943986823)) (node (lf 68727060930661) (lf 9002857861673805905932) (lf 68727060930661) (lf 68727060930661)) (lf 3178841))) (node (node (node (lf 11208302727) (lf 13087506460) (lf 11208302727) (lf 11208302727)) (node (lf 1433647) (lf 13423296570) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 105015977639996) (lf 14430134419) (lf 14430134419)) (node (lf 17248985273) (lf 97863783284786) (lf 17248985273) (lf 17248985273))) (node (node (lf 9731956871) (lf 1080983768276009050) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407855638) (lf 109963377115190) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101305037) (lf 120952655151184) (lf 15101305037) (lf 15101305037)) (node (lf 8657969217) (lf 1044938474891575356) (lf 8657969217) (lf 8657969217))) (node (node (lf 10330573015638421454856) (lf 100059853537304) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 103916332548252) (lf 1004393985495842824) (lf 103916332548252) (lf 103916332548252)) (node (lf 827461) (lf 7231952413996934955016) (lf 827461) (lf 827461)) (lf 3391797)) (node (node (lf 2214830105) (lf 524328) (lf 2214830105) (lf 2214830105)) (node (lf 1044945627757707400) (lf 1044940128051331110) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943823) (lf 6936804525309719674918) (lf 16040943823) (lf 16040943823)) (lf 3375457))) (node (node (node (lf 9740061028098951421956) (lf 123156241842216) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 16107552912) (lf 14631370842) (lf 16107552912) (lf 16107552912)) (node (lf 48934106587207) (lf 1004413780731969604) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980598971) (lf 9002857885863061717048) (lf 16980598971) (lf 16980598971))) (node (node (lf 10035389081661512712200) (lf 9664200720) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 31339772813337) (lf 123158993305664) (lf 31339772813337) (lf 31339772813337)) (node (lf 1843423) (lf 1098993765584724050) (lf 1843423) (lf 1843423)) (node (lf 3350935) (lf 1098986069003436100) (lf 3350935) (lf 3350935))) (node (node (lf 12550627467) (lf 963883575726948376) (lf 12550627467) (lf 12550627467)) (node (lf 11806492703664705601568) (lf 1044957718224109576) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040911015) (lf 882780299124572168) (lf 16040911015) (lf 16040911015)) (lf 3178821)) (node (node (lf 1466531) (lf 1008905279020367912) (lf 1466531) (lf 1466531)) (node (lf 129206509461643) (lf 1004418177033715754) (lf 129206509461643) (lf 129206509461643)) (node (lf 1990771) (lf 945847186716491814) (lf 1990771) (lf 1990771)) (lf 3195245)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 1035923583015338118) (lf 1008926169741606952) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100949364644900102929432590) (lf 1044957721042681906) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1675403390463279156) (lf 9002857878166480322602) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 11476885643) (lf 16107462768) (lf 11476885643) (lf 11476885643)) (node (lf 6863008549520194945170) (lf 138553095848026) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 121510733373595) (lf 122608834707526) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153060609606975708) (lf 8560235107285029503032) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12013756563) (lf 85766202163224) (lf 12013756563) (lf 12013756563)) (node (lf 138001394393267) (lf 1135026966287581274) (lf 138001394393267) (lf 138001394393267)) (node (lf 843843) (lf 1099005860212703327) (lf 843843) (lf 843843)) (lf 3391773)) (node (node (lf 12684861581) (lf 119857237147676) (lf 12684861581) (lf 12684861581)) (node (lf 15369609413) (lf 122604942458892) (lf 15369609413) (lf 15369609413)) (node (lf 1925227) (lf 6936804511016068513804) (lf 1925227) (lf 1925227)) (lf 3490127))) (node (node (node (lf 9463472261) (lf 13423370264) (lf 9463472261) (lf 9463472261)) (node (lf 1342130966965370923) (lf 117659824472116) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 12396716473473078771728) (lf 1044940129259290680) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2023655) (lf 846774593728774194) (lf 2023655) (lf 2023655))) (node (node (lf 112710479126669) (lf 123158994116704) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416622771) (lf 963880283500363828) (lf 12416622771) (lf 12416622771)) (node (lf 12839492374438441861148) (lf 111057050468426) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2056383) (lf 103359999246396) (lf 2056383) (lf 2056383))) (node (node (lf 5838921751) (lf 14362001432) (lf 5838921751) (lf 5838921751)) (node (lf 68723570860085) (lf 1135039061183922288) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990819) (lf 6936723444023752441864) (lf 1990819) (lf 1990819)) (lf 3424553)) (node (node (lf 1564833) (lf 1135017067730141212) (lf 1564833) (lf 1564833)) (node (lf 118211393151111) (lf 891817740720455718) (lf 118211393151111) (lf 118211393151111)) (node (lf 1639378441600868458) (lf 76971720179724) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3293529))) (node (node (node (lf 11208417415) (lf 981891931620196380) (lf 11208417415) (lf 11208417415)) (node (lf 11142328850567594819598) (lf 131953878499386) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14832787653) (lf 1004423675799896124) (lf 14832787653) (lf 14832787653)) (node (lf 1153056760913526968) (lf 990889780731117618) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 13892706443) (lf 1135039058432458864) (lf 13892706443) (lf 13892706443)) (node (lf 135802102669491) (lf 1008908577555349562) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709890863261) (lf 14966161488) (lf 123709890863261) (lf 123709890863261)) (node (lf 17249050849) (lf 891820484265033796) (lf 17249050849) (lf 17249050849))) (node (node (lf 10330573028833030774792) (lf 123151745286168) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 138551150149788) (lf 1004403881100640264) (lf 138551150149788) (lf 138551150149788)) (node (lf 134155989721284) (lf 8560117987306438590472) (lf 134155989721284) (lf 134155989721284)) (lf 3277113)) (node (node (lf 2214797329) (lf 14362001448) (lf 2214797329) (lf 2214797329)) (node (lf 1663051) (lf 91266713640998) (lf 1663051) (lf 1663051)) (node (lf 16040714415) (lf 828753596270444582) (lf 16040714415) (lf 16040714415)) (lf 3490145))) (node (node (node (lf 900799099506311300) (lf 13087703092) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1466419) (lf 13826097230) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 945863686705791044) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846250171) (lf 882806689282687032) (lf 16846250171) (lf 16846250171))) (node (node (lf 9731940489) (lf 119856431841296) (lf 9731940489) (lf 9731940489)) (node (lf 35737953542185) (lf 113263389507662) (lf 35737953542185) (lf 35737953542185)) (node (lf 1843297) (lf 122610311200856) (lf 1843297) (lf 1843297)) (node (lf 3326217) (lf 1098989367538155594) (lf 3326217) (lf 3326217))) (node (node (lf 1286173) (lf 1008926169741606936) (lf 1286173) (lf 1286173)) (node (lf 614467) (lf 1099000913752653832) (lf 614467) (lf 614467)) (node (lf 9076870068535266164902) (lf 74772696924168) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3293509)) (node (node (lf 160535408869380) (lf 109963377033256) (lf 160535408869380) (lf 160535408869380)) (node (lf 8634004080183119200394) (lf 1044957720505810986) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8255332403) (lf 91266713518118) (lf 8255332403) (lf 8255332403)) (lf 3342701))))))
set_option maxRecDepth 524288 in
private def p28394 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32237ac6eb1d461ccc37a877f0e6d3dde3758ea30e6f156c7c246f18dd21cdc10946eb8de2356c01a86eb1d1a08d42a18fa91d4a07fc39786ef0ff216847c38ea71f4a3ddc2dd4fab84ae03a413b46678cee1b2a331c6670d62198a7c0c6dd0d3d1bae7c086f11ab63e1c75385430a56149c7d58e7b1d4a08d47d983ff1f5a36a402381ff1d26179c29585271f020ffc20c872d0dd61e8c21e8fb581d203127d6c419046a07fc39686eb0f463eb47494fb3880a3a84749868b0bce07fc2df8fb19f221cba7d7c6750d3d3eb607685e708793e2e11a81fe9f031bc46ad809b1b5200cc0448543046a07fc39786ef0e0a3cf47494f438d16170279ec03301da02b2378cf871d4e14b429585290a4a30e4378801d004a02247a1851d0a4217ec2fe8e9d1c663eac73d8ea51e7a3a34051809b1c2a36a401c8f810e561ba439b874104863e2c1868de1054e08a4168821500a23a141e683c708fe11f41764f3d8de23eac73d8ea507363cf27d5c38b1f533e1c2c0855e9e873d0c752438d86f60e327a1c6f11f0e16042a1855f1e860dfc2d08f3d079a3a4c74285e70ac616f47d0c5231f3b1fd440e87e49e7b168479e4f438b023e1c2af86f11d4e150c746809b1b5200e47a18de11f161d04374872b1f023e9c1598e329f171bc474680a31c2a168c044801d0a5a14941208257043d3d0e378809b1b5200e40518e150b4616047c3855f0a86159411481ff0e561ba43f285230702119c74e46f19f0e3a9c7a18fa10a5a14ac7ce8e7b008600bc08b8e330bfa150c7528f8b0de207f27c5cf430a5a149461c8c3b04523e2c6f04fa78072080a378c7310de2204c3108fa58d1611b47504fa38b4216f27d0c52d0a560acc7198041022e00ba7cfc03f01fe03127cec041007a3d0c7c38ea70a8614b4295802f072a1dfc37a8733007a3e3610182b31f193e4e15c82029f1b045c719439586f60e527bdc5a30b793d0e7bd80391b523a947a18f931ce13d0e7c68e151ef60164742856300ae3784025801f0b46000c7c38ea70a8614b42948229057207f439586e90e6e1d043a9821504863d0c168830d054e38ca7c6c0571bc23e1c753854304520ae47c681fc9f3703040c6819703a93e661c885c11f2f1dec7c8c8190ff13dee7bd80571f2237827cac5e304ed3e4e02a8053002630e461d8f9281fb067407e80c09f2703fc060819d032607527c8c5431f1f08a40ff4f7b803e012c02c8e851ef639ec752872b0dd21f943a0873700ae37842b1837d00263e1c75385430a5a14a4114821505a23e3470a85a30a4617f471982a7061a090c04580931b523a3407f840701893dee39986f50efe0df47bd4f8d8a4e14b402c8e850ac6015c6f0872b0dd21cdc02582290426095c1284f8985721a343104f879f0e3e242ae8e7b007a150c2968525187230ec0ff8229046a37846ad80571f17087c1338f8a9ef33de43a04f8b8a5a14ac020802f0226040c03e4f898aba39ec01e837b0a860e447528089003a157473d803d0a8614b429287770efe1ba437a87410e6607fc1148de1043e098412b8f491c293e1e39986f50efe15747c2ce7b007a0dec7bd4f838de2204c3104f818ab63a8c2a1852d0a5614a42928c39187607fc101823504520aa415c8049022e356c6f082a5054639c402b82e5043e0c7401780dd03aa06640994f7f80723a9c2a1852d0a520dec1c5855f1f023dfc1018e3305520ae408b82a51ce20c3418d8e150116168c12187410dd21ddc1ca4f8186f6150c39986f50efe0e527bfc5430ab23a9c15982029efb19340a482ea9ef7150c1ca478f8f1e3de640e87769eef179c7494f3d9d4a156c75185430a4a02241bf8e930bce3ddc2de8f3d07c93dde014801d0832106c1e28e849eeb1e3c40e872a9ee700ec2ab81fe9ee3184434082a49edf19340a484849edb03442e085bd0d9e10d434980f51042208c3864f6b8c9e19543654f69808e0e927b3c6750955021e04c80c0810b021c00980849ecb13dc2894f5f870e3d7a2e1c57305c2017c11045bf8b86145c2df4f63822604ca7b0c5a10b813d7e2d980a307fd3d7628d85869eb300147ac4f5b813209841284f4f8266009408981010181044e08a811303a93d062c486a99e9e1cda215c5df08551a9e35386af0d513ca60fb82c51e51001e00380031e813d662fe828e8e7b13f421546f78dee1cf23c5c7d50f153cee79d87409eaf1ab42f788251eab209c4014f53903a1e3a3c1c6e90f053d46000856504253d0e00282b11e853d3e40e87e89e9b20743a04f4b8f0a1e427a4c5a304811d763ae83068f671bc43d94f47800e00047a2c563075d1fae37587ea9e870c3c2fe82908f0b1bac3c24f418b420f9279fc5c11e7b1e3c79dc81d0fe91ce640f87388f2f1bd43cb47438e72207c3a14755903a1cda3a2c75510321d1279cc007000a113279bc0f71e6b1f74387c8070e1d3cce0a18147005d3cc60a28141005d3cbe03182209e5b13e41f4842a86ef0d8c1bb4f2b857e045c1514f29822e18241514f278376070c0d34f2582da05c42004f2382de05b47914f21837a07140d34e2d9cee3c947164db79e420ad41558e3a9b3336641598db69e4b0adc1558e409cef0ad473b4e2d9cee38b2791c117005e14f41524e7785720abc71b4e2d9c5a0acc73b4f219c620abc737438f86f60e3a78fc1e906e9) (q (ReplayFast.packedGroup 6 0x972283c4ef0a0d0eae1be83aa87630df41d842d986ce0b6212fc36904bd0f961bf83e48eeb0d8c78f437586c60dd21b9c36306e50dc61b18370889b0e0422643ad86fa0eb21d7c37d075d11261c0844888a30e04228444b8702112a24dc4f10935107627a841c892f13c424b47158eea1c523b9c7750ee51d463ba87508e271dd438941b78fc206da390c7e10e411e7e3f0879e8ecf1f843e447118fc21c4238dc7e10e351cd63b387348e131d9c38446ff8ece1bfa008c7d500211f4e3ea87d28f7f1f543df47a98faa1ea2383c7d50e0d201640388048f3b201c3ce411190360442400c82310411f1641187c48ec3208c3b0475790461d5a393c8270e4d1bce41386f28f87209c3e1479b904e1e6a3acc8270eb11f9e40088128fa320043e847bd90021ef23b2c8010ec91d7e400875e8f9f20643e747a590321e923c9c8190f251c1640c87048f73207c3dc47a3903e1e8a291c81d0a451b9e40e86e68f5b20743d646ad905a1ab23f2c8290d591ca641586ac8e4f209435645238fca148a391c7e70a4506de39381b68e2b1ca40db46f38e4606da088c7150221004637980108ddb1bb400846e78dce004238fc1dd09de141c3ec88230e3e40e2826c54d1f250c5e1b2831686330d9418c449989e2126220fc4f5083d0f8e1bf83e287cf0dfc1f343e186fe0f82227c381089d1416277850493ff07a44ff503786d640da7b3c4f91ecd144e27b8512a0431aec810501f83e6407a80dc36b20353f7e2be8fde9ffb079c7fe4fb98db23ee2802c5a920093f6e1c38fda9fbb0e1c7ee4fe38c263f8a7e0c3871f81412e2a88fa6a09307b47ce4f7183ee3dc27d6c3651f593f261c38fc88ff30df43fc4f8787063e1a7b4c3831ed13efe27c8fbe84df0dbc137442f89fa10ba126c1f5049909460fa8250849f07d412743a587060e92253c4f9094d100e1c3840287fb0e1c1fe43fb870e0fea795c1f71e5510a627e8428884f13f4213442d89fa10b2174c36d05d10bb61b682ec85df0db4177433386d60cca196c36b06590cae1b5832a844307cc110421d83e60872111c1f30445094e0fa8252853f07dc14f42a383ee0a8a22ec38908b9086e0f9821a878f0e141e3448989f61222243c4fb090d121627d848485cf0db417342eb86da0baa153c1f7054d0a860fb82a0854b07dc152425583ea09521e4c38507910f161c283c487830e141e043c3870a0f0a1ffc38707fd10061c38400890313ec240448389f6120a823c5d31e5912be27c84ae895713e425544a989f212a2256c4f909593c961c38f248a1b13dc286450b89ee142a288c4f70a212b5e1c28ad6a02b07d480a4f6f89f63dba7c2c1f71f093df61b68f7c8b8707cc2e150458082408c099504382b241063ed871990361c6210fc57d043d1c9639281b68e7f206c39f475b90361d6a81fc61f072a1dfc40a503d80b603847e54ad780c615f41e440e181c2037401749ff89de1b64282450f89b2143a4accad712b224ac17d89fe92b30c144ac4ad792b62b5c17e8a00a077076c19c903982c60612814c1e9205140de33b832c8a1313bc28450358ba2173c2a0503380ae40c6020807ca05f09a42f88274a05b1ac435c869ea0571b747d2901d0a8140a627786d90a0a3eec1bb5027808a021a197c36b065d1d263b38748a04b006c011807ca047007c03e50218d661a9280fc057044140762bd85770d95406e33b832e9f4b1b747d2495992b20be44ad46fd8faa1bf27aac1f30ae608723a5c5ef1eaa1d2a80cc0cf04bd0cc61b58330a02f0dac33b8330a02b16cc0518252a027402480650118a92162211ec08b0479403e2ee85d90a81123e23b848ea01b022c12145138dca144a1c9c5490725402e2d1808b1fee090c804cf4d0e01401e35c86af0cc90e4601d8390a00b024c121477f8faa1dfa801c5f30be21b2a797c57d1e5d40062e48369019e09727ffc6d306e93ff627786d5086e141a7fdc37b0723153c1c84ff98a9a00d47c94ff781163cf27fac54d0d1a17027f9c5510b46022c7d382411fe33d343954fef9f9a1b6c3654fed870a13f427d83c89fd7194c32d86ca9fd3024c1204753903a1d4a7f3c0db02093f9611882271bb13bde2aa85511ded3f8e091845c85af0d9c16b46eb8dd61de27dcc3631f713f8601b8390843f07cc0318269043d3f7e16d8f2e9fbb026c1fe4fdb82e205b41fe4fd9886e10c448a4fd78ed23f56413874a9fa706fc0e881049fa31f647e7c8230e3d3f3633986710a81032e2d585e0818f031c00a80ca9f9707cc10f4fc981360ffa797c1f31e5d3f1e2d783ff07f6009c33c85409f8b059424d4fc38b9217ba215c4fd01ca10aa7e0c09b08013efe33c845909553ef627781e91f72141c7ddc7710fbf1f843ef4fb983d20de27dbc367040e172412f81b505b13ece0228113005d3eb63378169062d3ea61b5867f1f4b173c3654f9d89ee136c2874f8d89f20dac34086ca9f0f01241d24f858c26048c1514f7f8a463e742e04f778a9608023fcc56b00a20ec23a0c09f0a6a14cc297825502e600ba39bc2270df707fc37ac0730ddf1cb4375c81f0df51ba6294852d0a861bac751855b0ab23a9473d8ea7007a3dfc6d486f51f2639c41018f8d05520acc7bb8045033e38cc3bb877b054a1ba4377830d06361d043fc8e150b46090c2e0808901261a2c7468ea10812) (ReplayFast.packedGroup 6 0x2ede3488bb697c71d64154846d23222eea5dbcbb7059a2f8a8d0c72b0e661cbc7a987071f220f9405684350b79467e3ac919d855246462ab9190a33743440c251998462465e0a98074a32b02348c9c7330e0e02c28c8c03d231f4324101518d8ac60eaa24ec49d1f81462e02c83c6a313024c2d483e6a30f0d0452a515786de455a8c2c36b06da460e0918613054d46061e8917f80860e928bec12f06b945ee7c18730a2db3e442e04bab8b4645b45d551799f2216ea8bbc1fb22eb459c05647458006001412187450521200e40185eea2e703fc139516586d60dbc8b25171833e0d5a8b7c08b016145b61b5836f0b3e168412a80a3178545ae18791698b4640328b3c7050e5d459604c824ca2c7158c8b0c04f076140462b19010a2bf00f41c74bb38c02043c2264baf92a6254425989548eb32ecc3ac8baea2bb187c8a7c7e70e612ece1b6914f06da2ecc519515b81621a140bf835a97670db41858bb2a2b317f430f51578bea09d28aac5550bfa454630f88170e6a080a5d9cbb322a2454e8a982f905fa25228a9c92905f627aa8a8c759175e0db48a7c2ab06162eca3acc36b06da443210dc36d06de015c10d45ed8b9217b21b2c34510390bce1b2866d0e4d0b5e19d813f0c760a0417982d7103a1d643b449139226242e4858b0d086a2442485c4370862242a489c913161e10cc590514d807a42a61c690a903fd42ee30890baa0a31b94828514b8d62121a8a4c1c3095d42fe06990be883b079c068841d0a11451e05f81eb034d451601a82310aaa0adc8a1c0750dde08028a0c04d006e01d4375838ea27f05ec34084aaa27b1b6c3168660a2771b8c330513981aa035c0175137a0b60de289ac1630cda0c5a899c6d10966141a898c6e31ec9433e0f38433219d44be31d813f05b144b6218893c852b3cc4017829505d53ece04c81f51f6526f621889bca257267c54f84b51349267e25984b9133d44a60a48488a083078c820492589662492846c1e302b9293e0f1908c824304dc09c8a4e823b048408e81d4a24f114c240512583c20d14369830106e9448e1b5816f03a944860b78330a23f05c41f784aca23b177c072842ca20b04fc88250e9a1d20e5280bc353202d41660f490589e6b3cd4079511b807e030288cc4530909445e38c8154a22b013410a51138b62094a87cd0f903094446020807e883b10743cec79d0fb9443e09c81b6a21b045c14f510b8292121a884c4530d7212aa883c389070e12a2882c63b05ad440e3eb8506a203007c09950ff87d243f635786b3095a43ee0e2873ca1f31c843b150f78ec21d3287ac04501811c7e25c871ea1e7071425650f188a63dba877c03b072a02b4876c7090f0143ae0088746a1d31624873c7eb0ef1432e05f90ca9e433c840d38105008201e40b550bd86d642f2872c0411f8a00ba871c7190eda0de2289c1ef0a254386372850aa1bf0fa4286850b03721abc25650dd9ae6089c6f750db9e5e0f6a86cc1ef0a1d435e0f7850ca1ab0114062470b8b8e0344385841ca1a7360c1148d409f3b1f143ec41ed83da1b947ce418786ee061c868c7210ee1433e06880f2a19b138c20b50cb8d4e11c420b50c9a1520e520b5c16b02da00ba863c1d505ca09ba80bc16f202d43161d3841ea18702c4860c5c10e121ffa85fc5cd083942f633d832f21771834365425d8b9a097285cc7eb0e5942de3b887df0a1142d633f8330898f19d426386a4a1671cac101450f8dbe143a845c34721151c2e38580f2a16312e436885069f871f74402870f0fae3f5406785c91f86207c11780f48d2b0ddc34a90af90021daa856c39707b940e636f9038a1571fac381507582e241d282bc1e920ad40f681e85eca0831424820815ca1531cd43c050a79e6a1422852cf3105d9428e34084aea14310dc82b509f808a030a84ec39707a905a60b4849aa137139482e5099872e104284bc573212542561f4840ca127015c7e5504f8dca413a848c5d50be9423e2b98fcaa11b04e40ae508b8da60dda844c1710959421e0538416a10b15f41e3508389be42060f6850ca0ff0714082507d82ca12dc83dc66b093541e611a8d84a0ef07b426d850ca0eb0fa42565073a09641c67d885c089bb1374285506f87d210aa836c3a707a941ae0f7906989ae1442833c17b0d0212b2832c3b30851418e1d9842d0d82121a830c6d706ed417e0f78f64a0bb0e5c20b505b8e221dc281cc4e12071416636c8376a0af1b641bb8fbb0a0d415640285eea0a7026c064505183de1442827c1ef0a1d40f64048508a07307b4288471b8e361dc2815cfc5010140662e385ee90131f7c404470b8f361c2a7ffc5cd04bd3fa62b9901e8e271c4c2f74fe18f661df27e3c5e304f93f16029805503a93ef60968127005d3cde21b8f371ff9202e0db87288e271c4c4054fa58ba610b27cdc03f01823e6600e807c9f27154c81f4f898ba617d27adc3b3090d3d3e33588129e8b034407a4f438246184c1524f2383e640aa78fc0451e9d20b60228f9a90570dec7cc4737806a1cda414c1f32079209e2aa8f88904b15347a1436386c63ef2411c1f71e45143e27b850e872700dc1c948218ce63e9240fc369203120761b18ffe90370dec7f048198b523fa2409c4f11f89201e1be8f448fc315547c940fd807e03f23eac3871f8d1f260fa8f5a86f30d8c1bc425d86d2))) (q (q (ReplayFast.packedGroup 6 0x25fa917c4091fb948b6028856b075d2f6e60f860108992dde5ed8041044e2dda48ac3971229410e09c81e309161b4482185048f2716843d887b30f261df41f380031ff548ae02c8feca453153c1c65227834a1a821e1c4fb09fa0f0a7c1cf830ef90f0e02c83cd078548960748272a44713ec27c84fd07fa0fec01292218a6e117290fc4f909fa487605185b308054866154868506b5450630482a499b700740604975886225d21a9c353175f1ad4361898388de19724bfc6b50d8619721a9c97f06a6344427b89831a06140466d497f9a2213dc4bf84b3128525fe27c894092ef13dc27c8bae92a313ec27c921086a72544688897709f213f41a9898108d211c468e8d0319e2323c2a88477007a0e54657877712fe1eb4690c025003e045c7f68c1f0a5e1ca42018493198d260635e86b50d3d0d4e1a98c1f12a224c4159862d1a410d4e4c0835312a21ad43618117054a182432e49818d7a1ad4352497f89fa13ec56b8bdb026601045bb8953844e45024a8c95312a1255631b86a292a71af435a86a505921a7a4a8c6b50d86197c68884f709f248644a889530c6e2486490895512fe12e44c04955896a12dc4c14953a43204bc4a8cd1109ee13e44a98951096618b44aa521b928212cc4a35219988225dc0e784fb0d8613f41558c1f1e52340c23482ed15ae33c423b8cae84bb034c12e50af83ba202640485068f731ee43bc505589ee13f427d890d162a10cc5844b278342031a48bc4fb122e13ec27e905508662c9a82ac4f709f62cc24bdd05506f125e636a84371ffa202640485ee92ef13dc27d84fd12ee25e4857897b0862336a857c6c70d6a17d282ad0550edd0d960f486d90cd612cc1a283650d2742bc34952178232117290ac2db0615484e2fd85fd17322e14908c3891fc5483e5c88ad717051a5e3688696a41b1a040bd83308d2b1b4c3358694a2e71684842c54f22e526f60319084936f0d4480d4925937a26da490c921124a248a905c6e10cc9199e36e8666a413439c2c3422d8a9208b42c4507f837241fa903c1ef226148160288212a40715cc8ed520184c23f2a18bc7e50ec20c5a8d0c08d0b4246828ffc571078947f6152853704a547ee35d84a6a3f31b848fbc65d23eb1b042fa51f3889a002c1d851f19f42478a8c9c5550572464c10151ef8cea129a8f6c52f1f9547ae2d98400a36715148d991e9a17207fa8f3c08d015947962d091e38bce16f28f0c31b0549477e04685a107c947762b1804f075d476e16d8220a3b3159488a51d78ac616228eac2db0545474e05080a3066144a63269128a39700f41014d2b807200d46954291821e0abc14891cb040547461b6830aa39f3f841ca47398e721cb234ec2cd06d6068c34e51cd8aaa17f4100828f23971d4c395418783b6061a394c10f0e511a7634e835a8e531804227425597761ca2105c75906d60dbc10582090e461b9c2cf808904a90c1e1698306a39300341484ae3867628da4d8cae315ca12d44d851c78fce1fea24ec409093947161a38a60a38705fc1ab51c1859a0d6a8dfc51d051d46f67c88ff4a1d7024c8758818a3730f3c1e34b6596ca155c2a88c90a36f00740625173872a3e5c2de4f3f872a30167f0844c97c701343754b65a30a1d641b5836d1e52454c88685f70a6e0aa415f82c1180a2e2c63f8c97185631245f18381044a2fb40fe872b0e661cc439786fd0fce3e448db8b65006a45cc6248c9706de09e42f18f3f192145ce3ac804d0eaa0dac1b680e900de45cc8dc82fb148e46ee19d861aa3731d641b5836d1492295411dc20b0476148a8b9c75906de083c17d8a2c9e7f1a342d185ba980b0db41b5910d057e0aa43ac836f007a301440b8735040208945ae9173170d2f8e1b5836f17c530161b6803d06d644341548759180a089479f4c0586da0dac88682bf0552454c2fb827f0c3e30125aec759044a089c5ae51b786de45ca8dac5a31049455e2b1804f0b0e01cc21a83ae9f633ec42de47598d921adc3ac9156a367158c7a5c5e70b0d3d1e05884b71ec116a604985a908360f923a5c08b0e561ccc3978f4d0e0e3e4412080ad1e7a16f42e085c90d9e1d2c40f4745861e1d12003c41b000e3d2c7a351b18ac6161a8d2d16b0e8e1c1c8b74c458d224692602c36d188a3ca460251af833e03228d6c08b011a2fb45eb8c72a3570adc10046eb806e0e543758072a3531ddc1ca51a78dfe01d28d1c10f0dcd454e1b5836d022e0a9a4f4d15313d1467e02780749eef00f479fd0c904012f8e04c825497bb022c0564bd786d60dbc5e9c5b3014609525e7c03505663dda5d5d0b90b0d1d665d587589797004c1d24bc78b520f925e1c7b30f112efe2aa82b304011bbe37781fe977713d406981b6976f1cac3c18806802300443994bab86da0dbc7aa4b818b3619723acd19f17761d6423886b7037e2f8c2888bc717a607343628b811f0e119c5e78bcb090a14045988477177e0f2c32e4b81a33e2eec3ac8471178e2f8c35f86c90d6e156c5eb85f517ba1a7c2f38bb7167d1d665ee855117562edc79f919f17761d6401c8b8117ba2eac5f184071786000c8d18bd28eb31d645ee51a387ce124c2338bca8eb3467c5dd87590552468c5c0840717862edc8d2c55104063ec47b04bb797c62f4c3ac868b176d468e5d5855117c62f4c3ac82a920961cbc7c885c1104a) (ReplayFast.packedGroup 6 0x13f45e68ad71945450e28a8d20a10f13ec27e8b6b15ae2d5a806c51507293fb630b897e9f5713ec27e8c2f15ae2ed25e7c235179d3d1e27d84fd241d3cde04c825099c7067c68e4cdf81fe01f2629c0450d7a072408b8415005e0264198819f026530560269142980303fc8194bf789f213f404d840297eb09841394baf89f213f42038fdc975b079c79b421185a608425d1cd251a321a446364737892630ca222c30102b21c6c1ba433d8d161862085c10b070e0d4c27d84f90a9600e4222833d16b21cdc67a8fe308ce308c64a8469072a34943c082b30e6a1c925acc4fb09fa15942b18ba28e6f00e439b8b7b1e8e08d47b687330dfa01cc0768cde8e6f13e427e854b16b21cdc2cf83fb007213dc5d681ff0e661cb4383877f0fd62f741ca858701d232542f18cdf072e244a5d6c0390a9608a45f08c1f206603a45ee87090f020e541cb8c9496b300e42a587010e5607fc7b6822916f62f8481980e917b92d2e01281328e6f0e047a68523201a18042fd830d184610546924703809a1cda19ec44502160cf43814b338f021c245ee470389f213f41fd852f07fa009400e8015243e0d4c36386b50bea168c01c854b09ee13e438187330e5e1c1c3bf8f9122de0e548f185c102fe31f434284eb16651c0e2d180390a9607fc825823304520aa45ac870316960e525acc7fd0e0e45bc0bf81328e07029c35e81c10392478c2e08c35179231f434291db08da04cc1998359034d0cf622285a300720d4c2a5833d02fe45bc38487070f021ffc39991e303fe3db4114839518fa2db48f38bc8867b11142d1810b00720d4c2a5833d0e0645bc38087090e0e3d343ff873322d2478c2e0904b061a1a14154835b18a51c0e085870308892cce2d1808b007233645ac87f50ffa3d343838b3296b346d42388ce29697168c04580390eee1e047a68709166709047d58bdc8e070cf42d1803906a6152c599870309c611bc35a86c31a3a197a381c5a30a962d2c8f185c10e0633625a5c7f50ffe3d3439a916920960c34154835696671af435a84f709f22ccc3528c5f0e062a8c25a8a9e966710146298c4d23c63e5c1ca470389ee13e425b899f15350cf690f86bd03920cd4198808b00720d4c36386b50bea0cf44d19193234a179c671841518290cf62d1854b03020cf48f18ff519b211bc671433d8fea1ffc7a6873522d20cf482544458216487c1a9854b09f213f4381922307fa0fec5fb801d0b3e14bc7f68bf30ac60e0460083530d8e1ad427d84f90bea2fd42f391f11666111459c4703a43e00e46008353175e2ff4381854b0d8e1ad484385f517ea179c5a585bf0ffe1cd40ff8f6d04522d645d691e7872e307a5a5c4f709f212dc25c8b4a8e0700e42a5921f09f213f438187330e5e1c1c7c880b10112100c2cf91e317e91c0e01c854b09f613f40ff8f6d04522d645d6804115ae015c03e8bf301d2158c0598bf50e06179c24a51cb85721c92873c1170265429e20d922ca047439c1ca410b92fe11bc0854f8b8aca013411782129edb152c7c54f4789f613f4027804d1745348628e861e9a3b0b1c1af4d1193ae340e0f486d906f23eec4ff4b0f872e2c3a678c4fb09fa15942b18bc515ae3272664c5210a3647ca663c43301a2079c85380f4991f13ec27e85650ac631865de8ad718e131461148588988313ec27e8bd115ae329a60fc04117b7015c0414ba397c22b5c6594b7789f613f45f38ad7196d2d4627d84f9242d042e085897e92e313ec27e85650ac61d5e5ea8ad719551c962a58fa68983124c39444958fd6161220ac609022e0b14152410b88d211c405384f709f613e420a87250216321c6418c770982322a085c3530eae3314676808d06f60e443bb8f530b420f9c24a91df0ef63e443c087090076151430b810b229a479c0588335046a07647b6475786f60e443bd8f910f021c243bb8f5300760d4c2a284fb09fa1d5c65d8cc1229a08a45e28ad7150211dc64e4757811a16841f3808d1e8d1c96053841509ee13ec27c8cc91a2a342467a84c189262cbc59b848b12e1042e01c854b0eee1e047a987ad0e121cd48e581ff046608a411a8725011a02c405680e90982317c62a849302151c9662882af0e49042e30b872902161c965e28c3318260aee16d8f2882171ca404683e301620f9c056852101d20764068844f0216043415d84c183022dd48198bd4857713b45a882bb0eae1c921a9cbdb2462323c2608ba3007625fc1a98557198e05fc234846f19e234440c08395229a31843bb8781059a1eb439a87292396307c1818f29022e310416d8b770265331e5ed9231191e13045d1803b12fe0d4c234846f19e23444681838f0eee1e043be87ad0e121f4405884bd001a122c2254bff8aae472a5edc97f17fe2f6a657c01720452ffe5ff897f092611a46784bff998e25fc5ed84c11746487c5ff808b2462323c01d838f0f021c2468e854f0b4602c425b882a898313046814b17962a10c458b44c192fe13045edc46f1a2113064bf84f909fa48cc3bb87ad17b61304234804519e211dc91b8caf1a4204ca260c35317b6122c919877d0fa205fc260819f18c21a4468e4bdba4661ddc3d6804517b648dc099819f246948de31a897e97b725fc2348cf1020e045c5ed52359a3a12c435e86b509f631843528691153148ce9188c8f071a153c68e523188e2)) (q (ReplayFast.packedGroup 6 0x17ae21881e30bd549d626b850a936f0a4c4db527383860bba938c6d50a1149be09b815885b31d6c16c526d8226052a2f5c6d50bd614222f0c3b30bc1498608f81d4a40b12c42065179806a3db402786f4a2cf052417646f18de21caa69cc035007234e27e8d1790e5d3dd62b59204903b047c93041b1868e20720d5c43113c5062e01c8bdd22ce07fa0c4cf7507cd057e0c481a90315056e0af81ab02b506160d8818491eb12e44578fd103151c7e368871e91e323d447888f3886223ca935c05f0441064e04b8192a4d33d0c177526780aa1222932c17b0665498e0318fcaa4a3017c92846a98aca3e2c3548586a4c30c74152525f8996114c239525d8e32056292dc4610901496600a801d0105495e02b805505dd336e0098cdaa4ab0c044eb52539e5e0f520c9c1930181492e022924a8e871d0c109525185c2088285bc1e9216d493e3b6875b225d491600a9244a49b045c15149ff834a031a3bac9ff1f761dd285bc6d9216e1dd2925c19f0266009406040b393c6249c24589de815f02cc00180aea3ff0f3c02c91fea49310cc547524794d610c453345eb8fba20142f54a61a48e0d1419b8a60a48f295419f8a6ea48b007403f5209a4120e52921c9e7130a0d1c4eb5241803a0942874c54921d10a463008290a19713a4865482b8a9e20aa91fc03923650cf62a6833c9e9715147a551cd8566473220ec43308391c7e19f871ea3c7047c8f1484983ba212256ac54b15a948f607f911aa47700e40ff466786d6199a8e8c2cb23a108b62b2822ca3cb00ec1ca51d98a9e3d8289ac54523c92eee1b48bbaa143079c8504f6d806a3db288fc22f23b134ae01e8d2aa1630d0489a508b89ae143283ac4d3223d3e960ed908a915f077485848ad89a641d21c8c37b07211dd636c877490b7036c7d2485990b62164456833910c9216619d834710b1216e45588af0682216a91cc1f703ea48de1ac835f02de0cca829c047080e414a7a4c08b1e9148d62a983949e4307ac790523387da037c214510b8c9a442a183c22505560c1a900c573240146062ad9180a463156c7b4479d899e48c220fc5070f3a107a918c4532445243e58d890f08662c2a911c1710955485e2ba83c4a41f01740ea40d783d6035c0ea51f3861208723a5c5a30e9547c66a68d2f1fe636128f3c7590452089461f51e38392071c8d4d0bb054946960f08158909312d42824847908e21242a048e183b607940f088e08f631f3c3d851938bae150286fc4c521bd0d8e36c8362a2e7034421a85c7083d453e04c8252a2871acc35d869ea07f1b6c32e501183d602fc7f34fed8c6a198a7f1c1dd030933363f187731f712cb620d8b2c9807333490f8c029e7f13dc27c8b1b137212e458f4bc9872e020a1ecc47107b12e0e1cb8b1287b30e4c1be851f0b022e0c2a4810b08d22f241ec8b9f1a1233a460d803d0c023cfc29191a89e7f167c2d08bf719810f665e4858108d2042c5c1854907260f645c28b990c02043c23b8cc9807a3cfa1ecc3d91705301623b8601021e3012459c47717650f662a483930b060f6460f88b318a71fc43bf838c9167152428f90110b0a22cc2f3823516d90f661c98583074e16041ec4bc98b063ca416d86c30b021ad43324bc5886229ca5c1cc870726160c1d3858102162e3c2348c8308ee11bc6458b8307b330041ec4b8389ee13ec58a850118f92dee0cf9026916708d45bd458397a20e4c2c08bc911662ef427d84fd02162e0c2338baf179a2f1423b8583161122ce5e483930a3e1ad436185810a9200f40858b8311662f34234865c91670df427d8477116622d41ca87770f061eb466483b10a46012c2fd860117ce2ec41628c5297930e4c1d3858117920f4a7a3c025002e03025e4c6b50d8616045e48fe317a92f267a38bc517920e4a7f1c46b0cb93d1e1c983a70b023d1c0858b829e8f2ebc1e94c6188ee124c5894bc989ee13f45e4841b0a020e5c5954b7784c20cc22c1c41b17910e4e2c19087046a152c27d84f90726464c1c48fe308d2119c6788b7712e20acc7bb43938b020e4c7f68b7687270e041c9847112e10e4e2c19087046a152c28f84fb09fa0e4c3bc87eb18c22b5c6598f4b193d31862c19087046a152c28f8be11e962f224b8c4fb09fa31822c1c58309fa13ec56b8bc907862ef44b8852f0b02042c7a38be117ee00f42f391731789323e0cf90f496b30bac1104971a456160e5e08581021630047a3451f8b0215842b285630b06147c843922b178225c467882b316ee307c23883d292e315842b285630a3e421c28a89711f562d641198c8e92e348ac4b8451f846a147a647cb7708e24534647500d85b60a8c00f91da8a3f158c2b28515006a40345bb851f0e6607fa28fc51f0efe0e4c2388c8ea01b16047f64cf189f613f48d24b59856e160e2b185650b06310256ac235040125de8a7820092e32f0402b91da8b071b0c2c086b50cba158c2b2858308d2464a2c1c47108de323c67885150a3a146c36386b509ee16044b882cb16b200f47bb900d0b061ddc3bd87ad1f2218b42dc8977207e17d456a503f8966122c2244cf18aca158c81f91931f561604119810b1e8e145428e8f77191e2ebc678847116ee450c40688170f5a1cd41008005089e124c2368970a07f15942b185150a3a11a42338b77191e00f481f51a598222b5c5d8519389f6) (ReplayFast.packedGroup 6 0x30e40ea53738c7e18f42a0471b860a1c6a26cc4d90a154dc6320865ca6df1b6c316859b254e17d29b6c64126d70ecc7ad9369839610b289bc1e500da44dc07a471b80da423438d8fb8a6cf1c6c97a53658b264d929afc6d526bd4d962cc8fcca6c71b6c34f5361876644729afc1e7086e1422410c85b104201649af9226a6b7009c20052278082020a410c0db0ba61cf40f581052022489c27e85d310421b749ad52278d721b742fa864f244e1a7a9afc5d30dba4d762cd85f490431b7441086cb0cea3f029adc6bf0342067c35253598c4a40fa680c759045234029abce3305663a9a9aac641090d4d4e371850aa6a315e4365534f83e609ba85fc1e506ed1e7e2e690bf0f3e097a9a6c77f22bd4d2e51c8a63068a29f29a4c08100a601642165347878e017439e4ae3946a2b8c522534580b202029a1c3450da61a4c89253418c5a4cfe27386a6a4d31aec35785f4a0c316442cb8fcc8ec305248858f6f24c649a23a6c62d207d0c662ca858f1f9906a63a68fd50ec21da418c81a920c142be12e90bf0f3f1e7c3a74a2587b20d4a008c01103f5273636a90ae936b0cec4e649ad935a26d24c5ca25096e262a475c1df11d54aa632292a8a51b191c94652878c8a4a1a91ac03724692b5601a8ad4a67b154491d51678c9a459a931c57d24c541d633e9074a18f0dbc863526780b2499a99dc5df0ba609d299cc30514c94cde75182291bc14cd611289d8a6673a5c1148dde96672ccc1ca533182e2451a8bbc039045245da997c3fb01494cb600b801f01054cae2b6855b0b394ca62a0883b113a122c44a532794fe2a142188a86a64b1cfc3b653238b560fea578ca6515e22662990c2291b854af695e8f6ea63f00640108082a42f016490b531d8766442a98dcecf045237aa98cc15d26031c6c1b852f1838612aa974c5571eed06ae0d589e49c07379c1148eb0942f37cc1148eea9423284450b4d459a8a08d41138e02a56b4a4c5e2ca7b178a29e2949ca6306c629e2804d009260135269498231044a3522949cd61044e3792804c6bb0d6618bc9494e059bfe089c6c241ab83562772508ca15086228426cacff720123d226c6cd951c0a089c6c64d95846a08a46a44a0d940e282c2188a0c9b174ba4535496ba56a25aa5e3d2f1160d024e0498bc694bf297c5364d459a8a08a46c54d27844e3652509cd27045234da496ca13091624b243bc83510ea122c43b53178fce357e3be915e9a8f4c646af8233044a351a6afd3171abd4c661188235044e378a77ac54b0aa2155c77a45778aee09a47e55317845234f298ac0371f251e4e3c98728a60b089c98253138bfa1882988c5fb0c414c3e9878d71045234fa987c227046a37b21f2c78f07c94c0e1139302a61b0d8c4ad530b8a961c0a984cd5b044e3782404c6d510114c1e6bf82271bf12ba6574830512c5434e8698235044e37f2982c04d0de94c0e02692fea6031acc36092eaa5ff154437ac0350dea0802065c421019545de0459176a5fb15441004077806a01da860c5a30116430405652fb8a9e3bda944c04f009a37d24afd28914c5248e491895ea5f33f5412e5289932e0ce452b495fa512257a578c33914b1297e52f89a295df059425a8fe295d72bbc5758af0a5ef152c0c552f58dae0de2979c55722994bc62188afe95d710c4575503d8daa40f2977c1e90db214247dd9058a5d34ba44d052ed8c5e197a975c62f0cc1297e19c8a5ea5d30ce452e52e7816e02f47984ae58376072c08249cb870a0e0c1ea4923a51207840ed8922935b272c19d83471359272e572833913954b963358165096e126296ac17525a917862ba85e0a5c7133434f52e180a20852475c1e103ae23aa96fc1e90a1101961df80648ddf1bbc03a529d8d824a748c952dd823211ca1a6c69106994b6e14090b0a56b4ad44b44adf8dae0dd24dac9b515be0d0457e52d9855e396271dce3b05663b1a96bc57507914b5622d84aea5a7182415152d181b610a237dc0350df54b3e22b8484a51307a40ee81e3123d2b065628ac309662b0257cd28f2511257e4af81d713692bd657c8af708622bd2966c54f0dd54b2e2d583fe812f025c04a81d4a593011c06052c7823e0c7414f52c580ba0f12961c5ad04a14b061409104a57f004c00e80c8a57b052430982eea577071419952b98996129a95bc4db20a113862709050a56b10c44b252b3911622242a052b1a02e2752957c207225d4a9e35986c117013c8e2b6859c8d8f1b2435d86c70d8240d479181f503ee4a9a956c2eb05d205147e541858da212e40c252ab8fb61412953d2a705dd4aa622a84849ecf070c7b352a783860cca952c45907d2129a951c04502654a86149832e8fb307cc0fb82e8830b075c28287db0fb21c647e7818502b143e63e287e4a16342c41a0816321f14a7e01a86f51ed94a761d99286a327176c8c9529b93460d1c5525299803600a406452978692265294ac17b06b94a4e16386a0a5231214240814707894a3e1c483850901184e0fb83890c26150241dc8391076150244ec89b113a1502946c29705d54a2e35986c10c520c2433052899e66121a943c45509014a1622a8f6e813b0274128528389ca105a940c6d1208149fe1a389a0a4fb0524177527b8d661b0432e48fd886e200621888fc8d2f200434b527980b210a293bc1b909551dd625c83470ee9)))) (q (q (q (ReplayFast.packedGroup 6 0x132427a84ef08722bfc3d083cd0f06114465244c989ea13bc2038439197e1e847a983e0897f01641e68082897b0e6429485431a0e011c3e687b70f821ef43c187350fde114465884bd006a08d45e784bf0b12308462185651e560b6c5ef44bd96f203fc59343998a52150c54f83990bce1e5427884ef097a137c58284c9160512f65d2817f1a261eac27884ef0e661f4c25e47ab807212fc7d38c4305520acc610811705460b6c7c78bde8f2b0e642f38ba5153e05fc27884ef0f2a32c4228878d0f121cd43e88b8d16f91e561cc85e7174a00e454f817f079a2de411a80ed09ea13bc21d87ab0dfe1c249c5800901550e662a184f509de0e6421c87a10f521e0c3f884510f2a32c41e68b79046a16325c6d1cb034631921ccc3990ab62bfa1ccca9f02fe150c27a84f109de0e6421c84df0f4e1f443ca8b7d897a344a57fc4f509de2bfa54fca9f09e213cc1cd839f16fa1eb458e8b971602114c5814b7d89e613bc3db848d17392a7e2a1879509ea13bc54f872b0e661e0c3d48451087632c407480ed16f22d9e0218b27879a4d1254fc5430f2a150c7d382a9056630843e7c04921cd1e6621192c48f2b13d427785e708721e8c3d487f70fe216f428d85848e9312742ad83e31a360e7c3a48d0f0f62119c677474989e213bc1cd8b0509862c0a26fc4f109de134c26f8b1a897f08cc8d5449d897e2df41f184f509de324c3ca849d0f421fd421d843901d2178c3e7840918ea16847fa8c4b034a0f843cc8749204e2fbc61388188f9f03a4593449d8a4e3d4c3d683e118ea12743e7479596fa2e345be8c9307c614a427a84ef0f2a10ec3d587090e6a00e48258bdd209a0aa41598bef1896303408b91e08f9f2c7464047cd89e613bc246479596fa157c0768b6701d2166404244bf96fa0f8c6448ca1191a324c25f8b8d1952324c345854309ea13bc2e0851b0f2a2f9421d479589ea13cc07480ed16ce02141e78c6f075612ec3e78786897f2df41f18c9319121a2c27a84f109de1f3463a840d07c21e543c887d10f4612fc21d817f01d2031a3e6c09b16fa0f8c3e68a9f16cd32a665a87fc953f03fc6448c930d163e7c54f819f22351f365be83e31912324c3d88c810d1632a43e64cb58fa612ea654c09b1926149c27a84ef1952100c5488a8d09421b7c34f4ca989e213cc1f48ca914ee0ecc5494a9f89ea13c427786a715462a4486f8a9e8f9b026c1f18b7d1912324c27a84ef09761f343d1843b01d24352654c5270a8613d42798c6f223a013c79b83ad17de1e1c2d1916c99432df41f18c8918d6324a64cc09b018931ae27a84ef0bce10e45f2c7a70fa212ea5d3cbe5174d2ce659c84f509de179c21c4be589e613bc1c687b98f7212325d3c4f509de0e343bc87a30872179c6834b7d974e2df42a1881b24522de25bec7790f46150c27a84ef16fa10e40748fc6974f0f8c5f2854309ea13cc5d3804b00b20e343bb877d0f061eb43e883ad163a12ec650846319512e9e5d39030984f095c13b4be5974e457c3bb8783206213d4279804b00b20eb46584ba781d2150c5bec4f509de10ec59cc60507192c762fd84f109e611223d8c4f109e617ec25d87b1089112ee27884ef09752c1e27884f30bf62c1c7fd44bb8d1612ea583cfe108911f2e3d687b68e53025404d873c87c313d427885a107c1114627a84f32319112e02183d101010f8e6918be519321ca466584f509e216841f087950f660f8c3e5804909e613bc23684671a2e33dc25e84bb0982112c0bf8691184e041c63582c102650f8e27a84f109e63d4c3d683e107c61484006845108ce33da394cbe5193211b46918be5193213c427784670e5244fc58385e71a3e156c58e839726a62c6a58ec4f509e213cc2778b3716522cbc7c3850d076606ec2414b0797ca32642338729227e13c42778b07166e438459c4b0797ca32642338729227e13c427783971636438458e472997ca32642338cf71a461ca41cb8407174e2c1c27a84ef087603a4076808516f92c1e3d087ab0f5a1cd49c782a920951ca65f28c991a46012427a84ef0e520e942ad8d1f0bce2bfe5838aff160a1b947c4472997ca32642338cf71a4613c42798cb50f5e11242fb8728996b2f9464c84f509e613bc3c287a30872179c68f918107962df465a804f07591ca667b8d231a2e13c4279844b0e524e3c0838c2705820a9c63586a71ede1a4459a538f89e213cc22584490e52041c2fb82a5184d2f9627a84f30aae4e3c5be8be5196a013c1d687830eee206a5f2d38f16fa4e345f28063070a07cc27a84f109de457c3bb87791ea61eb43d1843b01da2e9c0229391005e022404d83e319954e4627884f3020e04642258cf6a71f010427a84ef22be1ddc3bc87830f4610ec074807d09ea13cc0258059075a32d29c6c22725e52f8e2ab822717c5059e7a680910486059c37346018c020a3a1f3c5a107cd4e2e01980728f3f034c3cf538992122c142198afea70f18943159192a70b0db432186caa3d7028c8f5537f80c64dfa9c1c3550d4d4e062ca858f0a81241e4a5806d120d4dfe2be83c49fe33fc4101537d8c92121a889c32122254dee85d82a0a2a315548a8460b8c1e182c36553798ae608829bbc963121201b450246058f4a1dea301c6050c061b2a952c67925494dd633b83329fff049c09680e09877034c7ff4c399876) (ReplayFast.packedGroup 6 0xe740dc84c309561abc285417982f20fe21ccc1af09ea13bc54641af835e0ffc1cc83bd07c213bc1d583e916090eae1de81af07fe0e6427783e1075643f21ffc3e1035e0ffc27984ef077a2cc21ffc4cb21fd0f860d783e109e213cc27786e3168d0f861de81af0d6613c4277936d16350ef637181ae8757132c58241af835e11bc1d583ff09e213bc1de83e1075606bc212860708a910961ff83bd09e213bc58d84f107fe13bc1de88d511a60eac21291930f8110960d784f109de15742ac83d316350f861d98b1a877b0eac1de84530f550ef61d583ff07d20f840e2842522120ef21f0c3e907560ffc21c86bb07c210b221cc3e907560ffc27784530956070c25e842d07662c12211c46507a50eae1d583ff09de13cc2788b47035e108c1f487ab08ca1032211c3ff09e613bc59843ab87fe13bc27984f107562d1a1ffc50b07fe130c45b43ff8a163d940dd81bd20c6130c3f743f582f61a0419743f38ae2462a1f1c6411eb50ef60e881cb09da1b2c1de83e187661f321dec4890942109a1ddc5db077a10b21ccc6b30d624daa0d7c1af0dc60e621cec4c30a190e660d783e10986142a0d7c39d035e108c1f084f309de0e641f183b307750f8e1cc83e1035e0e7427784f308aa0eee1d5847287330e740d7842307c20e6427684f309de0e241dd83d508a6232c22d84592326109c21683f5094606f40e890e487770e240d7842307c20e6427984ef07660ed4465867908b2464c2a083f30e7a071425683ab89962cc21cec1af08460f841cc84f309de0e0c1d583bb07660edc465845b08b20e74017919307ea037c39e43bb870613cc27784531196116c22c839d08be464c3db842d07ea1e1a1d5c4f309de06bc211839908720f841f183ab07760f2c22a839716610eee1c184f309de0f6c1d983b7076a232c33c846d00921eac25583f507f10eae27a84f3079a0f4488e8cad19de2c743d7878507561fe42b0909317b106be21183e1073213d427984ef1682231446381af0776114c1ce8b03077219e423684a6877706bc27a84ef118e23142798b4108460f841cc8453073a2c0c1dd83b90cf211b425580a107f305d401741af965e13cc27784f51682108c1f0839907ba0f542b883bb09de13d446288c70cf213cc5a081af21e2114c239879d15ba12c426689c7168a0fe43d284af25aa2b840bc802f216204c41408ad287f313d427784cd168a2314463867909e62d043ce89c7099612c48788add08a606bc7af849f07f20ffc29b8b43002e04c456982a306664b6c5704b4389ea13bc46388c509e62d047998b398c8212121fcc4ef09ea2314463867909e62d043ce89c708a606bc00a802507f2150424e8615026609fc14c90b115c12cbe27a84ef09e62d0421183e107322cbc229847309962caa597c4f509de231c46284f316820f340218b0388a64a1c89384830d7219240e18f330a820fe4257442389ea13bc2118b0c8a870fbc95c442387c2108c229854295ff174c791442389e613bc58a83e108aa108c36086bb08424524242442388460f840e5873d07d21f362778b04884711541de838507c20e6427784850d721914211873d07e622e42a04423838a108c2574455890612040e586c108590f8627784f10f9a234c27a8b4309e62d1c46a845507322bfc1f0929d26d2120a57fc7cd09e213bc58d4a9f83d63f9a3e6c4f309e21f3422a8a9f09ae2e0c2394a9f89e613c459747cd89ea13c43e68aff16521f3457f8455090213c454f4aff88aa12140dd908a8f9b11543588f650376120c28584f109ae1f3454fc3b316051f3627a84f116510dd686883748f774d6c2a0445588aa1f3437187ba916f13cc27884d7165d1eee27884f324ea2cba26cc6df09b1115627a84550f9a1eec1d984f116521f4e37192748f7744c427a84f1037606f424386b10d8249d42168b2888ab1f341cc8a9f0fa6135c285850d0d621acc0dd838909ea13c42798b13161622dc22a84870e7a0ef43dd4a9f837a14343f7c4d70fa713c458147cd89e213bc58d84ef09e2234c27a8b4309e62d1c1c4839907c24a743e0c42d03962cdc9be8f5b0d82191421387bb87d615023dbc42708521aec87947ab894e12a435d90fa8f4f468482547a582f6428a33cc6790cfa15023d0c5d30e791e562aa868f05724c422b7c0db0859150e27984ef1629137e39a933c897b1b042108488893b15bc3228540887f0984931443987c610fc3ca85e709ea13cc27784df093a11b425e87b119ce10e42a1848c893b13cc2778c851902127424644df887e179c27a84ef09be0f8c21f8795190a1e841f18c6b087d1e8622f8cfc8f2b151c59c478781c600ba3a4c4f509e613bc9a98b408a871e943dd44bd99fa33ac3e6849d8f962c72228c7a50f0d10fe68383e309e613bc246843f0f6e1eb458e846719e510fe64983e30a8e2e9a1f0c4f509e213cc2778b4707662d0a1ccc49d07c61d242288543073212f423685e707c21e843ca804709ea13bc661809b0f4e1ccc3d48fb5087d1e9e7fc8c5d033e414a1f0c4f509de0f8421c87918f461e423d0c5e709ea13bc34584390f461ea43fb87f10b72146c11a8f4a8f2b179c27a84ef0816101c21c87a10f4e3d4c3e883e10976330a228c74907c6127425e85e709ea13bc22884df88721e9c3de87cc89931b849b844518ab60e6425e85e716e2)) (q (ReplayFast.packedGroup 6 0x4d3a0fdd10b24c6459a0d4c36d02824984084c64305d500460d48039235a042423c875906d60db48868c0b03f6004451982b30556325c8e88c2a80230a1c1408207041221f400841fb86da0dbc5138281145106a6084847906d62e2c5b2916518162fb4187917118910426154847916a61d641b0836d06de07ec605820b145229240d48b8b22ca2fb4187831304b2312416382cd033e30ac64b8993044a15542fe81db03fa060c395871d0ea61bcc084828e83530aa40d4904b192106a68d6836d041629241b78a29055211e41b5872b0e5e3d4c7c8823b17da40541278c731922167c2a891df20e60f9c2de825d067619ac0d4423b86da082c0fd8c0b08f21d641878c49058e30ac11289d2841707ec60582a90eb20b4c615820b058e3122105c47905120a1c1b5836f061e2fb480a9165049e31cc6488b8b0b3e0dfc2a8904b007241cc39587350676082c51641fb855211e43ac836b06da0dbc8c18b6518fe00e41c082bf0582454c1628c2b189217dc29b8c97044a093c2aa81fb17da1cac39887e7092e46ec11d8a2c892f0aa41b691bb149111e623c875906d60dbc515847b840e275223cc36d06d6291a22ac5511f624cf2223c5650b0d0f961b5836d057e0a7a1e1c5a30b8103be04586e681d7187c8e385bc800f33641f2835301de322c0038cab07862dd47b6872f1f2203ac5d78cc5226a3452003c3e508aa0d4c07580ef19162ebc6628d1519b2001c8d943e587ca03ac0778c8b09ee13f466c844f1956111c5ba83d101fe244a227c4fb09fa0f2c1cc444781d603bc6458baf198a336420d83e509fa111c5878b2c888f03ac0778c8b175e331466c841b09ee13f42278447072e2c32223c44f01de322c66c84470ab60f9421b870317aa15cc1cb859c889f33641f284f709fa4c9a1f2c3e5088f154468a43e58bc603ac0778c8b175e33141f2844716ea00d40ff872f1f223e8c68a444781de322c07585e307ca111c1a98cd9175e331427e83c307a232ac20d8a06888f03ac0778c8b175e331428f85870fd21fcc3c1873503fe3db40008b75078632ac403841b19b10f9622a80ef191603ac66c85e3175e33140238d150b4216f43fa87fd0f063d4c3d483e516ea0f0c1e880ff1956020420d8057245a2f521f2c0ef191603ac66c8baf198a13ec27e822717aa2b5c655841b087a024c0748bf517f903be0778b750aae03ac40d914d0f0211541188735187a2ffc15486591a320ae41598c5f183a0c5e022819f21cd03be2ab803d01de115485440ef81d603fc66c84fd23fe32ac0338557007a03ac5aa84f709f613b427c80ef198a487c5fb8bfd0b3e345441583950eee1dec3c18f911ef617a42f28cff062e0f942188919123611dc23c866b21f2125a1f2c4fd23fe32ac9168c0117a90c5e07580a709ee13f45d68111886a2a32077ccd909fa47fc2508caa81d72d5427b84ed09f213f45d08039062e2dd4227845523fe32ac0888c8b0aae0e5466c8cff0f021c2422380e901de03ac24d8cc5081e023420d891701620f945948b2b08f211ec2d285a702ca140c405449b974200e40888c8b0aae0e543c08709088e1dec7c8921f17fa03a466c84f709fa345420b8f7b1fb210d45954447815a2f740468bfd243e331209ecb5108e5044618b8b75089e11548c08413062e2dd45d08039089e11541e8804309fa47fc655837d09ee13e41ef921f17fa345466c808b0aa2168c256904b095e178c7bd87f50ffa3d343838243015a02c4074816320aa0204487804b0cde1b9c24d8283027a111c08887c6895f0c5c5ba844f08aa156c1e884fd09f216742979259080512b604584f709fa1ccc39787071f2202b47bd80e91215113e5d0844f198a345499e872f1f22487c5fe85a30aa213dc27e85bd0316336421a84a3886e286a227c31716ea113c64583c3195613ec27e84a30aaa152c68c835308ca0f4466c8ced19fe106c23b8b0889472e8418b8b75089e322c01c81ff0e661c1c04683c31956042c23383d119fe33b423b80ad01d2415466c444f974200e42ab81ff0e661dfc1c88d14862f2e8425e8d190aaa12bc6628317007207fc3998707243e2ff47fb8cd8862f487c5fe808b089e15542c1803916aa13ec27684fd044e08d45ea8ad719560df425184ad015a345466c87010b4643043a5900b1b2a059c291868d0d121a1c82582830b9615a418b44af897a34642aa8ba1007213ec27e808d0c0e089c5ea8ad719561bb42578c8a8ddb0f7c0338ba103a6070427e84a30dda3364082841b12291bb60e981c1020a104c48446078b0600e40ff87330dfa128c039458389f613f4026804f0ead13d623b9162897b2e8427a8cc5243e2ff404584bc89eb2e8404684bd897a11c464544ad80721bb438284ac897b00e42ab84af90361e0438484ad815a128e0768cd88943106c8af87770f063d4c9168bd50ae6015c7e5809304c22ff21f2c3e522bd11662aa8977262111561a9823504522dd42c1810b18022e82227c5fd0bf630744a88cec887317ec2274425880e011c06143ff81160ffc28b85150e8609021ffc1ff07c21cac28d8f4d04810fe62a582351eda42e48eb43e18de207fa1ded35f1f764bd21d5c64109010e7631886270a810e662b883c0835f0e640d784f509e20e741d584d716510eae9a98398873b0e641ce8453073206bc2618748873b) (ReplayFast.packedGroup 6 0x13944534909856a0ae415784e5096214f401680230052006c1c2838906fe139c23784db1182398445f82a3208644a445d48dd8f4e237444cc4931131237644580230706006c779915f0f021cd45ff82af1cbe208c8128893a28e223a217d19d07060e1c77183851dbe3b9c20d8893085e079c3e6827687ff00e41ff48db806a15447d881fe91a715ac1f048cb87060e1c208488b9396222a462c2b725d122f62a7881a916f0acc7c948a58d721abc33048a38db64baa43ec56b25c1219e35c86a08f8313443e041e7870a0e1c96840f383ce03ca42fc59b07a5141e0f38f350a0d210e26b87ee8f9b0e141c387a88f5f1ebc3e688669083122c3d588c29067122c820480b846a349a403d02513951ff625988bc8f9b1f3446e47ef805a0e0c00d838908e618d409947cd896a236a3e3c48b10651f061c3838923dd1ebe3d784b7097223523d7c8610966217a3d5c641251d10be2ef8385070e039421747a98ba6109a3d3c171220d042614981088f4b166c26447938f2628523cad1911cf11816302843c8f27261c3ba8a188f0f0284201476b8ba6485a34bc30105ee27f20d8c4b903620d1c34b876a8f0b193495e47578eae26bc1a38ae68eaf0ce44da474b834242023a4c90324922a823a1ca1d0866288a382c5a50de3048c7b746ed82862ce2351c641259d1a7636086b30cc9145e06f85168cdf1894315854081bb0dbc06e80a103a9181e05184108c030f2429784028bcb190c17745cb870a0ee4942854089bb1b7c26e45c1861e4724121451787ee1cf2284c03b011602b438087091e9a1e04120851707291266903807c8847174c96b441f8c8219921f1c0db0f4106d61188b6c836708c46b44169884608644a4827115720dbc45288a3240e190c55b81b302d209c455c89490846481c55b81b30daa078c28487dd100a06d44f5841f07c6160488e901915610f8e1388ab91292108c9038ab7036606d41f189ea883f0f3c1f1c2331e1506ce0f186d50c86122c5598149090a442c87883e308860e9c1e78ab515621d3421885c7157644cc259866b0fae107c3e181b3093106d61388ab9240e2adc211864304322524033836f114a228c2e0925102d2078c36a850920821f5c0da81390f362acc1f18ab12216171c86245c184e22ae49038ab706de22944518e9302d310c45578ab109fa10ac88e81690b820f3c81f4423929227ac033827115722a9c80f8f2f1fd20c2c17e81370af617749038ab70daa108c82084310ade2ac2211d207156e252424586631566108c24045c1a70e18ac7f745bb873a4dc20b4c4fd1576229445183df07d20fb455a866b096616ec3eb87c31e9e41ec0b489a702c22aa40f5901106d63f147de45bb87d22ad455d84b30da214140f189488b4f276447c806d12711696326927c8a070ecc2b744bd82a6467a115c04d0456465a257c59526e512a605185b304a111ee2368e52869b17ec8a8424fa22e1db2106d05b01e1074611a91788153083462b80a91736067c1a641bf8c5a1a7a054c36f0a062fe404580391a0a12bc0df87330e0e02a4074836b049e083462b847b0aa21cbc7c882790bc612f42dd41bf9a0a1d640e681d1037e071c254933d1a16089468086591871140e68280390aa211ec257820d18ae093c1b5836f17a632f41ac808d0d0a430a257c20d18ae093c1b591c288f70dac1b785a30b422fe45e98cbc869b093c1b5820d06ae315a106c20d002211b41b5824f06da443460c834d1a160ac419a86bf0d6e06fc0e38cfb0d461a3c5558abb061e0ce45fc89ab22ca069a1a6c20d08e20042127c759039a07440df81c70552093c60c918519ca11ec67d834d18ae0afc1628c391a1608943ca8555102e1cd40fe447b841a11b4008424f869a315c154820d00220dac1b7847b17f22f4c12791651a0a32f42cf8b9b0aa200e48398c450d1a33ec2358d0a88f70d3462b875906d60db41b7830f145611ec523434d859a0b1c1a0c6c50d6e1982106cd0506d60db42578d0b041a3064304919d05410836106834117f2153c01e85a504061cc43b2850302fe067c0d08c5719f60c3c1a6450386822fe42a7803d0b4a080c3978f91095e342c1e186850b4e315c18785028b4f0dac8e045a5895e342c0e681d1037e071c15591d1187108361a08bf90b46153c1bd8759173600ec04585a502fe45bc38087071e9a1ccc8b48f49041a080a2d2c34117f22e6c2c18c57011600ec2d1854f06f61d642d28f4d22d23d2410690c92095083614282830a46083437345a586d61cac3fa820324320f0a2c1d16b055e3d34395904a897b1a141ac4341868200ec8b28b9a868312f462b836f06d62f4c65e84af1a16153c8b28b9b011a1684157904b20e61ccc38380b10682140e234829119c912f61b7836b17a632f42578d0b0d3a33ec2348ce509261e4a254c36b06da12a482544af86d60db48c884a985520acc8868c1888b742ec153417582ea116c25444ad84ce3f2a0d6c0db20c60ecc57283d5080e4b4207bc26123da1f22078c0f1035a03da1b3c367026e1c52250c97312ea25ba24dc6d302ca12dc0c344978c86199211dc551047511e62978537054a4ab21bfc843108200ba0adc15b06c307848714313821e1802147c54b03f90a2608791cc850f49b40ea40aba1da02aa140c26f04e908ee01c87a68417407c137420983ea))) (q (q (ReplayFast.packedGroup 6 0x1db43b487191faa21e4139815d1876224442d825b07664aca12dc1f9202222320fcc01b004214d41e3853f0a5a14ec0f983cf10c905760748fd5004e07dc01081f30a6a07d410388810b4a0574431825d0452352c4488e1b2372216a0aec01b03ee07cc01382071102169444d84ef0a7e14b429d853504b60bcc31c82ef05d204d4178830910724ca443d815d03f21c0a426c37720b207844264859893605fc42c88a1110e2214441889b1f4a058c25c87710e423f8a443c8a10936009c12b888511063e943b8872110f209cc82884b120750966013836903ee07cc10382591102169444a883909e6443a43cc02704ae09d234ac6e524e9126e45081f703ea0cac0b7885309360d1c442449b804e1a5424d820710d11a5643c8880893707cc0fb8dd303ea3734195816f065a19a438e830d110a21a444b885305f212dc0ed849b0d261a5401c82b30aaa3fc48b4487983ee07cc0fa832d06561ae4939486383e607d41138dcc90c3095c7ca485f8c6a132241dc1f703e61f02389c62d0cc5033636a85c70e26433a013c86910c6226c443885f10f2009c44281f303ea175413780cd0db2218429f852d0a7614d441d489da642364a443c879110e009a42fc879004e217c443c271105d217e43c886310be221c44d488fa6ea0d5a443c4331121134e370935c804f009c4464187872e0f4a013c27d004e221c44f8879111e218c42f81871122221442988a1113610c425c9056830f21e406c80bf03d6134c0828187082d223e19a888f09a64cc244ccde504523aa2443c0270e3a21e406c82090d761acc80484d1110e1a9420b80bf06ad221e01384d110f2036410490090e3a1aec35986a506ae02fc0f58105030f008400c8bc8804f21e444380bf111e029c013853b10be100c44c840d0962138c0c34899817e223c07f80d904121b0429681f30a6a0e5c2ce8d47261e1d3468e488790f2009c29d885f080610441cb888890cb4ca498d486390f2223444380d904121acc8354187910a061c43188df0936235a0c3c6d71132219446c8165030d2266429849b112d223e19a888f11272214445c8530672220a0dec1f703ea06e40de888b0665221e43c888d110e09f2447c1f703ea0cac19681c511171aec104488783e607d42ea86e504de06f4834480b9016284a430c305226d217e07285df04112176258905c90a31c741ae484f8b363e22425cdf1044e35d238ec17b0e39211e2ec826e87130e2433186430615211600d83192005210e31684e727050a6e14d8332851b085428e828c9083155c982483f803618b435c9365207d20f6197832b0b623cda41bc1e90862171c29c41e78916079a418c26104e9208e0d0809b213d201e59189bb096e2c6a3f7c5650a9631423e6c43711f51f2e31f857e8103010c04046938da61a4c1b947c7803619ec33f93808f57101c3d3c40908e51c760fb81f50d020cca29ec0e501b609ca29cc6d712f510be0f0936723490e263708b8084ab1b6412a43878db64bb21c2c64305d9060e379871d03050e0e368850481870da4061437f83c24bd212acccd25bd079e09c91a48187173412a401b885e1eac00d402985ea4aba00dc02900361fbc00d8383070e41dc20688be8053006c1c1838909fe11cc30b802909161fbc31686350f4e214441e884b110e0d9417f88368053006c1c4838308e6185c3f7862d0c6a1e9c46888a9119212cc430401b8f560dfc00d80c3091620fa011c46f0cc1006e01187ab06fe030c245884f0036201c0f380290b8e10c42588383070a1f1c1e985811399030e00d888a8053231c420884480470e0c1c2885e8037136c26b80230052006c90380c28a670d1c24d452b89c603221bfc887004606841bf88d10046138c94c437f90ba14e4299852b0a7a211c0f08023014e12c41c18385068e208c46687cd116a230c41888f4805b1f2c22640239196223c421802d004600a400d837e911f223c26b88b090871eac421487f8e422bba430c87f110d1f1e01680230052006c3e384e506ff22fc245837e8f8f1f1c430488fa40e201a418c43107a6166c46747cd870a0e1c3e692d110611f3685087cd119d222e29e852b0a7214cc44e484b9096122c46a487f8a7a14ac29c8533108e2324468866b2685215e7bc915e90870e0c1c3841111750d3601c834c9047135c45d47fd83921b2a260c03d0aae473c26047c18c860ba23c7c41b23ca1e3c8ef47af856a2ffa217c88f0f5e10bc1c1838709ca067c207442f885e21fa3d7c42f0706215c757915f0eee1eb43fe889310461f04421846f07123b241c38ebb005a3b3426087af1c7a3dc425347c187123b241c38ebb0f82138c44c8ecc90470e2476483871d76222c011801b09ca3b342608e3d204a208c8a3489387060e2443f84e508e51ff61c18eaf22be1e0439a8bff0ef63e443bb878307120e1475b802d004600a4299801b10fe1ff476982b7056639c471e91db08e6139c6f5837f0962136c46087f9208622fa3fec893118241dc45f846f0f4e1ff47664893870e3aec1c18eaf0d0a4764768487f805a006c0994857885e21fc44988570686221a449c42f1116008c1c1801b070e23744538ee322be1e0439a8bff05720abc77f88931c95237644580230706006c1c48ef122be1e0439a8bff05720abc78e8e5b1127208c812846f1125229e21788dd1212) (ReplayFast.packedGroup 6 0x487c5fd85a31efd25f648c839709ee13ec4fe8b490b9a25f24fec919072e13dc46b848b12d9271e48c84b1138d273620b813d139714dc5fb49c7889e10324e2c4fb09f2304c9088cba938713ec27c8c23242233d24e0c91319a926d66369159181117362458b18888b078422241f981a617340fc49af982e11dc60849ab97520acc5c249a79f5a43dc61d49938d161a3c6334987846201d24aac6bd0d6a25524c0ccf90566305a4b7c96f1a1925ee92e876c92ef11a44a4ccc1092633a248cc4f91292246427b8a8492eb12c44c0496f8566306a4a4c4b10d7a1ad40df44c1990e306c67484c11981246e48d8b3d166e12dc4e1491b9236271425989c0923712d425c8b3a92332a0c2598a88922f01340278392922b004c8db490f8bf617f46418951181d242e271862d2059242636086b30bb6175c47ac6330cc123ce31786db1f5d237e00a8f988c6718cc314854091bb1e14931910a91b32c242458964833b067404348d7872e2c8a46ac5fd0a9a1a342d18621101a3d343a985c091a3154c3458f831ff5191632281430905233e20489fe919b1904330444582721112465c01910e5232600c8868918f018490748c38b32164c2a048c18c5a1b6c3b143898b360e2245fc0e3005d22ee27186a6899b114c88c84cd1ecd22d689e874d0c5a450c7f547e5a4c610ac9bf4435886a23ca322c4812216191415147c58cd60ec41d6856708361f943e2907a8cdf101c7e48fdd0cfa414c267846724450c8e191835a86530ca40be458d8d821acc32f458b898614440dd91188a2b163428a858a8aeb15d49a8401b803619ba257c01b095d16ee00d85ba873b006c1ce47bb80361eea33cc01b0cf1127600d849c82f3006c0bc48b180363ffa0b5c01b02d522ae00d93648633006c18c48a980364dca453c01b2149228600d9060912f006c9c0489380364b9a448c01b2539223600d91929117006c7904887803644e214ac01b0529221600d8fbc9107006c7d948818036403a43cc01b21c920a600d882890eb006c81a486580363fba419c01b1f9920be00d8f30904b006c799402f803600ba2a0c01b0a811c7609c86d910651b1e00d8f6b0b620e72290c6210a422092333c465090104fe8da91c706790066013825704e6006409f82f911090d3e1f4825885cf190431a8660827f199c173834f0032057419a802704ae09d4442813f10ea214c80481db06e21db43b4875b1faa44bc61d88951122140c444434f82ba0cd41a783510e3a214c4508897110a076c7d2853f896e05948cd42e78032199c0ae8335004e095c43d82f504ea09cc442813f10a6076c1b8876d0ed21d6c7ea802918762254448885b0766222200cc667004207cc00c888110ca21ec29f82e710720c0c43c86c7105e01f40368d3c90cb2194440484f8dc2213a43ac15d027e0d72432c1f703e60c243e046c7827e0d5c0ae4667804e081c44086670a7e20ea333c1f303ee009c10388810f82009c103830911010b9e013825703ee07cc29a81f505cd14fe013825704e6009c12b853f027e09d229fc01b004e095c0ae82750a7e07dc29681f306160d5c1af86430d8e0bbc0e7866690c7078498c42e785ce4ab40e186b90665216601d838e909b3fb41ac48139b2208a46d547fd838e1ff22f2c1f703e617923c7c54f0f1d1d8e33a92e2877b07a41de474fa472057214dc173053504261848108884b026c21247038c7a4d6236fc4cb25491aae04c91128a2f175c28b43e5822e0f9231dc1af18f517ae0d78cd68a7706bc66e44f1835e333a263c1af19c1126e0d78cd281c3006c12b802701c106161a48184862b08d494f42d98b8e17aa0b1cdcf044e353209fc13f03da226a09fc15d066a04fc0b190591109058e01381f703e6169444082070a7e14b429d85350ed23f5461d88910ba6140c959413f82c6057419a8027112a2204103813f0c76221482c82f905b21db20b1c31502ba0cd424d888503d241643b887df09fe2284441816307061c74259889689370c3418a815d025e0d6218ac15d066a009c12d84e11042221444d88910b9a034c0fc82071102058c81484b11112223405f905c82c7006c0fb81f30b4a14fc296853b0a6a4ca20aec88d02c60574865825a84b3036c39e41b783ee07cc09b813910da169443a416390a6058c0ae81b7209e21e20dbc82f03ee07d40ae903711060c54442825902ca13c401381d9019e0da426386f3036e126c3b4874f0ec6220485f83711f5a1aac169881e898f07dc0f984c71102169444a81391071131e09b8838862b058c0ae8315112d126e01380cf06d207dc0f986f30ed20dc417887c0862b1b7c263425984b20ce4442425983ee07d40ae9037111622aa0fcd0591fae097a0b1c16303ee07d40ae90371125058e44d885303ba07dc0fa815d206e220c0b181f903e6096c12c8dd3062a214c013888520b21dc43b487671faa30ec44880db10f20f8c1ef849b112e411c446449b896a204a12cc88510d2416412c877085e700e4159915483f307dc0fa815d206e009c12b81f3110a226c434827304ea222c36c8dcd109a218c10387691a9622047ea85a504ba07e442d889085d3095c912425b804e095c139415d82ba2164013825710a609cc0138257256e09d20aec8590936009c12b853f0a5a14ec29a8885114221a4429888311361b4c19d81e920b2)) (q (ReplayFast.packedGroup 6 0x1ddc3c087ad0dfe22cc5ad8153009e261a37bc919072e04640e786c305da2f345de8f2922be30145d845b9896224641cb8473074e04640e786c3040a0bb479486f70ff216e44a489af19060b4c112887d0e761dfc1c6854f19e916e62588919072e11cc08c86c3039e08141768f29190e306c1698737071a1ddc3aa85b88e6f24641cb8737190d1bde25884730f061ddc37b8c87071a1cde2a78d088def1e0c3bb87890f66046436181cf040a0bb479483a70dee26bc6078c17071a0e3c28c8f388def1e3437b82d30b73089443e45538232074c0e781c1039230e43fd8737180e24845da85530b7230da2a9c11912422ed43fd8919025a0e5c61684b108d22d4462385370aa60e343bb8783186a429c6198bf7082d248608c8737039e1b0c17587fb074e246409683971fd20f5239bc7fb074e046448c812d072e07240e981cf038230e40da84b109f61b0c27c81f72422045c2398c371e52182423b82ed0ae6150408c81c903a6073c0e08c3912320e5c27b84fb09f20f5461a8057008214040178b4707e21cda468d2111e5211ca3fdc119025a24641cb8c2d1f5630bc27e91ff271a2d7a1ecc571079104b608c87ed07b230bc0e481d3039e070461c812d176a1b0c17686b50cc211a47948c37180e16e623b894917862eca1ecc12d07b216e408c86c3227a13dc27c896712d212cc4b645b982321b0c0e782ed0d6a198489e863509ee13ec27c8ac105ee2b6c2458ad887b304b45e887ed194e046436181cf05da08941ec8d0d056e15547bb89fd190d15ae08c81d3039e07040e48c3907b311c47948c871836155c1558f76827b04f41c9c30305fe256a09ec92b06022802096c6c3023244f42b5812d17b604f20dac559135904f608c81c903a6073c0e087ed040a04f40da8c39123212c435a84f70d8613e4330913d0c6a11c42b58ac1082e067c15a8c58836b046435a84f709f61b0c27c8661227a18d456081b50a0225a458a8a0b08ee0c0c2348c36836b30d45b68153036a24aa09ec11909ee30bc6208c9f210e14040a989688233046427d84fd07b22b5c4c98cb70aaa13e4659868b027a1fec3f38619138617ec6089211194504f608c84fb09fa0f6456b813d132632dc659868b040a0e4c1a98573135a16742f185550b72286c2d08c9c827b0f64102811907260d4c32c811909f613f41ec8ad7196624641cb8c71007a08141c98353096211cc09e8cb7139617dc468411987b208144c4811888730104099411987b2246427d84fd15ae10e41cb811907a9124e2498c6d055e30a208cc4b1123210e41cb847307b204644908041206604cc227c0bf213510e61ec86b50d86264c32e83d91326248427b84f912ea2b044b784fd09f20f6416d8f2b0a6e15cc8ed801d080625442338439089d25be4a8846707b2264c4ba84f709f613e44b7898112fa11dc5038b1292a30f644c98975123212c4239813d12a217dc4d8856b138a30a41578c6d033e105a4e2c5550566303c1c6877d0fce0cf461149b187b2264c4ba892109ee13e456049ad896214a42ad813c932708144c4c6591449248649082cb058e26224aac5730b39248616389208b9b2c8c2e6896c9243264c25889550d7a13dc0e484f9059604bc15f8921065e26c44e289ad1a1a321c60d9317138526b627b84fb135a122c4e4833915f5271609784b112aa24641cb856a932712c44aa8c5905960afc6368c090aaa270c40a877f071a25f462649898962264c5d147f18a3e16121f3c4fb09f213f400e801f2442100a1ecc3e707b219641a947ed89f613f41cc4601811200ba1ecc3e70c021604238810b07b21fbc3f687f10efe457c5c7819f0c5a15aa3f6c3530a961fbc3f887ed0efe3e448af8c4d192a1a447b083c31389204625989888c0324641cb84b1081a204448c8397096213ec27c84fd082e0f741e9809b00b218024ffcbb9044e2d8a4e6cb7316ae2dbc4a4c4770ff1137e26f878c902319641f3456b89ee13e44038f3f096a12cc4df449385660ae4604444f89f613e466a8cd118c232e221cc4f709f610e420d8cc11976140423b8b14887313dc27c84fd161a2c2c280894887cf25fc48c84b10ad60f9c65b844f13990f9e2b5897f0aaa27fc509844f1966119c3458ca30bf6186440688111ea61eb47c88a1b193a124c1f3800d0871286e90f91b517e5284e48c84b1139a31c24ffc56b12fe2464258838b13fe1a2c65989cd939a271a4ffc555071a1df43f3838b0ad625fc25889c308e6272e48c84b112a230444e38b511396105a4e1c55505664c4a2b5c9fd13fe284c1be84b108e604f422189510bee270c2b58be1177a2ec401e88d1856623424e1c55513860e3464a8c0f0566188440685230b42168c4e2cc77243e2fc24e1c5550eee1df429187e70c420acc4e185a10b46271490f8be8942727f41be84b117ce349464d856b25f60e343bb813d0bee284a4ffc9fd06fa12c409e85f713fe4bec3458be7193615ac1c687771427148c2d085a3180527fe25889fd027a17dc23984431a4a32544e188b7807a22da4fec6b50d7a12c434f891909ee13ec1cb89fd08ce33d4684847713fe25f24fec55112320e5c35a86bd09621a7c27b84fb13fa3434233897d19f211dc4ffc9ff140f12cc58a49ff89f613e458949fd92320e5c1be84f90d1625f45e8856b08ce33a42fd8b1f1292) (ReplayFast.packedGroup 6 0x13e427e81cf245e31da107c4f709f613f446c8b0c839f102c91841c9806e06d432c800b09f613e42ab838f0efa1f9c0e48ba92426187a0e4c037071e1df43f387810dfe155c0da865902a2013c0e7820f00ea001c0d081c8841f002c27b84fb157e122c56141c980161af40e482c7057e0cbc4af89b4839f13f44b2807509ee25a40388433261905463f6849318e2155c01a800b231d04b639a8bfe821b00d41138c14820f153464a400b820e002c09682a900ea001c23681a3098204640868b7f16d20ba42aa8c52821b002c09682a900ea001c23681a3098206d40e7810b07b230446389203271a2f02085c11912fd002e08383e7025a06d40e782a900ea001c0058c1716de068c260846d062e00d46418b99071e042c3c092030e6a2f341138f728017041c107855307ce002c0a8812d00ea001c0d1810c82a301d4003835309ea11b45b4410d8aa6083c4a483e7020e002c0da81cf055201d400384c108da303c9018bbc801700f41c787770f5a252423b812d036a073c1548075000e068c260856b0bf6113400583b10a3e0d4c0868b5b24062732086c477007a0e3c3bb87ad0bf6113400583b10a3e0d4c08684490efa1ef43f389490aae06d40e7848f02a218649018b4f076215a42b3807509da180230cc3b10ad2159c03a84ed169a180624686190cd61b4439387c5220515ae08c81b5039e30a45bf8be709ea480c1a94553820e1e0c3bb915f0f1a1cd408c812d036a073c1548075000e068c260846d19362da46078555006a0c5c5c7810b24062ef4295c22703fd0ba68438b6b07b21fbc1a9420f839e306c08b812d00ea001c0d1810716e606d415484c1254611b45cf8c870216480c9c68bd0820f083c1f38119025a073c1548075000e068c020813321ce11b40838c29182e303c2fd85551991083e1f3812d039e0aa403a800709fa068c02090e708da305c60d8c0f135e11dc01e91ff245633c41a98561045243a2096c119041e15ac68681cf185214ac0da8075000e13f42368c9b007a04b42a98b7f23fe32dc1c787770f0625241748be68aa7083c2b581cf185206d415486bd0392089c2a98be68ad7073c61482a900ea001c0858ba9008a0684873420f8572316415c856b039e302429581b5055201d400384fd041e01048ff90e7189e06842368b89189a00e41c787770f0625245dc82e980ae480a107c2b900ea001c107846d1899083e15c8b63246a1ddc3aa8555039e30240da860105a20b6c5dc89ff009a083c17486ea8c0306d4154830a8ad7073c6048117055201d4003810b17120684951455385b63d545bb910c8a570f9c67c82b918a90f9e03a8463000d06d608c81b4848b009412941cf84fe09140e783e68983004c880449380ea11b400341cf80ea001c0d1846f08c609fc0e782a9056626046238d0d08da326c2ab803d092626ac951801f07b232dc8e788b2892701d4003846f08da326c2ab81a309ee13e424984eb0d0a34941c8877b1f2247641e18c02892701d400381a309c634721f3c075000e11bc0e783e70566311a1f3c10b00ea001c237827f135601d4003804503460aa435e81c91a3a0d5c19980990a55091608c8492839f046417881b58d861ad4330412d80ea001c23692f31935046603a846f000d01d603a81190d6a1b0c3324075823224640e784fb0d8613f409683970aa613040da8ad723fe0f64176804b048a0f9c23486f700ea00f48af87770ea615ac5b78b5b0c02421a39bc2d3062515ae11891970ad501d6643897116d208940a9803500e91bde37c86ff0ea61e048af8971181e320c300c2d305560c4a1f3c1b507b212c448c812d072e11cc1f389c6848b12c427d84f911a106d62608553123204b41cb81190962073c27d86c309f2329c63881b50096091490884731e520bb401e915f00ae1e045b586ff233109162608919025a0e5c63885530232073c36182eb0e6d06d626085530c0206d41558c10836b180415484c1123204b41cb8c710f5e154c0da81190962073c27d86c309f207dc90884731e52105430482ed061a457c15a85730eee1e0462785411e9a1cd418d859f17e609145b5831704623dcc5c842458ae601047e5802f04ae0224122460189822464096839718e21ebc2a981b5023212c40e784fb0d8613e437b8c1103ee48442398f29082a1824176830d22be4ba42b98777046215047a68fcb16d648042cf825700822fcc30082448def130448c812d072e31c42a98119039e1b0c13f82eb0ded1ebe2608553123204b41cb8119039e1b0c00f811707b20bac638873798220aac37bd2e9044a08c45e08fe916d50f6627d84fd07b113062608919025a16e61cb9204898313045a8853717ee246442e812c8983154c48c812d072e06d408c84b1039e1b0c27c84fd08e616e437b8bd1190e07cc2b9915f0eee1e047a9873509821cdc2a084030c1200745ac473783e624641f8919125e60aac1188c1b16e6045c02b8041005d130664384b108e613046608977082a46245fd831b0f5e316237bc1b5025a12c448c839708e6154c2dc81190dee07cc2b981cf0d861cdc17586090a82045c1d383d503e624641cb84b100ae010401783f108191cde09684b112320e5c23985530b721bdc7948fe90e6e320c60b8b6f055608c497447378e6e303c5b488b302a6013c1188035234e1ed239bc03d22be))))) (q (q (q (q (ReplayFast.packedGroup 6 0x192a06ac0d51109260e36086b30cc11bc63788f7c8d8b15c49be41cd8d8a07342434981825200ba4bfc67b066525de35c897692fb0af419949778b6a191a340c68124c90616245818492eb025c06449718b9e0e74953414b803a052a4b7c33306b925b61f6873c92d31ae418f82ee92cf49ec34e86330615259636d840a92c30d4c110495b85c6074a4a8c113075919167c28644929f2bf44b0848b15f5192e33f85408c8f192c32385409243095c01385dd0bb224661ce927a922f16bc0e9491184921502487c6510cae074a0a5c025029524361598d9a91cf0f9c7954387916a1ae41c348d98cee22d241ec099107a0932468c15d0dba228435048c782de4a8245ac62f11671b6c35048838d721abc32f445188a210f243cc14b039d219645482e890bb11342a048458a924822416c16b039d205608b802e901f040407c81ce901b014c93c47fba0262f723fcc6db10661a7a3f8c6790f691ece3d988f88fdb19e425347c58d221a3c78d47b394e610cc53c4459856e1a2c22c47ad904a120a39bc0b7005d1bde32092908d6f0e740da41898b4206221f7cfbf08050bce78782b31ca103be5ee80ef0e010a0623680c282f70f9c15140c38f5a040c39b80c3071e1adc35f836b07a24604238869f02f6451c4af86bf0d6e1a7c6348c5b18c606be3458a7c82f745f41ac40c38f5a03fc39b855b07a21efc010801d2302071c061823b0c4e05ec20985af112d05ee2ce852f0f66104a083ced31b620bcc71e40c38ab60f4406187ad0e6e071c07f87bf00ae014c8c08043082605ec14040c3838e1eb407f8737003a460420980c3080a12943da40c38f5a1cdc02b8271230203fc20983df0be6435c8ff805526aa05842ad83d10f7e007c01086390d7240b420586530c7a22a41f78107031e030a083c6f7054604bc061c92314fa041c0d78a77127229e45398a2f0cd6048436880c28def0b3c37b47bf8be23c8a3dac5af08051ece25284028f5f242c17446bd85f2081c35e410794fa041c4cf8dfb266a3a52083ca5113c62a340838a308f5b0f44042478d86d61f1c0e9478986b238b239bc04307a2020a393cd93044a369a392c4b9096626e20b9c17702e600ba382c46d08251bde7168a388deb156c1e88aff00861ad2375c50d0a1606ec8a546cb81ae4afa363c88702091b0e0f583d88d7b08dc9928fb88d6b15bc9a4417b82064874041838f02f640522a1c4530a851866070826e8c17098425442ad855a1cda301c05f00b6073a0e2c1c51fb63c942eb842c8c03015403c805306e915d608181ce8ad706340e74569808213b22b3c1cf0aa705ac276451f8c9a05243b08705005e221c0bb81ce89fb15440fe4007800e231a27dc0070ae913e600388b489ef001c42244f5800e4dea276c0071ec5037600380dc850f001c143445b800e116a0d4c0070351124e00391a8812f001c04b448f800e182a226c0070c051126003902a8817001c9c240d7800e035a202c00720050f9e00390ba87b3001c89143b1800e220a08ec00702390eb600388788753001c86343a7800e42f21c7c0071f890dd6003882c86a7001c80e4317800e3faa174c00710c908ee0038f6a841f001c7d44113800e044a0eac0071e3d074e00386ca839f001c0ea41c183b60ce41ba903a836b22a43304151807e337a08cc0070b5a1b1a003c20f000d043620d83ac8217179c7bd4107840e1e7a003c493000d03ae8ba8724800f001c6434075a09600e48ba400b8a6214a42ce400780ea046464d890f000e002c35a84f70d8613f40758ad30cc2197418491ff1fd2041c63840eb98fa046464d890f000e002c0758c7100b20f641a985470c3e203c3f587f10bce3252075c075083631dc90f8bf1192a002c08c8c9b121e15342d1837d0c3e203440a85230f7e0ea424640758232326c487800700161ad436184fd0cba47fc6388c7d00ea10c420d8c77243e2fc464a854d0b4603aa03ac4fd000e1ad408c86c30cba47fc63886611936243c005807506123fa4083cbbd245a1e243f381070c3d01d600584fb09fa253c2458ad0800f054408581190462002c03a8007036a054c974810d08da326a086c10b0462002c9748075000e15548a2810d009e11b44b841b5821608c40058075000e4ba42368c86821706d408581c1039e124c64341cf96e6002c1c583d5074e310411392e883931cb43f591b083832dcc0e48353001601d400381c10e66074c64381cf173e412c68441d380162ffa0e0ccd516e607241a9803500ea001c0e981c10dfa1dfc174822717a2264c6868555047604140e7838f190d08ee0058075000e13dc27e9389072a342464381cf080a2e7c11d8cc085d307241a987ed194e013c01a800b00ea001c03980ed173e4ba40e78c868393002c27b84fd0a3e245c11a8ad50a961bd439680e90fd6161c2f189c08217042c0a8c00b092646445b4410b836a0544005810b0cb200d424981c90aaa083c487861f102e1cd4100822720da25c2107c00b2321072600591911935054603a80070d6a1b0c4c181d30382054405381c9020a13dc107891112d201b4505420f80ea13ec1b18aed0916256a0e4c0a703a613dc27d81c101da0414488890d0916239a0a8c20f02a201d400381d309ee070427e81c9062e106c1748b8f172604142029388862f01d40038b95039e31f2174c075000e) (ReplayFast.packedGroup 6 0x7e637081f9126e122c534937107b2190420f41f983f2190426483d9083f12fc33343d98dc20f4c1d9841f0be907e6061936f020e122c54c8345068e28fc097899c820f251c1a28347126204bc48e40c3820e223c56880c3020e223a061c10713b2041c4eb82f1124e07841b887691faa2b0c0fc80c301d20f646b68ecf261637aa1ecc107240e1b840fc88c901660f6c1dc89710be907e60fc80ff020e275c06188c904e2249c370870307b217c484b85950b36163c92c8e7105f6274c321840b0c8e229c2d78043082229921ecc10713ae249c0fc88c90dc21c0c21e830107b2274221ec0671436125c4e941f98d7a041c4ec810713ae0bc449381e106e21da47ea8ac30eda1c640818067119209c4903807900f6147c21e830903f1147e4f1892713be02cc527443d924e0bc44eb830b13a6286c42f80b2820f147c2cd863f0c0a147c2c785950be21b8408380c3119209c42f180e91cde35541138dd71eaa498c20589c510b639ac5148e0f087a39b2302c51f0c0a0a0425f885a8c0b147c2cd925904e2425c07f858f0b2a17c43708107018623242f180e914c628bc49c83051cde39a473a8dd7007a181453882070832104452587f1081518fe53183051271147e08380c30a3e183e3078233046235c2307ce73046a355228fc1070dc2030c13883e3212618fc33243e3944a08cc1128dec83f30db428f41078dc20bc4464827112ce17c42ca859b0ca6163c2898107061623741b6840b09ee19e453c8a7d14ee25ec2598ab6820f259c289859b04e20c240838a63145e292c53c81f914e5041e464896707c6030c35e85130cb2166c2f887a70f223f4c57283170b5e225c308860f167225ec08347a79192216c1f1858f0b2a030c15486bd0a2619642cd85f101d21eec18b85af0f6a225c308860f0f4e041c5728b3912f724e453c848b14e91eee3ac8b61108200423dac6790b5e1eec2008fc10c1e00745728b39078d1af6464858f0b3616542f886e104e203fc92c86bd0616237420583f30cf2216c3da8281082229c235ec2710b36019c289858106121af2164c6e10591259e37085d19192259c321865d0bea173c2e8839c92cf1b8446482c98bea0b0e2e785d112cd0a1e0e182868187030c4eb82c313a2249c18081e106e21da47ea8ac305921c0c4bd8135026e0e144e94703911e1c0a4bdc9d1060207844bd8370958709c456189ce911f166c4ec47038a26482c32080b288f3223c1af40c38592030c5ae8ad30b1e16542f888c90e061ebc1618ad301861c0c46480d506bd030e56982c90586163c2cd85950be21b844648271265a030c32186470f1a11e2061c0ff0e062b641b5835906ae13a441080c3082d2b662cd932d01f6040c2c785950be223243d786e106be0d640b7878d0c8221e2569c2c915a31b8434e85f4958708149318c3b10b62772560c41113b52a9e7f28d5688af115c943802f07e215024fecea3046a356a075c03901d525660b589fc8b1b0f7453842c3859209c4370858d0be2163c4ac840b0c864ab416188a494cb019c849916713b6299449d8305154d2afe7e8820292b3144c16489590dc20b9a4acc2710b1a3d542cd82c912b12aee4eb892705f6274a4acc9d9145e29e45258a7512722564103848b1bc12ae68c88e7a8d7b298c4ec8a2f14f21af45254a01846208946a147038b3629c22c6c2c911921b841ecc5f50b9e1744319858c86a71d641a942c9859223241ec8a008c57298c85b8a7887b30db432184f7207e1c0c34c862b10ea2592164c3d905912ade5318d0314f10f6655883d9156b232406a496f94fa298c4cb853314ed0b2646482c887b32aa455a8043097e020c42d805505021b8407d810311920b242fa8a0707b225ba55acab101fe232420b84e505931b841af835d059247dc559c6e10be2194c3c64ab1955229c2555c93b1502122c5424aa99192291a553c93b150204e45414a8d814200ba541c93b10c62992523c6e10b3628ae2fa829d8ba225c214cc299053a0c2a403c8070e4a26fc25a8b1e94533f2c00e87f0944f07bc0824a259bae08a47394a239ade08d476a48598386029441740ab807602ac42c4a1d814221e206bc36d105e00bc0e7811f05dd035605f81eb1fa62b9483f810501ae035250dc13710c521e61c788789127224c57244bf808612fa22bc14308ad280e6ec82291cf907e610381f88f271e4c5014a1391521e32504c36b039d1a860ae801b0d4125be1ac865d05921a723c2c62d26c51dae0cf896f06bd107e2e885cf0dc209c4931810300b21dac96b807b083e1e94504852d02ba1e14164830a94131b24319851f12cd281e35891f485270d741af829306652806163830a908b00f42b28229108927fe02792fe92df0b044b749fd82e60d7224fc403093e105a302c6051ff51e462039230887b106c21e879101252736023839701911146853841b08a1272e02682272599272602c922692c7258c2458b00938f044c01749c583ea102c2d886468e0b1c147c349c18dfe1e048af48dd8c9a237410787608c8f0db42a0864707ce4ab24dccacb1a062aba4dac5b103a526c620d91df0f2210f24d7c2311b0926b604f802e9357282c495848b1411267e36e86a093270b1c925498986360a8429b914e930f17dc98a497d86be25f41ae445788ae120a33fc67f0cf6230a325c3330cf6)) (q (ReplayFast.packedGroup 6 0x49ec23f830b12ca208c8fc84bf00b20bc407f80fb020601ec13a874f137225341ec82e1029220bc137808912ee028c208855f13b526e623f89ad820603ec2b4494d83ee0b741ec431d85ba0c740e7470391aa1c0a2afc0e90ad205fc33284b1129a26a44d68d9888ff0f3c8fc827d06123cbc1e7927b097e47e407d810300f609d413783cf24f6082418487610abe0164089802f0496027c4548879039e0ee423f8541057e18524a5c0251296073a157c2b9055e39124d6c0ab1c0526a615c82af1b3a02ac722494d929a2b24565848b137125de030827506b2083c123814912ee09ba2e7c3b30b9e172a4cfc247105d26462ef92d692ef4cec96b497185ba046c4d681ce92c74244139496187d6150206bc64301ad12ae33c84aa92bb1b044bb45f5805e046e08d85f48dc707cc17085668cbb0c2c37186430cb9255e2458a9692970bbc0bb9140925b28dc498830513a1249608f811b14120a8248cc8f508010bfe18182ff126d0bd618182ff05ea255a2d5c5ab0b5e0c5a48bcda71cf21424709465f8db6197a3d2c66313061e9247ac5ab122d23c62d585db1231237647789f9086e27da2ddd355077216ea3ead2cb0fa91fee2d187fa91ab2b1c56684311595231e92a8926914f1fbc323c54b23d118fe25f86a8827b18fc09e86471559222e4b2830a8d331a643b0440b881625823c7c78f12f5221e4b18b0490bf24b450a485ba4ae0c2a416c5b10b5a243a411d27b0dc6198c3b0840b0615208610380c28fe322a4451416182c2298a3eac7d503a51f3649d933913b51f2e32182948187030c55d47bb860a2792293c52f0a4e16723dacae914091e9e94688c28f1b190c946878d05291e961e7856e8187030c52482fd126d1e3e1cb8aaa8f1b0fc446147618d721abc32e4743950e1f34542471f978e2c1238ec92513750b2612d807d05921502251d1911dcd10d6478874311e210d42514717911a10b2381caaf15922b2c38e894c8deb290451f848b12611bce5448a851476266438f8a588d871b843c64601803a1802085c54502150ac615888d4819b10c406646bd8aa20f0a19bc611066d150e33e85428d531bd414046a58812208a1f9c3cf07e51a8e0a186a28d43018412d4353840a0d4a0d8c1dd0361193632687608ccf08bc354466582ba222a14ac7d905290a4e94a82928c273df410c8612893f127c20844038822100c26584168c8f0c144a5463f827a27b231bc7d9114d181624784848037219400d83408beb047c0e745cf862216d228fce7b1d0a36a47528e930f1e3a32257c58f0dc212bc47a451382ba221a196c299065913a6868815e89c3209424244cf83d6133c0d344c983c6257224bc319133d10f64d48aad068e2b121e0d37f0ae2459c1e0442386320c5a0adca4502b628da20fca6115c5034e069929714dd0ff64cb8a7d14f21dd453143ef9bd2089c6b44387883e29aa19dc045235d0cde18f82a0862302841fe42bd87de1502138c68d1b0d02ee05a80bb005d097618f82bd0925041e0838936841f0d7c3618358840f442c4bd40c3860a0be4499406180c2275c0618335124e0cec4f3820f00c20cec4f389d704e2273c06184e11042278c4ee825d13a20cdc18089d51f72405c103876884bb01844eb833b13ce13844f186d903c20c441b680c3066a232412e837905e20e1c32184f684bb018419d89e713ae078418887710ed23f54561825d0272277c1849166867701844eb833b01850c4603083110846413c4f3442380c2275c0618347256e2612188c06113a6249c09b89d705f60784061833513c63ee43b887691faa108c12e820f930a0ce44ea86770686083c4e8425d84e201844e780c31042277412e8bbb04720c44958442380c2275c06189e706770d141a389d1025e2612107c637133d081e11c92f8838f0ce48e2415b868e2642030c51300c2071c531406180c217cc06188c9038e056c10383350b1e0c644cf86a10c9e083c4af420782b601842f980c3066a071c46483190d4a13a4538415b838e030c0b0806101860cd4464815b060a0bfc17c833b126224cc3e388c682b7071c0308a790be617c406188c90db2056c4bd864114fa1e3410341e78c8225ea0e3c59b00c1056e19a8d03096229c405f81e7228e3c9c0e3815a80c30184568433b928e0cec49a441fa4fe2a8a161c33b14b9056e0f5806701f6073c0b882c31a06056c90d42c392860b0c55143d983d603ec03c807b10590b2602b87ca85871b4c0ad42078676295a083c947068e2472030c10700c2144c53c41f983d602fc08241e7a28e02fc83f4107820e132431a830b08d23dba0b0ca7d068e265a083c06105e2298c49c8a751f721db438c81e681a70d141a189a480c3107c37088c904e2034c03087a507b610f41ee406181a607e4464827101520f6c1ee92630dc249a45038f890bea47e427d83c90b9e0b0c2ae854100c2182417740d39192034c1ec84bf22160b22069c0fb0206019c27781f905e2030c19a82710152108c42d8107126e28b45348a6703c60da409c80d3211a1c5c7ea86f3187609740b08311040e08e40e78a5514920b74195442380f21b8421185f4820f019c06186d926de056c083443d87721574164830911b907e60fc841fa40e29ac061936f15460d141a38a41025e26820fcc27103f20f6c93190d30a0235141ee846b23f1) (ReplayFast.packedGroup 6 0xe4c334866b0cda2a6c52e829315090e4e34985b915090c7637a8a41148628dc98e8837147907ee41d8b5d004616642c9864313060ba4143859b0b0207ec4a18945126e251c0f492f5106e1dc449e8767127609f406a8259123a0f7c1f4907d12810a4e9069075052507ee41d8b5d004616642c9864313060ba42cd827d07262a842458a97063a07ea1c9c0230b3620ec13e839309160ff21fdc3fb036d0ff614381b716ba16642c9864313060ba42c0831d07f70fec54c431d81b2260c452859902923df48858f6f21e2083c2e58f4304920cc489085cf20fe02f418e43fb81b229a45408fb9068a20dc0fc877115162674390906f15de2a4a1c9c0230b3609f441d8b5d004616642c9864313060ba41c9838511262a121c9c1b701d22a8c5358345050e008c12b80d9150a0e5c0fc83d506be0c7421f8e0f1cd202f42848d9e86df48dc172820e8693166441d916703f63df43788f6f0c2645042ec867f04750d0644081b6865311941ee43259e5e49ac9aa430388e20f7209ec0d9036d008e4ec8a39004604f403085a70726356a09ec023050e1ba44fe89552611008e4bd8641111204f449c83030dc2008a181c30314f2078c320913d096229ec192898314c64d2c56f90a10ee24ad447c872104b229c41f480d514ee2bbc4cb43258c6211840d783ab064a351a139c9bd035f3dbc7978481090615ec935413d835e185c09e89d914f228e4139900713fa25ec3168a7d14c64d2c1b2860f065229da139c1af13b22d7453c8889027a156413980610b1e169c6ae86270c5a21d453e823b096619e453b4273835e15644ec813d0b3a15cc984897b0ae211a41d541af827a06bc7538d5b1d42198c45293631d4a1a2c13980610b4d09ce374859d0ae64c2450741af827a22949b182730b4e358c6ae81af1ac10ca63ce835e84e701844529363027a09cc4bd835f0f3a29e453b8a7d09664ad48088a70864b15c42ce42f585ea0bfe34b892684e70bfc09e8272823f047c19842fd85fa28ca18ed0e71c590bfe53882ff017e02f41a0810101f213b217fc13d14e228e403086630a4e002c71682c912f61a8c15181fb22ce3dbc309855b082d0b2673882b91d4d0a6e08d82a4850f24b417f88c684eb156c7c342738b4e35546b182b9147105e60bc8af3069226ca04fc09f04970dbc0dbc82304e5048680a842a813f027c4e4809f010a018413a81b70612190c08180fb01fe4cb492c931f02421aa40218921005e2f6c1c7925704de0c948fe4121861229c420b81210ad108269418568836f0c2c163809f265a021407d810300c209d40db830b2012210c36d863524b24c7c1d68c1f04de1d8c19488b4836f027c4e4809f061602149039259263e06dc320804115f106de178897b025e0ff20bcc345068626fa090c1910759027e104809f02f20184090827282f309d404f82090cb20f4c2ae86570ca2095c0138179105a0994418857f10b905e604f865904fa03ec0bc892104dd05e613e807b00f2040c07d81790dc60c2a0bcc635013d048632c865107a6010c2ae807d024218a4304885a824301f402b8caf01c2196412d8881121e09bc2d882c881af092495d8846813f027c12d8a4704fa027e10482f100c203ec081807900f6027c19a824b02420c2c90381b701ae0a1c13a911d02f2073c17082dd04de211c14d86bb26460d641ab84d526c50a6e340829b07f61aec2b7428780c203ec081807900f6027c125812106160bc419a9207036e035c32180ff050e115c81f83d12199035e051883101ad0a1e18e828688af03fc84d835a850f0a1c14dc33305362a32188c64120121b6c41f81d2850f19fc3b0417982f20c42125c09f066a01ec07d80ff00c20bc4090830b240e06dc13a824b0c8601ec03c810301f603fc81f83d111560c5c20882651376159a125c20f06b2267c42c41b780ce07cc0fb801910de20d42d281b710ee218a090c2c7013f01ec03c810301f60574090809f0616190c4b88287039e20bc051809f061601ec0ae810301f601e4090864312e20a1c0e7882f0112052409a920701fe0184074820905e2019c214824b02fe199484d846d0e0626a44e28daf01563ab2143c1c305de09843a09092849703ec0818569013f040c07d812100f601e4104806102ba044c017809f039e0c2414383ab04ea092c943846711860f4a090c15d00f601e408180fb01fe01841048275223a04840b58113005e029422b830b0dc6426c267884707f5115e0978121935a082407f80fb020601e403d845700c209d4184847f02ba044c017911d024219049aa912703864cba23fc52f203e211a090c20901fe03ec081807900f6481c22b830902ba044c01782f100ce21e40bb893b02422bc45558a8288af05741cb83d3082216642c9845708fd157e77782b31c8511fe0ae83090226287401743d992c609f2104c20908fe195c1e783d9212209f21ecc25b0cae28ac13d420988fe195c32883cf097e016403080ff01f6040c03d92070abe0c2c10483b302923dbc2f281cf023a0f64017894b014205dc2dd821f0816104433993270de508262af830b00f603ec07f847f079e01644a689b910462644104890f07b220bc34c82e112ed271657a84a103c24c040aa49bb919621624dcc46f0cc9253607d855f020615a2411c06104e9157e31a847f879e47e413e83cf0ec2))) (q (q (ReplayFast.packedGroup 6 0x2512066c0e10796006c14a83930b36030c2c082a904ee095c88e827f13c62794476843513ba3c347118ff3019909fe07083cb0b3609dc88e80c305ae09fc08c859b01c20f2c13b911d072e4c9a13fcd5b1d2609fc03688010e910b5e4a1894511c624f436a8437198e08c474940e1852a166c07088c90186006c15483d515722b5c9318f2f085609f43e6889307d61e9a14ac59b018611144f2892713c623242c0801b05520a541e582e901d20b244ee81ab05b20b5c6bf42e984ee23b421a82571afe3c3477d8df9251201a42a888d2852b030c222859b0b3209f414a89da85af4c0c6fc429593c6279436a88c900360aa417e84a3130a06ac484825907be0fac1f487f113c2279c4248f9d20f9085e2a882030b463ec2098d11d036d0386061821700360ba42cd80e102620fda10bc01b05d2166c154844507aa0ecc0d584a2840f02f439b40c38036030c2ad820712f6190431a86610dc216742b882d6840f030c174878e828b166c13e40c3803605144bd8641036e081c23f88210186085c3f2937f052a1f32103c01b028a25ec32081b7069215cc1928217040e0f043f28a71052b0fb414a434980360aa422b89d885cf118c59c414588ca0b9c0a283490263006c1ea8f2f043e018c1c988c90c6a229413e8ae5251a230c2da81310f1a1f320a2c3d508ca0b9c464801b0c6a260c23f80c30b261f041c28145052e072c1e488c30e7a16cc1a2447fa2ce030a14ac13105291196173801b05520f5423f846501660ecc0d5879488ff0b9c1a483f780360f54797926304ae087c0318393119218d4452827d01d22b9448b928d118616d409887cb0f1a0fdc993434980360b9c070c3d51e5e190c4519263043e0e4c1258635114a09f4080804501c20d241674465a33a2a9a173c01b0be6166c173897a88af4644553444d8bce145221ac277223a10d2222ca0126110ff60cf80c681cb177c072826e87f742d42a0439384c206da1c6c42b036d0dbe1cb812f018d05f600e817d0c050d96900826124810d2610b82e5012e1f2a1a2c1b704fa036413740e1833e01143b5835d0386045408480e0868315242a78ea8847716b42d8823a8653203c13e431d82360a9a070c1b701c2494c13740c981320322181c09b08190bf655a827c85eb188c28c861c85d30f2c16bc46707550b26484856e852704c44c0427f928601b448042499d2e08d46ac41d581f207520fdc5e71d49008e12481b68037006c01183030cc507e604c81bb84ca4b0a06bc2b31d35006e143801b0046035c4ed92f3072e39ea06bc01b124e008c4e880b313ae190489e89e713c6078c2cd88690b2644943b887df13b6035c30b839d06ca150c4f040d793c6190489e89e713b60e5c4c1925f13c244cc9b681aa8037006c06b828713f904661188d7e81af06ec01481bb0046164c2cd8599003602a46ad930903e6081479793791eaa49ac192803504d209841338e850096007c12b8e1506fa035c327865504764b4c2268679073a38cc22e88f51d3a3a3408790ea81af3a9c054827d01ae046436d817b26ae24c45218a37146628fc0f1924f25e90466107811881af29ac55086d701ad06ee011801b050e166c98481bb0c861f642c98599015240bc11d82e90cfe0d6420f8e70837722944c18965036e09f4418826706de0b2452081199d4e0b247388a37148a1a3c68140d79482250c5358a950572111200dc0230036351c86d801b0cc6008c06b83291edd035e8568aaa80530bd417e893080372d7401185930b3616642c082870036193c32a80d70052290443d8a43146e189c1ce883711ea28f41a2827c81af2d7431288c901ad00a6014801b0c2e0a1c5ae80230b26166c2cc8581023220e44a28937128e0d9441b8941127a19e499d823a823300a400d81fb050e008c2c9859b0b322d7431381bb064a232413e81b7073a046406c88468377122c30b858107262a64534889506ca20dc54983fd151500a600d864f16ba008c2c98599113600a431280d786820ba2014c023050e250c0fd801b1546166c53581e114a22a8444d8593073a0a4c23a82d7005219fc52e401b850e008c2cd85811306006c37a8a41148628dc41b827d0a0628f200dc98303f60a1c5ae80230b26166c2cc858101ae20e44a18945126e24cc0f492f5106e1db43b4893d0eb63f540dd801b05d218e43208fb7127e24bc960912f01ca24d4102824904dd06ee2cd8945050e24dc4a181e925ea1db43ad8581106e24f4499883912764db449f827d01aa44141af827f1c59035e0dd86db0cc219044858aaa805329ac5288a9503c24bd43b6875b258200a4897910514ba28c4102827f01ad06ee0fd82870046166c2c0827d03760e4c0fc848b07f506ee2cd8593114a1d3c13e898316ba166419286a3036e0364137831d0a824aa40dd8147076204120fcc59b03f22a8218ec53704920a8c3c441f98b26166c5358a5103c24bd43b6875b052607e413e429395462a5424683250f7a35243be85b7150a0e341cb8aa683f300a48828a3104fe03647168a8503f20d7a0fdc28716ba008c2c9859b0b321604321883b063a07ec30b86550692189c31686b7023223d41498943128a24dc4a38365106e250449e83fd8cf2223411d4293907609f41c9834505250e4e4ab8aa085270a4c2458a69106e2a2a1a2c88d04b10a4e5518a6b068a) (ReplayFast.packedGroup 6 0x3fc074809f05ef3a946f08da91cf63a1428f854f007647943bb87810f061c249168bdd08320bda104c02b1196040c89882970c7e03ec04f8333157a16642b682090f490cce04f802b1196040c89882970c7e03ec199856d80c24c9c3ca4333921210b217bcf5f1c290a5e01587cc841703fc03d88c311ea184a104c6270e2d06ee88981ba81c322ac459402b84960bdc0db8257004e040c07d8113008200ac31f80ff082208240709259093e0eb2070c041036e095c013863f01fe1044104809f01c203ec03c802f0146164c4618633059e260c14b820a85ef06dc12b80270082027c08180fb02260384015863f01fe0b3416084170346138c265835d082248741048787114a0cca104c0610a4e0fc403c802e81c318fc08180fb01fe092c104402b8c7e03ec07f911d085a48cc84b856d0bae038403d8079013e1e9431a86c10c6e1acc82f80e9005600bc0fa8019106a21b443582f7082e1a5c92d8876805700ac1ce40e1813e03ec216806101c113262648af703c225ca264c1e9099115a62aa856889cb0aa471690e709ca451a34cc85102b9187e39887e70c3e45642fd8e4e8d2f3a9473d8da91c2a153c0c5458b810a006a288c4c308a6162c28886b924ed1a4e01a86ee8d1f29ec47c843714f1039e02980e685c70b8c10e468394ce10c45364339962e2c22128ca5f0672362a0c8c15d110904ae2d88250824b07ac0d3812502560642340c55b074919f66f393051ac90f9e94d8a6c867310c419c42e987ce0ba40e9467ba30e29ba289c565042906460d18513032119ce2a89071267913ee27d83c68a6b3a6403a8da68803028420087fc8a5b14d4296859c8cdf1c5c38f412182420c9a336c5571ded19ae0f98063005d11e623c832a88031294200433994ce266c19c8a5a895f09a44ad415b895e3b0a069c0d302b519a631688ba8caf257c80d81608ca320fc4594473873a11ca327d07f08f1129e12581ce84a7092c4ba4065835e019209ed13f202a094c33e84a6820b04f408245d1a2561742324c6bb068919167c682df07e915e62bc83c88c73166c04f83dc89b71fb448d436ba2161912157c2af09b505ee1b5817a8c5327c421989f68c4b063c09946238026007c1db461d91c2247a309c50f26a91276358849c8493092411882331b050ed61da8716870b11141c246099dfa36041fc8f108bc316542f046078d96245212ec6af04b90ee632483b8813b16b404e460583ee20522f2c25b00c2227a196c67b065917863708a1289a31344479425d8d7609722e8caa3153612dc4d043b7876e15fa088c74911fa0444480450f8386072c28744d59a5e08d46e1416b82d6069a151c015169506ee0dd81d285433d1c951411f8546047c150429f822e493426a829e85d71114175426d932a26844d183bd11d1091612281d2813b09b404e434d9e2a37041a68f028b9f046c14f45cb8bc212021dcc3b9090116ee02b808081bf037c446873c8b7335f477c83f91e0916de00c88708b5f06640c7838e8aff037c216436b86d60a7a2bdc02f01be25b2191c35b06d60c8a2b4d17b03f90c8e0e7832303a5117623992dd08b90c960cb8324865f19fc197456789ca3c9a2aecd8f044e381a2accb25164610c458840df81be22fa28ccd87044e380224ec6b30afd066e24e8e3a8323066c0c881ce8a2b37cc1138d768a1f029441245098aaa45ec101437b86f60e0477243e18aca0f8226dce3905663ad226ac6112241133e41782ee895f08d46b444a3857e485224ec2b925b1116e49282a2864f447479780e4848b16c4193824508b5120e36e85d087f70e9c1fd4097812e43d223fc11709250ba619382e888d726844748433133510f6370806104b61b0c2494065828e019221ac43513c50196071806482f305e421e4465a2ca26d48a744578b464212222c1cb10b110d621989dc87ef3de48f243c1950a29fc21988fa864b049c0c68007005d0bfe25c881085fb1f4c1d2427f8d8a150424e860480bb0f1c1cc805d07d61cf2014c02905fe27a20f7d3470731006e0f782fd064a006a0bec01f02f907be13f83c104fa06dc00d81ef0a1e0a5486b80a70986136c4b743c185fa0f7213fc01b04fe0bf617e8a710036481c0a2434980c21b948249275018d0c96331846b26a50bf63e9801a85d316c434142d981320cea164c1b7052b0364513427f836e04b6372909081af035c71841198ba6018439490f481c3260c2ac8f22819b105c53840c3872e28ea054c463082d01ae303802e8037006c7f6806b1192030c00d80cd015203842ad859d0ae615c422282c905d2249a070c06b0152030c46480cd0036038416485710b3a1ba449c89d9060a298a070c06b0186006c15485a7232235e2054c0c3119201ac06680a9003601842f985f10b4e3624070855b095e14dc4ec844502321c5c88e805b211d0466031840b0b5e1f92070c0610b4e178c46482a91af2153c257859f0b7a04b43ff40cd819a01845e28e931afe08c44ec40cd8b4e1ecc6bf406b8b362324061858100360aa407083cb019a03a4164806b13c6249c4f289dd03560b646bf89ff1df501ae061806b02323a4a035c01b052a033407083cb11920b24074859b018609fc16b9247060a0e4c1548d5b1d4a3a1470a806b0aa2080c39587331ea61c1c5ee8da90cde16a474642d7872e2a1a13fc943225a)) (q (ReplayFast.packedGroup 6 0x39842368e630a020f2c2ad82fd141504360058041021a39142ad83d105022bfc9a4410d80ee37549798225013e38da03bc0771cca06dc1308e0d04ae399c2a8810d1aa6015c005844b180239146ce83f71e91043603b8e65021a01840b3c59b0b4d043661281b700ee39940b38e6704c2383412b810d0b56149c72688190e8e1dfc3cb88bd1c8a0f2c72c85a91c9104360db80771cca059c2e18c2504d2399c0d38d9d02da0c5c32d8653006a098470685a304ae04342ad85991c8a072472688191ef222f20e4c401094a102453b882b0a16398c2598a7882db3094194410d82ce01dc7328e61184a06dc13483170cb6194c0f985731cce069c6ce82611c1a168c2e182570a8219e413f848f1cba04343a388190482393404487ab123104360d38d9d036e09a4133878b0efe05b4726873d15ae39240278477021a39620b6cc250136072448c4167836e0984706825702ce36740b68d531cce38dc11881cd006a15442d181ff0e561ccc7a6877f1032090472680890676072601a84071ff639120b6c1d502cf01dc73281b704c2383412b81a71aa63fa47be83f30d52391473388571e9101de0e481671aa608d40db8205039a399c7b6872b1e9a05b403b8d9c839b0b3c71689d08393078c0b38d53046a00d42a581b704c2383412b8f6d0e561ccc3968f4d0f061bf43f58819041239240e481d1039a47748ab81df0e1508260b38d53036e098470682571eda1cac7a688191c9a078c6ce809b04ce30942be92511cce168c1208009062a03a41ba41e382ce354c11a854b036e48ec3958f4d02da399a0b3ce67036e0984706825702ce07566008d9c82cf3d247a687f502cd07262a5823503923db20e6c54b046a013c34941bf83aa0a820bbc6430cbd024e0cf81d5249501de022819f066a3db439587331e9a3d4c37e80770182409c04d8e0d1c9a46240498819134e401203bc235033e309407481d5058e38dc0bb8076834f06dc733825704c238346ca8e5883231c1c79e417782a639820b6c39304ae3d247064167821639620acc0fb0ae9055e01f8193248a03f422441558d62219a070c15d01c1050e0ae88ab116904ee2ad8954826b069c0b681908257220c34f40f58072465491d40f3872e174c1d983d3084e4a1c2cb859112c103761a18068819714a4292900c80bb018412d85f30ab60f2c2b8848f0a8223d423e83c700ba2f2a058c06104b6194c21186c306b101a648e8997016226840798853130a2654182899900d204ac12a8363091612c4895899d08a6150c1cb83b908e501a605889a103c603d44d180f3134a2614368899501961dc43888305132e01a4474826d086e01b47a2848b01ba266a095c99701ea268c07980b1134201a4218899b0256036c796912a81eb265c03484d281e7265c429883f0c5a4d8c271899881970c141bc40b1836e265c9038fc71346166c09640ab85e2162a034c91d00d21acc93a899880d3268405889a3015623a421b8068815702ac4cb4069934617144298997015623a4034899d13320e5c06585dd0bb224841ce858124be04d44bc40cb9346265c05588e900d226744cc86c90d761b044c780cb1ffa12c427c912b0a86114c2e540cb8daa078c2e288550fae1f743f181431faa1c3c40285ef01e617b2058c853053a265a034c48b00d102ae03089a30d921acc3608853015610c44cd89990bbe176c2eb8397073a49ec33085990016230c1788891213a1b7c4ce80cb0162402427181d5081d02c64d2912b208502ae03089a30daa078c2e286c10156267409c848b24e21f7440285ef0b021d3434e89a505e24a044cc8067215902ae4c280e910a61a8c4cc83970162002c03d807901fe061c490802f24c6227404480ab142d02c603089a31332171400d82f1215a160429c899480d3078c36a85c510aa10dc9af903d0fae1f743f18fd50f361c3c40285ef0a8a050c079898f0bbe266c663841d22e6433c034808d23ae42ac05840f38a8a10dc0f184ef06d2033c40f900101e603d402685650b4600cc04585890fd21d543738167222a04ec38a41438fba1c3c0368fc31e8a263c2ef899a826b1aec35984b1037e44aa095c9a10256268c36a843711d2140c48e899d03c6122c09c85050fb61c640ac815705e2035a095c06108d6213c4cb40dda6da267206bc067003500ae09581d28017002c1e791ff07e60efc913400b820603ec030802b052e44c446580d72216027c06e800b110e3a4c374866e81bb027c03c807b01ae190c01588cb020644c414b80fb01fe1604033806101d206a4017808901ba14d40a187a50cc2284425086cd09922bd41bc876d0e321cfc11b820505da04d40aa414381fe01e401588cb00f6035c08180fb035200bc04480e9052e037429a85992262018431386350e2e235206ec0790056232c03d80d7020603ec0d4802f0b26190c1b680ff0552037432a839d047623d41c280a505d6425c134817723c5037603c802b119601ec06b810301f606a401782970c7e03fc074814305ee147c9ab909705ca03720a1c0d72216040c898802b1555035e01581030666035c8988aaa81af00ac4658103039a4d540a181c301ae189c10492590759082632a8641039a00ac46588c30476082a06bd355026a0824154836b052e027c01581032262019c030898301ae39dc2b789c486673fa414b802b0c7e) (ReplayFast.packedGroup 6 0x296477886b13ee340c1b1848b11ba18a44f689f301e627ba050c16f053e0caa04ec427013a10a203dc1150c4901e6160816c80eb092c247406b8036004604f801080a300e45ee4011823e072407f800b002237946d6810d1d51004600884bf0142047c0e480ff020603ec03c807b001605a40288e311c6a37440b98e2e80a305a4074816b01d204741be806b011601446f185e70a8a158c0758039014a0a143fd405181160df4028803900ea03bc14187fa823b3a1c6ed85e70a8a15941148bab267901ae074811d0eb2378c6e585e703ea26c40358ddc823b03a40b98e171d4607d408e82b308e23aaa08ecc3f00ea412c044872b005e1e0c08e89491d3d05ce114923e82d7377c74b8e830a8a014499981df0072062c1f0933d011a42bc5db416981d2369c6d18dab0a8a179c6c88b8708a236940b48f7b1b2e07d403541698aca12543fb4011823e072407f800b002236ac6d38dad1b22368408dc5e7108902962d18fa11ef501ae05189c68023072408f807900f6040c07d800b01fe02940fa8011011200bc046811317ae30c2008c06101d205ac0b9801103ea044c0358a86814b03a4052816b02e605a2052c0030116384c70b8dcb1c2238642a48565072a179c24a87788143047c0e480ff020603ec03c807b001603a40fb80a1097e02940ea81a9011200bc08d8b8701162faa0d4c16902e605ac6d58da70bce36b20b9ce791cfe179c73e416b868243ba0b4cef502d236ac6c888451b4105a68778a0302d5029605081c9023e01e403d81cd071a07dc07d81030496046c0178089097e03fc208800b02e60f240e18531014a06c414d82a901d206a40b441cd80f607dc03c80fb02060724125811b005e028425f80ff0822047c8b383b302e6143c044824b01fe040c07d800b13b606c42e782a9035222620d8c247036d05ce0fb81cf02e606c48b3857905d906c618e91830a62183424283c88143028408f81c901fe040c07d807900f6002c07481b1039a369a0d8c0fb0206075407f800b01d2074474b8de31d0e3aa474790a70362137a0e8c0fb020607540e88e891d32379474890a70f061fa43f741d181f6040c0ea800b01d20744745808d03bf4ccc01c91752679074607d810303aa03fc00580e9036207420eac1f717ae028c2fa41d18a8a00e499e923f23423a020e6c1f71b56368c5c38dad1b22179c08d8451005e028c6d241b183ee479c409811b005e02240518899007202b438087090f061ffc0d88de31d0e429c74741b1845244d46ee416b9cfa4bdc708410d807208a445340a1823e072407f800b01d202849998da71d2e4bdc70940a1801601ec03c80fb020603fc08f816b03620aa40fb824b023600bc050810d08b64a1c43c410d823e459c0868061150e072400583d3039a481c3c741cd83f63a8a086c00b030d02860fb92c701422074294810c83630aa40fb80610496046c324855305520cc48a084e513b6296409983e3067e4cfc544416b839203fc0fb811f020603ec03c807b001603a40b5811b005e02240b48187035303a44ed8075102505ae3ac8c3f170e45dc5f541699d5203ac6d6411f836e05a408f807b00f2040c2bb821b01f6002c1308fed200e06a20b4c11f00f601e40818577043607cc07d800b0a6214dc29490930442219413089590752192c426411f80163fb4030800b00f2040c07f81c900f6126408f81b710621c4c12b81f302d2198c30b81b108de05aa0d8c0d31b3e383c5208a4500d23fcc0d8411f80f2040c2bb80fb00f6002c03081b704c2047a0d4c1f308161b6c0d4411f855207cc33187130c4e401c08f81a992b248dc1d4845a823f401c33186270932086c0f9811f04420e740d4802f0a2e0aa42da91d307e20a6c0e6411fa00e198c3138631055207cc10c857d076a047c0c381cda64e36da0e4c2f100163fb414341c58d721ac41a982e282f71ac416f817a82db045c0fb86c70332439a086c44512ba0bb2073c2d1051101de178801a80e7155401a82b704620802000c10d1cca01dc6ea82290aca00046a9854b00e6178c2c387f30e6a3db2039c10d1cca00046a980771baa152c0b6866704ae01cc13b40019cce072401c8d9d007a3914000803100e6096c03b8dd5021a39942b282290a96396461285e70b0e1fa43c187551ea2095c5938e49214e0ebc72684190136101c21280e7038a065c4a841c980ee37540868e650aca08a42a58e591cce179c323858682db39640868e650bce399a039c073021a399472c816d1c9201dc6ea822901fe367491f8e6682db07240b68e448393043473280771baa08a4979416d897e01ce07480771baa043473285650452152c6a98035009a01cc37f87f30b1104360b680e900c20744722855b021a39240d3c57107961672086c10d1aa600d403b8dd5044e05b4074804d03a239140e68e6082db07240d3816d1c91074603b8dd5021a2f8c6a941c9821a354c72c80771baa01140248d9d1c8a03b45f141a780ee37540868d53009a089c01a81a71c8a39840e481cd839a01ca0e4c1a71c8a39840868d53006a01dc6ea81c91c6e08ac0e6c6f90f0625242338e5c839304346a98e5901da36742368e671cc601dc6ea810d1aa6089c4c98e410d4e1a444f341a7821a354c03b938d1ba905b603b8dd5021a354c113816d25e639120b6c0771baa04346a982271cb2)))) (q (q (q (ReplayFast.packedGroup 6 0xa1416b85bb00a6020407282788103035c6ad805305ae0a1404e80590101014e37480d71ab60b5c8bf828504b6095474989130102135c00e805300b2015c285850d1d0a1acc24e81b9045609e4746826f0b660af216bce9304aa3a8c75285e705ad046e06b8d5b072e015207bc0d71ab60e2c2a48ea50bce457c08d877b1bc23e4402b8f7b1c2a10fc30580f70a3d0a1606b8d5b0022018412a8ea31d263a942f38a7a84ab035c6ad82550c7e39ea12ac0d71ab6002c13e803d1d4a178c12a85f10bc600f406b8d5b0016096c842859f0b423a342f0901484ab115c70a4253837e006a0e9c20b0035063e0c78199094d052e2618254827b01840d340c983a60c7c14240a3814604f48f5402d805a1232043c12f010e27341cb804706de040412980c900c20f441e5855b0036170c0db8345004e4a1c945814a86df0dbc043422d808e08b21bac85f0f25021e04389d886633b1412cc68b1d81021e31f801b04b204bc19880472592336c0438095022a0c249bc43318c7e156c7b4804700c202dc09d852d0a4e069c45487d315f21e3c98342598ab63da43c887d3066201849958259065d0cc62ad8f690fa604bc87a87bf0e521eca14dc7550ea646fc88a424d8ea20cc20cecf7b10c23d220a0c5510649005e18d914f0132262429b824d054a207414d801702820a740ce43558bfa22da0c8c045022619aa0bbc0ed0aa248ec37d873300120642095cf130d1a3c52055c0610b3602aa014c2f10c5a00a4030812a82ab04d40aa865e826b018412d849680530bc413e93410052002c00d402986aa18b41788177005104ae27386db0d3e04ac12d831904f902ee0f5812702ba02ec09a436d8db618b441f869e86d722449b643698d1614820becaa125de29b2060c67902f9015692280552222014c06043679e1a3c246bf8f011e1e00d422c4361a52212140e587a086a7361c3458d848697026488d43439f2e1af21a0c3d100350cfe31f801a849b098c126432184ee009e12b802711010536190814c86730c847ab433386420d9a198c3210d59015602a9110865f1ecc0308bc486430c8424d43298ae21bdc1cc4321864213cc27787b922bd0c9601a852a84ab144435886af04a90c8619084710c7506c602a805303610c86192832108da18ea190c325098e14ec190803d160d0c96263853b0bd60c9431d84bb0fa2357a192c5eb0a76131c23387b109e10c8623184f0851b0b4c155828c863b0e5c0f1431784d209b218ac68b13850c4622192e485fb154483881fe83071a9c1ab86770d3d05360a6818284974ccc11282331bf907be12581ee85ef092c2d740938496024a02ec24b00b906ee12581ba824b092c09242ed849613ea175c24b095d062612581888537092c14d417d849605f2174c24b12310b96125831085c7092c3ea42df849623d2167c24b0f5d0a861258602853f092c303429d8496203a003c24b000d0a5e12584f68513092c27a4287849613b2142c24b09250a0e125840484ff092c1c7426d84960c5a089c24b0225074e12581d284bb2f6c008903284ab446422992f0848b412403441c780d2071c33d411f8496047a0b9c5d5074e165c2c8891102e507d638f8061271102c60eb926e802b092c163809f03ea194c32d8317016206ec19086ab04fa0054012835703321b1a0efc97b0c5500ae1258117057e05ec32d82550056091418b847f03be0b744b4425584ca06da0efc24b0cb60afc18b847f0cee092c15f811702f6077c23f864505d1093e12585f1087909062ef85d911861c7a11dc6412231055e1258156846f11bc774409da23a12a404e422f937a1a8c335422d880e326208ec11d21724cf20e2d1dd100500ae125920104c200740e2802a834f156c0d3422b883629ca114c5d302b21ea2111c34f07d247ea077c56501dd088601a8227114d086e1b091a4828f051c475861c8433408c116408580c2006c2cd80848417015c60f8011206108263709090840b1a2c59f4071802201f2019c0ed00661bfc384807100123cf20fdcf4d0ea617f42e041f79e7609020f7c0b5031a20bc40741e3a64e01841e041e185a2088a0efc3e511cd076e1c091a2811b154404640f38d4203ca0b7c02102dd0766008909c83ab092c30041d1802242b20d6c0110359073e12583b082f71b040bd41cd80b612b20e4c6bf04b906fe00580848183011406081b1832e092c2b541a9849606fa0c5c36d0dc50626022832482e705741fd416f80260eda0b6c15d065d05ae2a3861a812f092c04b41598ae207ba07dc0d501f603d479686bb1159051e0eb81d903b6239207ac09f01ea05ac008800b01fe092c0ac925900c21c7c20b81470c82198c92d83c50a5e100a0acc0ff02d603d403080110e3e0564320800b002249640b6848924ce0f14297849e82db105c230866282d7004407a804302d603d40b684bf090d05b632080f482d7051c04140f5802201845758061002203d44b58305141903d6008806112d62bac0f083390272019c127837f1f722c82046c08d267a06242d080f5096e19ca0b4c25705b6087208fc317003504762a585e71eba115208ac27d036e175413741038d9e1b5c1a540ef845e3d0488f40a58612190c12d836d014a27b441f84f8814b4d4c18489fb061227dc477892913d6096c17880a5096627d44f690f1148e27cc4fc848b0779) (ReplayFast.packedGroup 6 0x24346e341399dd637cc7c58d76826b02540d4411186a63602084c2d305361d7207dc095204d037631e861481af17c43e3811e81ab010403882f7098103160ea8070817737ac75788411ad900a65438a6d01aa2a844a280290f7602ea014c0fb066a035c53680c5152e251406a8aa1091604e42588029153a05c48a380dc8053035c06a8aa114da1b640628a97128a122c09c802881f7035c06a8aa114da1b640628a97128a122c09c902901f62a74014c4b3154a00a410d40fb94da031454b894501aa2a84245817d01ae04e42f280fb01bb240c38d89e481af0354550806901ae12e425a8aa511822a7206bca6d018a2a5c4a2848b2052042405d40d589ba2a94841935300d20f9c53684c5153a1b4c4a281d70a7e0dda062c94514f6031413e844f150d031603480c5154a29b406a8a5305f6044455080dd01ad044625c80ba81bb3e943b887670a6612dc83e80a701760f7c5508219150d03560628aa500d229b47d287710ece052411d80d481af052c54e40d59ede0c4454e40c580d203145368a430c5e1b6c06a8aa10362233454e82f1096a02ea06ad0d904f9031626c8aa100d229b418080bb096a06c454e40bb9a0602ec54b848b128902ee53d81e90db213fc2f2837906c61dc406287210b320dac547811103c610cc00880d50176006c03480dd05520c2c57790f101ad0316062874302220ecc0c340c5802207441ed83b303c502ee5218a7b03d21b642f2837906c61dc417280bb025e0f9a05dca430c6a13fc06281350176078a09ac0110bca03541cb806924be21fc54e40c589fe031413c410994da03745218a5f07ce04244db8a5305f22792084c1c3128a0bec0848a5282370acc8f8803504061cac398872f1e9a1f9c7c8811b1b820c546e2411b8566046c71483691c49046e11e830d02360d6a056c18902ca382c6cd808b1fe63d2401c87471e9a1c1c3bf87f5015a03a409a83910cb246d423d855e83130b6c19b83171ea905962518e56826b05942f8826d02ca196471585f10ae607342e181f31b8e020478d809f031e361c09a87f51e9a3d248b48257061a3d541ad864d0d3620cc33a86710ab611720b2c6591c5609ec32c8dc70102095c78d8f491e9a1cac91d87f51fe60aa404f8d87044e38042e18573039a09a41368135831e096c35c86af026a0c8c1ad81f10cfe142c26b9376826b1a141e140f381fe025400d40cf8996425205cc0b90996276a05dd33b0a0502e605c84e313b502e64f0806913ce13ac05d89df13c607742588927091602e41c140bb93c6077425880bb11da276403089e513c60e5c00883dd035a16044ee81ab0b8e202205dc0bb019e03444e789dd26c2276205dc9e313b202ec4578ffd086a03cc4f240bb82ca278c0ee87d70fc61f0c97284431ede274c199892681731f8c3b98fa513ad02d63218635061244ea04ac007012a259c13e409b86623b1a04ac19f034204bc0ae818d008a451c05d80b5053e20bc1854007825e0c2c04a800704f902560cf815d008a07ba003c12f0cb2001c3a58389026a025405c809b0f4207d209ac12f008a065c0c6819f02ba049c1858653110a20bc150824f05dd001e003812f061601140cf874b02ba07bc185910b0cb20574178827d071204d4559841f03bd001e097830b033e05740c68197008a062400380b5012a02640c5811484570f5404383da8447175430c41bf85be10020bac0ff1f3505be2cd81be803f007c0b74157866a195a06fc0ff02ad00861f481750dbe037c1d0840c802708ac53884b104aa0fa487f86df069e088c3db81750d76114c17680130042037c1cf840c84ab018427f8559097204bc38e422b89a229c210cc4d70825081648389ec8373036c00883b320ca418c1ea905315c906c632084cc83270a644bf40818aaa154478d403f807e0d2c5bd81b10101038e2a4821880ff16b42d8826c806300f401c8db8805b0f2c194400580fe34ac23880e300fe34ac233846d032600d401c8d3b1a6634c46978d350a0206e42ad80310d0200d401c8d2f1a6611b469a850108ce34c42fd8005005a11dc6968571006a00e42338d311a6617ec697846d1a6a1404002802d08ee34b445c87051a72108434582cf11ad06e601c80351a7617ec6998005005a11d423b8d2d137a202c505419380fe34ac1cb846d08ce001401a80391a7634cc6988d2f1a6a17ec280802d08ee34b41e587611a6e00d401c8d35109e34e43c285e70409038e03f8d2b013b11b49a9407f80fe0044018809d0ba6177c13b409d8022096c311807080ff00c403f800b01b6038c01080590139038e018808280ff064c071807e83274d1412d81bf013903d62b780f481fb007400980fd01fe064c13f411b8d0a270a07bca6d00c223da06bca9d00c223fa062c68f26c20442021c09f00860a0423886628087010c1e68130813b10a4478842c8087010c04e815d0c7e12fc47886b4813b010c4068082810305748138099031a065c302802f107a098c08940738aaa0adc8ae807280e301c4041407d81ca4b12029ce9304aa3a8c02980f71cf5014e04e80d71ab6010c142805302360312029c08100a6035c6ad8043050a09547518e930dd236a475281b9079a3a1491f933700ae01f20dcd17f0d2a1eca04ec28501ae237c6ad408181ae356c02985d300860a1412d8b67195e15fa029c0d71ab6)) (q (ReplayFast.packedGroup 6 0x3532011c5f10be6032200bc1b31cdd003e4d78e98801b361c1188e9a8013168c04440038006388400780090726285a004c0171582002477680171b724cf4395875500063884254901500460c6c721806f0019002677680171b72013473c8009007e390c0378ee1011a08da037ceed002e36e499e872b0eaa003c77580031c4212a430582571be61594108403f807e0b144e840099dda005c6dc933d0e621f9c004404d9d5a00fc77680171b724cf439887e7001e3bac02682bf0596390c777868d0bfa05aa026c9d1007f3bb400b8db9267a1cac3aa803f1cf20adc155804d029e3bba01fc09f036e008e007800300de388200bc0031c42008c154803f1d5a005c72182ab02d239e201fc2a9056a04d473c40238006388401f800f1dd635dc56a872b0eaa01cc2d9807f010a069404784e300063884011835c811f000c16c8e20810b000c710803f001e3bac6bb8ad50e561d5403985b300fe0264206833a80ff3bb4756803f1aee00d4770807f188a3ba203fceed1dc216847568eed007e003c7758d7715aa1cbc7c88ff508de3bba039c00f0006388479b87c900e500fe0018e2101fe00fa039c257027101be12b8261027101360018e21056a0aac756831b1c85003e776800f1cf2000c710804d106237cc112806b1dde0adc03780730bee17f42fd8e431dca048c27e87310fce0bd4346868b1d5a3ba418d8017034a0a9c05a80b880e701ac777800f1cf20adc03985090ad200d41128d77180237ca039c0031c4202640078e7900d63bbc346868b1d5a3ba40d2923d00e501be02680291dda01ac777800f1cf20adc6dc803100de1a3434486871d5a45440358eef001e39e415b904b0e563d4c2c080031c4231e42fe85f91c860ce418d85c7202a477c770406f9dda01ac777800f1cf20adc6dc904b0e621f9c17a404d810a003e77680031c4201fc007806b1dde15541b28df3013e35dc28a8035009a4bf439587310eaa1f9c0db82571a42084a007c06b00063884015855e801b027c73c40099dde3bb4756868d05720bd2001ceed0b4605040048d77001a3ab400780ff00de39e415a808f1dde01ac7758233051e1cac7a68243200a000c77086a51dd21a4417e408f8b4615440478f4d0486000c0c48202811f1fd47fa40898bfa1d140fd90b280df00246bb800f01fe00347568095208a0afc1658e4305623bba007c00d1d5a05042a88db9006245a42c18f4d1c861cac0ff904b209a0ad47778e7900d60aec50b400d801235dc0a0800d1b7245a47a6872b20960aa406a400d832e00260a085a30aa231e401a81651b7205ec73c823103fe1cac3998f4d0dfa090c0048089011e02440068ead033e323c03480e9029a01ba006c141006a15440bd8e79046207fc3958f4d200a02b42d1823f0b92090c0478089001e002439887650ea61d543c181651b72011463c82b5020600347218117035a06c428e82151be61e7c12f866b1faa071476e41b19cf200d42a8823103fe1cc43f3872b0eaa011429181b11dd601ac4138eee8363144c2b18df30cd63b720d6c2d11e5206b2006c2b50486023c0068009047e1704145828d05aa17fc126825e835b39e401a8551046207fc39887e7035a3bba0bdc1651b7205a475680350282168c2a881b11dde01ac7758f6d0e563d343aa823f04ae05ec6f9911f05a23ca4721829108d23b920d8c1651b7205a475680350b461f840c4d1bd0e5d05a6163813482cb00d40a0855122d23d343958f6d064a07fc8258eeb1be608c403585731cf23bbc2af87e1022e0b6c75681c9062e0872056c03500ce05042d18239031208c428a82351cf23bac03585731dde05946dc91691e9a1cac3f0904b1d5a0aa4159855f02d202b20b2c1b102ca070e154813483631a143468ce31d5906262d188da828305046dc8045036239e40c48231044a35dc12e8df2835b1a3473c8eef056e0bd20c4c1ad1dde06c473c82b709fa1cbc7c881890b46070c1608ff51d59070e0d68eef036239e415b89d0836306240a08db9057e04d20d6c189061a10520c4ce43028236e41878ead031200d40cbc0fd1aed06260a08db9061e3ab40cf830d06ba0d5c34282a9059a3bbc2fe850882830c340a08eef00d63bac0c48e7904664cf4399872f0e0e3e440cb82cd011600e48ad86bc832f0504777830d032d06260a08188832f3ab4187814e83133bbc0358eeb0312095c7a48f4d0e563db404f8d7683133bbc0358eeb013e35dc0bd82211be505ee777806b1dd6498c1fc8edc82830c342a881891c86045c0cb82bf02f60a94886861105a20b6c6f9809f1aee1454026814107fe1cac12b8755223e3bac141827701d21bea0cbc1891c8600e418685511cf20adc10187310e5e1f9c7c891b51dd2065c756868d05e9065e73c81170582068c15285f7087201ce0398d768313022c01c830d0b46154415985830bfa080c7f98ead0e561cbc39a82570ea63e448da8ee9032e39e40c4837b1dca1c8c0ed82ad0626158402581e11be5065e0d1855104061cc43f382c706b61a1430d4189856600e42a882030e5e3e448da84631dd1053e20a8e42829b053c0a6418785821f3a0bec111033608120b8c15d0092119c27084850ace0a8a07ec0fd02a101ae32c80850cb205c4035827c82e3196412941658aa22afa03ec57100c206dc03e81148297419c84483568293) (ReplayFast.packedGroup 6 0x15c0db40598c72006a02bc0570b36082202bc05900ae0e2c00a405993b201641258c1f04910166003838b025a29c420b84b105e24a4a02bc06b00c2096c0b781b70baa035c08f83190036018402b8309083e0d642d38d6880af1b842ea805705524644001405785120d640cd8a38806306dc02d80591b76095c02f80630062371c46292e91b4e128c0a4403180c60164018825700b236ec02f805b0716015a031c25700b236ec02f805b0716018c0388d2f00af010402b808300d60f4a038c0670462135432c8da680c7371c0388d2f00c6006a038c0591b76095c105805f9b26017c113807f0e4d017e03c805a80b3017c00d8059008201c202fc05f00b60e2c03d8659013e13541ee892a80f7371c03d807f813e34ba03dc05b00be254c1aa8d931fbe366a018c05b071636ec018805f1a5e27048cf40799eea4d3439d405f9b7e01e46e3807b1b4e196404f84d500bd01ee0a98d2f00f2371c02d838b006201ac1058dc301c6364a03cc05b00f2369c0a98d2f056e082c39392e880f3017c04f8d2f00c7016c1aa82271b36128c6c9405fa5e6016e6dc84711b8e00746dc8007000237142a68daf057207f439887e72622119c6de405381be006a004c009003a001c0cd89fa809b4bcc001403b80762cca024c247037500fe1618aa2807312444c582ff096a2632016c35111150096336806b1de9008e00180010099007600e80010006008c238800504b23b1a011cec508e2001200ec46d000500560008003000e0054238846d003a0014198401d88da005423880051d8d005623684710d4e283a002c7c5025500060018007000200242388005067e198a002c00508e20b1c25182f313d9002600180070002001400a8009058e082c7858f0d07b615142be84711e1e05a40e69263087e49447ef825708da063c08d8e508013000c0038001002a00741e68008803b000c0038001000a014c238846d08ce0d9a00ac3d10036005402f805b031e0b1c2604015800a0f446bf803506821964901846726f23c3c72880e71e01002610583da800b074c233820b009211b400293530012049c00a83db0ae6170c414818e802b0eac4d540098092074c23682c708ce00140f982a30f5a4d4c4d5839710bd00160e9800500920b1c0998187054615f4031847108da119c0f986ed1f9608bc56b839b072e10ac051801c800b15f4031804903a60b1c0f981991f9622c40c58f2e8003001c001800108e2198c00284711c0237fc2338df70bf605a46c9933d0e621f9c19e846d1bf500162388001000a0b1c331400580120054110846708e200140b4809f1a5e35f46c2933d0bf61cc43f3846d067a360200ac4710012024c0868dc6801311c40008f171e32119c3318f0502d217ec6e1933d0e621f9c236833d1e210016331800180120aa416382cd0582021c31f80011bf2014c6bf8f0f1ca200d416991cd021e119c78040018c7e000400a8467005a00142aa861f0401005600a8d591a8235446bd8d2f05a600e443e8739177d005601a855504021ccc37e80151bbe12f46fa40158aaa0804398875f0fce1ccc37e801502a612f41838e46802b15548ac8e30800318fc74d8d871c0200040a9807f0211002619f865302d218fc024800900f20212004c6590092119c2ad825b004601ec00a80250346420418585a5014a049c17986191356166c13b4007800600240034025858e00fc3298049002a09dc30c8025099e0c2a042c30b15ca0bba01fc65315660a5c1ad4009810a002431f803f0046194c0b482c708ce156c18582ef03962b9403d8015022901ee32c86bb0be2185419040238ca6196c0b482c70c7e012408b80790046032413b826b030e063c16e830a807f002404285c30ae607cc16386590ab607341c984a3031e0076024807b08da192c3fc835a800f000c0038009010a00fc0ae808d079619642b991f30612038488e937908ce0074329865b0cb2021c2ad846d26a60aa4236812f072e0d3417184da811b15cc2ad813b08da04bc329830926a60184559828326f207c4060403f8012021432c863f08ce01340d79215011a00fc09d846d26a601840be85cc811b19640cd863f1ca23c3c6bf8ebf1e1a00d42fe868d0a1100fe04280090cb248540cd80c2800f000c00480850cb218fc70283ef260e00fc28c868d009a001c3e7819b158a0e5c56740078cb20134024800720ee023434085cd0c8205c2046c00708da19940a2404d88da1a9a01fc0850012196404382bf055218fc98383ef02ba156c17880490cb6194c04e846d08ce04bc1a686a70f8a00fc34087050b9a0eac27083ed005900fe491815d0ab616041e583970b26166c240891b129e0fd425587ed0eae14e42e281be8013021404f81b7010a434c004815b094605a416383930092099c01f82e1031e193c14384710cba07c201fd0d30726119c79785b908e211b404486090bf6013409f803e801302148698049066a002408b82bf1fbe0b6c06582bb23aa44341ed8531074a087445d8261014205e2004c47101120cd40cd808d1b0636146a8854b012200246a640918726434a046c089066a066c86982351e2e39547fc872b011a023e1c9803e811b168c0fd40899e3208d46c34085867e0924105824a80ff043c2338f0680e736141388d6880df1544101404da0f23c5a006c24900d6003201fce27046a))) (q (q (ReplayFast.packedGroup 6 0x16f43fa87f70fd635d402085631ace1d4c30780171e5e3f7c69482d11a9e00c47ac8216808300246b485e70b0900d6004854b0b4616f43fb87eb261e111c69f4031808e35d415482b31a9e02548734017a4c610fc12b8d4b0116168c0fb810a802b0044003c2bf0062002c00b806b0612001c83f800100c203a40db8015006a048419781e30b3201041a286bb004e03741cb80a88083405484c4035855205740b6832b048e0cbc538911d034e02ec20b829308c601944bd40318016005c572907f024a0afc0ab814302da071a00bc00700162b9483f81250062005400b803300020184014800b1b1a179c98786350ec2157445a868d02c20744544403380c200040d580b30372276200bc06100520bc400580171b1a249c4eb8137085d005e034806100520bc400085e70bd2005c01982f11b9204dc03481d7030202c410d8719255629aa019c00b124e250c40581811a0624da018c309149a07445254007800e3cbc18480108047008c2f38e1d1b6a022c075401d870e0d1c3414007801606dc14a81b7223a000419781d903c5000600082a9232200ca001c00b07b5000600081350021000600380010aae00c4005800301d24bcc01d808f21a5001e003846f0066000c00592f32322022415c815a800f00cc1c58003082e002c2c6400380221964001838b000e007200ac00b0591000e001803d0022196404080e9072a1e0438480150062014401a82c70016004408281eb036e0364572865901d20c2c10783570ca6196c0c1869b00920bac6a68be31b9d00d60088659010200f41ca87810e1203a40188051001602bc979919102fe0aa40cd84c10056480c0b14015802219640408003007a0e543c08735026a0aa410140118036002e04f800b0cc611bc00a801101fe033200ac011240e002c1c584bf0d3a03d400a4033800e01341c58471003900be0308028801300240218eb125e6008c10583e28047027c00440178012010c758801723220aa48224009805e35c401a8ec30bc63b5c2a880091d62206c97987770f021de43bd8077261e1e0c38487350f463e445ff90850b7e3dec28d859f1c361f2421f8db31d7203b401980af22c2061422040099dae005c00480410b423af4116860b1b664c3c01140419dae00242f18d7111b600de1c9930e80133b5c2f18d711c36168c00488da8047029c011402f84fa005e01b80411b663b5c08080f90226154400b80431ae201046d9804701d2057437d804b005e02dc4ed4041802e010c6b88ec31dae05dc01bc0170086002200bc017006e35c4008809f0f6a39ca01bceb1006e3b0c03380e91dae3fec3c08709139637b4979860f233a0e4c70d8ff71b660c2c07c810105c20a74022818d050d005e75880e9002e37b40208be31ae1010604f80171d620f8c9794017802e01046b880ff082101060208ed6802f005c008804f1ae1005e76b8017041635c2027ceb1006e019c1eb8ed71ff61e04384926301b2013c05b81010321013e7618db31fee10fc70d40179d62153c761881b0f021c24033804f002e10fc76a8e1b08123fdc6d9404f9d6235c40748eb9009e4b349878d7100833ac476180371ff61e0438480411b6610447fb860b1c35010605f8eb1233a06a200bd37f0962105c05f840d1d863ac46b880371ff61de43d180e908320fa41f5843b0e4a005c4e58e1b0f9237b201fc04101fe031402a40239dae36cc0118ec3008605dc6b84023a5e63ac200bc3431ff500263078ed71ae200d4987838b08e2119c2368ecf1db23b2c0d78a230d4e1a2c00b81351b66008c931843f1fbe26f412b8e1b1b2a0022011ceb908ee2cd41cb8b18802f3b6476b868b1d9617ec2a882a90c42205c39a806e801f088c0db400d8826117c208400580c60014011805300b6003c00681a102e9003e17880050962259c01f84ff0b364a4a006c017001a1a340074053800a12c4029803f00c2241402d80a714de1b6428380d11522068408c4023800a12c401f833520ae014c03085e3036e29bc07b80570da2029c467850708560344533400592ce01ac030825b004600147c088a10b4d00160118067000a018c003838b00b229f2011c00512ce01ac03682f100461a9c4b3805b014e018448280f10e1e1dbc53781e51f720dc40388aa28047018c003838b0046016a036c063000e016c1c5802312ce018c02d800500d601843538a6f128e0c146ac815103aa0152011c061191e0c0c1fe400592ce018403580050046059c088402381fa016a002c00501350076011801c80c7223c4b34053890606dc035805700c6166c029815480c7015c035803f09fe0bc4949816911a100fe030803f0dba06dc1ec805700c640e426e80c680c7166c53c403f836e00fc0558208807f08240358057007e29ac03181ed14de001403084d7018d018e4eb85e301ee015c05381ed00d2018c078870d1f9e057a031c06d126d00fe02b80a700c200fc03989e312022a8c369806300da250a039c057014e01840f68069028e13a41b8403f807e278c0f69242807f0cd4104806b00ae00fc0388aa302de01ca038c06104b607b466d81c702a2035a01fc2090be6018401f8901120a0d1c122403f841217cc036803f2092041a01fc335041217cc035805700c2096c5518387007e4a4c002819502e5018e5358901041a0dca00ec01d13cd017e165813480b7) (ReplayFast.packedGroup 5 0x2600492070d0a001c01784b100c2000434c81ab00420e7c06740098d0a0024502400780220bc490389e3000e3442004c061240e00441788001142206e41ba4007a40e00ca001c011000600b490382f113ae278c4f380330eea01a2001c013000e06dc001813d240e000488e831c800f004c0058009004a0f5400c8015087e001a00ac003005a002c83f801101d200ac00a80d31d6636d401d8e1c80570d7433f897c80130024003c0110016000c5729207000206dc06c800706160a8c32982ef00560394423840303c5002600080610026002c1ea9207002210fc01485e900d2000c7ef821f0ae2009400c8659005a41fc17880e9000e347406984790b32047c33c85d1001228dc0e08a3480130abc6cc803b1c3e0d547044003801211c40014023801600e2004c00b07ba004a001c003000f001c0084003802200f402080090062004c18582db000201840748003087e00a42f380231db60acc71f4041805a034a018c02d01a600f400580110002005c00480310bce0104168830a8063002c030803080833b6c6f7854701dd00f6016835e8073005c11a8008805b18b4016801302ba1942016c011005a0b1c1ab402d801641fc90380110002018433b862d036e04140de88b3005a1b0413285dd0bb2064c2a0903f0ab64334120401380c229ec0098a7109ae435c009c001065e29e401c80110026001e16380068073298c0058013153e00e4008830b0c8606dc215803d15ca29c4837880707d6447499d85b701b60bc4681897b07760efc35192a9008215ec2a083a3082d01060058ae505cd00f633488c10db60a8c174403980162a7c008835f06ae19dc99d888a802716dc00980bf14e1004e5318a7100220bc453c8fb90ee21f7c36a800100d200e468188490eea12c453b8a7d00260fa41a786750296408201cc0b7017a25ec0f386a315f20efc1034037800201841284035a29e16b4232402f8072288417f8a1e802f005c0178d6500ee355432c8d75006a00dc1aa8d4e806f005c0178d651ae601dc6aa8d290aae00dc3bb87810ef63d343848f910056352c02880e9033900de0178d651ae60e446944035805e359403b8d5503864642017cd73002e01ac6ba802f1ad2005c0358d7504ea11b41e58d6f0d4e35b42338d670d1614046b58477167a1bac59a402f9ada185c6b488bb08da35bc34585010fa62a8a00bc017006e00bc6948d69006a35ca017c017003600bc07d4035823a0022017c0091ad235cc2f3802e80634c3c4f24017801235a46a580171aca00f46b985e708ad005e6b984710012152c6a585a31ad2179c2de87f70fd61134004854b1a9635a42f380350b46)) (q (ReplayFast.packedGroup 4 0x12000c6e11f120024098800104e6002a000cab100020064006400b8262003c3708f890016194c2c785d3002240543cc801480230d840ac40098ba6002429e842c8013174c3708ab11f12000420883eb001201d4007800b202a09cc03e400f8dc22ac47c4806b0b2a233400b83eb0039000e37292751561000601f80010692006c4b385c3012a000c00840018036259c32980010616011404a90e70025000600d8045000204a400740138546004a00ec84f045100662f8805c8003000407d4017919206d200ac0010229004e46484ce8023000404b400b91922aca004c8c9112d001e000827c800707c4000c00103d6002c08280f3000300440018135000e00640018009002e000400981b70022002c2cc867f023e07e419680268003000c9038001002600540e881e2802f005c0048011061206dc00381210026007401180030022196c329803500220c241548019000603e400580e900be08ac797930f1096211c86e80870a9a230c4c3867c803b481c01b40178012000c90380010016018400b8013002a09440018009002600540058017240e000403088d9070e00a40348431003a2a4200ac011061206dc07c8101064e4cec00f81ce80130b1c0084007801200545028873000e12c41b68a18802b0054001801100be05a445d401593ce) (ReplayFast.packedGroup 0 0xe2aa40008003065e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28394 : (runProg 6 (evenMask 217) (s28394,get4 s28394 0) p28394).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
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
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  intro h18 h22 h36 h38 h74 h76 h82 h84 h86 h88 h96 h104 h106 h108 h118 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s28394 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u18 (R Z888 u17 17) 18),(R (R (R Z5258 u36 36) u84 84) u96 96),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1922,(R Z6344 u118 118),Z1922,Z1922⟩,⟨(R u49 Z2932 49),(R Z7382 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4262 u22 22) u86 86),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1236,(R (R (R Z5384 u22 22) u38 38) u86 86),Z1236,Z1236⟩,⟨(R Z2236 u108 108),Z6547,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3166 127),Z7652,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4795 u22 22) u86 86),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1406,(R (R Z5755 u36 36) u38 38),Z1406,Z1406⟩,⟨Z2465,(R Z6678 u108 108),Z2465,Z2465⟩,⟨Z3372,(R (R Z7818 u104 104) u108 108),Z3372,Z3372⟩⟩,⟨⟨Z691,(R Z5050 u76 76),Z691,Z691⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6038,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2647,(R Z6865 u104 104),Z2647,Z2647⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3874,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z967 u84 84),(R Z5306 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2015,(R Z6443 u118 118),Z2015,Z2015⟩,⟨(R Z2990 u42 42),(R Z7446 u104 104),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4310 u22 22) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1283,(R (R Z5412 u22 22) u86 86),Z1283,Z1283⟩,⟨Z2338,Z6579,Z2338,Z2338⟩,⟨(R Z3225 u118 118),(R Z7678 u108 108),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4916 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1482,(R Z5783 u36 36),Z1482,Z1482⟩,⟨(R u49 Z2518 49),Z6708,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3456⟩,⟨⟨(R u74 Z715 74),(R (R Z5084 u22 22) u86 86),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u106 Z1756 106),Z6088,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2706 49),Z6972,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3689⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z4086 u38 38) u76 76),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R Z5336 u22 22) u86 86),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R (R Z2056 u36 36) u38 38),Z6484,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u127 (R u124 Z3050 124) 127),Z7587,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4620 u38 38),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u74 Z1320 74),(R Z5546 u36 36),(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z6612 u108 108),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u127 Z3257 127),(R Z7714 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4947 u22 22) u76 76) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1510,Z5824,Z1510,Z1510⟩,⟨(R u113 Z2540 113),(R Z6772 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3517⟩,⟨⟨(R u79 Z746 79),(R Z5160 u38 38),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1812,Z6260,Z1812,Z1812⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7018 u104 104),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4176,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1156 88),(R (R Z5362 u22 22) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 Z2168 106),Z6524,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u124 (R Z3120 u108 108) 124),(R Z7626 u108 108),(R u124 (R Z3120 u108 108) 124),(R u124 (R Z3120 u108 108) 124)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4733 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1375,Z5683,Z1375,Z1375⟩,⟨Z2390,(R Z6651 u104 104),Z2390,Z2390⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z7741 u104 104),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨Z618,(R (R Z5011 u76 76) u96 96),Z618,Z618⟩,⟨Z1553,Z5986,Z1553,Z1553⟩,⟨Z2594,(R Z6827 u118 118),Z2594,Z2594⟩,Z3591⟩,⟨⟨(R u15 Z764 15),(R (R (R Z5203 u22 22) u84 84) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1892 u38 38),(R Z6288 u118 118),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2855,(R Z7338 u108 108),Z2855,Z2855⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3831,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z934,(R (R Z5271 u36 36) u84 84),Z934,Z934⟩,⟨Z1959,Z6408,Z1959,Z1959⟩,⟨(R u113 Z2947 113),Z7412,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z194,(R (R (R Z4274 u22 22) u36 36) u86 86),Z194,Z194⟩,⟨Z1248,(R (R (R Z5389 u22 22) u38 38) u86 86),Z1248,Z1248⟩,⟨Z2241,Z6555,Z2241,Z2241⟩,⟨Z3188,(R Z7658 u118 118),Z3188,Z3188⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4859 u36 36) u38 38),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u124 Z1424 124),(R Z5762 u36 36),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2479,(R (R Z6684 u108 108) u118 118),Z2479,Z2479⟩,⟨Z3380,(R (R Z7823 u104 104) u108 108),Z3380,Z3380⟩⟩,⟨⟨(R Z696 u10 10),(R Z5068 u84 84),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6060,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2671 u36 36) u60 60),(R (R Z6876 u108 108) u118 118),(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3882,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u18 Z974 18),(R (R Z5314 u22 22) u86 86),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R Z2025 u104 104),Z6448,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u124 Z2995 124),(R (R Z7472 u104 104) u118 118),(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨(R Z268 u22 22),Z4400,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1288,(R Z5521 u96 96),Z1288,Z1288⟩,⟨Z2343,Z6587,Z2343,Z2343⟩,⟨(R Z3229 u118 118),(R Z7685 u118 118),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u106 (R u74 Z495 74) 106),(R (R Z4923 u76 76) u84 84),(R u106 (R u74 Z495 74) 106),(R u106 (R u74 Z495 74) 106)⟩,⟨Z1493,(R Z5791 u38 38),Z1493,Z1493⟩,⟨(R u113 Z2527 113),Z6720,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3467⟩,⟨⟨(R u15 Z726 15),(R Z5105 u36 36),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1782,Z6100,Z1782,Z1782⟩,⟨(R u49 Z2719 49),(R Z6977 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3694⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4100 u76 76),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1064,(R (R (R Z5341 u22 22) u86 86) u96 96),Z1064,Z1064⟩,⟨(R Z2104 u42 42),Z6494,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3061 127),Z7604,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z298 u86 86),Z4676,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1327,(R Z5553 u38 38),Z1327,Z1327⟩,⟨Z2378,(R Z6624 u118 118),Z2378,Z2378⟩,⟨(R u127 Z3261 127),(R Z7718 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4968 u76 76) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1519,Z5859,Z1519,Z1519⟩,⟨(R u49 Z2544 49),(R Z6777 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3525⟩,⟨⟨(R u79 Z750 79),Z5182,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1817,(R Z6268 u104 104),Z1817,Z1817⟩,⟨(R u63 Z2815 63),(R Z7028 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3739⟩⟩,⟨⟨⟨Z152,(R (R (R Z4190 u22 22) u84 84) u86 86),Z152,Z152⟩,⟨(R u88 Z1162 88),(R (R (R Z5367 u22 22) u86 86) u96 96),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 (R u74 Z2172 74) 106),Z6530,(R u106 (R u74 Z2172 74) 106),(R u106 (R u74 Z2172 74) 106)⟩,⟨Z3124,Z7633,Z3124,Z3124⟩⟩,⟨⟨Z353,(R (R Z4752 u22 22) u86 86),Z353,Z353⟩,⟨Z1389,(R (R (R Z5708 u36 36) u38 38) u96 96),Z1389,Z1389⟩,⟨Z2394,(R Z6656 u108 108),Z2394,Z2394⟩,⟨Z3318,(R Z7750 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5017 u36 36) u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5992,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2608 49),(R Z6832 u104 104),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3614⟩,⟨⟨(R u15 Z768 15),(R Z5222 u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1899,Z6300,Z1899,Z1899⟩,⟨Z2873,(R Z7346 u104 104),Z2873,Z2873⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3845,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R Z939 u17 17),(R (R Z5277 u38 38) u84 84),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6416,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u113 Z2956 113),Z7424,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4282 u22 22) u86 86),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1260 u17 17),(R (R Z5396 u22 22) u86 86),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2295,(R Z6562 u118 118),Z2295,Z2295⟩,⟨Z3197,(R Z7665 u118 118),Z3197,Z3197⟩⟩,⟨⟨(R Z429 u10 10),(R Z4864 u36 36),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1455,(R Z5767 u36 36),Z1455,Z1455⟩,⟨(R Z2504 u104 104),Z6692,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3397,(R Z7827 u104 104),Z3397,Z3397⟩⟩,⟨⟨(R u74 Z704 74),(R (R Z5074 u22 22) u86 86),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6068,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2679,Z6920,Z2679,Z2679⟩,Z3663⟩⟩,⟨⟨⟨Z35,Z4028,Z35,Z35⟩,⟨(R u18 Z984 18),(R (R Z5323 u22 22) u86 86),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2038,Z6462,Z2038,Z2038⟩,⟨(R u124 (R u106 Z3005 106) 124),(R Z7571 u104 104),(R u124 (R u106 Z3005 106) 124),(R u124 (R u106 Z3005 106) 124)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4556 u36 36) u38 38),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1295,(R Z5534 u96 96),Z1295,Z1295⟩,⟨Z2348,(R Z6595 u118 118),Z2348,Z2348⟩,⟨(R u127 Z3249 127),Z7694,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u106 (R u74 Z505 74) 106),(R (R (R Z4938 u22 22) u76 76) u86 86),(R u106 (R u74 Z505 74) 106),(R u106 (R u74 Z505 74) 106)⟩,⟨Z1497,(R Z5803 u38 38),Z1497,Z1497⟩,⟨(R u113 Z2531 113),Z6725,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3493⟩,⟨⟨(R u15 Z731 15),Z5137,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1789 u36 36),Z6244,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2744 113),(R Z6987 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4120 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1072 u86 86),(R (R Z5348 u22 22) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2109,Z6504,Z2109,Z2109⟩,⟨(R u124 Z3101 124),(R (R Z7613 u104 104) u108 108),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u15 Z309 15),Z4692,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1341,Z5560,Z1341,Z1341⟩,⟨Z2382,(R Z6632 u104 104),Z2382,Z2382⟩,⟨(R u63 Z3267 63),(R (R Z7725 u108 108) u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z583,(R Z4974 u76 76),Z583,Z583⟩,⟨Z1533,Z5910,Z1533,Z1533⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6811 u104 104),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3543⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5194 u22 22) u84 84) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1860,(R Z6276 u108 108),Z1860,Z1860⟩,⟨(R u127 Z2837 127),Z7320,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3746⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4214 u36 36) u84 84),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u88 Z1218 88),(R (R (R (R Z5373 u22 22) u36 36) u38 38) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 (R u74 Z2182 74) 106),Z6536,(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨(R u127 Z3151 127),(R Z7638 u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4776 u84 84),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1394,(R (R Z5714 u36 36) u96 96),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6664,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3324,(R Z7754 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5024 u38 38) u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1627 u24 24),(R Z6011 u108 108),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2623 113),Z6836,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3618⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z5227 u84 84),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1907,Z6312,Z1907,Z1907⟩,⟨(R u88 Z2892 88),Z7352,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z961,(R (R Z5284 u38 38) u84 84),Z961,Z961⟩,⟨Z1977,(R Z6430 u108 108),Z1977,Z1977⟩,⟨(R (R Z2986 u42 42) u60 60),(R Z7432 u118 118),(R (R Z2986 u42 42) u60 60),(R (R Z2986 u42 42) u60 60)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4296 u22 22) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1268,(R (R Z5407 u22 22) u86 86),Z1268,Z1268⟩,⟨Z2318,Z6567,Z2318,Z2318⟩,⟨Z3210,(R (R Z7671 u104 104) u118 118),Z3210,Z3210⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4890,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1471,(R Z5778 u36 36),Z1471,Z1471⟩,⟨(R u49 Z2511 49),Z6700,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3434,(R Z7831 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u74 Z709 74),(R (R (R Z5079 u22 22) u38 38) u86 86),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1750,Z6080,Z1750,Z1750⟩,⟨(R u124 Z2687 124),Z6960,(R u124 Z2687 124),(R u124 Z2687 124)⟩,Z3670⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R (R (R Z4058 u22 22) u76 76) u86 86),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1023,(R (R (R Z5330 u22 22) u36 36) u86 86),Z1023,Z1023⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z6474 u108 108),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z3018,Z7578,Z3018,Z3018⟩⟩,⟨⟨Z282,(R Z4574 u36 36),Z282,Z282⟩,⟨(R u18 Z1306 18),(R Z5539 u96 96),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2364,(R Z6604 u104 104),Z2364,Z2364⟩,⟨(R u127 Z3253 127),Z7702,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R (R Z4942 u22 22) u36 36) u76 76) u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1503,(R Z5808 u38 38),Z1503,Z1503⟩,⟨(R u113 Z2535 113),(R Z6729 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3500⟩,⟨⟨(R u79 Z742 79),(R Z5152 u36 36),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1799,Z6252,Z1799,Z1799⟩,⟨(R Z2774 u38 38),(R Z6994 u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4142,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1141,(R (R (R Z5354 u22 22) u38 38) u86 86),Z1141,Z1141⟩,⟨(R u106 Z2115 106),(R Z6516 u108 108),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u124 Z3112 124),(R Z7617 u104 104),(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨(R u79 Z334 79),Z4706,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1366,(R Z5611 u36 36),Z1366,Z1366⟩,⟨(R u106 Z2386 106),(R Z6640 u104 104),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3274 63),Z7731,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z588 u10 10),(R (R Z4981 u36 36) u76 76),(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5972,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u113 Z2569 113),(R Z6822 u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3572⟩,⟨⟨(R u15 Z760 15),(R (R (R (R Z5198 u22 22) u36 36) u84 84) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1868 u108 108),Z6283,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u127 Z2847 127),Z7333,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3759⟩⟩,⟨⟨⟨Z174,(R (R Z4254 u22 22) u86 86),Z174,Z174⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R (R Z5378 u22 22) u36 36) u86 86),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2197,(R Z6541 u104 104),Z2197,Z2197⟩,⟨(R u127 Z3162 127),(R Z7645 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u88 Z382 88),(R (R (R Z4789 u22 22) u36 36) u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1399,(R (R Z5722 u38 38) u96 96),Z1399,Z1399⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6672,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3351,(R Z7776 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z659 79),(R Z5043 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1631 u24 24),(R Z6023 u118 118),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2634 113),(R Z6843 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3633⟩,⟨⟨(R u18 Z879 18),(R Z5232 u84 84),(R u18 Z879 18),(R u18 Z879 18)⟩,⟨Z1917,(R Z6330 u108 108),Z1917,Z1917⟩,⟨(R u49 Z2914 49),(R (R Z7378 u104 104) u108 108),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3826,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R (R Z5259 u38 38) u84 84) u96 96),(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨Z1923,Z6348,Z1923,Z1923⟩,⟨(R u113 Z2940 113),Z7392,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4266 u22 22) u86 86),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1241,(R (R (R Z5385 u22 22) u38 38) u86 86),Z1241,Z1241⟩,⟨(R Z2237 u108 108),Z6548,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3175,(R Z7653 u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4796 u22 22) u86 86),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1408,(R (R Z5756 u36 36) u38 38),Z1408,Z1408⟩,⟨Z2471,(R Z6680 u108 108),Z2471,Z2471⟩,⟨Z3373,(R Z7819 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R Z692 u10 10),(R Z5053 u76 76),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6040,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2654,(R Z6866 u104 104),Z2654,Z2654⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3875,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z969,(R Z5307 u84 84),Z969,Z969⟩,⟨Z2016,(R Z6444 u118 118),Z2016,Z2016⟩,⟨(R (R Z2991 u42 42) u60 60),(R (R Z7469 u104 104) u108 108),(R (R Z2991 u42 42) u60 60),(R (R Z2991 u42 42) u60 60)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4378 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1285,(R (R Z5414 u22 22) u86 86),Z1285,Z1285⟩,⟨Z2339,Z6580,Z2339,Z2339⟩,⟨Z3226,(R Z7679 u108 108),Z3226,Z3226⟩⟩,⟨⟨(R u65 Z452 65),(R Z4917 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1483,(R Z5785 u36 36),Z1483,Z1483⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6711 u118 118),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3460⟩,⟨⟨(R u74 Z716 74),(R (R Z5085 u22 22) u86 86),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1757,Z6092,Z1757,Z1757⟩,⟨(R u49 Z2707 49),Z6973,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4088 u38 38) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R Z5337 u22 22) u86 86),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2083,(R Z6487 u118 118),Z2083,Z2083⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z7590 u104 104),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z295,Z4628,Z295,Z295⟩,⟨Z1321,(R Z5547 u36 36),Z1321,Z1321⟩,⟨(R u106 Z2375 106),Z6615,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3258 127),(R Z7715 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4948 u22 22) u76 76) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1512,Z5828,Z1512,Z1512⟩,⟨Z2541,(R Z6774 u108 108),Z2541,Z2541⟩,Z3519⟩,⟨⟨(R u79 Z747 79),(R Z5161 u38 38),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1813,Z6262,Z1813,Z1813⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7019 u104 104),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4178,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1158 88),(R (R (R (R Z5363 u22 22) u36 36) u86 86) u96 96),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 (R u74 Z2169 74) 106),(R Z6526 u118 118),(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨(R u124 (R Z3121 u108 108) 124),Z7629,(R u124 (R Z3121 u108 108) 124),(R u124 (R Z3121 u108 108) 124)⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4735 u22 22) u76 76) u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1376,Z5701,Z1376,Z1376⟩,⟨(R u106 Z2391 106),(R Z6652 u104 104),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u127 (R u124 Z3296 124) 127),(R Z7743 u108 108),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5012 u36 36) u38 38) u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5988,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2597 49),Z6828,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3595⟩,⟨⟨(R u15 Z765 15),(R (R (R Z5204 u22 22) u84 84) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1893 u38 38),Z6290,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2859,Z7340,Z2859,Z2859⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3832,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z935,(R (R Z5273 u36 36) u84 84),Z935,Z935⟩,⟨Z1968,Z6410,Z1968,Z1968⟩,⟨(R u113 Z2952 113),(R Z7416 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4276 u22 22) u36 36) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1256 u17 17),(R (R Z5391 u22 22) u86 86),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2249,Z6556,Z2249,Z2249⟩,⟨Z3194,(R Z7660 u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u1 Z421 1),(R Z4860 u36 36),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z5763 u36 36),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6686 u108 108),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3392,(R (R Z7824 u104 104) u108 108),Z3392,Z3392⟩⟩,⟨⟨(R Z697 u10 10),(R Z5069 u84 84),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1712,Z6062,Z1712,Z1712⟩,⟨(R (R Z2672 u36 36) u60 60),Z6878,(R (R Z2672 u36 36) u60 60),(R (R Z2672 u36 36) u60 60)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3885,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z978,(R (R Z5315 u22 22) u86 86),Z978,Z978⟩,⟨(R Z2027 u104 104),Z6454,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u124 Z3002 124),(R Z7473 u104 104),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4470 u96 96),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u18 Z1290 18),Z5531,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2344,Z6588,Z2344,Z2344⟩,⟨(R u63 Z3234 63),Z7686,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u74 Z502 74),(R (R (R Z4927 u36 36) u76 76) u84 84),(R u74 Z502 74),(R u74 Z502 74)⟩,⟨Z1494,(R Z5792 u38 38),Z1494,Z1494⟩,⟨(R u113 Z2528 113),Z6721,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3488⟩,⟨⟨(R u15 Z727 15),Z5114,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1786 u36 36),Z6234,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2738 113),Z6979,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3696⟩⟩,⟨⟨⟨Z88,(R Z4104 u76 76),Z88,Z88⟩,⟨Z1065,(R (R (R Z5342 u22 22) u36 36) u86 86),Z1065,Z1065⟩,⟨(R Z2105 u42 42),Z6495,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3062 127),(R Z7607 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z299 u86 86),Z4678,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u74 Z1330 74),(R Z5555 u38 38),(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨(R u106 Z2379 106),Z6627,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u127 Z3263 127),Z7720,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4969 u36 36) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1522 u22 22),Z5863,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6782,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3536⟩,⟨⟨(R u79 Z751 79),Z5189,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1847,Z6270,Z1847,Z1847⟩,⟨(R u63 Z2824 63),Z7295,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3742⟩⟩,⟨⟨⟨Z155,(R Z4198 u84 84),Z155,Z155⟩,⟨(R u88 Z1165 88),(R (R (R Z5369 u22 22) u86 86) u96 96),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u106 Z2179 106),Z6531,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u63 Z3127 63),Z7634,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z357,(R Z4757 u96 96),Z357,Z357⟩,⟨Z1390,(R (R Z5709 u36 36) u96 96),Z1390,Z1390⟩,⟨Z2398,Z6659,Z2398,Z2398⟩,⟨Z3320,(R Z7751 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5018 u36 36) u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5996,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2610 49),Z6833,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3615⟩,⟨⟨(R u79 Z786 79),(R (R Z5224 u84 84) u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1900,Z6302,Z1900,Z1900⟩,⟨Z2880,(R Z7348 u108 108),Z2880,Z2880⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3847,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z940 u17 17),(R (R Z5279 u38 38) u84 84),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R (R Z1974 u104 104) u118 118),Z6420,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u113 Z2958 113),(R Z7427 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4284 u22 22) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1262,(R (R Z5403 u22 22) u86 86),Z1262,Z1262⟩,⟨Z2300,(R Z6563 u118 118),Z2300,Z2300⟩,⟨Z3200,(R (R Z7668 u104 104) u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4865 u36 36),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1464,(R Z5774 u36 36),Z1464,Z1464⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6695 u118 118),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3399,(R (R Z7828 u104 104) u118 118),Z3399,Z3399⟩⟩,⟨⟨Z705,(R (R Z5075 u22 22) u86 86),Z705,Z705⟩,⟨(R (R Z1736 u36 36) u42 42),Z6072,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u124 Z2681 124),(R Z6925 u104 104),(R u124 Z2681 124),(R u124 Z2681 124)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4052 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u18 Z985 18),(R (R Z5327 u22 22) u86 86),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z2039,Z6464,Z2039,Z2039⟩,⟨(R u124 Z3006 124),(R Z7573 u108 108),(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4566 u36 36),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u18 Z1297 18),(R Z5536 u96 96),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2351,(R Z6596 u118 118),Z2351,Z2351⟩,⟨(R u127 Z3250 127),(R Z7695 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R u74 Z506 74) u76 76),(R (R (R Z4939 u22 22) u76 76) u86 86),(R (R u74 Z506 74) u76 76),(R (R u74 Z506 74) u76 76)⟩,⟨Z1499,(R Z5804 u38 38),Z1499,Z1499⟩,⟨(R u113 Z2532 113),(R Z6726 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3495⟩,⟨⟨(R u15 Z732 15),(R (R Z5138 u36 36) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1796,Z6246,Z1796,Z1796⟩,⟨(R u113 Z2745 113),Z6989,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4126 u22 22) u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1074 u86 86),(R (R Z5349 u22 22) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u106 Z2110 106),(R Z6508 u104 104),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u124 Z3106 124),(R Z7614 u104 104),(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R u15 Z320 15),Z4694,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1343,Z5562,Z1343,Z1343⟩,⟨Z2383,(R (R Z6635 u104 104) u108 108),Z2383,Z2383⟩,⟨(R u63 Z3268 63),(R Z7726 u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z585,(R Z4975 u76 76),Z585,Z585⟩,⟨Z1536,Z5915,Z1536,Z1536⟩,⟨(R u49 Z2549 49),Z6817,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3553⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5195 u22 22) u84 84) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1865 u104 104) u108 108),Z6278,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u127 Z2840 127),Z7321,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3747⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4218 u38 38) u84 84),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R (R Z5374 u22 22) u36 36) u86 86),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R (R u106 Z2183 106) u108 108),Z6538,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u127 Z3152 127),Z7640,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4780 u84 84),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1395,(R (R Z5716 u36 36) u96 96),Z1395,Z1395⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6667 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3325,(R Z7759 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5025 u38 38) u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1628 u24 24),(R Z6012 u108 108),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2624 113),(R Z6837 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3619⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5229 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1911,Z6316,Z1911,Z1911⟩,⟨(R u88 Z2903 88),(R Z7355 u104 104),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z964 u84 84),(R Z5288 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1978,(R Z6432 u108 108),Z1978,Z1978⟩,⟨(R Z2987 u60 60),Z7441,(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4298 u22 22) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1273,(R (R Z5408 u22 22) u86 86),Z1273,Z1273⟩,⟨Z2319,Z6568,Z2319,Z2319⟩,⟨Z3213,(R Z7672 u104 104),Z3213,Z3213⟩⟩,⟨⟨(R u65 Z446 65),Z4894,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1478,(R Z5779 u36 36),Z1478,Z1478⟩,⟨(R u49 Z2514 49),(R Z6703 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3437,(R (R Z7832 u104 104) u118 118),Z3437,Z3437⟩⟩,⟨⟨(R u74 Z710 74),(R (R Z5080 u22 22) u86 86),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u106 Z1752 106),(R Z6082 u108 108),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u124 Z2690 124),(R Z6964 u104 104),(R u124 Z2690 124),(R u124 Z2690 124)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4060 u22 22) u76 76) u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1038,(R (R (R Z5331 u22 22) u38 38) u86 86),Z1038,Z1038⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6476 u108 108),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u63 Z3037 63),(R Z7581 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z284,(R Z4600 u38 38),Z284,Z284⟩,⟨(R Z1311 u10 10),(R Z5541 u96 96),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6608,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3254 127),(R Z7707 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z524 15),(R (R (R (R Z4943 u22 22) u38 38) u76 76) u86 86),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1504,(R Z5810 u38 38),Z1504,Z1504⟩,⟨(R u113 Z2536 113),Z6730,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3505⟩,⟨⟨(R u79 Z743 79),(R Z5153 u36 36),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1800,Z6254,Z1800,Z1800⟩,⟨(R Z2775 u22 22),(R Z7002 u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4146 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1142,(R (R Z5355 u22 22) u86 86),Z1142,Z1142⟩,⟨(R u106 Z2116 106),Z6518,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u124 Z3115 124),(R Z7618 u108 108),(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨(R u79 Z335 79),Z4708,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1369,(R Z5613 u36 36),Z1369,Z1369⟩,⟨(R u106 Z2387 106),(R Z6644 u104 104),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z7732 u118 118),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R Z589 u10 10),(R (R (R Z5002 u36 36) u76 76) u96 96),(R Z589 u10 10),(R Z589 u10 10)⟩,⟨(R Z1549 u96 96),Z5980,(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2570 113),(R Z6824 u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3575⟩,⟨⟨(R u15 Z761 15),(R (R (R (R Z5199 u22 22) u38 38) u84 84) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1869 u104 104) u108 108),Z6284,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u127 Z2849 127),Z7334,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3760⟩⟩,⟨⟨⟨Z180,(R (R Z4258 u22 22) u86 86),Z180,Z180⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R (R Z5379 u22 22) u36 36) u86 86),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2198,(R Z6543 u104 104),Z2198,Z2198⟩,⟨(R u127 Z3163 127),(R Z7647 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u88 Z385 88),(R (R (R Z4790 u22 22) u38 38) u86 86),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1400,(R Z5742 u96 96),Z1400,Z1400⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6674 u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3352,(R (R Z7777 u104 104) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z660 79),(R Z5044 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6024 u118 118),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2635 113),(R Z6849 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3635⟩,⟨⟨(R (R u18 (R Z885 u17 17) 18) u22 22),(R Z5234 u84 84),(R (R u18 (R Z885 u17 17) 18) u22 22),(R (R u18 (R Z885 u17 17) 18) u22 22)⟩,⟨Z1918,(R Z6332 u108 108),Z1918,Z1918⟩,⟨(R u49 Z2920 49),(R Z7379 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3829,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z917,(R (R (R Z5268 u36 36) u38 38) u84 84),Z917,Z917⟩,⟨Z1955,Z6402,Z1955,Z1955⟩,⟨(R u113 Z2943 113),(R Z7395 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z4270 u22 22) u86 86) u96 96),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1242,(R (R (R Z5386 u22 22) u38 38) u86 86),Z1242,Z1242⟩,⟨(R Z2238 u108 108),(R Z6551 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3177,(R Z7655 u108 108),Z3177,Z3177⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4798 u22 22) u86 86),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1411,(R (R Z5757 u36 36) u38 38),Z1411,Z1411⟩,⟨Z2477,(R (R Z6682 u108 108) u118 118),Z2477,Z2477⟩,⟨Z3375,(R Z7820 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R Z694 u10 10),(R (R (R Z5057 u22 22) u84 84) u86 86),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6052,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2668 u36 36) u60 60),(R (R Z6867 u104 104) u118 118),(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3880,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u18 Z972 18),(R Z5309 u84 84),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z2019,Z6446,Z2019,Z2019⟩,⟨(R u124 Z2992 124),(R Z7470 u104 104),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨Z244,(R Z4380 u96 96),Z244,Z244⟩,⟨Z1286,(R (R Z5416 u22 22) u86 86),Z1286,Z1286⟩,⟨Z2341,(R Z6583 u108 108),Z2341,Z2341⟩,⟨(R Z3227 u118 118),(R (R Z7680 u108 108) u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u74 Z491 74),(R Z4920 u76 76),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1490,(R Z5787 u36 36),Z1490,Z1490⟩,⟨(R u113 Z2525 113),(R Z6712 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3462⟩,⟨⟨Z717,(R (R Z5087 u22 22) u86 86),Z717,Z717⟩,⟨Z1761,(R Z6095 u118 118),Z1761,Z1761⟩,⟨(R u49 Z2712 49),Z6974,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3691⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4092 u76 76),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z1049 u17 17),(R (R Z5339 u22 22) u86 86),(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨Z2095,Z6490,Z2095,Z2095⟩,⟨(R u127 Z3056 127),Z7596,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z296 u86 86),Z4634,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u74 Z1324 74),(R Z5550 u36 36),(R u74 Z1324 74),(R u74 Z1324 74)⟩,⟨Z2376,Z6616,Z2376,Z2376⟩,⟨(R u127 Z3259 127),(R (R Z7716 u104 104) u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4949 u22 22) u76 76) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1513,Z5834,Z1513,Z1513⟩,⟨(R u49 Z2542 49),Z6775,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3521⟩,⟨⟨(R u79 Z748 79),(R Z5164 u38 38),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1814,Z6264,Z1814,Z1814⟩,⟨Z2806,(R (R Z7020 u104 104) u118 118),Z2806,Z2806⟩,Z3735⟩⟩,⟨⟨⟨Z139,Z4186,Z139,Z139⟩,⟨(R u88 Z1159 88),(R (R (R (R Z5364 u22 22) u38 38) u86 86) u96 96),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2170 106),(R Z6527 u118 118),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u124 (R Z3122 u108 108) 124),Z7631,(R u124 (R Z3122 u108 108) 124),(R u124 (R Z3122 u108 108) 124)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4740 u76 76) u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1381,Z5704,Z1381,Z1381⟩,⟨(R u106 Z2392 106),(R Z6654 u108 108),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u127 Z3298 127),(R Z7748 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5013 u36 36) u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5990,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2598 49),Z6829,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3602⟩,⟨⟨(R u15 Z766 15),(R (R (R Z5205 u22 22) u84 84) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1894 u38 38),Z6291,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2862,(R Z7341 u118 118),Z2862,Z2862⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3842,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z936,(R (R Z5274 u36 36) u84 84),Z936,Z936⟩,⟨(R (R Z1971 u104 104) u118 118),Z6411,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u113 Z2953 113),Z7422,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z201 1),(R (R (R Z4278 u22 22) u38 38) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1257 u17 17),(R (R Z5393 u22 22) u86 86),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨(R (R (R Z2263 u36 36) u42 42) u60 60),Z6559,(R (R (R Z2263 u36 36) u42 42) u60 60),(R (R (R Z2263 u36 36) u42 42) u60 60)⟩,⟨Z3195,(R Z7662 u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u1 Z424 1),(R Z4862 u36 36),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1447,(R Z5764 u36 36),Z1447,Z1447⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6688 u108 108),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3393,(R (R (R Z7825 u104 104) u108 108) u118 118),Z3393,Z3393⟩⟩,⟨⟨(R u74 Z702 74),(R Z5072 u84 84),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z6063,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R (R Z2673 u36 36) u60 60),(R Z6881 u118 118),(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3886,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z979,(R (R (R Z5316 u22 22) u86 86) u96 96),Z979,Z979⟩,⟨(R Z2028 u104 104),Z6456,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u124 (R u106 Z3003 106) 124),Z7567,(R u124 (R u106 Z3003 106) 124),(R u124 (R u106 Z3003 106) 124)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4510,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1292,(R (R Z5532 u36 36) u96 96),Z1292,Z1292⟩,⟨Z2345,Z6591,Z2345,Z2345⟩,⟨(R u63 Z3247 63),(R Z7690 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u106 (R u74 Z503 74) 106),(R (R (R Z4928 u38 38) u76 76) u84 84),(R u106 (R u74 Z503 74) 106),(R u106 (R u74 Z503 74) 106)⟩,⟨Z1495,(R Z5793 u38 38),Z1495,Z1495⟩,⟨(R u113 Z2529 113),Z6722,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3489⟩,⟨⟨(R u15 Z728 15),Z5134,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1787 u36 36),Z6236,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2739 113),(R Z6980 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4106 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1070 u86 86),(R (R (R Z5343 u22 22) u38 38) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2107 u42 42),Z6496,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3063 127),Z7611,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z300,Z4680,Z300,Z300⟩,⟨(R u74 Z1333 74),(R Z5556 u38 38),(R u74 Z1333 74),(R u74 Z1333 74)⟩,⟨(R u106 Z2380 106),Z6628,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3264,(R Z7723 u108 108),Z3264,Z3264⟩⟩,⟨⟨Z573,(R (R Z4970 u38 38) u76 76),Z573,Z573⟩,⟨(R Z1525 u22 22),Z5890,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2546 49),(R Z6786 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3538⟩,⟨⟨(R u79 Z752 79),Z5191,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1848,Z6272,Z1848,Z1848⟩,⟨(R u63 Z2826 63),Z7296,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3743⟩⟩,⟨⟨⟨Z158,(R Z4202 u84 84),Z158,Z158⟩,⟨Z1171,(R (R (R Z5370 u22 22) u86 86) u96 96),Z1171,Z1171⟩,⟨(R u106 (R u74 Z2180 74) 106),Z6532,(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨(R u63 Z3128 63),Z7635,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z366,(R (R (R Z4768 u22 22) u84 84) u86 86),Z366,Z366⟩,⟨Z1392,(R (R Z5711 u36 36) u96 96),Z1392,Z1392⟩,⟨Z2401,Z6660,Z2401,Z2401⟩,⟨Z3321,(R (R Z7752 u104 104) u118 118),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5020 u36 36) u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6004 u104 104),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2621 113),(R Z6834 u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3616⟩,⟨⟨(R u79 Z788 79),(R (R Z5225 u36 36) u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1901,Z6310,Z1901,Z1901⟩,⟨(R Z2883 u24 24),Z7350,(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3848,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z941 u17 17),(R (R Z5281 u38 38) u84 84),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R Z1975 u118 118),(R Z6424 u104 104),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2961,(R Z7429 u108 108),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4290 u22 22) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1264,(R (R Z5404 u22 22) u86 86),Z1264,Z1264⟩,⟨Z2312,(R Z6564 u118 118),Z2312,Z2312⟩,⟨Z3201,(R Z7669 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4868 u38 38),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1465,(R Z5775 u36 36),Z1465,Z1465⟩,⟨(R u49 Z2509 49),(R Z6696 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3405,(R Z7829 u104 104),Z3405,Z3405⟩⟩,⟨⟨Z706,(R (R (R Z5077 u22 22) u86 86) u96 96),Z706,Z706⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z6076 u104 104),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u124 Z2684 124),Z6929,(R u124 Z2684 124),(R u124 Z2684 124)⟩,Z3666⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R (R Z4054 u76 76) u84 84),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u18 Z986 18),(R (R Z5328 u22 22) u86 86),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z2040,(R Z6468 u104 104),Z2040,Z2040⟩,⟨(R u124 (R u106 Z3007 106) 124),Z7575,(R u124 (R u106 Z3007 106) 124),(R u124 (R u106 Z3007 106) 124)⟩⟩,⟨⟨Z275,(R Z4568 u36 36),Z275,Z275⟩,⟨(R u18 Z1299 18),(R Z5537 u96 96),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2352,Z6599,Z2352,Z2352⟩,⟨(R u127 Z3251 127),Z7696,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z512,(R (R (R Z4940 u22 22) u76 76) u86 86),Z512,Z512⟩,⟨Z1500,(R Z5806 u38 38),Z1500,Z1500⟩,⟨(R u113 Z2533 113),Z6727,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3496⟩,⟨⟨(R u15 Z735 15),(R Z5144 u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1797,Z6248,Z1797,Z1797⟩,⟨(R Z2750 u118 118),(R Z6990 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4127 u22 22) u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1075,(R (R (R Z5352 u22 22) u86 86) u96 96),Z1075,Z1075⟩,⟨(R u106 Z2112 106),Z6512,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u124 Z3108 124),(R Z7615 u104 104),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R u79 Z328 79),Z4696,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1345,Z5581,Z1345,Z1345⟩,⟨Z2384,(R (R Z6636 u104 104) u108 108),Z2384,Z2384⟩,⟨(R u63 Z3272 63),Z7727,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z586 u10 10),(R Z4978 u76 76),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨Z1545,Z5938,Z1545,Z1545⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6818,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3557⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5196 u22 22) u84 84) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1866 u104 104) u108 108),Z6280,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u127 Z2841 127),Z7331,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3756⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4230 u84 84),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R (R Z5376 u22 22) u36 36) u86 86),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2189,Z6539,Z2189,Z2189⟩,⟨(R u127 Z3153 127),(R Z7641 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4781 u84 84),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1396,(R (R Z5717 u38 38) u96 96),Z1396,Z1396⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6668 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3326,(R Z7766 u118 118),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5026 u38 38) u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1629,Z6016,Z1629,Z1629⟩,⟨(R u113 Z2632 113),Z6838,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3620⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5230 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1912,(R Z6324 u104 104),Z1912,Z1912⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z7363 u104 104),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z965 u84 84),(R Z5289 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2001,Z6436,Z2001,Z2001⟩,⟨(R (R Z2988 u42 42) u60 60),(R Z7442 u118 118),(R (R Z2988 u42 42) u60 60),(R (R Z2988 u42 42) u60 60)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4300 u22 22) u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1274,(R (R Z5409 u22 22) u86 86),Z1274,Z1274⟩,⟨Z2326,Z6572,Z2326,Z2326⟩,⟨Z3222,(R Z7673 u108 108),Z3222,Z3222⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4905 u22 22) u76 76) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1479,(R Z5780 u36 36),Z1479,Z1479⟩,⟨(R u49 Z2515 49),(R Z6704 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3451,(R Z7836 u108 108),Z3451,Z3451⟩⟩,⟨⟨Z711,(R (R Z5082 u22 22) u86 86),Z711,Z711⟩,⟨(R u106 Z1753 106),(R Z6083 u108 108),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z2696 u84 84),Z6970,(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3684⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z4068 u76 76),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R (R Z1044 u17 17) u22 22),(R (R Z5332 u22 22) u86 86),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6480,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z7583 u108 108),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨Z286,(R Z4604 u38 38),Z286,Z286⟩,⟨Z1315,(R (R Z5542 u36 36) u38 38),Z1315,Z1315⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6610 u108 108),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3255 127),Z7709,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z525 15),(R (R (R Z4944 u22 22) u76 76) u86 86),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1506,(R Z5813 u38 38),Z1506,Z1506⟩,⟨(R u113 Z2537 113),Z6767,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3506⟩,⟨⟨(R u79 Z744 79),(R Z5154 u36 36),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1808,Z6256,Z1808,Z1808⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7016 u104 104),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4168,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1153 u24 24),(R (R Z5359 u22 22) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2135,Z6519,Z2135,Z2135⟩,⟨(R u124 (R Z3118 u108 108) 124),Z7622,(R u124 (R Z3118 u108 108) 124),(R u124 (R Z3118 u108 108) 124)⟩⟩,⟨⟨(R u79 Z340 79),Z4720,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1370,Z5628,Z1370,Z1370⟩,⟨Z2388,(R (R Z6647 u104 104) u118 118),Z2388,Z2388⟩,⟨(R u127 Z3292 127),(R Z7734 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z590,(R (R (R Z5003 u38 38) u76 76) u96 96),Z590,Z590⟩,⟨(R (R Z1550 u86 86) u96 96),Z5982,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2575 113),Z6825,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3581⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5200 u22 22) u84 84) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z6286 u118 118),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u127 Z2850 127),Z7335,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3761⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4259 u22 22) u86 86),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R (R Z5381 u22 22) u36 36) u86 86),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2229,(R Z6544 u104 104),Z2229,Z2229⟩,⟨(R u127 Z3164 127),Z7649,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z390,(R (R Z4791 u22 22) u86 86),Z390,Z390⟩,⟨Z1402,(R Z5749 u96 96),Z1402,Z1402⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6675 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3357,(R Z7778 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z669,(R Z5046 u76 76),Z669,Z669⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6027,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2636 113),(R Z6863 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3637⟩,⟨⟨(R (R u18 (R Z886 u17 17) 18) u22 22),(R (R Z5236 u84 84) u96 96),(R (R u18 (R Z886 u17 17) 18) u22 22),(R (R u18 (R Z886 u17 17) 18) u22 22)⟩,⟨Z1919,Z6336,Z1919,Z1919⟩,⟨(R u49 Z2921 49),(R Z7380 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3830,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z922,(R (R Z5269 u36 36) u84 84),Z922,Z922⟩,⟨Z1957,Z6404,Z1957,Z1957⟩,⟨(R u113 Z2946 113),Z7396,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R (R Z4272 u22 22) u86 86) u96 96),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1247,(R (R (R Z5387 u22 22) u38 38) u86 86),Z1247,Z1247⟩,⟨(R Z2240 u108 108),(R Z6552 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3182,Z7657,Z3182,Z3182⟩⟩,⟨⟨Z406,(R Z4816 u36 36),Z406,Z406⟩,⟨(R Z1418 u60 60),(R (R Z5758 u36 36) u38 38),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2478,(R (R Z6683 u108 108) u118 118),Z2478,Z2478⟩,⟨Z3378,(R Z7822 u104 104),Z3378,Z3378⟩⟩,⟨⟨Z695,(R (R Z5064 u38 38) u84 84),Z695,Z695⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6054,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2670 u36 36),(R Z6868 u104 104),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3881,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u18 Z973 18),(R (R Z5313 u22 22) u86 86),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R Z2024 u104 104),Z6447,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u124 (R u106 Z2994 106) 124),(R Z7471 u104 104),(R u124 (R u106 Z2994 106) 124),(R u124 (R u106 Z2994 106) 124)⟩⟩,⟨⟨Z247,(R Z4388 u38 38),Z247,Z247⟩,⟨Z1287,(R Z5510 u96 96),Z1287,Z1287⟩,⟨Z2342,(R Z6584 u108 108),Z2342,Z2342⟩,⟨(R Z3228 u118 118),(R Z7681 u108 108),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u106 (R u74 Z492 74) 106),(R (R (R (R Z4921 u22 22) u76 76) u84 84) u86 86),(R u106 (R u74 Z492 74) 106),(R u106 (R u74 Z492 74) 106)⟩,⟨Z1491,(R Z5790 u38 38),Z1491,Z1491⟩,⟨(R u113 Z2526 113),Z6715,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3465⟩,⟨⟨Z721,(R Z5104 u96 96),Z721,Z721⟩,⟨Z1765,Z6099,Z1765,Z1765⟩,⟨(R u49 Z2717 49),(R Z6975 u104 104),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4098 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1063,(R (R Z5340 u22 22) u86 86),Z1063,Z1063⟩,⟨Z2096,Z6492,Z2096,Z2096⟩,⟨(R u127 Z3057 127),(R Z7598 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z297 u86 86),Z4636,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u74 Z1326 74),(R Z5551 u38 38),(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨Z2377,Z6620,Z2377,Z2377⟩,⟨(R u127 Z3260 127),(R Z7717 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4951 u22 22) u76 76) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1516,Z5853,Z1516,Z1516⟩,⟨(R u49 Z2543 49),Z6776,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3524⟩,⟨⟨(R u79 Z749 79),Z5168,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1815,(R Z6266 u104 104),Z1815,Z1815⟩,⟨(R u63 Z2814 63),(R Z7021 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3737⟩⟩,⟨⟨⟨Z141,Z4188,Z141,Z141⟩,⟨(R u88 Z1161 88),(R (R (R Z5365 u22 22) u86 86) u96 96),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 (R u74 Z2171 74) 106),(R Z6528 u118 118),(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R u124 (R Z3123 u108 108) 124),(R Z7632 u118 118),(R u124 (R Z3123 u108 108) 124),(R u124 (R Z3123 u108 108) 124)⟩⟩,⟨⟨Z349,(R (R Z4741 u36 36) u76 76),Z349,Z349⟩,⟨Z1388,Z5706,Z1388,Z1388⟩,⟨(R u106 Z2393 106),(R Z6655 u108 108),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3317,(R (R Z7749 u104 104) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z5016 u36 36) u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5991,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2606 49),Z6830,(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3613⟩,⟨⟨(R u15 Z767 15),(R (R (R Z5207 u22 22) u84 84) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1896 u38 38),Z6292,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2871,Z7343,Z2871,Z2871⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3843,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z938 u17 17),(R (R Z5276 u36 36) u84 84),(R Z938 u17 17),(R Z938 u17 17)⟩,⟨(R Z1972 u104 104),Z6412,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2955 113),Z7423,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R Z4280 u22 22) u38 38) u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1259 u17 17),(R (R Z5394 u22 22) u86 86),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R (R (R Z2266 u36 36) u42 42) u60 60),Z6560,(R (R (R Z2266 u36 36) u42 42) u60 60),(R (R (R Z2266 u36 36) u42 42) u60 60)⟩,⟨Z3196,Z7664,Z3196,Z3196⟩⟩,⟨⟨(R u1 Z426 1),(R Z4863 u36 36),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1452,(R Z5765 u36 36),Z1452,Z1452⟩,⟨(R Z2503 u108 108),Z6691,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3395,(R (R Z7826 u104 104) u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u74 Z703 74),(R (R Z5073 u22 22) u86 86),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z6064,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u124 Z2678 124),Z6882,(R u124 Z2678 124),(R u124 Z2678 124)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3986 u22 22) u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z980,(R (R (R Z5317 u22 22) u36 36) u86 86),Z980,Z980⟩,⟨Z2029,Z6460,Z2029,Z2029⟩,⟨(R u124 Z3004 124),Z7569,(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4550 u96 96),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u18 Z1293 18),(R (R Z5533 u38 38) u96 96),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2347,Z6592,Z2347,Z2347⟩,⟨(R u127 Z3248 127),(R Z7692 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u106 (R u74 Z504 74) 106),(R (R (R Z4937 u22 22) u76 76) u86 86),(R u106 (R u74 Z504 74) 106),(R u106 (R u74 Z504 74) 106)⟩,⟨Z1496,(R Z5802 u38 38),Z1496,Z1496⟩,⟨(R u113 Z2530 113),(R Z6724 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3491⟩,⟨⟨(R u15 Z730 15),Z5135,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1788 u36 36),Z6242,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2743 113),(R Z6985 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3699⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4112 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1071 u86 86),(R (R Z5346 u22 22) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2108 u42 42),Z6500,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u124 Z3099 124),(R Z7612 u104 104),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u15 Z308 15),Z4684,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1336 u82 82),(R Z5558 u38 38),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R u106 Z2381 106),(R Z6631 u104 104),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3266 63),(R Z7724 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z582,(R Z4971 u76 76),Z582,Z582⟩,⟨Z1532,Z5902,Z1532,Z1532⟩,⟨(R u49 Z2547 49),Z6807,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3542⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5193 u22 22) u84 84) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1854,(R Z6274 u108 108),Z1854,Z1854⟩,⟨(R u127 Z2834 127),(R Z7300 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3745⟩⟩,⟨⟨⟨Z162,(R (R Z4210 u84 84) u96 96),Z162,Z162⟩,⟨Z1181,(R (R (R Z5372 u22 22) u86 86) u96 96),Z1181,Z1181⟩,⟨(R u106 (R u74 Z2181 74) 106),Z6535,(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,⟨(R u63 Z3140 63),(R Z7636 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z368,(R Z4770 u84 84),Z368,Z368⟩,⟨Z1393,(R (R Z5713 u36 36) u96 96),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6663,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3322,(R Z7753 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5021 u38 38) u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6008,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2622 113),Z6835,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3617⟩,⟨⟨(R u79 Z793 79),(R (R Z5226 u38 38) u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1905,Z6311,Z1905,Z1905⟩,⟨(R Z2884 u24 24),(R Z7351 u118 118),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3849,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z960,(R (R Z5282 u38 38) u84 84),Z960,Z960⟩,⟨(R (R Z1976 u104 104) u118 118),Z6428,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z2965,Z7431,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4294 u22 22) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1265,(R (R Z5405 u22 22) u86 86),Z1265,Z1265⟩,⟨Z2316,Z6566,Z2316,Z2316⟩,⟨Z3203,(R Z7670 u104 104),Z3203,Z3203⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R Z4870 u38 38),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1470,(R Z5776 u36 36),Z1470,Z1470⟩,⟨(R u49 Z2510 49),Z6699,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3432,(R (R Z7830 u104 104) u118 118),Z3432,Z3432⟩⟩,⟨⟨(R u74 Z708 74),(R (R (R Z5078 u22 22) u36 36) u86 86),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u106 Z1749 106),Z6079,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2685,Z6934,Z2685,Z2685⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4056 u76 76) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z995 u24 24),(R (R (R Z5329 u22 22) u86 86) u96 96),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2050,Z6472,Z2050,Z2050⟩,⟨(R u106 Z3010 106),Z7577,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z277,(R Z4570 u36 36),Z277,Z277⟩,⟨(R u18 Z1303 18),(R Z5538 u96 96),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2358,Z6600,Z2358,Z2358⟩,⟨(R u127 Z3252 127),(R Z7700 u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R (R Z4941 u22 22) u76 76) u86 86) u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1501,(R Z5807 u38 38),Z1501,Z1501⟩,⟨(R u113 Z2534 113),Z6728,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3498⟩,⟨⟨(R u15 Z741 15),(R Z5149 u36 36),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1798,Z6250,Z1798,Z1798⟩,⟨Z2764,Z6991,Z2764,Z2764⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4128 u22 22) u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1129,(R (R (R Z5353 u22 22) u36 36) u86 86),Z1129,Z1129⟩,⟨(R u106 Z2113 106),(R Z6514 u108 108),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u124 Z3110 124),(R (R Z7616 u104 104) u118 118),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u79 Z331 79),Z4698,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1364,(R (R Z5598 u36 36) u96 96),Z1364,Z1364⟩,⟨(R u106 Z2385 106),(R Z6639 u104 104),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u63 Z3273 63),(R Z7730 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z587 u10 10),(R (R Z4980 u76 76) u96 96),(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R (R Z1547 u86 86) u96 96),Z5968,(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6819,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3564⟩,⟨⟨(R u15 Z759 15),(R (R (R (R Z5197 u22 22) u84 84) u86 86) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1867 u104 104),Z6282,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u127 Z2846 127),Z7332,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3758⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4238 u84 84),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R (R Z5377 u22 22) u36 36) u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2191,Z6540,Z2191,Z2191⟩,⟨(R u127 Z3154 127),Z7642,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z379 u24 24),(R (R (R Z4788 u22 22) u86 86) u96 96),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1397,(R (R Z5721 u38 38) u96 96),Z1397,Z1397⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6671,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3328,(R Z7768 u118 118),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z658 79),(R Z5030 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1630 u24 24),Z6020,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2633 113),(R Z6841 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3632⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5231 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1913,Z6328,Z1913,Z1913⟩,⟨Z2912,(R Z7377 u104 104),Z2912,Z2912⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z966 u84 84),(R Z5303 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2002,Z6440,Z2002,Z2002⟩,⟨(R (R Z2989 u42 42) u60 60),Z7443,(R (R Z2989 u42 42) u60 60),(R (R Z2989 u42 42) u60 60)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4302 u22 22) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1282,(R (R Z5411 u22 22) u86 86),Z1282,Z1282⟩,⟨Z2330,(R Z6576 u104 104),Z2330,Z2330⟩,⟨(R Z3224 u118 118),Z7675,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4910 u76 76) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1480,(R Z5782 u36 36),Z1480,Z1480⟩,⟨(R u49 Z2516 49),Z6707,(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3452⟩,⟨⟨(R u74 Z714 74),(R (R Z5083 u22 22) u86 86),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u106 Z1755 106),(R Z6084 u108 108),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2700,Z6971,Z2700,Z2700⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4084 u36 36) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1045 u17 17) u22 22),(R (R Z5334 u22 22) u86 86),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R Z2055 u36 36),Z6482,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z7586 u118 118),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨Z288,(R Z4608 u38 38),Z288,Z288⟩,⟨(R u74 Z1317 74),(R Z5545 u36 36),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R Z2372 u38 38),(R Z6611 u108 108),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3256 127),(R (R Z7713 u104 104) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4946 u22 22) u76 76) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1507,(R Z5815 u38 38),Z1507,Z1507⟩,⟨(R u113 Z2538 113),Z6768,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3510⟩,⟨⟨(R u79 Z745 79),(R Z5156 u36 36),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1809,Z6258,Z1809,Z1809⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z7017 u104 104) u108 108),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4172,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1154 u24 24),(R (R Z5360 u22 22) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2167 106),Z6520,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u124 Z3119 124),(R Z7623 u108 108),(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨(R u79 Z341 79),Z4726,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1371,(R Z5659 u96 96),Z1371,Z1371⟩,⟨Z2389,(R (R Z6648 u104 104) u118 118),Z2389,Z2389⟩,⟨(R u127 Z3293 127),(R Z7736 u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z591 u10 10),(R (R Z5008 u76 76) u96 96),(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R (R Z1552 u86 86) u96 96),Z5984,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6826,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3585⟩,⟨⟨(R u15 Z763 15),(R (R (R Z5202 u22 22) u84 84) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1871,(R Z6287 u118 118),Z1871,Z1871⟩,⟨(R u127 Z2852 127),(R Z7336 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3762⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4260 u22 22) u86 86),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1235,(R (R (R Z5382 u22 22) u38 38) u86 86),Z1235,Z1235⟩,⟨Z2230,Z6546,Z2230,Z2230⟩,⟨(R u127 Z3165 127),(R Z7650 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4794 u22 22) u86 86),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1405,(R (R Z5753 u36 36) u38 38),Z1405,Z1405⟩,⟨Z2454,(R Z6676 u108 108),Z2454,Z2454⟩,⟨Z3359,(R Z7811 u108 108),Z3359,Z3359⟩⟩,⟨⟨Z671,(R Z5047 u76 76),Z671,Z671⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6028,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2645,(R (R Z6864 u104 104) u108 108),Z2645,Z2645⟩,Z3639⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R Z5237 u36 36) u84 84),(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨Z1920,Z6340,Z1920,Z1920⟩,⟨(R u49 Z2930 49),(R (R Z7381 u104 104) u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3817⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28394 ok28394)
