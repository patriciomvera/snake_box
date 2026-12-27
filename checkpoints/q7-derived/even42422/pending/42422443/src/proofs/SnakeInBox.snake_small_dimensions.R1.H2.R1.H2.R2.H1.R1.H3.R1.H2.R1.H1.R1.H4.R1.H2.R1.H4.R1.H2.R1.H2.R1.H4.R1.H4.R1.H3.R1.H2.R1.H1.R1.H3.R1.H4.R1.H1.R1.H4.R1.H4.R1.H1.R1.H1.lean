import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s35353 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440987) (lf 101159096746032) (lf 57349)) (node (lf 6509830173) (lf 8264898028930557345808) (lf 6509830173) (lf 6509830173)) (node (lf 7181393995) (lf 8264979114614571089974) (lf 7181393995) (lf 7181393995)) (node (lf 16040911055) (lf 14764728380) (lf 16040911055) (lf 16040911055))) (node (node (lf 40134926082057) (lf 107212047581200) (lf 1044956072983199812) (lf 40134926082057)) (node (lf 57728186064937) (lf 954855485616750616) (lf 57728186064937) (lf 57728186064937)) (node (lf 134705007206611) (lf 8855401042256591503444) (lf 134705007206611) (lf 134705007206611)) (node (lf 13872528070710259515496) (lf 74770012209160) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 9731956877) (lf 878297596123529256) (lf 9731956877) (lf 9731956877)) (node (lf 12550824083) (lf 7895990175650529263644) (lf 12550824083) (lf 12550824083)) (node (lf 778327) (lf 891817738975625228) (lf 778327) (lf 778327)) (node (lf 1056889) (lf 7305739392490930634764) (lf 1056889) (lf 1056889))) (node (node (lf 3959644171) (lf 954876383787122766) (lf 3959644171) (lf 3959644171)) (node (lf 4094124061) (lf 92367030386728) (lf 4094124061) (lf 4094124061)) (node (lf 15638257831) (lf 1044940128051331110) (lf 15638257831) (lf 15638257831)) (node (lf 3309867) (lf 882796790993436708) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597575) (lf 3178857) (lf 120959567183920) (lf 1597575)) (node (lf 1400995) (lf 819734305072136208) (lf 1400995) (lf 1400995)) (node (lf 12322848423038629232654) (lf 9298167919530025418806) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 2105585) (lf 1098986069003329604) (lf 2105585) (lf 2105585))) (node (node (lf 2885902347) (lf 1080971122617221136) (lf 2885902347) (lf 2885902347)) (node (lf 10994736881380318601250) (lf 100060390408216) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 14430134471) (lf 1135039055815180400) (lf 14430134471) (lf 14430134471)) (node (lf 16980598971) (lf 882780298319101960) (lf 16980598971) (lf 16980598971))) (node (node (lf 12013707411) (lf 927837191689322542) (lf 12013707411) (lf 12013707411)) (node (lf 30239992635415) (lf 837755300651417628) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843361) (lf 860280997248581652) (lf 1843361) (lf 1843361)) (node (lf 3482023) (lf 1098999264753647628) (lf 3482023) (lf 3482023))) (node (node (lf 18143888187405) (lf 1080981571400237142) (lf 18143888187405) (lf 18143888187405)) (node (lf 1597507) (lf 8855446054063609479208) (lf 1597507) (lf 1597507)) (node (lf 66527500509225) (lf 1098971775352168490) (lf 66527500509225) (lf 66527500509225)) (node (lf 3506491) (lf 882806686598234148) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630683653) (lf 3342709) (lf 8560172056890246201400) (lf 4630683653)) (node (lf 96218610196615) (lf 927820696129224720) (lf 96218610196615) (lf 96218610196615)) (node (lf 131956429406352) (lf 8855446063959214129210) (lf 131956429406352) (lf 131956429406352)) (node (lf 9224480056519836713138) (lf 1044946171204460618) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9887580933094851559428) (lf 117658683621400) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 25841409253391) (lf 1008919572671741976) (lf 25841409253391) (lf 25841409253391)) (node (lf 12765696389844703002650) (lf 74773166424072) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 16980599005) (lf 1044909887320457224) (lf 16980599005) (lf 16980599005))) (node (node (lf 10537312403) (lf 927848737836482614) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651925142) (lf 1080949680529866780) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892547) (lf 105014769303588) (lf 1892547) (lf 1892547)) (node (lf 3375385) (lf 120956211560468) (lf 3375385) (lf 3375385))) (node (node (lf 720662262378037388) (lf 138551552344184) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125357547602052) (lf 9297996778346138517550) (lf 125357547602052) (lf 125357547602052)) (node (lf 8255266859) (lf 127550328922160) (lf 8255266859) (lf 8255266859)) (node (lf 3162439) (lf 120960372588580) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10134560903) (lf 3539325) (lf 120959835652156) (lf 10134560903)) (node (lf 31338833174565) (lf 756690501989793816) (lf 31338833174565) (lf 31338833174565)) (node (lf 120410953375891) (lf 1135030259721961544) (lf 120410953375891) (lf 120410953375891)) (node (lf 16443547861) (lf 630578717038575624) (lf 16443547861) (lf 16443547861))) (node (node (lf 11745222795) (lf 878304192388087836) (lf 11745222795) (lf 11745222795)) (node (lf 7583703087) (lf 1135039055815114776) (lf 7583703087) (lf 7583703087)) (node (lf 139103322218715) (lf 1098983321566609416) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105535) (lf 666609713080860684) (lf 2105535) (lf 2105535))) (node (node (lf 12282159239) (lf 1080971125435793466) (lf 12282159239) (lf 12282159239)) (node (lf 33539064487979) (lf 8855256902879259574312) (lf 33539064487979) (lf 33539064487979)) (node (lf 1908965) (lf 14764728356) (lf 1908965) (lf 1908965)) (node (lf 3522847) (lf 990899680093700116) (lf 3522847) (lf 3522847))) (node (node (lf 1319067) (lf 6420169578360718196752) (lf 1319067) (lf 1319067)) (node (lf 127007486173319) (lf 9298113871936450363438) (lf 127007486173319) (lf 127007486173319)) (node (lf 2072817) (lf 909832140437930040) (lf 2072817) (lf 2072817)) (node (lf 3490127) (lf 882796790993616934) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 90119) (lf 3375457) (lf 945857082320945200) (lf 90119)) (node (lf 270353) (lf 6715398548333900709904) (lf 270353) (lf 270353)) (node (lf 120410416439435) (lf 1008906378532159542) (lf 120410416439435) (lf 120410416439435)) (node (lf 1974385) (lf 134148203995196) (lf 1974385) (lf 1974385))) (node (node (lf 92918464454791) (lf 878297594512916496) (lf 990907380030652486) (lf 92918464454791)) (node (lf 101716168335497) (lf 1134999473395925016) (lf 101716168335497) (lf 101716168335497)) (node (lf 16443482325) (lf 8855446078252865290324) (lf 16443482325) (lf 16443482325)) (node (lf 13872528070710259417144) (lf 891787497707962376) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10805715085) (lf 1008898686447255592) (lf 10805715085) (lf 10805715085)) (node (lf 12416606357) (lf 9297942725255005323292) (lf 12416606357) (lf 12416606357)) (node (lf 1827031) (lf 945860934504169484) (lf 1827031) (lf 1827031)) (node (lf 17249050865) (lf 120955674787852) (lf 17249050865) (lf 17249050865))) (node (node (lf 10537361547) (lf 1080977173353726030) (lf 10537361547) (lf 10537361547)) (node (lf 1423205656064114716) (lf 8855364989270316662824) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 16577781927) (lf 93464864096298) (lf 16577781927) (lf 16577781927)) (node (lf 3309873) (lf 882798990016725028) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335443) (lf 3285391) (lf 1098993765584617520) (lf 1335443)) (node (lf 10773348921001831055364) (lf 837748703581650960) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 16040714443) (lf 954865381221662778) (lf 16040714443) (lf 16040714443)) (node (lf 7986896979) (lf 945864779774967878) (lf 7986896979) (lf 7986896979))) (node (node (lf 11476770955) (lf 1135014318145765392) (lf 11476770955) (lf 11476770955)) (node (lf 11745452171) (lf 1135007169977434136) (lf 11745452171) (lf 11745452171)) (node (lf 14430036119) (lf 105015709261880) (lf 14430036119) (lf 14430036119)) (node (lf 16846250171) (lf 7231925392399170682888) (lf 16846250171) (lf 16846250171))) (node (node (lf 12013756563) (lf 981880387217866798) (lf 12013756563) (lf 12013756563)) (node (lf 11437512781245968695334) (lf 85769960620060) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 942181) (lf 105013293056020) (lf 942181) (lf 942181)) (node (lf 3244301) (lf 120956211462164) (lf 3244301) (lf 3244301))) (node (node (lf 10477894764999764770828) (lf 1080983770423492698) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 680003) (lf 9298239969427482083368) (lf 680003) (lf 680003)) (node (lf 108807751488355205487591464) (lf 12818284592) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3375425) (lf 14764441636) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221568645) (lf 3424633) (lf 990907379091128376) (lf 13221568645)) (node (lf 127004935774343) (lf 8043744265628499492880) (lf 127004935774343) (lf 127004935774343)) (node (lf 63228026200147) (lf 9298239979323086733370) (lf 63228026200147) (lf 63228026200147)) (node (lf 68727597867109) (lf 120960372695122) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10537279629) (lf 131952334995480) (lf 10537279629) (lf 10537279629)) (node (lf 11142328842871013457934) (lf 1080980466318344216) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 121510733439131) (lf 105012487749640) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153060609606975708) (lf 7748515291257270468616) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 117108525670533) (lf 1008913531129298998) (lf 117108525670533) (lf 117108525670533)) (node (lf 3825655849) (lf 6862972514117985091624) (lf 3825655849) (lf 3825655849)) (node (lf 1925283) (lf 97862910623780) (lf 1925283) (lf 1925283)) (node (lf 3490073) (lf 7305739396888977145876) (lf 3490073) (lf 3490073))) (node (node (lf 990878240020267148) (lf 819734300642705424) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 47834058006599) (lf 981880382318772270) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925323) (lf 105015306321970) (lf 1925323) (lf 1925323)) (node (lf 3293511) (lf 765703199339659302) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355835527) (lf 3441023) (lf 127558113624124) (lf 13355835527)) (node (lf 26940786663433) (lf 85766739034136) (lf 26940786663433) (lf 26940786663433)) (node (lf 8929206032956583854226) (lf 8043735292514105196622) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121147447) (lf 7305541231908302716936) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892968591) (lf 954870333855924252) (lf 13892968591) (lf 13892968591)) (node (lf 62125695639569) (lf 6862945485923151052828) (lf 62125695639569) (lf 62125695639569)) (node (lf 139103053766813) (lf 105012755988492) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023663) (lf 990873291277369356) (lf 2023663) (lf 2023663))) (node (node (lf 13745439023113) (lf 1135014320964337722) (lf 13745439023113) (lf 13745439023113)) (node (lf 11584825526706189451290) (lf 7600896320263237877800) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1876165) (lf 134148203995172) (lf 1876165) (lf 1876165)) (node (lf 3260709) (lf 990900779605344276) (lf 3260709) (lf 3260709))) (node (node (lf 1269911) (lf 7600761199080276983824) (lf 1269911) (lf 1269911)) (node (lf 1035941177349128326) (lf 9298122879135705120814) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584211051) (lf 120958627864632) (lf 7584211051) (lf 7584211051)) (node (lf 3227987) (lf 8560199068592405823526) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1106053) (lf 3490145) (lf 107756703416368) (lf 1106053)) (node (lf 15100813469) (lf 7895990169053459496976) (lf 15100813469) (lf 15100813469)) (node (lf 1053962173196812426) (lf 7896134305132256542774) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1657386792662138928) (lf 909834883244310596) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 756683911430455428) (lf 107212047974416) (lf 990907380299087946) (lf 756683911430455428)) (node (lf 101166412513416) (lf 927837185984806936) (lf 101166412513416) (lf 101166412513416)) (node (lf 16443416725) (lf 1135023662652391508) (lf 16443416725) (lf 16443416725)) (node (lf 8389615723) (lf 6789149491433807593480) (lf 8389615723) (lf 8389615723))) (node (node (lf 1812111379) (lf 92369916461096) (lf 1812111379) (lf 1812111379)) (node (lf 12349489300) (lf 8264961085922410414108) (lf 12349489300) (lf 12349489300)) (node (lf 1585337444088922144) (lf 1044940126306500620) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3162371) (lf 7748515293456293724172) (lf 3162371) (lf 3162371))) (node (node (lf 14698111123) (lf 963886881576763476) (lf 14698111123) (lf 14698111123)) (node (lf 4094107697) (lf 8265096200508301541416) (lf 4094107697) (lf 4094107697)) (node (lf 66528037642343) (lf 882798991828877354) (lf 66528037642343) (lf 66528037642343)) (node (lf 3277107) (lf 4026925092) (lf 3277107) (lf 3277107)))) (node (node (node (lf 872488965) (lf 3457393) (lf 9002893911361545863218) (lf 872488965)) (node (lf 30239724216359) (lf 963849490866438160) (lf 30239724216359) (lf 30239724216359)) (node (lf 8781650092016033906830) (lf 7896134307331279798330) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846332147) (lf 1044943972181205062) (lf 16846332147) (lf 16846332147))) (node (node (lf 11476885643) (lf 95668450738200) (lf 11476885643) (lf 11476885643)) (node (lf 102816082649227) (lf 1080966172666970136) (lf 102816082649227) (lf 102816082649227)) (node (lf 15034138836) (lf 860264503768612872) (lf 15034138836) (lf 15034138836)) (node (lf 68727732084797) (lf 7305739390291907379208) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1220629) (lf 1080971124630487086) (lf 1220629) (lf 1220629)) (node (lf 101717107957911) (lf 8265096193911231774748) (lf 101717107957911) (lf 101717107957911)) (node (lf 106994141370981130044981282) (lf 909832138022010900) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457297) (lf 747678906030800916) (lf 3457297) (lf 3457297))) (node (node (lf 10478020867438799912972) (lf 1080987066810892384) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1728707) (lf 7822239238048180518958) (lf 1728707) (lf 1728707)) (node (lf 131957033582820) (lf 108864469516336) (lf 131957033582820) (lf 131957033582820)) (node (lf 3506497) (lf 945863679390810148) (lf 3506497) (lf 3506497)))) (node (node (node (lf 882786900221427845) (lf 3187075) (lf 909834881834975292) (lf 882786900221427845)) (node (lf 127005875298439) (lf 8265123208911926280208) (lf 127005875298439) (lf 127005875298439)) (node (lf 102158438020456222141603906) (lf 116556286296136) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13724936101522781798484) (lf 1098993765584724050) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3154255887) (lf 138549404860440) (lf 3154255887) (lf 3154255887)) (node (lf 131403384938639) (lf 1135024762163740696) (lf 131403384938639) (lf 131403384938639)) (node (lf 120410684874907) (lf 909832137216704520) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056863) (lf 990900778800037896) (lf 1056863) (lf 1056863))) (node (node (lf 1237015) (lf 1135007172595253302) (lf 1237015) (lf 1237015)) (node (lf 66524279136281) (lf 7895990182247599030312) (lf 66524279136281) (lf 66524279136281)) (node (lf 8929278100447367282850) (lf 107764957872164) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440925) (lf 882786895388966932) (lf 3440925) (lf 3440925))) (node (node (lf 270351) (lf 954842291477086224) (lf 270351) (lf 270351)) (node (lf 47833655336967) (lf 1135002771931070510) (lf 47833655336967) (lf 47833655336967)) (node (lf 16846250187) (lf 945860937054306354) (lf 16846250187) (lf 16846250187)) (node (lf 3195211) (lf 882796790993518630) (lf 3195211) (lf 3195211)))) (node (node (node (lf 7305658333200028598407) (lf 107212852977692) (lf 990900782826569796) (lf 7305658333200028598407)) (node (lf 57727112241161) (lf 1080949679992307736) (lf 57727112241161) (lf 57727112241161)) (node (lf 46734814781461) (lf 9298122896727891165262) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880247) (lf 6789068426640514777096) (lf 16577880247) (lf 16577880247))) (node (node (lf 26939175854089) (lf 1008895937198424092) (lf 26939175854089) (lf 26939175854089)) (node (lf 32439284424723) (lf 7895963154052764991516) (lf 32439284424723) (lf 32439284424723)) (node (lf 139103053717661) (lf 765688908842614796) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445859000902036996286) (lf 882782497342259212) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10330428900450345598996) (lf 119859854393416) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 138001260109995) (lf 837761897721184296) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047274567) (lf 860288695038050342) (lf 7047274567) (lf 7047274567)) (node (lf 3211559) (lf 9002920916466635718676) (lf 3211559) (lf 3211559))) (node (node (lf 1237135) (lf 702640714760290320) (lf 1237135) (lf 1237135)) (node (lf 40136939708425) (lf 8855446057362144362542) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449960495) (lf 107764957872188) (lf 7449960495) (lf 7449960495)) (node (lf 3359063) (lf 990893084500230186) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597573) (lf 3195235) (lf 945863679390810160) (lf 1597573)) (node (lf 319523) (lf 783705508053106704) (lf 319523) (lf 319523)) (node (lf 22280749068) (lf 8043744286519220420662) (lf 22280749068) (lf 22280749068)) (node (lf 16175194345) (lf 120959433171012) (lf 16175194345) (lf 16175194345))) (node (node (lf 1138699) (lf 963877532305375248) (lf 1098999269451268178) (lf 1138699)) (node (lf 1044936279962468488) (lf 1008901980485435416) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 9003002017000365523092) (lf 1008926171352268890) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8255135803) (lf 990885385637019656) (lf 8255135803) (lf 8255135803))) (node (node (lf 5570256915) (lf 837765199141748782) (lf 5570256915) (lf 5570256915)) (node (lf 16376021140) (lf 837755297430192156) (lf 16376021140) (lf 16376021140)) (node (lf 17248821469) (lf 105013292859412) (lf 17248821469) (lf 17248821469)) (node (lf 3260675) (lf 8560181039900245147660) (lf 3260675) (lf 3260675))) (node (node (lf 8043618171440365453450) (lf 116561319755860) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1441222253529727024) (lf 8855401018067335692328) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 66527500738633) (lf 945849386612178986) (lf 66527500738633) (lf 66527500738633)) (node (lf 3506487) (lf 127550328537124) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1409392645) (lf 3178869) (lf 1044936275599523896) (lf 1409392645)) (node (lf 88859811120685952419553314) (lf 79172890853392) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 16175079569) (lf 8855392020763685584954) (lf 16175079569) (lf 16175079569)) (node (lf 16577880243) (lf 945866978798223434) (lf 16577880243) (lf 16577880243))) (node (node (lf 1155085) (lf 107214866432024) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 123151745351704) (lf 1433647) (lf 1433647)) (node (lf 1835222) (lf 105012487553032) (lf 1835222) (lf 1835222)) (node (lf 1711438235534573628) (lf 882780298319200264) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 10182981046451145187346) (lf 1135014320159031342) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 100617327796375) (lf 8855419025868775440412) (lf 100617327796375) (lf 100617327796375)) (node (lf 1876163) (lf 1044940126843371540) (lf 1876163) (lf 1876163)) (node (lf 3195157) (lf 828743699055116308) (lf 3195157) (lf 3195157))) (node (node (lf 88521223348365) (lf 131952335061104) (lf 88521223348365) (lf 88521223348365)) (node (lf 4899512325) (lf 837765193034842158) (lf 4899512325) (lf 4899512325)) (node (lf 131957033566376) (lf 115455096930352) (lf 131957033566376) (lf 131957033566376)) (node (lf 3195205) (lf 120959567183908) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4764803079) (lf 3416479) (lf 1098986069003108412) (lf 4764803079)) (node (lf 8486322021408760414342) (lf 8855446040869469945872) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 102158438020456222074355730) (lf 1008926169741606984) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16443662549) (lf 134155183489119) (lf 16443662549) (lf 16443662549))) (node (node (lf 9731956875) (lf 878297595318222876) (lf 9731956875) (lf 9731956875)) (node (lf 1071961176664227982) (lf 1080987063388209176) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9224371956933029675162) (lf 120959097962504) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14093889000144529899614) (lf 990907375869902856) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 5838659603) (lf 954870335869190202) (lf 5838659603) (lf 5838659603)) (node (lf 66524279021593) (lf 9297942731852075089960) (lf 66524279021593) (lf 66524279021593)) (node (lf 7047258149) (lf 111057050353700) (lf 7047258149) (lf 7047258149)) (node (lf 3359007) (lf 120956211658772) (lf 3359007) (lf 3359007))) (node (node (lf 188431) (lf 1080943082922508304) (lf 188431) (lf 188431)) (node (lf 98531217821732469624815622) (lf 7896161322331974303790) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1974507) (lf 882810542673657912) (lf 1974507) (lf 1974507)) (node (lf 3359055) (lf 1098969576328527910) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13745036271621) (lf 123158389325859) (lf 8560199085085080240196) (lf 13745036271621)) (node (lf 31338833158153) (lf 819747494782369816) (lf 31338833158153) (lf 31338833158153)) (node (lf 14295916741) (lf 9298140911126400680014) (lf 14295916741) (lf 14295916741)) (node (lf 1112522164304265398) (lf 990873291008933896) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10035244966473436872716) (lf 107212853674012) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 11289920815357025861650) (lf 9297915703657241051164) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1135028616763703452) (lf 828739303625916428) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8658067553) (lf 828739301008605196) (lf 8658067553) (lf 8658067553))) (node (node (lf 1269787) (lf 131948912115779) (lf 1269787) (lf 1269787)) (node (lf 1126004372998078634) (lf 963862685005971496) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6912794663) (lf 891817740720455718) (lf 6912794663) (lf 6912794663)) (node (lf 3162411) (lf 9003056024455457079316) (lf 3162411) (lf 3162411))) (node (node (lf 1318945) (lf 6862945479326081286160) (lf 1318945) (lf 1318945)) (node (lf 1663051) (lf 9298239972726016966702) (lf 1663051) (lf 1663051)) (node (lf 16175194319) (lf 111063492804668) (lf 16175194319) (lf 16175194319)) (node (lf 3490135) (lf 9002893906963499352106) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 155653) (lf 3490139) (lf 882806686598234160) (lf 155653)) (node (lf 2214797329) (lf 8855193839290336739344) (lf 2214797329) (lf 2214797329)) (node (lf 6107521035) (lf 837769594302578742) (lf 6107521035) (lf 6107521035)) (node (lf 16040911023) (lf 127556167467068) (lf 16040911023) (lf 16040911023))) (node (node (lf 79790579942186610048679940) (lf 878287698908119056) (lf 1098999268511744068) (lf 79790579942186610048679940)) (node (lf 57727649128457) (lf 1008898681950502936) (lf 57727649128457) (lf 57727649128457)) (node (lf 121510330785941) (lf 8265123246295321624660) (lf 121510330785941) (lf 121510330785941)) (node (lf 113643749955258445950943288) (lf 828737101985251336) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 9731956873) (lf 819747502097350696) (lf 9731956873) (lf 9731956873)) (node (lf 16308986035) (lf 8264925057125391384604) (lf 16308986035) (lf 16308986035)) (node (lf 778319) (lf 891789698409218060) (lf 778319) (lf 778319)) (node (lf 8657969249) (lf 990893082486964236) (lf 8657969249) (lf 8657969249))) (node (node (lf 6107127819) (lf 963883583041880142) (lf 6107127819) (lf 6107127819)) (node (lf 8389107771) (lf 1134999473396187176) (lf 8389107771) (lf 8389107771)) (node (lf 16040911047) (lf 1044926379995160614) (lf 16040911047) (lf 16040911047)) (node (lf 3359023) (lf 909818389160312868) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1204363) (lf 3211625) (lf 1044943972181000240) (lf 1204363)) (node (lf 1466531) (lf 837748700360425488) (lf 1466531) (lf 1466531)) (node (lf 12322920488879339945998) (lf 1080963974181027894) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1990771) (lf 909835989198389318) (lf 1990771) (lf 1990771))) (node (node (lf 5033517067) (lf 89619862323216) (lf 5033517067) (lf 5033517067)) (node (lf 10994736874783047434250) (lf 954863182198259736) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16577650899) (lf 105012756471820) (lf 16577650899) (lf 16577650899)) (node (lf 16846315739) (lf 891787497708060680) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161191059) (lf 954858789453594670) (lf 14161191059) (lf 14161191059)) (node (lf 65424633258023) (lf 954848888547246108) (lf 65424633258023) (lf 65424633258023)) (node (lf 17248821409) (lf 105013292957716) (lf 17248821409) (lf 17248821409)) (node (lf 3211529) (lf 828743699055018004) (lf 3211529) (lf 3211529))) (node (node (lf 33537319477269) (lf 117660831383638) (lf 33537319477269) (lf 33537319477269)) (node (lf 565315) (lf 1008898683561574440) (lf 565315) (lf 565315)) (node (lf 108807751488355205487820840) (lf 105015306240048) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3178813) (lf 120958627545124) (lf 3178813) (lf 3178813)))) (node (node (node (lf 4630814725) (lf 3252619) (lf 990900782021263416) (lf 4630814725)) (node (lf 127005338443943) (lf 9298086833846011674640) (lf 127005338443943) (lf 127005338443943)) (node (lf 16107962512) (lf 1008908579166224442) (lf 16107962512) (lf 16107962512)) (node (lf 2007157) (lf 1098989372571549770) (lf 2007157) (lf 2007157))) (node (node (lf 9731940491) (lf 117660831105048) (lf 9731940491) (lf 9731940491)) (node (lf 61026049810471) (lf 1080977167783411736) (lf 61026049810471) (lf 61026049810471)) (node (lf 12765696389844702937114) (lf 860285394489851912) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 17249050869) (lf 1098953083654209544) (lf 17249050869) (lf 17249050869))) (node (node (lf 117108525670547) (lf 954870335600754742) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651826838) (lf 9298239962830412316700) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1892515) (lf 12818186276) (lf 1892515) (lf 1892515)) (node (lf 3408153) (lf 1098959680723877908) (lf 3408153) (lf 3408153))) (node (node (lf 8117288054694580748428) (lf 702640708586242064) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1026937276495052932) (lf 927837185985019950) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7181262891) (lf 134153237332016) (lf 7181262891) (lf 7181262891)) (node (lf 3211591) (lf 127558113624100) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208302727) (lf 3359103) (lf 1098989367538040892) (lf 11208302727)) (node (lf 22542605918217) (lf 783712100156669976) (lf 22542605918217) (lf 22542605918217)) (node (lf 133605092909203) (lf 131949449314376) (lf 133605092909203) (lf 133605092909203)) (node (lf 1135041812513980628) (lf 6789032397843495747592) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 13892706443) (lf 107212853280796) (lf 13892706443) (lf 13892706443)) (node (lf 62125695688721) (lf 138546787581976) (lf 62125695688721) (lf 62125695688721)) (node (lf 123709890977949) (lf 1098953083654496264) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056439) (lf 6789068428839538032652) (lf 2056439) (lf 2056439))) (node (node (lf 14429642887) (lf 102265521111098) (lf 14429642887) (lf 14429642887)) (node (lf 33539064422427) (lf 819747499211669544) (lf 33539064422427) (lf 33539064422427)) (node (lf 16443580645) (lf 127556167467044) (lf 16443580645) (lf 16443580645)) (node (lf 3178789) (lf 8560172037099036901396) (lf 3178789) (lf 3178789))) (node (node (lf 1319063) (lf 6715317483540607893520) (lf 1319063) (lf 1319063)) (node (lf 127008023044231) (lf 8265105211006091182126) (lf 127008023044231) (lf 127008023044231)) (node (lf 2072805) (lf 909828286174543928) (lf 2072805) (lf 2072805)) (node (lf 3539279) (lf 7453367402570055188518) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 155655) (lf 3408225) (lf 120958627545136) (lf 155655)) (node (lf 6509830161) (lf 6862972500923845558288) (lf 6509830161) (lf 6509830161)) (node (lf 1053962173398212802) (lf 1080963973643829302) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 62129856913457) (lf 891820491177246788) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 92918464454789) (lf 819744752043212816) (lf 1044956073117417542) (lf 92918464454789)) (node (lf 128105521160359) (lf 819750793317302296) (lf 128105521160359) (lf 128105521160359)) (node (lf 14832803989) (lf 9298167936022699835476) (lf 14832803989) (lf 14832803989)) (node (lf 13872528070710125199416) (lf 120955406155784) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10805715081) (lf 1008913530189774888) (lf 10805715081) (lf 10805715081)) (node (lf 16443187379) (lf 819740898920677404) (lf 16443187379) (lf 16443187379)) (node (lf 1827023) (lf 945832893937762316) (lf 1827023) (lf 1827023)) (node (lf 17249050849) (lf 1044912086343712780) (lf 17249050849) (lf 17249050849))) (node (node (lf 12550643867) (lf 113262784872526) (lf 12550643867) (lf 12550643867)) (node (lf 1564859) (lf 927833890268758056) (lf 1564859) (lf 1564859)) (node (lf 15503777959) (lf 860285396771553322) (lf 15503777959) (lf 15503777959)) (node (lf 3162419) (lf 891806189405683748) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1597587) (lf 3375473) (lf 127558113624112) (lf 1597587)) (node (lf 10773348921001831055364) (lf 9297996761853464100880) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13893197967) (lf 1008908577555415098) (lf 13893197967) (lf 13893197967)) (node (lf 8255332403) (lf 120959568175174) (lf 8255332403) (lf 8255332403))) (node (node (lf 13624254603) (lf 89620666875928) (lf 13624254603) (lf 13624254603)) (node (lf 15772016811) (lf 954865381221548056) (lf 15772016811) (lf 15772016811)) (node (lf 16577650839) (lf 108864469721158) (lf 16577650839) (lf 16577650839)) (node (lf 16846119099) (lf 990889783683596296) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161240211) (lf 1008901984982138926) (lf 14161240211) (lf 14161240211)) (node (lf 11437512781245968695318) (lf 1134992876326420508) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 876647) (lf 882810540257738772) (lf 876647) (lf 876647)) (node (lf 3293453) (lf 1098959680723779604) (lf 3293453) (lf 3293453))) (node (node (lf 10478020867438799962132) (lf 119859854639194) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1614019) (lf 1134999473396580392) (lf 1614019) (lf 1614019)) (node (lf 108807751488355205353373736) (lf 6375833648) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3408193) (lf 127550328635428) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000375941) (lf 3449251) (lf 1044956072177893432) (lf 10000375941)) (node (lf 100617059360903) (lf 8265105194513416765456) (lf 100617059360903) (lf 100617059360903)) (node (lf 50033483997203) (lf 1135009369001230394) (lf 50033483997203) (lf 50033483997203)) (node (lf 68727597867093) (lf 1044950575089516626) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10537246853) (lf 131954482479128) (lf 10537246853) (lf 10537246853)) (node (lf 11142328842871013425166) (lf 116556286296088) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 138003542139083) (lf 882810539452432392) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056891) (lf 990899679288393736) (lf 1056891) (lf 1056891))) (node (node (lf 14295474325) (lf 1080963977066709046) (lf 14295474325) (lf 14295474325)) (node (lf 3825655833) (lf 783718698971414568) (lf 3825655833) (lf 3825655833)) (node (lf 1990851) (lf 105015708942372) (lf 1990851) (lf 1990851)) (node (lf 3522841) (lf 7453313349478921994260) (lf 3522841) (lf 3522841))) (node (node (lf 990879889489035404) (lf 837748699420622864) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 56630151028807) (lf 1008901980485648430) (lf 56630151028807) (lf 56630151028807)) (node (lf 1925291) (lf 882810542271004722) (lf 1925291) (lf 1925291)) (node (lf 3342663) (lf 801731996492890150) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208417415) (lf 3473791) (lf 134155183489084) (lf 11208417415)) (node (lf 57727649128487) (lf 927827290380009496) (lf 57727649128487) (lf 57727649128487)) (node (lf 8929206034056095482002) (lf 8855392031758801862734) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986896983) (lf 990868892962357256) (lf 7986896983) (lf 7986896983))) (node (node (lf 7600842263877932630150) (lf 963877533110681628) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7583703057) (lf 756690504137375772) (lf 7583703057) (lf 7583703057)) (node (lf 139103322218709) (lf 76972189581324) (lf 139103322218709) (lf 139103322218709)) (node (lf 2023615) (lf 9002677717688710758412) (lf 2023615) (lf 2023615))) (node (node (lf 31337759285257) (lf 113262784528456) (lf 31337759285257) (lf 31337759285257)) (node (lf 11585104750433446281242) (lf 7822257249148155150376) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 16443547845) (lf 860280998456541222) (lf 16443547845) (lf 16443547845)) (node (lf 3309861) (lf 8560181044298291658772) (lf 3309861) (lf 3309861))) (node (node (lf 1269903) (lf 7822122127965194256400) (lf 1269903) (lf 1269903)) (node (lf 1035945575395639430) (lf 8265123225404600696878) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584211023) (lf 1044940129259290680) (lf 7584211023) (lf 7584211023)) (node (lf 3277139) (lf 93462515286058) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 14764441648) (lf 1138821)) (node (lf 15100813457) (lf 8043564121643404345360) (lf 15100813457) (lf 15100813457)) (node (lf 8634058124478159274122) (lf 8855392018564662329398) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657395039200722992) (lf 945863686705791044) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 92368171745412) (lf 927848735286345744) (lf 1044956073385853002) (lf 92368171745412)) (node (lf 127555698237606) (lf 954858784151683096) (lf 127555698237606) (lf 127555698237606)) (node (lf 134705007206597) (lf 8265123247394833252438) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389615707) (lf 8560036922513145774088) (lf 8389615707) (lf 8389615707))) (node (node (lf 3422724115) (lf 107213658980392) (lf 3422724115) (lf 3422724115)) (node (lf 16376070322) (lf 8855256896282189807644) (lf 16376070322) (lf 16376070322)) (node (lf 1585337444088922144) (lf 1044912086343999500) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3187075) (lf 990899679556829196) (lf 3187075) (lf 3187075))) (node (node (lf 12550627467) (lf 981901280086278228) (lf 12550627467) (lf 12550627467)) (node (lf 4094042145) (lf 8855392010868080934952) (lf 4094042145) (lf 4094042145)) (node (lf 66527500755017) (lf 891817740988891178) (lf 66527500755017) (lf 66527500755017)) (node (lf 3309875) (lf 107756703318052) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 990907378688475186) (lf 1409359877)) (node (lf 30239724199943) (lf 981863889644355600) (lf 30239724199943) (lf 30239724199943)) (node (lf 16175079631) (lf 8855364999165921312826) (lf 16175079631) (lf 16175079631)) (node (lf 16443662547) (lf 1098987173548294214) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624369291) (lf 107214061027352) (lf 13624369291) (lf 13624369291)) (node (lf 8633913991695749628042) (lf 102262634922008) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15034138836) (lf 630578720997998600) (lf 15034138836) (lf 15034138836)) (node (lf 1711438235534573684) (lf 7453313342881852227592) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 15944596496403) (lf 95668451344430) (lf 15944596496403) (lf 15944596496403)) (node (lf 135802102669491) (lf 8855392004271011168284) (lf 135802102669491) (lf 135802102669491)) (node (lf 1892581) (lf 909808494965243924) (lf 1892581) (lf 1892581)) (node (lf 3490065) (lf 9002758786880050085908) (lf 3490065) (lf 3490065))) (node (node (lf 86322065875085) (lf 1080987068958376032) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613893) (lf 8264961095818015064110) (lf 1613893) (lf 1613893)) (node (lf 1080992019110461608) (lf 108858027065392) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3522881) (lf 120959432949796) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1105927) (lf 3219847) (lf 945863679390810172) (lf 1105927)) (node (lf 6715398561535624495238) (lf 8855419019271705673744) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 102157552558725185994768402) (lf 1135023662652096584) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13724936103172250566740) (lf 127558114336872) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 5301739535) (lf 138551552344088) (lf 5301739535) (lf 5301739535)) (node (lf 855780147877691534) (lf 1008926169741606936) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 138003407855771) (lf 909801897895477256) (lf 138003407855771) (lf 138003407855771)) (node (lf 1007735) (lf 9002902895471056437256) (lf 1007735) (lf 1007735))) (node (node (lf 1677910035) (lf 1135014320695902262) (lf 1677910035) (lf 1677910035)) (node (lf 3825541145) (lf 8264925063722461151272) (lf 3825541145) (lf 3825541145)) (node (lf 1876069) (lf 107758515421220) (lf 1876069) (lf 1876069)) (node (lf 3473693) (lf 891794094777925652) (lf 3473693) (lf 3473693))) (node (node (lf 778273) (lf 963849490866044944) (lf 778273) (lf 778273)) (node (lf 98531217821735768226848834) (lf 7822347324439237607470) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16846250155) (lf 120959098306610) (lf 16846250155) (lf 16846250155)) (node (lf 3244363) (lf 891803990382477350) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1122313) (lf 107214597963811) (lf 9002902928456405270596) (lf 1122313)) (node (lf 31339370061861) (lf 85769960259608) (lf 31339370061861) (lf 31339370061861)) (node (lf 64327135158293) (lf 8265123242996786741326) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781975) (lf 666607515668217864) (lf 16577781975) (lf 16577781975))) (node (node (lf 26939175837705) (lf 1008913529384468508) (lf 26939175837705) (lf 26939175837705)) (node (lf 11289668611578869858322) (lf 8264898035527627112476) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1135030266232520916) (lf 105012756086796) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2105473) (lf 120955674591244) (lf 2105473) (lf 2105473))) (node (node (lf 10330428896601853558792) (lf 123156241842248) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 138001260109979) (lf 9297996775047603634216) (lf 138001260109979) (lf 138001260109979)) (node (lf 7047274535) (lf 105014501015590) (lf 7047274535) (lf 7047274535)) (node (lf 3309863) (lf 990907376675209236) (lf 3309863) (lf 3309863))) (node (node (lf 1564823) (lf 9297861653864642740240) (lf 1564823) (lf 1564823)) (node (lf 57729259986953) (lf 1008901982096457774) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449731119) (lf 107758515421244) (lf 7449731119) (lf 7449731119)) (node (lf 3408215) (lf 7305793452179133595690) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1138823) (lf 3260771) (lf 120959432949808) (lf 1138823)) (node (lf 352291) (lf 9297942718657935556624) (lf 352291) (lf 352291)) (node (lf 22280699916) (lf 8855401025763917086774) (lf 22280699916) (lf 22280699916)) (node (lf 1974511) (lf 1044942878508122180) (lf 1974511) (lf 1974511))) (node (node (lf 2885787659) (lf 981891930814890000) (lf 1099005867192123496) (lf 2885787659)) (node (lf 127555698237576) (lf 1080959575597105176) (lf 127555698237576) (lf 127555698237576)) (node (lf 1761367) (lf 1080987063925211232) (lf 1761367) (lf 1761367)) (node (lf 16980599027) (lf 8560054936911655288840) (lf 16980599027) (lf 16980599027))) (node (node (lf 5570453523) (lf 878304193596047406) (lf 5570453523) (lf 5570453523)) (node (lf 16376070292) (lf 7822257242551085383708) (lf 16376070292) (lf 16376070292)) (node (lf 15101304993) (lf 81370236092436) (lf 15101304993) (lf 15101304993)) (node (lf 3285391) (lf 990902978091761676) (lf 3285391) (lf 3285391))) (node (node (lf 1286173) (lf 1135023667417153620) (lf 1286173) (lf 1286173)) (node (lf 1441222253529727008) (lf 963862687287787560) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 66528037642313) (lf 120959098241066) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522871) (lf 882803388063301668) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483134469) (lf 3195253) (lf 7305793459875714990136) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 1134986279256653840) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16107962574) (lf 954865383637680186) (lf 16107962574) (lf 16107962574)) (node (lf 16846315731) (lf 120959836610634) (lf 16846315731) (lf 16846315731))) (node (node (lf 1140957195) (lf 13086818328) (lf 1140957195) (lf 1140957195)) (node (lf 26941189349415) (lf 131948912115736) (lf 26941189349415) (lf 26941189349415)) (node (lf 1835220) (lf 860278797419986952) (lf 1835220) (lf 1835220)) (node (lf 1711436586065756220) (lf 891787497708158984) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 10182981044251920580612) (lf 837769597188259894) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 135801968418983) (lf 8855446047466539712540) (lf 135801968418983) (lf 135801968418983)) (node (lf 1876131) (lf 1044916484390510612) (lf 1876131) (lf 1876131)) (node (lf 3277077) (lf 81367887380500) (lf 3277077) (lf 3277077))) (node (node (lf 121506840682645) (lf 131954482544752) (lf 121506840682645) (lf 121506840682645)) (node (lf 97926681115941660810297348) (lf 7822257252446690033710) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925227) (lf 14765514800) (lf 1925227) (lf 1925227)) (node (lf 3260741) (lf 1044943972181000228) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4764852231) (lf 3441021) (lf 120959567183932) (lf 4764852231)) (node (lf 8486322024707295297670) (lf 1080943083460100112) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410953392339) (lf 1080983764853276744) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664461525) (lf 1099005865245966440) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 9731956871) (lf 819744752848519196) (lf 9731956871) (lf 9731956871)) (node (lf 8781505959233624260750) (lf 123153356161048) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9224371956933029609626) (lf 120955406639112) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105595) (lf 1044956068956667912) (lf 2105595) (lf 2105595))) (node (node (lf 5838921751) (lf 963877535123947578) (lf 5838921751) (lf 5838921751)) (node (lf 12416639145) (lf 819747495990444072) (lf 12416639145) (lf 12416639145)) (node (lf 7852564549) (lf 115461539381284) (lf 7852564549) (lf 7852564549)) (node (lf 3440927) (lf 1044916484390223892) (lf 3440927) (lf 3440927))) (node (node (lf 778263) (lf 79172890460176) (lf 778263) (lf 778263)) (node (lf 98531217821735768159698950) (lf 8265096203806836424750) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2072811) (lf 882806688410271800) (lf 2072811) (lf 2072811)) (node (lf 3408207) (lf 828753594928267302) (lf 3408207) (lf 3408207)))) (node (node (node (lf 40133852209157) (lf 131954482479139) (lf 9002920942854914785348) (lf 40133852209157)) (node (lf 57728185999397) (lf 837761893560287256) (lf 57728185999397) (lf 57728185999397)) (node (lf 16443416787) (lf 1008919574282502222) (lf 16443416787) (lf 16443416787)) (node (lf 66528440393833) (lf 8559955857719852957704) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10035244966473436872712) (lf 1134996726765027356) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 12550856883) (lf 6862972507520915324956) (lf 12550856883) (lf 12550856883)) (node (lf 1135030266232471708) (lf 105012756185100) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1056893) (lf 120955674689548) (lf 1056893) (lf 1056893))) (node (node (lf 3959660571) (lf 131954482479176) (lf 3959660571) (lf 3959660571)) (node (lf 1126004372998078618) (lf 981877083783888936) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16040927463) (lf 945860936248999974) (lf 16040927463) (lf 16040927463)) (node (lf 3195179) (lf 91262686642212) (lf 3195179) (lf 3195179))) (node (node (lf 2214830105) (lf 756683907067609104) (lf 2214830105) (lf 2214830105)) (node (lf 6107553867) (lf 1135002771931463726) (lf 6107553867) (lf 6107553867)) (node (lf 16175194287) (lf 111057050353724) (lf 16175194287) (lf 16175194287)) (node (lf 3539287) (lf 8560181056392919564330) (lf 3539287) (lf 3539287)))))) (node (node (node (node (node (lf 286725) (lf 3539291) (lf 891813885987192880) (lf 286725)) (node (lf 270361) (lf 756683910288834576) (lf 270361) (lf 270361)) (node (lf 99740291233317385788735498) (lf 9297996782744185028662) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040714415) (lf 127550328922172) (lf 16040714415) (lf 16040714415))) (node (node (lf 79791760605864921497911300) (lf 756694357259911184) (lf 9003056050843736145988) (lf 79791760605864921497911300)) (node (lf 57728185999369) (lf 1080956277062172696) (lf 57728185999369) (lf 57728185999369)) (node (lf 134704470319253) (lf 8855419056655101018196) (lf 134704470319253) (lf 134704470319253)) (node (lf 13872528070710259515448) (lf 74770817515528) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 88520417976457) (lf 837761900606865448) (lf 88520417976457) (lf 88520417976457)) (node (lf 16308920467) (lf 8855220867485170778140) (lf 16308920467) (lf 16308920467)) (node (lf 1843423) (lf 909832137485139980) (lf 1843423) (lf 1843423)) (node (lf 1056881) (lf 8560117989505461846028) (lf 1056881) (lf 1056881))) (node (node (lf 6107389979) (lf 981897981551394894) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860061) (lf 7822347321140702724136) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040911015) (lf 1098983323579875366) (lf 16040911015) (lf 16040911015)) (node (lf 3211569) (lf 120957419438116) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335435) (lf 3309929) (lf 120959835652144) (lf 1335435)) (node (lf 1315073083908046852) (lf 7896044212248988041232) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 12322920488879339913230) (lf 9298239977124063477814) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7852679251) (lf 909835982755938374) (lf 7852679251) (lf 7852679251))) (node (node (lf 9597722763) (lf 107212048367632) (lf 9597722763) (lf 9597722763)) (node (lf 10994736881380117200906) (lf 1080963973643681816) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14430134423) (lf 105013293342740) (lf 14430134423) (lf 14430134423)) (node (lf 16846315707) (lf 120955406254088) (lf 16846315707) (lf 16846315707))) (node (node (lf 12013723795) (lf 954870335063883822) (lf 12013723795) (lf 12013723795)) (node (lf 65424633258007) (lf 1008892084880998428) (lf 65424633258007) (lf 65424633258007)) (node (lf 843877) (lf 860285395295158292) (lf 843877) (lf 843877)) (node (lf 3293449) (lf 81367887282196) (lf 3293449) (lf 3293449))) (node (node (lf 33537050976269) (lf 1135024766928781398) (lf 33537050976269) (lf 33537050976269)) (node (lf 581699) (lf 9298167911833444024360) (lf 581699) (lf 581699)) (node (lf 108807456308923179341512744) (lf 105015708942384) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3277117) (lf 1044936275599491108) (lf 3277117) (lf 3277117)))) (node (node (node (lf 9463472261) (lf 3375481) (lf 8560181064089500958776) (lf 9463472261)) (node (lf 100616656707719) (lf 8855391997673941401616) (lf 100616656707719) (lf 100616656707719)) (node (lf 1728595) (lf 9298167921729048674362) (lf 1728595) (lf 1728595)) (node (lf 68727597867123) (lf 1098989367538212938) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10537246859) (lf 119859854393368) (lf 10537246859) (lf 10537246859)) (node (lf 61026049777679) (lf 113257751363608) (lf 61026049777679) (lf 61026049777679)) (node (lf 121510733439179) (lf 801715506838388744) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249050845) (lf 7305793433487435923464) (lf 17249050845) (lf 17249050845))) (node (node (lf 14295408787) (lf 963877534855512118) (lf 14295408787) (lf 14295408787)) (node (lf 9076653868811560468630) (lf 1134992876326813724) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990891) (lf 6375735332) (lf 1990891) (lf 1990891)) (node (lf 3424537) (lf 828743699323617300) (lf 3424537) (lf 3424537))) (node (node (lf 990879889489084564) (lf 756683904919994384) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1026937276495052932) (lf 954858784151896110) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1958123) (lf 134148203995184) (lf 1958123) (lf 1958123)) (node (lf 3227975) (lf 134155183489060) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13355786375) (lf 3383707) (lf 120960372588604) (lf 13355786375)) (node (lf 57727112241189) (lf 819740897712504856) (lf 57727112241189) (lf 57727112241189)) (node (lf 8929206034056162730178) (lf 1135039055815114824) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2023543) (lf 630578718649188360) (lf 2023543) (lf 2023543))) (node (node (lf 11745222791) (lf 927831143905607708) (lf 11745222791) (lf 11745222791)) (node (lf 3288670225) (lf 6420223628153316507676) (lf 3288670225) (lf 3288670225)) (node (lf 139103053766869) (lf 860268902083624972) (lf 139103053766869) (lf 139103053766869)) (node (lf 2056431) (lf 666609714691473420) (lf 2056431) (lf 2056431))) (node (node (lf 14429905047) (lf 107214866939962) (lf 14429905047) (lf 14429905047)) (node (lf 67624059232299) (lf 9297978760649094119464) (lf 67624059232299) (lf 67624059232299)) (node (lf 15638241477) (lf 127550328922148) (lf 15638241477) (lf 15638241477)) (node (lf 3195173) (lf 9002893894868871446548) (lf 3195173) (lf 3195173))) (node (node (lf 1319055) (lf 6862891436130552741904) (lf 1319055) (lf 1319055)) (node (lf 1035945575865442498) (lf 8855401021365870575662) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 138554573144292) (lf 945860937456959544) (lf 138554573144292) (lf 138554573144292)) (node (lf 3162451) (lf 8560172046994641551398) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 155659) (lf 3440993) (lf 1044936275599491120) (lf 155659)) (node (lf 794657) (lf 783705504831881232) (lf 794657) (lf 794657)) (node (lf 981897982089117834) (lf 100063611781174) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1657395039200723048) (lf 891820484734795844) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 756683911430455428) (lf 878301992559493136) (lf 1098999268645961798) (lf 756683911430455428)) (node (lf 128104447402121) (lf 837765192095219736) (lf 128104447402121) (lf 128104447402121)) (node (lf 16443416773) (lf 1080980466855444564) (lf 16443416773) (lf 16443416773)) (node (lf 2056315) (lf 1044909887320260616) (lf 2056315) (lf 2056315))) (node (node (lf 720655664502898824) (lf 1080956280485314600) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16443138197) (lf 7822239228152575868956) (lf 16443138197) (lf 16443138197)) (node (lf 1843297) (lf 120959097995276) (lf 1843297) (lf 1843297)) (node (lf 17248952545) (lf 1098955282677465100) (lf 17248952545) (lf 17248952545))) (node (node (lf 14698127515) (lf 1135020366734786638) (lf 14698127515) (lf 14698127515)) (node (lf 1564855) (lf 9298086847040151207976) (lf 1564855) (lf 1564855)) (node (lf 9076870068535266164902) (lf 105014769451050) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195187) (lf 120957687906340) (lf 3195187) (lf 3195187)))) (node (node (node (lf 7158066364012550996100) (lf 3408241) (lf 134155183489072) (lf 7158066364012550996100)) (node (lf 1315106069256880132) (lf 927820693310603280) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 16040714439) (lf 1080966172667084858) (lf 16040714439) (lf 16040714439)) (node (lf 7718199347) (lf 120959567388742) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476787339) (lf 107212852920344) (lf 11476787339) (lf 11476787339)) (node (lf 12550758539) (lf 981886979388424216) (lf 12550758539) (lf 12550758539)) (node (lf 9076798001593970114710) (lf 14765514847) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298289549712696230074) (lf 828737102253850632) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14161436819) (lf 1008913530592428078) (lf 14161436819) (lf 14161436819)) (node (lf 11437512781245968597014) (lf 7896134290838605381660) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 942183) (lf 891817739512496148) (lf 942183) (lf 942183)) (node (lf 3375377) (lf 747678905225494548) (lf 3375377) (lf 3375377))) (node (node (lf 10478020867438799962124) (lf 1135026963804553306) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1630403) (lf 6863008546213539004462) (lf 1630403) (lf 1630403)) (node (lf 132506789404841) (lf 107764957872176) (lf 132506789404841) (lf 132506789404841)) (node (lf 3440961) (lf 891820483057057828) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221601413) (lf 3506553) (lf 1098999267706437688) (lf 13221601413)) (node (lf 127005875364007) (lf 8855401004873196158992) (lf 127005875364007) (lf 127005875364007)) (node (lf 63228026216531) (lf 981897974504865864) (lf 63228026216531) (lf 63228026216531)) (node (lf 13724936103172250681428) (lf 1044950569250971730) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 702640716170477700) (lf 10939727896) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 96218744414351) (lf 1135023662652096536) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510733373595) (lf 882780300131205128) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056887) (lf 9002893888271801679880) (lf 1056887) (lf 1056887))) (node (node (lf 14295408773) (lf 1080971125167358006) (lf 14295408773) (lf 14295408773)) (node (lf 8120639543) (lf 7600842277067709333544) (lf 8120639543) (lf 8120639543)) (node (lf 1990819) (lf 12818284580) (lf 1990819) (lf 1990819)) (node (lf 3375389) (lf 990893083023835156) (lf 3375389) (lf 3375389))) (node (node (lf 270363) (lf 79169669234704) (lf 270363) (lf 270363)) (node (lf 43435608825863) (lf 1080959575597318190) (lf 43435608825863) (lf 43435608825863)) (node (lf 16040943819) (lf 891817741525762098) (lf 16040943819) (lf 16040943819)) (node (lf 3375433) (lf 828753594659766310) (lf 3375433) (lf 3375433)))) (node (node (node (lf 13355901063) (lf 3506559) (lf 1099005860212703292) (lf 13355901063)) (node (lf 31338833174537) (lf 954848888546885656) (lf 31338833174537) (lf 31338833174537)) (node (lf 1744981) (lf 8043744299713359953998) (lf 1744981) (lf 1744981)) (node (lf 7986667575) (lf 8559919828922833928200) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187857) (lf 981874339434151964) (lf 1187857) (lf 1187857)) (node (lf 11216124826914795094032) (lf 7600815248872875294748) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 123709890928797) (lf 747674510333100044) (lf 123709890928797) (lf 123709890928797)) (node (lf 1958111) (lf 747674506507878412) (lf 1958111) (lf 1958111))) (node (node (lf 84626873552489231146975240) (lf 116561319460936) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11585104750433446215706) (lf 8264979106917989695528) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1892455) (lf 105014500917286) (lf 1892455) (lf 1892455)) (node (lf 3326245) (lf 9002902902068126203924) (lf 3326245) (lf 3326245))) (node (node (lf 1564827) (lf 7895909104260166680592) (lf 1564827) (lf 1564827)) (node (lf 8486466157489704943750) (lf 8855419035764380090414) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584210991) (lf 1044936275599810616) (lf 7584210991) (lf 7584210991)) (node (lf 3293523) (lf 120957687955498) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1204357) (lf 3539297) (lf 127550328635440) (lf 1204357)) (node (lf 123156108116112) (lf 8264925050528321617936) (lf 123156108116112) (lf 123156108116112)) (node (lf 5033730061) (lf 954863184614424630) (lf 5033730061) (lf 5033730061)) (node (lf 13577380161132323209264) (lf 945863680263340100) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 92368641532038) (lf 954870333050617872) (lf 1098999268914397258) (lf 92368641532038)) (node (lf 127554691580040) (lf 963865983540641816) (lf 127554691580040) (lf 127554691580040)) (node (lf 134705007206549) (lf 1008923972329013334) (lf 134705007206549) (lf 134705007206549)) (node (lf 8389615675) (lf 7231889363602151653384) (lf 8389615675) (lf 8389615675))) (node (node (lf 5570207763) (lf 1134999476013858856) (lf 5570207763) (lf 5570207763)) (node (lf 134152768077972) (lf 819740902141902876) (lf 134152768077972) (lf 134152768077972)) (node (lf 1585337444088922144) (lf 1098983321835044876) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3195139) (lf 8560172032700990390284) (lf 3195139) (lf 3195139))) (node (node (lf 14698111115) (lf 1008922877850550356) (lf 14698111115) (lf 14698111115)) (node (lf 8657543217) (lf 954855488033030184) (lf 8657543217) (lf 8657543217)) (node (lf 66527500754985) (lf 909832139498405930) (lf 66527500754985) (lf 66527500754985)) (node (lf 3359031) (lf 108856349163556) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483101701) (lf 3506545) (lf 891813885987225656) (lf 2483101701)) (node (lf 56628540203047) (lf 1008885487811231760) (lf 56628540203047) (lf 56628540203047)) (node (lf 15101190289) (lf 8043735281518988918842) (lf 15101190289) (lf 15101190289)) (node (lf 16443662515) (lf 1098987168514957382) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624500363) (lf 107214597963800) (lf 13624500363) (lf 13624500363)) (node (lf 1400973) (lf 1135009369000722456) (lf 1400973) (lf 1400973)) (node (lf 15034138836) (lf 860268901815189512) (lf 15034138836) (lf 15034138836)) (node (lf 14020102025499227619388) (lf 990893082218528776) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 46731190542357) (lf 107214061633582) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107859607) (lf 9298113862040845713436) (lf 101717107859607) (lf 101717107859607)) (node (lf 1925349) (lf 945860935041040404) (lf 1925349) (lf 1925349)) (node (lf 3522833) (lf 765693304540315668) (lf 3522833) (lf 3522833))) (node (node (lf 121506572230805) (lf 123158389522528) (lf 121506572230805) (lf 121506572230805)) (node (lf 5704851525) (lf 8855256906177794457646) (lf 5704851525) (lf 5704851525)) (node (lf 128108541542568) (lf 111057050353712) (lf 128108541542568) (lf 128108541542568)) (node (lf 3547567) (lf 1044942872669356068) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006706695) (lf 3375485) (lf 120959432949820) (lf 1006706695)) (node (lf 8486322024707362447522) (lf 981863891657768976) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 102158438002440724053245970) (lf 1008923970718318664) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104664576213) (lf 127558113624159) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3154239499) (lf 756694358065217564) (lf 3154239499) (lf 3154239499)) (node (lf 1071961176664260774) (lf 1080983764853276696) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9224371956933029675210) (lf 945860934235734024) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007727) (lf 990902977823326216) (lf 1007727) (lf 1007727))) (node (node (lf 3691192343) (lf 107214866546746) (lf 3691192343) (lf 3691192343)) (node (lf 8120639529) (lf 8855220874082240544808) (lf 8120639529) (lf 8120639529)) (node (lf 7852597349) (lf 108864469516324) (lf 7852597349) (lf 7852597349)) (node (lf 3490077) (lf 909808493555843092) (lf 3490077) (lf 3490077))) (node (node (lf 221207) (lf 981863889643962384) (lf 221207) (lf 221207)) (node (lf 98530627489893313900199942) (lf 8043708253324154880046) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15772246187) (lf 120958225211442) (lf 15772246187) (lf 15772246187)) (node (lf 3342667) (lf 909818389160394790) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13745036271623) (lf 13086818339) (lf 7748542345840383574084) (lf 13745036271623)) (node (lf 26940786647049) (lf 1134992876326060056) (lf 26940786647049) (lf 26940786647049)) (node (lf 64327135043605) (lf 8855419053356566134862) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781943) (lf 7231790284410349322248) (lf 16577781943) (lf 16577781943))) (node (node (lf 10035172900632860393480) (lf 1080971123422527516) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11289920815357227327522) (lf 8855193845887406506012) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1008927827197329564) (lf 860285394758287372) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8658067577) (lf 1044912086343516172) (lf 8658067577) (lf 8658067577))) (node (node (lf 10330428900450345598984) (lf 123158389325896) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 138001260044443) (lf 927833887450136616) (lf 138001260044443) (lf 138001260044443)) (node (lf 7449927751) (lf 882810541465698342) (lf 7449927751) (lf 7449927751)) (node (lf 3326247) (lf 1044956069761974292) (lf 3326247) (lf 3326247))) (node (node (lf 1564815) (lf 6420223621556246741008) (lf 1564815) (lf 1564815)) (node (lf 57729259970569) (lf 9298167915131978907694) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175194347) (lf 108864469516348) (lf 16175194347) (lf 16175194347)) (node (lf 3424599) (lf 990899681570095146) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204359) (lf 3309923) (lf 1044942872669356080) (lf 1204359)) (node (lf 417827) (lf 819734301850910736) (lf 417827) (lf 417827)) (node (lf 1695823) (lf 8265123229802647207990) (lf 1695823) (lf 1695823)) (node (lf 17248952553) (lf 1044942872669577284) (lf 17248952553) (lf 17248952553))) (node (node (lf 5033271307) (lf 1008913528579162128) (lf 5033271307) (lf 5033271307)) (node (lf 1400875) (lf 95665565057048) (lf 1400875) (lf 1400875)) (node (lf 12618104422856248672278) (lf 9298240000213807661152) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599019) (lf 828737101985349640) (lf 16980599019) (lf 16980599019))) (node (node (lf 10134659219) (lf 95668450951214) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 8264979100320919928860) (lf 1499191) (lf 1499191)) (node (lf 17248821469) (lf 860278798225293332) (lf 17248821469) (lf 17248821469)) (node (lf 3293443) (lf 990907376138338316) (lf 3293443) (lf 3293443))) (node (node (lf 15944730714125) (lf 981902379597906006) (lf 15944730714125) (lf 15944730714125)) (node (lf 1441222253529661472) (lf 8855419032465845207080) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 66528037642281) (lf 1044940128319766570) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359035) (lf 120958224842788) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630618117) (lf 3277173) (lf 7453367412465659838520) (lf 4630618117)) (node (lf 88859811120682653817520134) (lf 7896134284241535614992) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15034073232) (lf 9298113878533520130106) (lf 15034073232) (lf 15034073232)) (node (lf 16846315699) (lf 120959835824202) (lf 16846315699) (lf 16846315699))) (node (node (lf 1946263563) (lf 113262784528408) (lf 1946263563) (lf 1946263563)) (node (lf 26941189349391) (lf 8053653528) (lf 26941189349391) (lf 26941189349391)) (node (lf 1794139) (lf 860280996443275272) (lf 1794139) (lf 1794139)) (node (lf 1711438235534524476) (lf 945830694041911304) (lf 1711438235534524476) (lf 1711438235534524476))) (node (node (lf 10182981046450943836164) (lf 878304194132918326) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 7010591510958326464662) (lf 1008892086491807772) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1925351) (lf 1098983322371915796) (lf 1925351) (lf 1925351)) (node (lf 3293461) (lf 882786895388868628) (lf 3293461) (lf 3293461))) (node (node (lf 121506840682637) (lf 1135039060579942512) (lf 121506840682637) (lf 121506840682637)) (node (lf 125358554259650) (lf 8855274920576303972398) (lf 125358554259650) (lf 125358554259650)) (node (lf 7449960523) (lf 14764728368) (lf 7449960523) (lf 7449960523)) (node (lf 3293509) (lf 120959835652132) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4765048839) (lf 3473789) (lf 1044943972181000252) (lf 4765048839)) (node (lf 1384489) (lf 9298239956233342550032) (lf 1384489) (lf 1384489)) (node (lf 133605092925651) (lf 1080987063388209224) (lf 133605092925651) (lf 133605092925651)) (node (lf 16980549861) (lf 1099005860212703327) (lf 16980549861) (lf 16980549861))) (node (node (lf 11745239183) (lf 878301993364799516) (lf 11745239183) (lf 11745239183)) (node (lf 3288719401) (lf 1135030259721961496) (lf 3288719401) (lf 3288719401)) (node (lf 9224371956382669815962) (lf 1044940126038065160) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105591) (lf 1098999264485212168) (lf 2105591) (lf 2105591))) (node (node (lf 12282159251) (lf 981891933633462330) (lf 12282159251) (lf 12282159251)) (node (lf 12416630952) (lf 7822239234749645635624) (lf 12416630952) (lf 12416630952)) (node (lf 7852564517) (lf 115455096930340) (lf 7852564517) (lf 7852564517)) (node (lf 3473695) (lf 7305793440084505690132) (lf 3473695) (lf 3473695))) (node (node (lf 778255) (lf 1134986279256260624) (lf 778255) (lf 778255)) (node (lf 127008023109831) (lf 8855392014166615818286) (lf 127008023109831) (lf 127008023109831)) (node (lf 16980517093) (lf 891817741928415288) (lf 16980517093) (lf 16980517093)) (node (lf 3440975) (lf 7231952430489609371686) (lf 3440975) (lf 3440975)))) (node (node (node (lf 22541666230281) (lf 13087211555) (lf 990907379896434756) (lf 22541666230281)) (node (lf 57727112224777) (lf 92363808899096) (lf 57727112224777) (lf 57727112224777)) (node (lf 14295916693) (lf 1080977168320561230) (lf 14295916693) (lf 14295916693)) (node (lf 70926621122665) (lf 9002677715489687502856) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10035244966473436856328) (lf 1135014318951071772) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 12282388627) (lf 783712101901647900) (lf 12282388627) (lf 12282388627)) (node (lf 794719) (lf 882810539720867852) (lf 794719) (lf 794719)) (node (lf 8658034801) (lf 828739301277106188) (lf 8658034801) (lf 8658034801))) (node (node (lf 6107144219) (lf 13087211592) (lf 6107144219) (lf 6107144219)) (node (lf 1126004372998013082) (lf 1008898681950765096) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16577798375) (lf 120959098208294) (lf 16577798375) (lf 16577798375)) (node (lf 3244331) (lf 828753594659684388) (lf 3244331) (lf 3244331))) (node (node (lf 2214830097) (lf 7822176171160722800656) (lf 2214830097) (lf 2214830097)) (node (lf 7181295691) (lf 837769591081353270) (lf 7181295691) (lf 7181295691)) (node (lf 16040943823) (lf 115461539381308) (lf 16040943823) (lf 16040943823)) (node (lf 3359067) (lf 97860561813552) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 548869) (lf 3318163) (lf 909828284765110320) (lf 548869)) (node (lf 6509830169) (lf 9297915697060171284496) (lf 6509830169) (lf 6509830169)) (node (lf 129207314800843) (lf 954863182198407222) (lf 129207314800843) (lf 129207314800843)) (node (lf 8855513644349823500462) (lf 134153237332028) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 79791760605869319544422404) (lf 783715955024183312) (lf 990902981984075846) (lf 79791760605869319544422404)) (node (lf 89464347826477860678582280) (lf 92367030124568) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14832804037) (lf 981901275053113428) (lf 14832804037) (lf 14832804037)) (node (lf 13872496543863466164280) (lf 882780298319003656) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 9731940489) (lf 981877088682983464) (lf 9731940489) (lf 9731940489)) (node (lf 8929061901273685835922) (lf 783712105122873372) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1827035) (lf 909804096918732812) (lf 1827035) (lf 1827035)) (node (lf 1056865) (lf 882782497342455820) (lf 1056865) (lf 1056865))) (node (node (lf 10537361555) (lf 1008919579315667022) (lf 10537361555) (lf 10537361555)) (node (lf 8389107741) (lf 8043708250025619996712) (lf 8389107741) (lf 8389107741)) (node (lf 16577781959) (lf 1098969576328912934) (lf 16577781959) (lf 16577781959)) (node (lf 3244337) (lf 1044926379994693668) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597579) (lf 3342697) (lf 120960372588592) (lf 1597579)) (node (lf 1315106069458231330) (lf 8855274904083629555728) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 13893198023) (lf 1135007169977974838) (lf 13893198023) (lf 13893198023)) (node (lf 7852679219) (lf 945864786217418822) (lf 7852679219) (lf 7852679219))) (node (node (lf 10403029131) (lf 1134996725959720976) (lf 10403029131) (lf 10403029131)) (node (lf 12550791339) (lf 100063611633688) (lf 12550791339) (lf 12550791339)) (node (lf 16577650887) (lf 12818571312) (lf 16577650887) (lf 16577650887)) (node (lf 16846250203) (lf 1044909887320358920) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161207443) (lf 963877534318641198) (lf 14161207443) (lf 14161207443)) (node (lf 11437233557518980268054) (lf 1080949679992668188) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 876645) (lf 860288693830090772) (lf 876645) (lf 876645)) (node (lf 3326217) (lf 882786895388770324) (lf 3326217) (lf 3326217))) (node (node (lf 85835946946058649289785356) (lf 1008926176385433690) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 614467) (lf 1080956277599633448) (lf 614467) (lf 614467)) (node (lf 108807751456828358694338600) (lf 101161445556272) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3350935) (lf 107756703416356) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3408249) (lf 990902981044551736) (lf 10000343173)) (node (lf 127005875314855) (lf 9298113855443775946768) (lf 127005875314855) (lf 127005875314855)) (node (lf 50033618231379) (lf 1080966173204283450) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528306159701) (lf 120960373481554) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 9731940485) (lf 123158389325848) (lf 9731940485) (lf 9731940485)) (node (lf 11142049619144025096206) (lf 1135020364117164056) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 138003542139091) (lf 860288693024784392) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980549853) (lf 7453367386077380771848) (lf 16980549853) (lf 16980549853))) (node (node (lf 10537312389) (lf 981891933365026870) (lf 10537312389) (lf 10537312389)) (node (lf 1515577) (lf 6715398561528040243240) (lf 1515577) (lf 1515577)) (node (lf 1925315) (lf 105015306240036) (lf 1925315) (lf 1925315)) (node (lf 3473689) (lf 7231952420594004721684) (lf 3473689) (lf 3473689))) (node (node (lf 990879889489084556) (lf 783705503086870544) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1630279) (lf 963865983540854830) (lf 1630279) (lf 1630279)) (node (lf 2056427) (lf 860288695843356722) (lf 2056427) (lf 2056427)) (node (lf 3260743) (lf 1099005860212703268) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11208351879) (lf 3408255) (lf 1044950569250865212) (lf 11208351879)) (node (lf 31339370061863) (lf 837755296490422296) (lf 31339370061863) (lf 31339370061863)) (node (lf 8929188018558074372242) (lf 138546787582024) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121147479) (lf 7231754255613330292744) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892706439) (lf 927848736091652124) (lf 13892706439) (lf 13892706439)) (node (lf 7583703081) (lf 6715371533333206204444) (lf 7583703081) (lf 7583703081)) (node (lf 121510733455517) (lf 666609717040283660) (lf 121510733455517) (lf 121510733455517)) (node (lf 2056383) (lf 7231790286609372577804) (lf 2056383) (lf 2056383))) (node (node (lf 963870385950048390) (lf 1135009371618508858) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 32439015923739) (lf 837761894499958824) (lf 32439015923739) (lf 32439015923739)) (node (lf 2007269) (lf 134153237332004) (lf 2007269) (lf 2007269)) (node (lf 3227941) (lf 7748524305053594992660) (lf 3227941) (lf 3227941))) (node (node (lf 1564833) (lf 702640711539064848) (lf 1564833) (lf 1564833)) (node (lf 963883583311200390) (lf 963865985822670894) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1957999) (lf 120959098355768) (lf 1957999) (lf 1957999)) (node (lf 3195219) (lf 990900780813303846) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473761) (lf 1098979471933243440) (lf 77978150488493595035746308)) (node (lf 10805813393) (lf 7822203192758487072784) (lf 10805813393) (lf 10805813393)) (node (lf 1053955576127045770) (lf 1135007169977581622) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13577380161132323209264) (lf 909834889686761540) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 79174032212100) (lf 837759150552727568) (lf 9003056051943247773766) (lf 79174032212100)) (node (lf 128105521160329) (lf 95662343831576) (lf 128105521160329) (lf 128105521160329)) (node (lf 14295802005) (lf 9298239993616737894484) (lf 14295802005) (lf 14295802005)) (node (lf 8389615731) (lf 747672308155727880) (lf 8389615731) (lf 8389615731))) (node (node (lf 1204243) (lf 1080971124227833896) (lf 1204243) (lf 1204243)) (node (lf 16443187349) (lf 7896026204447548293148) (lf 16443187349) (lf 16443187349)) (node (lf 193522637217886) (lf 120955675074572) (lf 193522637217886) (lf 193522637217886)) (node (lf 141304157569248) (lf 7305793435686459179020) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 12550627475) (lf 1135020368882270286) (lf 12550627475) (lf 12550627475)) (node (lf 1564847) (lf 8043735271623384268840) (lf 1564847) (lf 1564847)) (node (lf 1908841) (lf 882810541734133802) (lf 1908841) (lf 1908841)) (node (lf 3227955) (lf 101158828245028) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1089541) (lf 3441009) (lf 990899682106966066) (lf 1089541)) (node (lf 1368103) (lf 954842291477479440) (lf 1368103) (lf 1368103)) (node (lf 13893165199) (lf 1135009369000837178) (lf 13893165199) (lf 13893165199)) (node (lf 16577896691) (lf 1044943978019749958) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624270987) (lf 107213658325016) (lf 13624270987) (lf 13624270987)) (node (lf 15772115115) (lf 1008908577555300376) (lf 15772115115) (lf 15772115115)) (node (lf 15101255893) (lf 127556167467103) (lf 15101255893) (lf 15101255893)) (node (lf 2072701) (lf 7231952413996934955016) (lf 2072701) (lf 2072701))) (node (node (lf 7748434236364146507923) (lf 1080959579020197934) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 8855364982673246896156) (lf 101717107957927) (lf 101717107957927)) (node (lf 942187) (lf 891794096455729172) (lf 942187) (lf 942187)) (node (lf 3440913) (lf 6789149498030877360148) (lf 3440913) (lf 3440913))) (node (node (lf 10478020865789331144716) (lf 1135026965952036954) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1663171) (lf 819750794525327406) (lf 1663171) (lf 1663171)) (node (lf 132506789388457) (lf 107758515421232) (lf 132506789388457) (lf 132506789388457)) (node (lf 3473729) (lf 909834881834975268) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221666949) (lf 3539321) (lf 891820483057057852) (lf 13221666949)) (node (lf 127005338427527) (lf 9298122862643030704144) (lf 127005338427527) (lf 127005338427527)) (node (lf 50033618214931) (lf 1080980466318344264) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724918087124272316500) (lf 1098993770618060882) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1171471) (lf 13087211544) (lf 1171471) (lf 1171471)) (node (lf 131403384971431) (lf 1080981565829988376) (lf 131403384971431) (lf 131403384971431)) (node (lf 138003407855819) (lf 891817738707189768) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056879) (lf 7453376393276635529224) (lf 1056879) (lf 1056879))) (node (node (lf 954848892909928580) (lf 107214598504502) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 31339772715033) (lf 7822203205952626606120) (lf 31339772715033) (lf 31339772715033)) (node (lf 1597603) (lf 6375833636) (lf 1597603) (lf 1597603)) (node (lf 3391773) (lf 8560117993903508357140) (lf 3391773) (lf 3391773))) (node (node (lf 270359) (lf 927820693310210064) (lf 270359) (lf 270359)) (node (lf 56630687899719) (lf 95665565270062) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040943787) (lf 909832140035276850) (lf 16040943787) (lf 16040943787)) (node (lf 3162443) (lf 91263492030502) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13356032135) (lf 3539327) (lf 7748524331441874059332) (lf 13356032135)) (node (lf 57728185999399) (lf 1008892084880637976) (lf 57728185999399) (lf 57728185999399)) (node (lf 64327135158341) (lf 8265105228598277226574) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880279) (lf 666607514057605128) (lf 16577880279) (lf 16577880279))) (node (node (lf 26939175854093) (lf 981891931620196380) (lf 26939175854093) (lf 26939175854093)) (node (lf 1466419) (lf 7822176177757792567324) (lf 1466419) (lf 1466419)) (node (lf 139103322218653) (lf 860280996711710732) (lf 139103322218653) (lf 139103322218653)) (node (lf 1958079) (lf 76969840771084) (lf 1958079) (lf 1958079))) (node (node (lf 10330320810210796666888) (lf 117660831105096) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 102816351084699) (lf 8855274917277769089064) (lf 102816351084699) (lf 102816351084699)) (node (lf 7449944167) (lf 860285396503117862) (lf 7449944167) (lf 7449944167)) (node (lf 3162407) (lf 990902978628632596) (lf 3162407) (lf 3162407))) (node (node (lf 1826971) (lf 8855139796094808195088) (lf 1826971) (lf 1826971)) (node (lf 57729259987013) (lf 981880384332185646) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449960527) (lf 1098983324787834936) (lf 7449960527) (lf 7449960527)) (node (lf 3342675) (lf 828755793951522858) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1335429) (lf 3162467) (lf 891820483057057840) (lf 1335429)) (node (lf 303139) (lf 8855220860888101011472) (lf 303139) (lf 303139)) (node (lf 22280749124) (lf 9298113876334496874550) (lf 22280749124) (lf 22280749124)) (node (lf 1657395039200673840) (lf 120959433957444) (lf 1657395039200673840) (lf 1657395039200673840))) (node (node (lf 92368641532036) (lf 963859940119330832) (lf 1044956073922723922) (lf 92368641532036)) (node (lf 1044936279962468488) (lf 981880382318559256) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 134704470204565) (lf 1135024762164019286) (lf 134704470204565) (lf 134704470204565)) (node (lf 8255266907) (lf 7305676339897124077576) (lf 8255266907) (lf 8255266907))) (node (node (lf 3422740499) (lf 878301994572759086) (lf 3422740499) (lf 3422740499)) (node (lf 134152768077972) (lf 9297978754052024352796) (lf 134152768077972) (lf 134152768077972)) (node (lf 1843421) (lf 1098955282677751820) (lf 1843421) (lf 1843421)) (node (lf 3219847) (lf 990900779068473356) (lf 3219847) (lf 3219847))) (node (node (lf 14698373275) (lf 1080980471888609364) (lf 14698373275) (lf 14698373275)) (node (lf 8657510449) (lf 9298113868637915480104) (lf 8657510449) (lf 8657510449)) (node (lf 57731273269289) (lf 945860936517435434) (lf 57731273269289) (lf 57731273269289)) (node (lf 3424567) (lf 14764343332) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630585349) (lf 3539313) (lf 120958627577912) (lf 4630585349)) (node (lf 88858040197222780681601030) (lf 1080943082922901520) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16174932113) (lf 8265096210403906191418) (lf 16174932113) (lf 16174932113)) (node (lf 16577880275) (lf 945866985240674378) (lf 16577880275) (lf 16577880275))) (node (node (lf 7453250302387237781643) (lf 102265520603160) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1392780) (lf 116553870278680) (lf 1392780) (lf 1392780)) (node (lf 1753300) (lf 666607518017028104) (lf 1753300) (lf 1753300)) (node (lf 14020102025499227619388) (lf 8560117987306438590472) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10182728842672787832836) (lf 1135002774548742190) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 135802102669479) (lf 8265105201110486532124) (lf 135802102669479) (lf 135802102669479)) (node (lf 1990885) (lf 120956211945492) (lf 1990885) (lf 1990885)) (node (lf 3178773) (lf 990885386442326036) (lf 3178773) (lf 3178773))) (node (node (lf 121506572230797) (lf 1135030264486920288) (lf 121506572230797) (lf 121506572230797)) (node (lf 6778593349) (lf 819750797746552878) (lf 6778593349) (lf 6778593349)) (node (lf 131957033582760) (lf 115461539381296) (lf 131957033582760) (lf 131957033582760)) (node (lf 3178821) (lf 1098986069003108388) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2617319431) (lf 3391869) (lf 1044942872669356092) (lf 2617319431)) (node (lf 8486285992611741450374) (lf 9298140877041540218896) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 102158438020455122562727954) (lf 1080981565829988424) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980549875) (lf 134155184103540) (lf 16980549875) (lf 16980549875))) (node (node (lf 5301985295) (lf 783715955829489692) (lf 5301985295) (lf 5301985295)) (node (lf 1071961176664260750) (lf 119854821228568) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8191345281055680184474) (lf 945830694914506760) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 974959) (lf 8560199052099731406856) (lf 974959) (lf 974959))) (node (node (lf 5838675991) (lf 927848738104918074) (lf 5838675991) (lf 5838675991)) (node (lf 8120639513) (lf 783718702192640040) (lf 8120639513) (lf 8120639513)) (node (lf 7047258181) (lf 111063492804644) (lf 7047258181) (lf 7047258181)) (node (lf 3522845) (lf 945837291111677972) (lf 3522845) (lf 3522845))) (node (node (lf 221199) (lf 1008885487810838544) (lf 221199) (lf 221199)) (node (lf 98531217785703672605851654) (lf 927837188803641390) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16980517099) (lf 105015708975160) (lf 16980517099) (lf 16980517099)) (node (lf 3391821) (lf 1044926379994775590) (lf 3391821) (lf 3391821)))) (node (node (node (lf 40133852209159) (lf 113262784528419) (lf 990902981849858116) (lf 40133852209159)) (node (lf 57727649128485) (lf 783718697226534936) (lf 57727649128485) (lf 57727649128485)) (node (lf 14832804051) (lf 981897976518230094) (lf 14832804051) (lf 14832804051)) (node (lf 16577650871) (lf 7305577260705321746440) (lf 16577650871) (lf 16577650871))) (node (node (lf 10035244958226898321416) (lf 89620667629596) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 11289920813158002606098) (lf 756690507358601244) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1135030266232520860) (lf 860288693293219852) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658067569) (lf 8560036924712169029644) (lf 8658067569) (lf 8658067569))) (node (node (lf 10330428900450345582600) (lf 131948912115747) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 855786745484361882) (lf 954855485617012776) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7986798663) (lf 882796792805621798) (lf 7986798663) (lf 7986798663)) (node (lf 3424553) (lf 1098999265290518548) (lf 3424553) (lf 3424553))) (node (node (lf 8191210140627507527822) (lf 6715371526736136437776) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1477237857281687620) (lf 1080959576134516782) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 16175194343) (lf 108858027065404) (lf 16175194343) (lf 16175194343)) (node (lf 3473751) (lf 8560172049193664806954) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1335431) (lf 3342691) (lf 1098986069003108400) (lf 1335431)) (node (lf 1368227) (lf 8855256889685120040976) (lf 1368227) (lf 1368227)) (node (lf 61028197523471) (lf 8855446061760190873654) (lf 61028197523471) (lf 61028197523471)) (node (lf 1974505) (lf 1098986074036666436) (lf 1974505) (lf 1974505))) (node (node (lf 5033287691) (lf 1080953530431176720) (lf 5033287691) (lf 5033287691)) (node (lf 10994520702000933650442) (lf 1135002771930857496) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12618104422856248573974) (lf 1135030259722158176) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980599003) (lf 74770817613832) (lf 16980599003) (lf 16980599003))) (node (node (lf 10403094675) (lf 107214061240366) (lf 10403094675) (lf 10403094675)) (node (lf 31339772796967) (lf 8855274910680699322396) (lf 31339772796967) (lf 31339772796967)) (node (lf 2105569) (lf 747678908379611156) (lf 2105569) (lf 2105569)) (node (lf 3350935) (lf 1044956069225103372) (lf 3350935) (lf 3350935))) (node (node (lf 33537051025429) (lf 1008923977362178134) (lf 33537051025429) (lf 33537051025429)) (node (lf 1441222253261226016) (lf 981877085797302312) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 62129453998121) (lf 1098983323848310826) (lf 62129453998121) (lf 62129453998121)) (node (lf 3391803) (lf 101159096746020) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483200005) (lf 3309941) (lf 990899682509619256) (lf 2483200005)) (node (lf 100617059377319) (lf 8043708236831480463376) (lf 100617059377319) (lf 100617059377319)) (node (lf 16107815056) (lf 8855419042361449857082) (lf 16107815056) (lf 16107815056)) (node (lf 16309182643) (lf 1044946177043005514) (lf 16309182643) (lf 16309182643))) (node (node (lf 1946296333) (lf 116561319460888) (lf 1946296333) (lf 1946296333)) (node (lf 26941189316623) (lf 138546787188760) (lf 26941189316623) (lf 26941189316623)) (node (lf 67626072694859) (lf 105012487651336) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980599029) (lf 120955406352392) (lf 16980599029) (lf 16980599029))) (node (node (lf 10182981046451145187332) (lf 107214598111286) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 9076653869361651925158) (lf 9298167905236374257692) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990887) (lf 105014500835364) (lf 1990887) (lf 1990887)) (node (lf 3326229) (lf 945837291111579668) (lf 3326229) (lf 3326229))) (node (node (lf 121506572181645) (lf 138549404860536) (lf 121506572181645) (lf 121506572181645)) (node (lf 116561454579844) (lf 837765196256067630) (lf 116561454579844) (lf 116561454579844)) (node (lf 7449960491) (lf 127556167467056) (lf 7449960491) (lf 7449960491)) (node (lf 3342661) (lf 1044946171204288548) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9597689991) (lf 3506557) (lf 1098987168514752572) (lf 9597689991)) (node (lf 26940786663461) (lf 1134986279257047056) (lf 26940786663461) (lf 26940786663461)) (node (lf 118211795902611) (lf 123153356161096) (lf 118211795902611) (lf 118211795902611)) (node (lf 16980549845) (lf 5460866824533992112136) (lf 16980549845) (lf 16980549845))) (node (node (lf 13892722831) (lf 837759151358033948) (lf 13892722831) (lf 13892722831)) (node (lf 3288719377) (lf 131949449314328) (lf 3288719377) (lf 3288719377)) (node (lf 123709890978005) (lf 1044909887320743944) (lf 123709890978005) (lf 123709890978005)) (node (lf 2105583) (lf 9003056017858387312648) (lf 2105583) (lf 2105583))) (node (node (lf 14429642899) (lf 1008913531397734458) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 8264961092519480180776) (lf 1531963) (lf 1531963)) (node (lf 6778560549) (lf 14765514788) (lf 6778560549) (lf 6778560549)) (node (lf 3490079) (lf 7748515297854340235284) (lf 3490079) (lf 3490079))) (node (node (lf 10551960966120767406094) (lf 6198808649475800924176) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 118211393151111) (lf 954858786567913518) (lf 118211393151111) (lf 118211393151111)) (node (lf 1974501) (lf 891813887665029176) (lf 1974501) (lf 1974501)) (node (lf 3457359) (lf 8560118003799113007142) (lf 3457359) (lf 3457359)))) (node (node (node (lf 40133852274697) (lf 89619861536784) (lf 9002956971651933814852) (lf 40133852274697)) (node (lf 31339370061833) (lf 927833887449874456) (lf 31339370061833) (lf 31339370061833)) (node (lf 121510330785989) (lf 8265105231896812109908) (lf 121510330785989) (lf 121510330785989)) (node (lf 66528306077753) (lf 747672307484622856) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 79724190736521) (lf 783718705078321192) (lf 79724190736521) (lf 79724190736521)) (node (lf 16308953267) (lf 7822203199355556839452) (lf 16308953267) (lf 16308953267)) (node (lf 778331) (lf 882782499154460684) (lf 778331) (lf 778331)) (node (lf 8658034785) (lf 7231952416195958210572) (lf 8658034785) (lf 8658034785))) (node (node (lf 6107127827) (lf 138551552344136) (lf 6107127827) (lf 6107127827)) (node (lf 9224227823600260169882) (lf 1080956277062434856) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15638257863) (lf 120957419905062) (lf 15638257863) (lf 15638257863)) (node (lf 3260715) (lf 91263491948580) (lf 3260715) (lf 3260715))) (node (node (lf 270365) (lf 7895963147455695224848) (lf 270365) (lf 270365)) (node (lf 5302214667) (lf 7822257256844736544822) (lf 5302214667) (lf 5302214667)) (node (lf 16040943791) (lf 14765514812) (lf 16040943791) (lf 16040943791)) (node (lf 3391835) (lf 120958224842800) (lf 3391835) (lf 3391835)))))))
set_option maxRecDepth 524288 in
private def p35353 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4512897c63f225d44761d7911ca363019487d5123875e448a887c3a5221d072e1d581caa1b70e3c86d516d809a430a863c565218d43561c590d4a16f13a485b448f809e123a16ac38f05a910c6285843089ab141c26a43bf87560efa1dec3ab0779104e1d78412881b0ebc206440b875e102a19fc38d067d0d0e1c68342868b0e341a24465876211921bfc38b06fd0de61c5837886ef0e2c1bb4259843e096212ac21f04a9096e10f825a88d70ec42354253843e094a1f5c3ad07d512b628484ac867b0e3419e4341871a0d02183c223060d0ace11082b287d30eb41f443e5875a0f921f3c3ad07cd103e1d7840e88230ebc2084469876211a226ec50709b9136628384d889af141c26b44db8a0e136a853c3af214d0fb61d683ec8a9f153c8b650f7871a43da8d7c04d2191125e0278496a35b05c48d5c80d0e8b212c3a251a980820eea3bbc84b0eed1fe640987f88f2f212c3cb51a7854e0dda8d2c07d1d39468e0c581c0a343193c1dd87bd107d467e39e883e87db01bc2c583eca33b088c350869b060d466e07280e100590eee1d183baa33313f43838510a32f3d0480981a51df54656383813522f644a48c74aa1954229f41a58b5a95430d4c55051938d3e13a436444678762119a8c8c38f01ba436a8c7c1ff070205ec0d5518d88e641f28c5c0d903ed46262b085b4a30f080440a81ab0eaf1ed43ab5171841a45c28c2c1850d32111c26051838d420de228ac4fd0a290f0e02483c2a30316042da517f8bee17d42a8517d901a21264258848a2f713f4100851094f30d541ab834d14f122be1aa8357115d45e606481c8a2d73ddc84184712131119e31f8466954f45ac553516fa2de23e2814c189018a070280fd01f1e8611c48144467825a119a8bbc0bf13b545d61c08ab2a2e7244c1a988cea2e313f4383851122360e728b7c38112c945b62a0802104b10dee1c5837aa2d70d4c1a58b62954f2a9c1a48a86a2d3048c2345167808e053c00e808ca2cb018c12c51638b1216143785161854e0de217bc21d05ed457e1d8812308cd4576350837aa2b70ec42334aa186922a82392c8070e4945662e28550a2af011c0495155875a15fc1f447cf843e160412a47838f9e1e0a165c0d105950df61c5837ca2a70e2c350837ca2a3062c0e342d9871e0b628a7c5570b4d453610d809b053d452e16a85ff8c0617fc2a8514987ea155c1dd5147979e0b7c51c51458436028c15247bd900e1ef28a1c115007e11cc8769141a1ca04ea39ec8070e791cfe3d3873ea27f3b6476e846f1d9544f629e853f0d59204629a85370d591d3e383838103fe0614404880b1022219442c88130f3a1d3c3d89115035642741778131068e0c52859c58b216544ee2b085810d390b6e37386e50dc609341a281f105b544e638185ed0e4120b637b86930d72184c42b8859105944de37d839a8a2713f438185128eeb0324062877500ce00b289ac7790ec544ce05182a2a2630aa415584108f1721443c5512f825a11aa391c7230f7144b64328782a25713f428981a92253202c893c8590e9d44963e787d88d3b1a7434d855084af087c12b51238156103a859c21f216544860eb80f8a23f05f4261511d8156104288dc7b12233204c4085117841a0e7a88ac699030a0daa889c38b0d5217d437843c18a0e0e2c35586f08397013c1e041c9839207840e5511188ea044c09e422b8ab208aa887c57900ba0f62886c0b10a86150429e82b3031e00b2885c263221308a4883c085220b1d94391c8530e45440e08380cca2031fc44328740a1ff1c4c3db50fd84ee08a287dc5390a660fa2116c217007608b287cc21704591c6e38d883d0ca143de33b8165068143d6304843ea1e7041c04750f18c3a186437850ef88e6045409e50ed8aba08b2875c20121d3077c288875910ca2022873c13d21cb1da439dc8290e75438e0ab866702ea438634490df8e92204c42650dd83ca078c16c86e90685436e2fd82d8a1b30554334832d0d121e544328844812f1a7c26c4095812e004404a50d7875e175405a840ea1ab1aa41bc50d38aa2181c31886f0a1a3047c08e81f685af0e3c16b4e6f8a1618142184775836606e406281f7023a087c066802d036606e4737471f8e3e1dd2867c7730f93201c3e447cf90ca20aa3e0c8510f9d1c4e38987c08f87001400187c2a19b1f044288820892f0eac24b477990a21de23e8c78d0fa11fae38d87ea800f001c00088238ae20f5a38bc71710451f0e1b0862705f11e4638d87908f1b1c5c3e1448f8756123c1df47718ee2214c3c650cb90a61dc224bc56b092d43261d585650781125e24b83c285a70e3c169477b8ee2214c3bd50c7891e43161d583c28edf21443b750c387560f02860c78f0efb210c3be50bf8ae6169a85ec80f0e6320cc39850bb82be058c01650b982c2057401650b78d3e063426c50b581a20b7c07d50b380de0962858c79d10ca2152857c5ed0e0613fc10585130e43203c39088310c2542b6044808b005942ae0f181e9038d42a681f8415208d429e0c4818d0821429610f80210a82096a850c1e503d6071a114c21704512286850893105be2282851c2e105d6282a850c2e105d6222284fc0671cdf01ac0fb4e6185c20bac50c43c5809a0f1272fce611cbe00c401a8ee09cbf3984737803b1cbd39860198039007e398284ec20d0735) (ReplayFast.packedGroup 6 0xa9c1be48518c0a46ec07482d910a2090412183eb08614aee0ad866d03be1e64195525781ca092c16c50e9a4ae03e23a8c4fd02ae43a2077c17b03fa1d440d380ef01e61d643a2816c8ea31d443a687450e3a03c40b652b980ae08f294dc60525354ade0f88344a56b01fc0ba52b38d261ae2958c2e30c254abe3a48798a55b1e840d552ab8dc619c433b915f09b14aa6023808ea54f061c0a181c2a54b14548b086b6a547034c0688bd6a54311ac24c51738df245ca94fd19b05b14a761d883af09ad4a6e07482d8a533062c0e252978cda0caa912d29302e91f7691287dca52b1d6c3f151eba3d606b23d0c7550f4147b60bd869523da06b2949c7450eb14a4602b85730ebd4a3e15482d6a51b1e7438e836b02a20bbc1a0528b847e0b5416986e903e20d0a944c2a7237703a48dd528780e608bc2c78298a50b1bec906d20d073d4a0e35482af06f949361c5924ca503011c899802ca4ff458428a527d80920efa93dc7450f5a0e7a93cc507031a07da93bc18d09c6071a93ac19706f549ce3fa880ca4e304d40d4526f8ffe202a936c39d24d706b4934c7550f61485690a83baa4cf1b948fa52658fe2202428a5263a15a061c86881c08313061c0c490aca4c30a9c8a9525f826205c292ec29d245f05ec917525b830e0624016522f870a48ba92cc15502e9495e398875c8fb71ffc3ed482b9056184a92ac18b22a5494e0c38143038946ae28a91ab02ed494633786f0a49f0fec2f98422a49b1a941bd924b8c721bc2924c5a7248f1c5c3b25237831648da922d01b082a4092921c5d305654906354837c8e6b03442f68734a47f0a9c8fa81eb22a548f60bd8381035948ee1c386fb073948e606882df01f144e61719138a46f0a9c91ad1f524671b941be523182f648be34a836c883302e420c522d8df648ae1ce92298d72489e41e87aaa44b1fd424f522380fe03ea910c0cf03ae185a90fc20b00fe487628a91ab02e947ce38291f2a43701cc1178294a3f7075c8fd521982f606b4893880b2331478e28491e2a42f08a490ac76d0f7d484e896872ca4231a641fd84c2a41f0e6c906d1c502e9482e85c8342a413035c21252078d561372902c5df0aa1480e06380c30059480626e84db08b613ea8ffc2df01a247ea8fec04b019947ee1ce91cf01f147e62f682e123e547de06e91f5854e0b5a8f9d1d3238e184a8f8c6f702fa1a4c1fd86b923ae130a8f7c7fd0e9947b635c91eb8eae21828f4c1850d320db28f3c185098547960318256a24344840d651e38cee1bc28f0c5690779477e0ab8174a3bb063426d51db8b160faa8ecc6930985475e3d3885ea383470430951d5832e1aac26d46cf8e96201230bc36d053a0b5a308c6170d9e18428e9c1ff23a143f687e87b0a3a31c141ce51cf8e661ec28e6c0dd05ad472e06e91bca393158c2da5129835a44a428a51c78f6620da8e0d1c10a2947163a487b0a387111c26051c1a23220d28dfc0dd054e46f62fd82d6a377181416b51b98aca0ef28dbc7310ea5469e3f587baa30b1a4c26051738a2a1ae48b0c83d1015452e1388f98a29320f435c51438f6244648da513b90362022899c05f00c207da3afc00f0ebd44c60ef881e8e6b03e43098735106d44ae2ad91a0a23f1a4c42551118df2145279ec46f1e79442e3d086f921fb446428a50ed8bf60b523bac04b0ee943ae27e90eaa1bb0e3c8a550d9840244aa85ac0352215144637f8510954f0d4486c48af8716469a437c4ff230921b601b914890d722bc8b94869871e4582432ca79154d216610f913a90af085c8a148538b8644ca428c3af2261212e27f911e9087079c86e4823874a208a419c03f21d9204e2ae90f88457085c115480780824442401c55921f90bce10e82f2844b085c11242a184360a82152c21b05490a8e10d82a2880b0e9c20247b5841242d21e9c3a507a50f661d283d8847b086411e4239843208e211dc219047508de10c8236844f085c113429f84360a7a17cc21d05f10bd610e82f488ab0ea422a43d5874a0f521ebc3a507ad0f6e1d283da88a30ea4228445987521162229c3a908a5130e27f84c28847140c211475b8f6a1d6a3d9c7b50f651e6e3da879a8e971ed43a547358f6a1cd20efc81303bd1d5640987548fc3204c3f047a79026200a399c8130e651d2640987488edb1e9c3b647278f4e1c9a007c807001d1cae403872a8fdb201c3f64831906620c23efc8330fbd1fd642587f4907b216442b47ff90b21ffa3ebc8590fad1e7e42c879e9037219440d471d90ca1c723fec8650ff91fc643287f08fb321943ec479d90ca1e723cac8650f2920a6414883c8f4b20a43d247d390861f4a3c3c8430f0d1ca642187288f0b214c3c2481790a2205a388c8510e211f9642887e48db321ac36c486790de1b62431c8670db1207e43686d8903b21a436c481b90c61b62298c81b0a61206640c8530902f205c2984761903e14c23afc81d0a61077e3af81de8ebb1d740ef475b8ec2077a3acc75b03bd1c763ac81de801f1c7400747198e32003a38ac715001d1c46388800e898313fc260449d8a02127224fc501093d10862818420884b140c21244578752115a287c4fd0a1d46d61069198a3070e2c8c143c387560f0a04bc507012d459610f9164878b0eac1e2515d871645728b4c3b122d146ce1058512a22f1c1c88b51458b86)) (q (ReplayFast.packedGroup 6 0x42940208d18a14b0e341c7806304b614fc852821f0716011c0a2802d060e351c10e80a91a82170c40b8627092a359a9c6c3ef0ae24cf42d2867f0c12359c32f85e49b2b15c402c83ef08da0e8c43687b70e260f5c20e87b90e2e1efc3938037010a36542d2538b871a21941ae8d4aa6fb010c9be8228a7130164043538799c219fc6635385872237d29c1c03f02d609e4882538181e60212711c2b526de340420a8e22a6ff0a24994537d8eca1c5c99e537ba42a08a299bc38b071a0e3c1298255003a4cda9bcc0a905654dde29e856d224610741eb5375820e4dce28b844299a335f41c6838f04a609549948053003614f46678cd1081e0fbc20e8822a6e335f41c6838f0ada15c412d8063199d4dbe1c5838f26cf175405a82b2a6c31efc3b6822aa6bf00d41154d818ad236029add2470b494d6639e813ca68b14f420753378a7e0c1a6c0c465077a36048615249883a16ec1fe912319a143d62ac92490455439628180d703bd373e1a689c89b0335f41c5838d071e00440098015005e013c024804d04a6096c12e853d0a7e15b42c0830721ca36042438e2a9b03360469c8cb51a3215641f9805904521d8c3b587650e261c9438b83d7010a169420e8d9581da43d26c0cd81090e33626c0c38b071a0c1c1c782b31b0210446ca809d266e373c1f984871ca5373e10b8059074a0e2c1c683071b9e1c4c38883d9022a044c24d846b1ba14cde2438d5ea1cb0e2c1c782b31a2234046588ce921ca0fcc02c840f045610743b18713104549f63f6876a9b9f1d8c98e4d959a62388c6ca8cd11aae373c1d2821b013601640898d85263943966888ce51a0233d46828cb119d233bc1d2821d02260164051822b1b0b003c3b54d818dce07b423c848709b135f61c6838f1af7162c037825a9af300fc0b590e49aeb172488e4d73811e35c600d80cc88cb11946be4d1d891612ea232c465269a34726b6c42721ad34fe90a90f8997715c41e94493837e053a232c49308da11946c2847508e635d46bd8d6d0ec61c4c9ac8d811a7e14dc1df927d002a32ec6bc915a9adf131488e4d3f8926119499b8d8488cb1194249846d26b634fc01f8d6d0ec61dac3c5873d026e159c6b8830b1ae635bc1c082f90c464d7c331534189424cd603283ea9ae3124c0989367268a124a232c4651af935ae2b583bc88cb124c2328d810d8e4cd2232cd711a7e35cc1c6835d04ba4c743b18713268232ec2b3878b061635bc249846d26b611946bd862d05f211c41b08d7526c235aa232c6331af2198c25a84e108c94d06249846d268235d42388d7d1af64db6319936b8d8e4da62b386629ae3124c23681311ae205ac65d934126cf35d42388d7b26ae0c429a7c5170965124e9ad8d6d0ed220a469f803f0ed61cf409e8493269e4d9c6c2534fa69e19441c38d72a6cf35f4363935b1a7e00fc6be8d6d0ed61cf409e819b09124d1a9b2c62305f1124e69f8d7d0aa6157c2ae8d75092636126b6cd3f007e43e42a9855f1aea4cb465d8d3f1ada4c728a0d14121f14d8e03290f2a6c30e2c1c785cb077e004c15943c58ad60f12249c49307794d7e3638d7ca6bb18cc331533588da158c33186331af611c499a43c589260f129a7c627269e35ba9adc115022635ec9ab8d6ea6b311b423a91b91ae94d5e1c5838d26ab04b431f8306a6a717242f253518aca4cb29a7c38b071a188c3128307025a35ea9a6c48b2697145c25d50c7809e431a9a4c13b233e193a9a3c51709f51ca63948766a68b11b41de5331a66208a2872c13b21ca08aa6bcc49b094235e49a1c3f30ae201641ec53418ad60f0a99fc03f02764394114533d87de15c48a7533b8942457a99cc56b091a0f0a99bc46d08ea4cd61de8d74a66743e4998c64f265f20a43b4532d8092430a6b6c2751ad94cae3199168a6530e341c7806304a54ac62f692b0a64f1a5440d53258f2a1ea2991c221043e0b52231c4630959492e31e924aa6431a5435c531f8a2e10f2947c02d23364a3a98ec03f044942be17190aea63702fc0fe81aca63315ac8b6531785ae0b6415582430aa14c563338680a6271fac29853118cce055c24f5105810e4414114530f832e1aac26c52a58df24a92986c0d901b600b2985d1cf073d4c260bd836b8d2a0daa983c67506894c161058514a60719b40ad832ca603055c333849ca5ff408c1f8901ca5fb0bbc97dc64306314be657191ed15654bde13c8f98a5eb157c1dd52f388fa053a978d2f125e63e9413a900ca5e70a0c13e8f8ea5e33a7475b82771d0547b61c291eca5db2034407884910624bb434452ef8d2a45ca976c6d70c194bae093802ca5d31454972879b10294b9e85c802d05fa0d02970c30106f51a0e33483510d053086100817d22512b7664e8add18424b8463052d786a24b5a972c35102aa19a419652e38b422a9a970c59b154d4b7e0b284aca5bb1a4c8b952db840e05d296cc6670d094b5e0aa92c6a5ab061c0e041278256049c0fb52d382ae4b1a968cb6f175248c457a52cf88b612e2966c43108754b2e0a581c0a593004c00d8092a58f1bfc90ec207243948ae37d869324554b161c5818b03ed4b0e0c5837ca4b301fc92c529782b64a5a960c36d0f3f1e7c3d5482b89de08448a845b9903620aa2dbc5b70a6616e2890c1fd0e661d5489052bf817e07f488890bd01f149860c59260a57b) (q (ReplayFast.packedGroup 6 0x1cf4392808301da03cc67e80cd0336215c09b8e1302264d5c6e547c78c860d8c1c6838f0f9e0a2c6be81f30dd61f1c70b848b0a2e12cc92484ac99a30d5c32747c78c860e341c787cf04ba0a2c1468d7d0f8e334423792491c8d33462ad8cd9006e33441dd87bf0eda08a49c94cd187e238aa3e3c38d071e160412d801d00221f3c14687c7199f06fc245814e995700dc1dd872301091f1e0fa81e7021a1c6e28b861f0885191e15b85cb056517a6043808307e236c40798d0086c70e341c7858104b6006c02980110f9e0974145828d1afa352c6ec8cc71bba157c02183f104521dac39287bd010a0d8c1dd80ed019a17a46f784751a4e06fc6f345e98b0215de2b185758c3e16c21b2c71b0f8d0d8e6ee8da519ee01649c040019b02000408bc1170ab2155c6a841179c36157c6b140019b0211946be8001042e045c70d8e2f008617a49bf8cdd00b20fc432382290ec61dac3928087010a36fc389877908ca35f47178d811c364dfc66e83f100b203c40798d11056a36747018203195e0b7c1ca88531c7e1724891841d07ae0f5429585750aee055c150836506c644c23fbc7970eb1191e66e82751b7d17a66f58dbf0722380a220c4ad09710f6602290f282b314f42f2411788ca3604000821702b24e341d1804319a208a43b1876b0eca1c4c3c587250f7a1c5c22083f510da11b423a846f199e4ca48a785a50cf619f432388170bd2045c02c938907ae0f6404283fd01a64c0421185c18fbe1fda08bc34708ca35f46558e231a5a364c18485c11b9a37d443383610f360be417a811706594ca66be838d071e15b42b8825b1a5a38ac0088053003a36c40a7808501e606fc6804ccf8c8635f466785711c4e49269ab8312999f0fd48a7867f1bba379c02c83d909364d3a220c00119a2190c1c6838f274a4dc402182290eca1c5c3b587bd0ec61c4c1d182171afa07d40f38ccf07de4df41dd85a50c8e11b4304881719b212dc24d83d3083a492408685170881334602183a3042e0e2c1c6838f04ba09f4129825526524cdc9b8801b0a7a330c1598627197a43e43b18713102e170c668538d9b0211949c6822708ca35f46c08e0b0ae21d9438b93970b46169433f83f31bb24dfc66553978eca1c5c2328d7d1b02382c2b88643071a0e3c9cb85a707e6332c9d2c06326fe096c29f831b273a0c4a9cbc76b0e4a11946be8e0b0cfe166c6ec937f199600d402c808505d636b23c1d397108105662328d811afa05643c18e0b07e6332c9bf93a39b5a4e866ec8d3f872237c23c1cd7d07de0fd4667937f1b624e146ee415988ca3604000815908da1e0c0218d3e8f0736042328e1f0ace197c3c1938d84ba09f49948cca8f0711946be8d811c1615c410b838d071e089c3b1876b0eca1de439287170b4e169430486fd0bca14f42e485cb04b6383c6c7805300c6214c66585ed006a1e0c042415988ca3604000938d02b24e7e41393978eda089a9c6c38d04ba09ec13e932906ba331a0acc4651b0235f40ac8e0b0ae24e342d2538f872237629c6cd811c3e18241ff8c878d8e385a1ffc5670cc615142f2415988ca36040008d7d008608a43b587bd0776056471983ff1a5a321c71543ff8ace11c47138e2b0c6642920acc4651b02000402182290ed61ef41dd87630e260e8c10b838d071e15c49be85a50c124e340988471271e0d1c9bf815900a6016412d8ce119b214cc29e86c70bc9056637e83d707b217ac33392d9109a1fe43f0849d03b2056421183ff001d4e3e3048465071a0e3c9c785330a7a179418d83110d8e4d5c723538d88ca3604000937d0ae2010c114876b0e4a1d8c389938d272e32d49bf8d231a4e0e446945397a72e4dfc1878ce0a72f4e5c1c6838f00c6096c29f939d0626321c6f38dbb072237fa9cec38b071a4e6e0908306a733041c954539799c2321c66c538d8dfa01649c4808507b2080c1ab938b82ae4b646cad0df02e11e0e17192b10f060b2a000cd7d1aa2358c6aa83ef1b2a00049cc87cb0e261c9c3db938d1a324e2c9cb8d66a7174e2c6be8d5507de15c412e933d0b4a19fc6a5937f1972350c01b939aa7334e646af539b80b20bac04253999aa2358c6ca80011afa35541f78571071a0e3c9cc8d670ace1b1c331853f0a8a09542f2825d0c1216929ccd39d1a3235446b18d95000235f46aa83ef0ae211d49cc939b1a954e766a88d631b2a00046be8d551abe4e746a58c871ace19fc99e825d050a4ca465c539d9afa35546a88d6307de15c49cdd37f197201641ec849b096d4e661c6867f267a0d2460a5397861e4e566a593939a9a0e446a140018002357a9c8c5c9224500066be8d551ac60fbc41287bd271a346441080011ace321e2b3939080031c4c6be8d5507de15c41d186e703da0e341c7939310da0eec65c8001007a001c031937f07b233a412d8d4b093614fc9bb867f22be355c26e83fb190d4e4e38983a308de356c9ab8d47043a189c40b8d7d1aaa0e341c7939304b614fc8af9169093613141e983fd1aad4e4e2dd805300360f5c20e83fd081e355a9c8c38d071e0c3c36386630a7e4e3e12a825b00c60a6a9c6c041077611c423a8d5b1ace4db46af50a58d8e198a6cacd7d1aaa0fbc2b883a3071a0e3c236938b04ba365465c806326fe096c6a585330a7a4e3441088250e261ef41dd8001007a33a49bb8d571abe) (ReplayFast.packedGroup 6 0x10c13082290ec61f949ab8d09022a11c46548d150c4a115424d84b90a2e3432654c38b071a18d41838023006d329e4208083010e329c076804326ae34b46e38ca91bc211d4114876b0f7a0eec6f28e4b19aa37be1f88db71c4d379611487630fca04546be86250a0211526f0c30b01da4d5c0008e5b1c9e3384238805719560fc46db8e329953010c000822f1bd632a46f28cc708e235f402b8cab1bde0fc42b18ddd0afe17a26e3cd2d00864d5c6e38deb195237946be8def0ac618d46f38dd78d8e12243314dc780864d5c1858dc3195e392c72d8d7d9afa08a2696cd391a4e34b465a8dc3851e36ee1c6835c9a5b4d5c69a830b1a7a11bc076800100ae32ac1f88d2d1b6f15fc6cfc5610ae9329e000825f1a46000412f8ca71b860c2c6d24ca78002097c021935721f236dc6538d7c9083020c4208d2a9afb189423981150752000410c87630ed61da43f2873d1052115422b90ef0276193c328866702ae1a4c0be81fb0dea1a24871884d00ae1e9c0ef8711013e130a668c76b0ed21cf44148cd1027521060008dad04be00fc9ab8e1304521da4414876b0e7a1d8c3f28115108211cc31290ef0ca2115c0cd86af097a385c66cc51709ed21066d68e1f06164e82041c08706124e8c18480010086020c420876d0452333e12f82611b49020e9ce85370a8a188c1869357010634446848d1508de19443578cb98c3e1792041c309273a1514090830d05de088c0258cb919b234140418d7d199e366a6bec001071a0e3c6be8dd71b520aec6c0c34d06ae2a2a6bec04b0086152c29b853f0002086440987630ef235f415d839110a637ac6f38de10b6a06fc05590ad019935f60258ccf1b75020e0418e070722370a682c38b071e4de266cd357061a048466c939d0c46193c72b804b199d3366025846d19b211b40258d809973012c184939d0a6e188c29f8121061a4d5c65c8d0508da35f46c0c46f0926391a6becd0508da012c66c4d05800208bc32785e91cb532e6184939d0a6e14fc65c8d049a7f0a444324d05800208bc1c68deb052e29e265cc001045e17a614885b4810f4d5c00082650ae632e402185e9061a4e74311830904561d8c3b587690eca1dbc39288290e2e341469f8d7d00ae0fd4042823b010e453c2d282e304061bf439a4d7d99aa33849c3846f0c9d34166848d151a0a33da69fc58f000208bc14986ce9a0b11bc65ec67f0c9d1b3e08380948bd332e4021800104ca163c9ab822f07160e342f48d3519ca1b3c2378d3d0c6a0c1c00a801d061608ac69387650e2e32f469f8cb4997b00042b9858f045e0e3403983f5052e29e48a746cf80860e8c00082650d9e32d49b0886c8d9f0114021800104ca08ac3b587bd07760fbc9b18d2c8bd332e402183a3000215cc1329357043208ac3b1876b0ed21cf43de88290bd211d443683bb07de32f43678cd51c4e330e02293628d9f1f9408a862521de04ec40b845508ae193c32881fb02ae1004349884b0cfe1b3c0ba4cbd8fca000410c8d091962340408a862500ca205c22a8457093610041f384271a0917a6021800104ca08ac3b587bd0746163c9ab822f07160e342f48d091a2a11c431a886d060e32c400a801d06160a4c04945e980860004132822b0ed61ef439e85e9181a0e8c9ab838b071a365c6cf811508e218d409e886d060e066c65e80150046440a2f4c043000209941159357198617a47278015003a0c2c6f28d7d19aa015c1fa93829afb163c000822f1a7f041c149809099871dac3de873d074600042b9858f07160e3408a8471027a21b40cd8cc3060e005401180cd1afa0c2c69f4d7d820e338269fc01d002a000411782930126331c6648391197d330e31186350746000410c87630fca205c22b85c3097a35d47214cb9800209941138cfd0ec61d9c3bc876f0f0e32e46658045181a363c6618dad000215cc13282bb04760bb402980ed011d330e6068d8f000215cc13282190c1236b415d823b10a6041c02e8e0f1c16109c21f4cb98ec61dbc67e80010ae6099402b823b181a363c15d8dac981b0e2c1c785cb26f11f3e1f78db08f8f14fc12d45778ae21692232c06325510d8e319915a810737bc1868dc6806f0e2c1c78646800311941c6838f1b0200043e7828d06c6020c3e38577008600dc65c4577a726157c1c6838f0b02096c02987cf04ba0a346be82290ed61c942bb8db1197e0fc4043834b06ae30322bbc55f071a0e3c3e7825d04521dac392838d071e160412d80530f9e09746be8cc31a7e021c1f885771c65330e6618d3f871a0e3c3e7828d0722332266cc14f037e395a661cd7d19860fc49c24cc3871a0e3c2c0825b00a61f3c12e8085071a0e3c1a582df06ae2eda3e3c3631a7e36b2391c54505651c6e08a85e987160e349ab83070c6a393a09bc113022a351c9ab8d5a81070d8c1c6838f0b02096c00d805300221f3c12e828b051a35f43e381370ab6020c6aa8cb91a320fc401b816b08ea4e2439183ba8107156c321804304521dac3de80830e3605ac69683f1077611bc2f48d348e3707cc3758cd90a2e110432185e9a6ae0c5a041c55b008608a43b587250e7a17a40768083196a11d409d8113022a330c9ab8cd48bd3156c02182290ed61c9439e85e90e3633622f4c0870bd20fc40668d2d033611d409f41379aa2332c6d68d2b0aba00d40b582290ed6)))) (q (q (ReplayFast.packedGroup 6 0x122423d8e470c5a0e0417c47a58912374a3d1c70107361df43424793908a1a22315c0990106385c24483188b771574313822905ee08e63c58762810f021c3b182290a52149417b87710471021e3b7878b010d0c8601182b285431c743d4423583fe49b2050c55f008643e204cc493010602846f8809919f508ce872881e813334a4021855f1b92044c11987630ed61ef404c8cc9181a36343b78779000208641888dc31c0609942b98da90576214c11d8df900ba02ac2e48df5084e103a04ccc0d1b1a0e8c000821900ae1c4404c80a31bf21724207823507760fc42138df4846b11c46fe8d6f1bfd08ce000822904be36a2050c4930106028467e8cf519ca010c2af811321f21d8c3b5878b0e7a0c6411982f90c464dac686423382260e0409e84711a124db468640d5800208641c5838f046a08cc3b087110b76026415940a18926020c0508d2b1b960c646438c0d0ace363c1b08dad0226000412f931d0ec61e2c9b286628143010c2af8311063243e43b5873d0142349406a82a108e237449b68dd285433494000838b071e159c6e986c70cc618cc6e88da3022a0aec09e8bbb070a2f8206acc0d1b150286021855f21f21d8c3c587790c8603540508d2d06c20c84150829f0a5e0e2600682f886431e4c00040a18086157c87c87690f4a1d8c3c587790002044c190836105e60be4297862305420a9415d82c10142159c33183470d5e0e2409a81a319461b1c6564321981a0c82191c2e304750c862388d9726da366a06ac55f00861e8c87c811307461d8c3b5873d027a068c0cf83810f160d1c000821907160e341c78bff17760be4190832304660e1c316862b0e2230f406a8c3b0e021a14875884d186e1e9c0ef84c1195a138461a47a380020e2c1c78c0d1a420d845dd87938576348a3c7c7010d0a0e7c3bec7b3109d124e0418d5119d24e4c08ccd470f46346408c8d4b061e359c249804b1a9a1b9c1c586e106c21df4087811b1ab61e3c97981bf02961b2461e478f8716357c0df8483070e2c6a3bec3610c4e0be43c9878f0fda1df44204493809611b424948419abe45146ab8d75097a131422b8d5a8f4735346a381e703da04c418c88410336071424487a30d5e01040898c0d0ace350433183610c4618cc17c8d5b0f2611c49ac47a38912044c60685670d8e350433183610c460e2417c878b0f45329e3d9839e994700041c5832103be1ec45598bc18e020e7a420cd4d10821b1c6af484180020e2c1c78c0d1a82350c1b082bb17820e1c57d471b8246053a249c46f1ab6357c09184928b6b0d1c18941378e3e1efa043c2390a5a0bda041c083010e359c1859394810f020c6748087023330346a0408781064d5c6ad8625010e33a46a8846f026e4e7468c838b071a0c1c087801d0232194402085b51aea12f422b87ef0e7e04f41c38d4c8b6b356c2378625023219441d1800104321b9c0f68d5709ba170c2da85310ada15cc6cf8d628b6b1abc020873b027a066c66c8d5e823311bc31283a30002086441c88290ef21f9422a8457093612f42da911d1aae046442945b5800208642dd853d0a620fac2bc8d54826f4d5c6ad846f0c4a15146828d41026e1c6c32888390fca115c25e911d1aae028c2e185b48e374d5c6ad846f0a8a34146a0800107160e3c6a182bb1a9a357c38d80a31aae35d41c183871776139c57d47818e221cda38dc00105760e441c183871a960a7c18487811a321cf4020813c826f04dc68c8309272916d63bc8d051a82000415181198576350a078c76f0475021e04180870ab63542043c0831ace154c31a8dd71abd020e9ab8001010614a42a9855f0aba384c70f830b061a18d46ec8d2b04c21c6c98e87630fca021c23690a51c2d021e22a849b1c2e122425b4083a6ae00041c5838d010e020c4208043194e03c46848ce5022a11c408c8d150c6a0c2c1838cf7002a007413082290ed61cf409d816b011e32c208cc8410106021c65380f119ca4d5c6848471022a328c0218625023208a46688d7c8233000412f8cf281e34d5c00080f10232392c2da8caf04be36fa657c471022a32bc02182291afa1dac39e813b027a05ac0cd8ca919b916d69ab8e4b08e20454021800107160e3472d863506160c1c6f58015003a0984114876b0e7a04ec0b5808f19b904669ab811908da11c423a8e4f1c8e158c31a90a4823304642da85e98c860c6a2dac5b500860004117838b071a1c6c114876b0e7a04f40cd8ca5060e14fc29b85e9195301146b94ca5802a008c06645b5999e000208cc38d02320d74185825d051e338438d830b00864d5c37381ed04521dac39e87bd027a0eec0cd83f11cae38cc28b931f0886109c2f084dd09ed04661c6835d068e010c9ab825d051e08a46f2876b19aa1ef46f783ba81e3010c1d19357000208641c5838d1a7234d469f8d27061634f4237862501e20c1c0878dbb04ba0a3c1148cb50ec6015c3f2871108ae12f42018d751a6103c69ab8d351a7e349c1858d3d0c4a11bc1778d230a8a341469085370a7e349c65280430002086412f82bb04521d8c3b387790ede1f943c388531a6244742d885b5097a1824147845708a20bb465a800b0232082407892bb046d329e0418ca7195234fe69483911a4534b66068d209953329c4208d2d19511c6e087871a9a5b041c1a38001045e0e3469f4ca98002) (ReplayFast.packedGroup 6 0x81490753b18092023a9d7c06109594eb61ad825aa75701bc12b53a99cfe09ac746539580d64e52870c66921c24962992c701040a4c9276fc2051aad3b4e9c08ad89837055c0aa8c1a9d9b3b4c76f83ef1d994e9e109843aa74b018c0308344a7431bfc9cfc2070a294e760aa921c8ef71dec11d53978c0a10fa9cac33504b14e4e216806f07d14cde0099336a64b4b94992839aa71b12940fb4d578736355c3d65389840a43f29c3c3c9093d4e160f8810ca70346d488d909ca1fb1c1c87e909ca277145434c913a88d7049c235537f8852435a9bec48909754dee3348688a6f30c240e0537180ca45529b2c18b06f54d8e1bd812521594d7e37e935ea6c310b421d535f8cd21834344882f909220ba9acc0dd05a54d3e40788310c194cee1678606a66f006c047533183c207ac086532b841e0702994c42922454c760ab921ca62f01941f447bf8c4e044c17c4727841e0432191c0570f6e1efc3dc876f0e4e1c5c191530985c6169261bc5370a660cbc61b801d060d1dd610f87748fd711cc3f542398c5a08e2947d323251d4bde2ff9316a357081c8d54751840e1d4239ac2e30e6932f62aa8cbc85e7020c17945938086164a667c03b199d016e37a805aa4b3080c92c51f98e0a47e28ffc20923fd47ee2bd91faa5e700ec11452b9807e08a2727c5571c9d335601c8cd4a49f035c9275211830a484291cc2092471144627e8510a4ef0a3495c51a182c24682461c677118530d61388c348c57010c31544638cde118a91dc385261144460ff923aa16f084493b486d84024442429c3a310d9086e10d88529067085c419509d8e0e4272242c4852655259e28390b691bf237c4b3838111f5237e1c1838711bd4b7e978827305023a3295dc4c50821389e2ab80431c4d4ae62b19180a52b15ec2be86f0a4db19a41955265854e33ca054c0a9014a0b5a924c023002a04240de80cca48b063426c434f81020d3c96d523d8a8214e42d8523180da0f9a90bc1e903c6070a8fdc5c50ac215428edc58307d146a603481f6a34309141a1519fa5e244d613f828525ed44be2b9823a85e70bcc67e450b8a16037c0fb511d840a05c2461c47b25bd230646088c30aa144160ff8209040a270a881c20d040a2b6a2fec5fd0aa143ce31a8662899b02cc26684108c2f05e40f58616a19705f486550e5840206aa865c201035942d60ff923ca14b1bfc96c4efba36a0b9c40a87b3222d396e1d28713102e0ff46434e578dfe081c93293009c9f0fbc8d44e4b8fca1152723c03f21ce08a2719c7f11089308637f8c209af31f243b54759a26a4512327c27d0ab235e400593828b2f11cc32745958eb2127a2c9c5250a5a164c8d083bb0b2a485a2c9c5250a5a164c2cb93309c5f4cbc1144e2784f608a2711c04326f5382e10d82bb10a5381e39387ca8b4f4e7c2d344b188da12c2701c057220937f64108713221d37d602b90b49bdf00ec4014de58ae6015c138823a9bc308346ebc7071ba7450c1cf4dd1a52a108a6e4c55707ea09f42d34dc7808e0a246e1c063012508b62ac822c8fd718946aa90ee8e331fac38c4dbba2fa1a223acc7f50eb136a631386509b47055c6cdc2070df2365e8d685149b1b141428484b89b17015c3884d7d8a12142c68c4d738ad245b26b3c5691ac7121c1de4d5f8a8a11aa6adcc8f05c22f826abc8490d1135568cf86509a8f052c0e24d4186820d0c17f8d3f848e154269cc48b063534d669084989a5b1c141cc4d29a38e1832693d2270d6d34961f383e5002214cc8614d23857608ea690c3b1225d0c8e2d283230109346603283e69a1302fc0fe86f7070e0bac8fd926c9a0b199c0ab870106ae0e7c3d687450fea21240ba8d01893e0fcc3444cf38d56065c1be4cefa48a3bea672c68519bb45f428a41a1843e0a4a0cec06f23b5016e27e864b0a2245f4342400fa3c233940178cf319ba15748f0846d19de333c10b8625075220cc42b87630ed61da43f2873d1052115c22a90ef0ca2193c27f81570342067437a86930cce1ae442d885f0fea1e9c24f84c3013a003c02d81de99ef017411d4cefa3c201240278cee99e747840278049022a33be2438e7899cb01242438e8a99bb012466e91e099c3187c2f2853d1b3d33762438edc99b304f422b87e50e6d33560d290ee99a31a7c26a4ccf834a439c87c4cc98b92103a65ac5d5082132c628b843a995f13cc0c684fa995b063426e4ca384fa4d7a643c57107e601641eb4c37865e096261ac57325711c568658714977748c437d879f0735210633b92de8fdb14d4299842707d21e9600d840e8c5700ec01a8e668c470ab40c983768473046c17c823921f1120601f836102260a943bf87790f221d8c17c852921f10bce1798cf485eb097c11442f399f60c3c021855f21f21d8c3bc878b09020bcc677876f000233dc18f826105ea0bdc29686230c5a08f4684805d2676340217ac2210002002c08d823d1a1215b42b983b10c6634442b185cb0aa10bce000836105e60c7c1878cf685e70bd4179852f001a0a92240c4951a1902662498083013211b431580430abe0c643d28cf519ca33ec08990f90ec61dac3c5873d027a0e0468682f9090218b468447a58f4a12246ff47a58086157c87c876b0e7a1d8c3bc87a50fda30346908361228a34c437381ed08f6122426c8d748fdb1e2c2368113027a)) (q (ReplayFast.packedGroup 6 0x1b24901824515bb2ca4a668b030e022b741c395211da52ca697487032a46540c59494012a0d4ba6106951716261c04974952594e2506c5705523841a4fc4a6b94e0864f05541934b2998ce506c5944b1987062c625fac2e117e930963b78c3496273094589941b183d5486170938115322fcc9928bb29aaf1c046ab551f81b601c2a8ec059221300d48844edf8e023b7a883c035220e0892a8dc06b2981546663183571575545ea6694e128363282a6bc2e128362fea769d4d71da64e04a8ad325183d544e8d092e6aa23173c159550f841e0324086550d8b060f929c2c1e32709542e06d816100e15416a828adea9bb14cca6e5509a702532aa83c2e1175d2a2e1708a8aaa0b0b8454e550385c22a3aa80c1ff040a29c41708a62a88f210437484ad288e0a54a42923d0a7642eaa7fc29505360d6ca6054fd80de476a366c6e90d9953eea7d8ad88d9b12b436683b10bf953ee1708a98a9f312e4a7bc6e9095a1b341d8917ea9d3181ca6f94e8a997532c62e54f58e021c1463154f3964e53c61708afca9df313c1708bc4a9db315c1708bc6a9d715eca74c5850529539e5e782e118c5539628b9080a9c71584a4254e1960e0b845a04b0396062ceaa6fc6ef0dca1bb436f9295290a537629a8606a9b70b845db4b0385c22c0a975c6ef0dda1ba403884ad07624baaa48c5412921536637286df19621b22a60c6ef0dca1bb436f94c0a9af4e0464d54d58b9a103aa3fc1ff28fd534e841909b07de4232a68c59b1db6422e84583f12101533e06f843aa99b326c1708bf2a9970b845e554c98dde1bb4a63c0a7014a07daa62c06907d14fce33383c927e6127aa61c63309a953068b1825aa97f0bec8ae94bd83d20d029f1d3e3097152ee011814ea9731bd428a54b78b1e50baa5ac357283534061ab8d00a9330d5ca4c54b3a1624c823fcc7f90f6152c61a8935ea95f192c6ca54ada59612ea366c6cd095952ae2c7937aa6cb0c0c9b254a9868e0a428bec35122f9529e0988d949b7714443338dbaa94b160c9c954a38af616caa50c01f07d1527e0ff8387226e1df4a41549d8a7e15143034d0182ae199c1028701070e44dc90787ad0fea212468048638a06484434c8862a79307ec9e4839aa937059425b5499826a08141c3913727931eb43d887450eaa4f226cac1550cd23652a0cc65f283149d61819274a50f0d0419f816104ad45f6103851122fa1bfc9435497826206a2a4ac51727f5524e10994810096022c9d354918a8e181aa47c18b291b0bec1bd548b843e088c19f5489a2fa1a1a9e4d3c902e1218e3ff8862a90f145c7a654858af616c22fec6010bf950f6101943ca9071bd43258684a9031bbc37690d1029d437e86f911ca8ff1bf432583870d7a489c1cd547d831645723c9c793280551ee32192d8a8f3166ca0a54778096053a3b8c77105f151d611183b10c7e1542943d40125ae4a1c9bd547385fe0d02a38c045012546b61038135235a45eaa37c1571cae4b642398d969f773eec1f88fb48f27199c3f887928d9b117425d468b8442087c9ac46878d161b34343546d8cce1a2296fd2df04fe4bc2a35c18d08d151a637c850ea8cf0e0c34a94658c961adaa31c0eb03ed518690887db8fb6493aa2fc4dd03d212b21a7c155069d517610381552875516e06b87dd82b61f72a2cc157241d515e2768bc4a8ab08bc149527fa4fe4c829c4c35727111f761e4866d0fb9116e25c845b0975514e13b825f1d25514637c921ca89f0554a26c3872775391e08a8e46a8974c5c14a544988f212b2a23c6e92726096c03584ac88b7116c4205445850609a413a8f86a8871bd432586bca883018c047543f86b650e2274c4e923b950f603f941c9b2b3654342528d8d2a4a32a1dd1ad233150e617d90f6a86f05941a2543589ba11dc27d543382b61272a18d21b25ad50be0398294a30f461c28a542d847e0a4aa15c20704062802a14c6ff174d509e7038084a6bf166c9af482f8c1a20bc345542585f60c62a11c73101e91f763ee8424a843111c24e541f85de4572a0ec157280644068808174a8370e1c9c0541989e21b22a0bc35b063550561a6937aa8270ed47895411847e503e1ad8292a807055ca01540d85f64572a05c1e9068950260aa926ca80f136c26a819122b550162cd820d269d500e1e48667093d500610392e8a7ff05540b853fd8e06143a9fdc3b5026a3d829fcc4e109b54fde28b86c8a7eb04c41778318a7e7076421253d78b364f5a7d6c3f507e63eb29f8c59b269d43d62b890f4a7df43440b353ed8cd20d44344534f8e064d3c28a5293a52605c29f5c70724394fa609481f6a7cf437c0ba53e58e064872967d2cf09754f8e23e84aca7c315e41ed53df890e123c23c8f75022a425a9eec03519460fcc02c9106a7b705d486f8684a7b305941a153d78dfa2a9a9eac043045103c60788762a7a7007404753d1841642f628a90bd01e933de2bc8cf6a79f07fc9e6c387226d4e9e9d3810ca7971ffc3d551eb824e11a20d8c17d23d64aca0d7c1af039a06c20bbc68b109a1d240b9c177039e05ca9e4c1d503554f1e1f480e505a54f169d5806f0c0a476a9e1c49b09714f0625d84b908ee12b29dfc18f21594ef614082671f0d4eee380920ea77301ac12c53b7a76e3adc1358e90a76f0a0c1348fdea76b2a141a58b60a76709fc1338e7ea41f) (q (ReplayFast.packedGroup 6 0x29665978a58987f0b845264c3385be2a72611c2df17e1306e1708a0c97672ecc73082df17ed2ece7308a5a96732ce417582e1138d2ce64ec82df15352cbe1708a149607005c01280cc95c32f2c16f8a3495bb00446b84ad585be2f32567c14103812b0e37286e928bd2ac61c381b0954b0fbc2bb4a8b869a29924d8c34d116902de30d80b68a171ac440d42a18696253a0edd0bb29ed02de2e294e313622b0c56e81db05425414064843529f61bfc27e80df085226c4107808b0dde1b942f38a8b1192232c0c4820d0a1614540a88165217220344048acf016e1fd4333849d26c6206c2228ab109ba1a6456a4a8b83b610d458149b18542032410781db0b8a2b744d8949129ba511c6118189165e54142f394fb151613f437f8aa50cd208349c08515101a20240e3884910361a143588ae109e212ea4d8cadd0542032421a820f01125304a7186e5052626c415b42a1a9c6171459c82a1086a2b0e3038585281d0a8659c821303b62b742e28107086a5244a23860718462ecc56f8a9b1586140c06b8a712a02022c04486e5056e2c4c886815126c62ac41c0817b05424ba25d9cb390b8a10d46118c1a9673076c56e94e30b8a022c04485e70dd22ce4a7d9505041a1bfc61988c9119630fc1a3839125ce041ca278293156249fc57085e329be1bbc37485fd28e6195c0f18bb2987f29c4a0d8ae127020e041ad94bf156130ce9f8950296732ce421d4c23868e537a60dc1db0bce2a2a59ccadd011253040ed94e3167229c456c8293068e232c464941b15c2178c2fe938107022ac49df830322b92ce60ed8b038bce53eca8194052a092a2ea81950526be2a2a0edc5c515ba076c1098b03019210d4a4894dd288e0624597c5e509de071a581c1db0b8a10d4581835b29bd2c0e0ed8add011210d4a7194c105260d1c5818c1b0b8a02240458107086a181ca2394dd2922084c03986e50bce0adc589910d26c605449b385e527f22cbc61193ba965f2ce45828b1f165e13fc0c283fb2a02035c6e84c2383f605d43a087d907022ef461f924f1865306ea4880730dca2d045fb8c2318fa07ec0aa850301ae48940bc817b188e0deca99837c9607076c56e94e316060224a608293068e1714044808b020e10d430394472922084c03986e50bce0adc589910d02a24d8c9dd86fd2a020b840ba8747106218342cd94f307022ee2581d4e10b8a076c56e8107086a181ca48821316261c145814b138116022437282b723164434a99837a9607076c56e808929d2041c21a949129c65304149834700e61b940a881e9056e4d8c90782e107022efa0edc1db0192083ca7185c50dde1b9415b8b03291e0d6c8c595232a22537c14990ab25964f8a581c1db01920adc1078add29c6022437294c1052626c65fa95232959076e9f28b0315ba538c2e2808b011201cc37489b10342537c14986012982041c0ed85e3297e0adca8880272a5615420edc3570e021ba458989b3167632749739501070e44dca2793bb0f5231040ec81d503b64a32589c6e926f20d0417d9473056e544401385fd0ace0c6c09891aa93634f9456e8b0300e60d1c1ad8b13183626c44d98b3b183e54040aa817527761d041c08795188250249df941e98372b740398b0327ca0d1c1ad8b130e02178c0398107056e4de4110843b085a48743668c1a96271c045898155273a2ceca268c9ca7cb2c0c56e8b411936022c044807327ca1c1c10389bb1372538c2e286e929be0a4ca6092e7289e311c8ca8381191a49fc65085e30cbe54842fe544f85f6188a9f2cc9b0e0e0d1c1ad939d18454de60a8921c96072b74a7185c501121bbc3728b03041e032415b937929be0a4ca60948f2a46544496581c727c72ecc36383fea6f32c0c06482b7041e2b7403986e50bce0d1c1ad8bf5231605449bc92c72a5d4de69f294cc97eb062c9bc837a96072b74a7185c5011201cc2f386e929ae2c0c2f18bf50342537c14994c1297e041ca9682b697eb0d1c1ad95312a5d2ece15b831301620ce42854b0395ba0224a718b03052653042e294df0c021ba49c985e50ace12e425d816527c6505a581cadd29ae01cc2f3834706b654c45fa82e11606513c5d9552fa9964d7ca97553384460ab418090acaa6308349f892d72a0d54be1708bb2a9b7159c2f254d795ba538c2e2808900e61ba4a6694e9041a041ca6b85e3056e536ca6f8293298252fca96d511004e17f4a95c6572a430bfc18954db8e060d1c1ad8515101a1d1496d815529b5535e56e8089299a538410694e300e654aca6b82932a42530417782fb299a144c404879d05c22fec91d8bbea9af0d1ca6b552b8e06538c2e281510a26487440683470e8a0a4c0b7951b067204c42f28567062d4fa637786ed024a4fa2a94c2ad016d462e37786ed2a22548c8c553bf83264efa9b1c2ad26c5549e382839aaa4702c4a8854dfa9be181c2c28292aa431ba41a094c10525545e1118129215953a64dc82e11265511e2a185490c0d4ba6380839a9da71b1c27a848306312ca632f86c895bb171430d8add086a53a2417c59b0dfa20ba56ec4b91652186ca7193850b8a179ca74829b052a037c216821f045e543c36685e3068e0d6c56e4b298186031c06485c50dde1b9437686df0bce186c080810929d2538c3008435085a0a6c14a84b909760d1c10f822f288e11ec1d88477024e) (ReplayFast.packedGroup 6 0x13f438088a10dca1b7c2f386692146486c32b93652326294c513521ba3f62882851c207269e163c51042bd81de076c15b8221016e2ce44508bb3188e0af452c821122b2287c33090a3144e486610283832895456610881db0b8a0adc37786e50dda0d6ca4782b32a4602b496581f70bee0ffc2b083130672503a851c0b701de2ecc59c81db057a29641088c47056e08844508a1f0cc2428c2fb85610706486a330c6e517ea4d948fd918a857b311c37282bd291e1984513913b86ae1d0e1c193808d6b052c0e44661840e179c89d450b8a6e17da15ec5e7143e0d5c334850a81df1d0c0ed80b711421ad405b8b39057a1d0c05b8bb305d64b1c1ad93e104062284374835705be2c145de9499070e2f7489b87a90f3a48ec33082ef026203ba898c17b070a4c6a077d0f706822cbc0a8850101dd0af605b88a10e86076c15e86b58dd20d6c15b948b27c217142f182b30026008c9ce921923f50af605b8b390e86311c05b820517661c041ad93e113ca1ad44f78a17144e0d5c89b879f05791ad605b8bb327ca0d5c05b835b27c22ecc37486b4857b05ec34a85e70dd248ec91782ef057a43dc1a08b2f02a2140433391308cc31ba41ad948b24760bbc19f8317048e198432c91588d6b428c34a89e5040a1c0489b87ad0f521eac3a2879d107a48ec17786b50682190c0a8925f062d508ea59922ea82b1c04a534c3f89d61b223a1d423016e2ecc59c8a1f282a50c4a20940105be080c0aa83510dca1b7c5828bdd0e0202fc09a911d1b2a1d0c32191270d9249c42708c3ea88302dc5d98b39143e5054a188203258e0b7c5828387289550c62f3835126be2b52a0ad441016e27bca118b39040a2ecc3808a1f02aa0d44372944b070e0e046238a272802291409a911d1b2a1d043a486430f2a2134a0492e5282a0bbc117858f2861512e33483511aae163c90d5441816e2ecc50f8b3906a2179c9af8c1aa8630c641bd8295008e047c0a7521b82aa0d4490d5423a9c602dc5d98a59167249d65108a1e9867195c18c4a1f9866287a769c6e50dbe195c36486e924ea0c0c7698640a83f0b7c54f51dd89c647720edc61b03b5501639f882697af011406649e587060e1c4f24747803a4b9a0eec77d25b1076e0ed921f016e2f5c4508a590e8e0772912c4ad096d1d1e2f186e50dbe13bc36486570e8e53fca75801f27f11d1e973843f003e17f20eed40517ae02dc59c88a1018a032c90f86e5244a0d1c1ad82b518664b0c5d986690172179c17592c70dea2b54101807f24b21d043a3873101ea07740689327177950165eb80b716722ecc90f8c471142031406586e5244a0d1c1ad82b52586287c0aa85e718364d7c513838324374c9490d93baa3430bac8d054018dca1b7c594c4eb16514e761ad940f048e154490cc2ff24314b4e0aa81750cd21b9436f87410e921e5442694090d0a0bbc32186c9273a0c62963c2df17f1468616f8bdc97af02dc90f8bd69cc329141708a0e97af2b7465494fe8bef17142f241dba43e2f5c2fc8e610bee082c0ed86ff017214544078731234201cc14d51a1841603d48d080d301a20d5c54851a1841603d48d080d301a22a4290cc311062619640a74e61816e487c0ed85f72432032c06292250536462c1d883ad110201cc42083571cc1486690f85f717ae076c05b8add0a1a085410680b929fe462c039804527c20334a6485e102a24b1c1ab8391138648644e552c7a58e2774a0d89c29cc34b4c44c45f786b62f5c2fc85f70a1a487c05b85df1cc24b9c98b801f00c253e2730c5df1cc20a528d0c6ff0a2a4b1c40781d928452f5e90f8bd7016e22848d080cb018a48929fcc5c5251b178c2a8522583421ba4a89918aa3432f5c05b8b3903b6143490f82150dd2462c8d081a1114253fc6528073008a00b4a64815106ae4b1a8c5c29b0526018ca60513ba7e2306a85ec83d0d65294e89d8a528a17081c37f84fd188e52e467288090a164e025ebc34703b602dc59c80b9251a2f5a619c2eb23152f5e1ad80b7243e076c59c8a1f14431bfca18940093e34fa401647dd852617d6022944083b702dc0ed8c3313b5076e05b8bb30bf2487c05c82070bea4a8c2f089f10df2076c510829a83b717d490f835b217a032c0628bd7244a02dc5d985f90bee14342f387dd0bbe076ca7e944aa17b02dc5d985e113e21be42fc92a3040e487c05c8add29fe288603990bc93e30b7c5fd45f5840e02dc5d985f7243e02e437488a51432228c2f08a5f0bea0a6c149804500c6096c9f09513145203141c1921913e117d62f085f91482035c38382070bea143427e86e506b628840aa93f9018a103c28a88090fb21c74927817914aa136c27384baa7f30d1c4f8941b14bd36ee37f8dbaa7cb0b844f053e3825a11a22cac66d0792056c2ca53e18dca1ba417d94bd06f54e76275814ea6f301749f052e7808a023a946cc7d15a939862fc821f29fa546ca7c4a1f9cc2287a6e7d28d06ae373a946c9db06962882556c6930d2a2ab25ebc2df12691f7616f92a3176e2f3c5eb87dd17cd489616f8932a43f1864a71521d85be22ca8c5c2df176939861708a089ae30f7c0384c7d8dfe01fc90f81d927a1311e50d82e114b930fe0be8bec95ab0bac56a4c238eaa06ba60dcc1b146d2cbe5978c3f142129666118a58965f0b7c5974c2385d6308a597c2eb17c9))))) (q (q (q (ReplayFast.packedGroup 6 0x183aa0cd3a923a1501e5738af726be2bd2532ca6524e9398e73183f51dfd4fee806900307ea3a72736c08102e939a673483ef1cd9423e1fa83f1211d4fd62d0859f19194f8e2d0859f15bd34161028d04a753471c53451eb802e47aa9cec1a50fd54e36a229453275148565a782e11725452e050855f008648527e3c24b06b939fe73f835c9f0f156c7e34e8f84f23a3a6e9c31b1ba60c4a749c31b1cff0cbc18c4285850a3a4c7468e7f04de3a0a749cf8704f609847494f87a2963ada142d38d050a09b413c8f86a71b4e347be82711f494e3613e82631fbd452e1328e908e3711f438d4ea7a2963a9c9c68e80a2974e748a58f7aa73b09f41318fd6a7273a9c13d8e80a033407c239847520314e3613e82651d1d4ca631286508a9f17842a7457b8af64bfe2b085b28a9f17142a78101021210ec994842d01924bfa498cb6f07022bd2487cba105c22d4a480c90105ce0b744984901921e0b8448052ff8dca1b7c97f86c926c7197c25d52ff89921b1c05b848b08ee0c6c1ae92d3908212e28f5c0290446462e0a783188a9f171405b86e504265004538865d0d8e195c15a80c701860404994843525a6153ca0384d50762462c9ac944723d5153e15a8c4525fe1a2c9ac85ff0a9e4d3e42084b6a5ff030c06385c50dde1b9437686df2922511c303916323d612da751d2ff1d4e3a8c1f78ea0a5ff4bfc1f983f5202d4bae5a582e116fd4b4e2c1939326b2181a885c381221548365428b93292a2bd28f5d0bb25d527c611189f08c7f18fc9f1518b843e517a264c6ef0dda1ba425984f509924e34561510b82f608d2264c1e9096613d426484aca1cb12ec803d44909713cfe09a81fb1baf0d446ca4a8b95164d3a3a8c7010ea20e7a6abc6671aad2a2e1ab8a8a988b1bbc37691ea854326c41504c159ee611bc7b04b4582fa439205bc0b70bf62d144ba80dd0d16181430186e90192543c21d82b70112022c98b84ef0552305485583b124492d166eb80b70d1617ec37482b7059e0aa4622835b281e0d0c0ae8b4505213cf6382839e988b02dc2fd94e3016e375c15b82a70d16180c15485fb0c0a03749d3808b011230542a5802b060e178c99682cf05260d1c21d802b274e01cc2f38213280252049ce83190c861b1c622897b11c622ec49f86fd03fe4b4a4d8c35713613be633483289baf02dc06e868b0c0a180c2fd843b020e04242f1916d018e030c15a940126b2520411f8241182a10ec37286df0bce538c9ce829b068e145c3648643188a25ec47188bb127e25b438281ff2899311641788f511964fec4cb4b1380f605d2538c6e50dbe4fda529cd390d9102de2f080b692eb1b9436f941892e73cf479f41dba006401c20a8ef8816f02dc06481db056e178c10786e5188a0224a6094e305262fd4885952321564b2c27784ba816f178c05b8c4500e6041c538843b12e6076e15b866103b6294c013951092e729bca7185e723160d1c4b98dd7241a26d44ba935f129129c62f18c45020e0adc330810b265a040c0458089016e1714372843528025274a4886072926435c5388b13221a4d8c96383190d8e33ba622c5c529d6181c21a94e329fe0a540358245188a12e26e9c121029d29c6374835b2916294a4b9c3470bc625cc2f38347222e374c538497394de179c9068705073e1eb43d78a710e8a1e5c418860f0b3625cc6048ab90bfa0554a04865727ea05b2906cc9b183e2b6438081552419374e1a38a6f0e02374a78cc3f11e31517e2c28550a3831c0c8e0544d826a3652938c1fb24e1183e382860ea8831b4c1b64d4186b6522c6a04d3f86b6522c0b293d928e634fa622c21f0b0a5304303806f0d9929c63d887af223220c48da8c9b14d31c143094a65840a07fc5348a7126be2992537c20d040a07fc5374b1d988a0e0c1c38b1c988b31141c08b3ea86312ec22f84b8a7d30a9c96153e7854e0c0c8c1539d919e25f447c949513314d3e58a834b14e54b1e9f48306a4eb08140ff8a72a4370c1c18c51ab8c06312e32b93f8982b1b94374802d27f2195c1828319024619025a2d23d21590a8615088ce96432d141c1838716412d165a2838118952b2e565834b18294566a6e85f699bb1bfc66e90a4a2531734214840aa2171bbc37685cf0566548c05681f6a1470bac963477d84161df284ec201221648ba52cc64b2549288637d83832422475c990477d817e44a23a8c77d0d0d198611082b6857b05f43a841db86b64f82077c61b03b602dc0778bb316720af43308a2114b2084441584ef038e548c15b4a218406144440688490dfe228415b822114a6287c1a894ab1441289e0ab93e725b119860778a27042202dc45081db22b20adc2e282210cc20acc00d85f70ac24cdca7f4a27816e2ecc59c835701de076c2e282b7016e29645d98b39057a289c85182b30036088496386ff04062284374909d143e0d6c90d81c9215604c4a3991fb29fe01cc8d5521b816e2ecc59c82bd0406296451392c7213a287c2fb85671a3a505a84ec6ff0bce145433486ff09fa203440488151092206c3d986850d624272851c0ef03b60adc11080b716722ecc45086e526ca523c8fd9274944f080c2f393f115a90af605b80ef167222845d981db056e088415e8a53143e289c52c8211105613bca9181c694a71bbc37286ed0dbe0d6ca9593f923f6458ca074a27840e) (ReplayFast.packedGroup 6 0x558605f8234aabf1224641555da8ce556e1a6885b1092520aa4fc34d293d49163188633248955660cb86ab06f5555e29d854d0cc555565d18a8316be0d449ed5545875e159caa25553832200b2870c35121c15546914839aaa9f49a41cd4025804a1542aa6c1f10959481e2bf84ac98ef065c90346a78a0613fc63b46a38d461a9c2a8554b88da12daaa4c0b3082131a628184ff09fa31cc2578c68a977004ca5d4c798afa19bc2a84c7798ee192c63c55478b8e172426a55458b921542aa1c47923c1550628184ff0146170c202553f8c4a48143f2883919794ec600e814ea4e732940a7520589fe140431284509977140c2808cbaa34f469c8f7c4ff0a020454229509f8e264d0a7fbc05907a90bde31682f685eb157c17a4ff3806202127ddc51324e6127a7d6c5d9240932d605a8cb49d1301bc7444f17a13e096a74acff31fee0fcc74a4e8d9e3e3c5c1f983ef1cd64ec47894e879d0e3eb47dd4e898b160fa2743ce8d1d0e0fbc744484b8d260fec0be91ef109554f690891efa3de4c6a999c17b245e1e863d0931aa55b1574999463b82f64ab491746378c7618dc378553b8cde1bc431d84acaa7311bc7e055378ad2430aa9accc921ae54ce07082d6aa6311fc8f0552f8b020962a96c6310c5e1bc2a91c28901295486145918083bb082438081dd073d546e34986b2aa2305040a3919a968b0e1c5a2550d8ac216c2a82c39f03b21eb43a292b4aa0708241a5927b24b14a362ed928c81f7082407d530b841201f417280fba61603eaa80c2eb1e795016a02813ca9ff055c3338701073e1eb43a287f51092447498084730d094ad610192b4a38b471479e54fd8dae18528d0c357222d009601284109aab070c05c8098900f156c40386271aa927d64fa8b5505be280a730d1a11cc15246a488b76a9f7161c37854f9a52a16c2a7bd4d90b6d53ae2c0829098372b5460d49f585d60b844fa54e3833a0b64302950ca9c34c8c016919b00c60b62a6fca0505d62e9a7efc25f04e63f7a048c017003e0242829c20907393af6829906707ea3af2a6ec6e906851d461048750a9b30a44a6bc5810b61533629f85b0a943150ca5051cf841203d48e7839aa96714fca6254ada03640b423a8f40a9470c6c1888635060d527680d83f51d4952465ca859b172551ce6d687cf8f9e36faa23d01b204e11c47a0440b83ca07ac064932b159e051c986413f8ba2102a09cc13f000604e2a0ac57f0b65502610b826300ae36166c28224a7b30a2c2db4ae595ca0b8457a4ae987062ba29d5ccaf265613ea9b2c5690bc94cee5b3838115d54b8605a936725c200b25a1c3831685243ea56890ea41340ac81083ef203546ae630838716493c061708b568b9f173c99d4e5b8ce251ca6e8c351281133962f99208988b1a949b244e98d3e13a2529c67727b1118e2c593aa82bf057c23146ed8a0637422bdc5711cb5153e37a8ce48993158467040b7816e15ec26480b70a9e294ca0084b7086a145c0838103282a4b242e285e10bc64cb466494d90cae153c5e680b71da64b2426486ef0dda1ba415b933b27b23c04049802122664ebc8d58c45032e5442780c0b7099221942a78ed3003246aca2390a91e0a3c041f78efea903403480183ef2009511e4ba8ceea75f01949d754158992084c529d36314a612ea9e2c5852789501e21691da8af718642bd53e78d8e0c6a9c6d4b31679294e37286df14a51dde00a801d012513262f084c8850f0a1c3bb87aca6c326844d48447132d4bae2e6840aa03f4f9c2ff4ed3802e007c0494bcd80ca476a532c2a9056d13262e280b70dd22994264865f26c60c2c25b8435056e0d7499d943692eb4bac17382dd1799132637286df0d92145c05b854f0dca1b7c364901f259229942e285e3099225d4245831904464d8448082b705663b4c2fe8cb0a6c31b9436f86c90992122c18c82230a9e25d453785e3203e02dc9648a650b8a0d1c2f3843b271a0adc2fe8ed30565132605b854f0dca407c9648a650b8a13241078bf505660ada264c6e50dbe1b242a7810302164d8421d842909914fe60239480a03f1814a6c50198ad24cb24b9d01912e6407a906c26520292996083854e8d9b0b741738bdc84cb3e441328fce8a9f186c2a7460786aa2b6a2a7c54f0d9a084ca648435293a500437484b70c0e13bc85b90ab2142171462294490959181e30380b70a9e1b3410994c9086a5374a51949d288e52449fc82850c0e02dc2a786cd0426532421a94dd0dd25274a23949127f2500425b93d910ca0ef42f3940729b2190c53294cd241a535c5d3520d905e4834542941516c1535e5ab82e12899533697594cca80f501c57553f98b0a4fe2a66cb7f289b07fc65346078d9a10d42e2854f0d9a084ca649401016e1bbc37286ed0dbe1ba4303916329b212dc1ae816528991c86381872127f9532606e810ca97b2c941c08c2aa9670e04621544da89a0d72a22c58504a93006a228f3c96232c441c08c00a95b0b741738bf0a71b378465389b29d4f4e3475354ab97020d5c53e54a7950a0b8453b5493968e0b845b04ca7a7523cf241bca690e0a08146538836a8bf0bec8c146cd8bc6153c9c2866108764d8436684b8a677161499d54539d3a40341388fcca0f30ed42cd83fb20f151361858344a79304d49e4543b840204d4a1d54498b0610b43035445a38e)) (q (ReplayFast.packedGroup 6 0x4bbe94d94d525dd4be64f782df16094bbe86b82d4a5c70b944ec52c1938a0bac5424a5ba9be0b9c1728a5aa4f729141728b929fd34a6c86b4fe597320b845a84fbf85ba0b945074f819f7e3e041358fb49f7f09dc12f8fe49f073e0c13b825f1fd13e0e7df826b1f053bd61358ef4a4eb0b9c16e82e5142d43ce8798310a4df037c06c840ea4c7189c17c4fa59fbe3df41358fa49fbf09dc7ef525d818a52ea928c5fb01dd067e0cf81110279388e2af8e2287db118c85991bb21ee0fb2880c15722024c428bbc0dd05b145d633b9436a20717442658410a163109c744501f996a46ec2064f87815e10ac2064e8f8a7e14dc2d8413f899604fa65cc7ed084e430c0088013268a0fa2625c41d190d1fde0aa87f71ba12b8e0fe80bf0e692b7e1a582e1194d2b6e0bd838503592b5e13e93dc958b0b9c1758a06878b07141e281c09567125c043482d8ac232e2283c2bb1bc90db64168ab301ba0b5c2e582d90a0e2b7c1b688cf119a0b9c543824323ee178c15a855115ae45d45398ac51d1d2b5e1b6850715be2acc46688cf0bc620b406e82d70b960b641738a870486154415a823f158a2b6c7c39380958b037416c838f0a0a1c2c21a8c4b05124e9a559c50724de2b7a30bcd8d2a59142628492508a0f17841b6cac515c6141c1b68ac501d210f2283d10315b620b48fa92c115650db680f8a7315c62b1456d90b122061be428a88090f3a083c41680dd05ae0a741c788cf119a47dc15480c92a1e2acc34a836d0c2e061456b8507159e4a0499550b1905a0e0c8fb8ab2a03f2b8c1c38ac515b620b406e82d7053a1be48fb9423156533669258306958b2b144ed8ae30df6082480f8a73070e45dc0d88cd925f1407e4ed82eb15be0b94543882d119e23348588ab30706407a858d3e9054e1a9416a82431f59407e41689db05d62b7c1728a8704121bec3868505119e233455990b107360d1c80f50b18f5620f4990501f871e312c7d682430b5a0a4a625d52d24960c4a562c50515c620b41c788cf119a037410982d7053a10e456f82e7150e47dc1548ab307062b1406492632a1d2b165718a73245e42c46e5486d8a6e1792416c5fb15be1814562870518962b8c4168a7324ea0e1c8f88ad724ca2acc97c9321017221543ce925d056d20b63028ac50bf62b7c4368adb18962b8c37285e727d22acc1c1882d05d6276c06490b714422b5a416c82d28322b5c10484e3031a559c4ed4e1f8bc6407a625c86d15b6145c30186e50dbe233c4668c4b0d9121b643685fb15be179c390486d90da49ec571486d8bf62b7c93785fb15be21b41738a8690db4b8c53992ef26b221b440a87b31016449c100823f070e44dc70f82b6a6930e1499052ef853a0a9c84e8ab2a5c7143437293e91566440c960c38325dd49ee2fd8adf016e49be17589daa24b0e0c99050df8c4a04549a450cb851a487c16c4f87841a144c405912710121e7428688cd0c120a84432834707220b8454e8e1f1d1e2a2c21d8605237647dc14e8ab302f6463c1b4813105de0c42747c0dd041e10eca8786050112022c0c48acf251d387e05c80c9151642d48658ab319b3499456b40fd822a333c2948cd881ef03dc0e880fc9c371bf43d687af109220c4a7e86889c2f05543ad4e1383d20dea11ac6fb02fa08d26f8c3fb1be1383e33882ff068937c628a926f098537661c091d302f64b026e5c6f7264136b606e935905ae07dc30193b89b1f44949274d5184c2098c74e4d2b9d1e3f3267ec23125c533a631f884082e705cc665c20524f52eb62e4841096130814a7f477b85ba1dea179c2f319d12bee9f781f68e571b8c25647298a8614ec2d847158aae3e1a060c03b21f21ca4060448386a62b7a1c4c5490a76179217bc5470a72179214fc53d0a6a16c211bc70102ae437ca3640d58e2a08ea043cdf11b5a0e2c1c780872ade172c15a82b319fa4e8c6a8803b2ade000412f82250ec61dac3b6873d0e5608dc6e5829f0712066c70b878b071e0e2c9b38e0f074e52ec18784831c3e384c2ae86270236035417b43899aa200ec1c7838b2ade4d9c707809d018203b4079933719950bc62b985a4853f0e3c1c5956f26ce383c04e8d2b034a0b7c060423787160e349aa830b0612384c70f8cd51a55021e6d68d511be20e2c1c7829f1b1e4d9c2e582b51c1e0acc67e83a7013a08dc043938e846f00ec000825f0716079c1c78d2b205206941128afb07062eb458482eb0bc22c12043ccfd007636b4000825f0612372c1788225010e1d8c005876f046d0bc667e803b1b5a000412f82250ec61dbc3c582f107120c3c3138e1e85e3000412f803b044a0bc4a048ccb175a03b499b4bad8ed61cac1c080c0871333f46d68001071607d40f3838f16920be4005912f1c360a3c665810d01e6282a14fcdad0002354412f838b071a0e3c14e82b70172020c04c8dcb06c22eb418f8dd9061e387c2ae8627044e1d8c3bc878b07120a7aa0ac561282955be00082bb1b1d516e102820913ad38be2f9945a8ef70d241188fcc88af1574717932885470454239862508ad03c607885270a4a1dec15140f1845203c43b1852b0ef20a8a078c0f1045155b623180e91d1155ae10092a4a36746cc88d9500aad3063410884e303891ffe3ff87f2aacf083c06481c6aaa715fc1f24195832a554aab2c6b7244e4ba2ab1d2270739) (q (ReplayFast.packedGroup 6 0xeac7b086f90c86080428a880d1016212441e86b30da61a4c4d586850d020fbcad28359118956961d58f611c463ca2ad1c3af076231dc1c1838711c156860ff87051561567e1c1895aab3b18b417c559b875a0ebc21d84432b33037c21855978df603eaacac6b30d2a1a4c4ae49878792339230ac70505c21852496c987273224b2ac9c98109da239aac8c4330bc9563e4cc84ed11f156364b684ed11c5418e20a9062ab1722f488fc3fb223d56264b28c771355561e0ff817d03554f5634986fb0d6d1e7e3cf923a83df07bc37850c18abe4f5217cc11b06c20be48609144ab0b062c1bb44598a0213fc22c5583816e4732709c2fb067e0cf43718e12a13f427c3db5581a73224d2abfc841134555f611f8290aaf7254c42089a4aaf31384a945577816e47daabac8c518ee22e2ab9c3af0762255463b8970aae30eb41d8815502ae267e4a48841133d55beab789b50e0626eaab7c6fd0dfe26caaaac8dd108223aaa94c3af0762334277bc6951ded411e82388e295b702fc56d54ff82961262a7ec2fb0625524e27188bea73318141d683af01d210c28dec1e903c607128abc3ab0762455c83e84731ec1455e1d683b122ae0fbc84484711ed1455e84b84711ee944ee82583f51d6943a61d683af0bf210c2857c0c9011d411e456802107560064441808f208d41860f0802b00420eac00c84391b2a220c471808f115a053c823c07f208e3b2c2388e78a08f0ec476c4d958872008400c808f117e10e42198943076a365444d83ab1d9601fc4624d95876a0eac1d78ecb20ee0fec449807f1179250e1d583ad075e0ec44b5897107f6424483b846f08e2111c84a8f6f12de2104150830f208d22fe0c6929c8ebb0ed41d583ad21023b2c0fcc3f320e1078647481f9031606344ac899320c226540f085e129f907860f08205117d07860fc81eb132e43a483089950eba0724098818d1326062c0f081790a9600ac01082f71286225421a898107f61c1485780d7124a53248ab80b7117e45dc6ca823f05120c1c18950afa15e1bb24a1c1f902f206344c984ff03d6265c8748943215e077c41a82eb14d143a61d683af0bce17ac2188980a0c31d740fc818d1326062c4ac869903d605e41d683af041a1c1c830899b0bc2265c6f889810862179c30291c105c22492830c38320c11d7606481f9112a1d74857d0af117d1d760bc820903d6250c0c6899309fe1d7439880b921d248e41758925132e0ad48de4943875a0ebc06880d3292507e694e899303f2250c4ca8211038a44ec01083ad075e0bdc219861f13020fec4b69093210e0fcc9cc8ed4a9fb266c8f3c2f7144210cc4c0513b917e08144a189950422071409890af03f24a744c984ff0e1639bc4ac81852276365436486e523cd365610283ad076236528f3c0b9056a17844cb80c9112a0bac39a90e9124a033c16b513b8e0a17844cb4e6fa2ba1a8418686c8928707e44a18e6f12b20ad492a4e6f8e0e4a744c98699030a22fc4a18207215e07e427f851510121ff438e91e71cde02dc44a82b501a2034c49291bb130142be1d683b102aa055ca6f4e6f875a0ebc06784311b370fec4c049439332250c4ac899b227622fa4c8c0e91cdd250e4cd88bf2ace22548578943026207140f28de105be48dc4924943875a0ec46d189911082250c0aa8d9aa15f07e41a5894305f60ad41bb41f9a15607240e3813103f2083c10888bf112a2654857895929fa266ca7f8357133153fe1d683b11b46264425686e327d2378416f8924a9fb265445f940d22ba1a844a1830d06961b2438491b3132d41861d583af20c142be1d583af215e41867849055082a4182857c1c704222654383820f112a07e4850929d13260e0c857899a9b2b190c4cc83571b2a4e2ca6fc94310822642857c699030a0eb41d785e1132e37c48579493930239bc49251158f3e4452a38c18702820712719c66706ae4c047198684a84755b416b4a59870629628edc79f279d17a62f48065075a02540498ed301ba011c8ed8e890b1642cc21a8e9323124fae32c84baa3b74a6c8ed82d8a77b1bc42678f00a5af1b1436086f0a313159c9c75187870a508a2f4c5e901293f962138cc89e0318dc2344ef585be2d2a6bec2df16a517a62f48065259251c477a80370c8e0adc03283e90b0e476c68c850d1afa042c081843b0c421bc41ba84a903ed3bd621b85e91dea0194964947108c601cc1e394a71e02081c96b938929260e445af93eb220205447f2918706853e0617d834496bf161c33b93348bd301940498047259251c423180731dea462468c918714a621942f48439294e3c04a4981550cd208143808f808bd32e8c5418b5f0e02081433481550bd255528c4c435086e243a7c0c5e927b53bd603292c928e23e042318ef5230e346421a84b8a30f0d748ba8fdf85f6191a7d2c1932a513e0e10091869e033c045d34f818afe462277bc20122e53bd67ef93bd1f493bb67c08f83082a3bb412f8ef49ddb3bdc13b8eec9c77105471d54d5899e12625e6c5f91799518e48682e111fd17162e285c70de14b6e0aa835125b550de44282df11fd5026a63946282b314cc0ac52c185ce4b029f7cb7107062eaa9eec2e514b94e8e15382b6a71f17fc2a885cb05ad4b8e9718a8498932ccc644941b191d2d0e2e285cb23992c7e5a18b1f070e31225a1c3811685) (ReplayFast.packedGroup 6 0x23c25781532b26239c4c1887712d6524c0a5807f130a3b5476c8ed11cf23b2c2018401089e11341e783d100820edc3af415388da0eac1d7815311c65634a49897107f641dc76a807d1c463ef20a9c46d075a01fc10e83c902a6563c768421d895e0ebc475949309da26741fd8ed482a701fc1018357283904ce03b8133136e234c4e083570e02054c4548439137a12bc4bf89a50b361e4c21a898e82a70bdc219898f11a625fca1e84af134904f606980d1125904ce03b8133095e04f410e83870df608ec0a9817d25664c6c42f88810f4e10d4ac5423b875e0ec41629573047631dc4b28d0112b50b161c386fb2566217c43087a70f660bdc88f93cf08660d5c4c5423baae6267468089aa843b0e1c37d83af0762449c3aa87ab10be4f3c959815306ae56220a9c3af076255d209ec6fb027a1d5442f9348827b01dc09986fb03fe2b6c17b934910c21ecc9e7843911020d5c4524133870e1bec0ff88c7136a0d5c1cd87ab107a04cc9a4895e82670ebc1d88c772566269a03bc3ab075e0ec4286854f026601dc0cd813d043a31dc27b84990262054ca5a89aa843b04f409980770df2080428a880b107a0e1c9c4932112c9082e1d683b1128221044c141818402145440a84fd075a0ec48758e1702ae55fc4a741538df2080428a880b224e2d1209ec13300ee153c46786f9040214544059127033614341d583af076204f44408adb017e22e463b88c509ee05f4a4b8498827b080409e88bd273210dc45988bb119617b49f8413d8df2080428a880b107a20243fe83af0762447c4628c77269222e203bc1330df2153c1d583b100ee22b40a5849909ce2314349813d117a0fec28788090fb21ff49279211116622e437c850f10161f5c1538419056d04f69cc88cf0a1a13f41d683af076212e4420850f116a202440786690e62206c2f38431019e07ac0f280df1102082c09e921d01f104f605c92ca80ef04cc37c854f07560eb41d783b1040e01dc47c814b0932139c28a89ab101a202434987450f2e1f6408889a31082253c4be834f122604f44c5939902a643a421889bb0bce03bc8e04153875a0ec4420894f01be22941509258827b0d3c0aa887d040e0e846f8924f07f6075c0bf81830842108c1e583cd0dae0d2c1968b1301a9044628693c280ef01dc3a2880d274101de099854f075a0ec40888076822704f4877817f23090446420956a80ef0a8410386f909fa11b41d083ab075a0ec408884990a2a2034404884900ee1ff496d817511ba21cc0a881d502ae054c2738945128e12b434991d9230a199440d840103021a14344856f08aa192498941118262052c0b8815511b901de10386f909fa0e843cb8077030204440aa86691ba24fb497281710d0a0874089855504e215cc02b803321de1cdc3b7878b102e145489782c5101217c499341118df201dc0c087f5040e11b41d583b111ba21cc0a5849909ce14544a3880b0fae044408a8033027a1cdc39d87e50f76115498890a528da393c324857b082d060631486450d09044610386f90a2a20243fe83ad075e0ec40b88da302a207544a291d9095a0fec49f86e9128201fc21880df111901de3cb820707560eb41d8807702e2055446e814b1ebe3d9c1f8893e80ef081c37c84fd08da0e841d583b1026200cc24c85151012205411d8111027a1cdc3c581810b3206140c182c510e61c4403b893e858b19a46e892630d0906061d083af076231dc27388e110e223740c08d8b25c908ee3fe803308da0ebc1d891850b3231dc27388e11ec2237499386891ba2385c97282c50ade044c02a8271047604f439e87728b330eac1d683b1128e4fb44b883f307ea41ba099c46d07560eb41d888d31382081c37f95550a2a20343a28797109204ccab5884112a625fc1a88dd125b64fb42cc92a502e2201c1f9906e8b33555437f820706a24b6c9f692a502e200cc2aa87ea8267234c10389c10dfe4b4c28a880d10921e5c3a2854f08da0eac1d683b11a7204ccab5849b1082254c4bf83511ba24b6c9f68599254a189c1f983f50ca241bc7258838aad7143425c4d39840e1bfc28a880d0e8a55540b883471a714b4e46995551382081c2a7850d07560eb41d8849902624e84406874502e20d449698952aaab0eb41d8815702aa55ea2a7c6430a9e234c4e082070dfe1454406884906ae4a9637f83ad07621a148528cdd8cd255ea2a7c64319ba12241069555254a22b47b083570a9d4a961d783b1070e506c95283570d1a1a4c26a88c4aaab0ebc1d888f9070e4a94346869309aa26aa493c94d0b3624fa48bc3ad0762245c42089269ec30eb41d886670cd25552119c5f3046533767b08643091222fc09886f922f2337446288810d26082cad352d986ae4ba496c959e99bb1be41038515102a1ecc4078731101620f440688490262072405c9179117e55ac0e28cdd03ca26ac45293d524720e0c49a923712c955ae37c82070a2a202c41e88bf0316565266ec207039202e48bc91bd0df20eb41d881c503ca0d5c9748cdd0d0a0e0c33284ad12b6226491b9239124d3d8623684892ad6052c7b055a3933a21044a34f61a2f200842a383ab00320eb47b08f691e52452c1f783f1105a023c73d556b88da1244ad152a5aad64a9410388acab473d6437c86432b46569445688ef040e1a4cad3c515217a202aad2c3ad1ed2)))) (q (q (ReplayFast.packedGroup 6 0x153e27883cb000a153a2b7c3b511c5153e0158019029e145c2a083fb11ce10d4823454187560ebc1d89077212211c47b745318e020d5c9e442a1870207fc0c08701030a0eb41d8884105420e6c3d887550f4e06ac90881351179108e0c08005075a0ec421145118bd6218a278c5e1135200144c983cb03020eac28b923d12e213961da844f8b364202211c6670cd2537a210c5eb0bda082c9cc891688330b841a6911687a30eb41d886670cd2568a099c0b7026506060c083cb800a12ea0c0c18108720604219898b000a26644be83cb29260f3c4d543cb800a26644be88a5004e0eac00c88f9019a02fc28b9412830300144cc854b0a7225f491e83cb0cc606044d594930a2e00ac1d58019075a534c0a79156830300144be89990302262c1e7c51705790f2e0c0898b0a2e55e44d5897d000a266415ec3ab075e0fec1da9076843b3b2c76883ef1db5060691e897d000a26640108019086a01de04785170eb90016002821d114a233c03b842313560af422783cb136a1c1c1e8898b01a64c141e7893524c2060447c43d1800a0f2c4da8707119e08744528203273224d428a83cf800a087445283cb136a01dc89c85e113750f2e03b82bd089e1a84162c70b16510af600288cf043a229410182c513164e6449a82df057a26d421989bb12fa474403f87b10e661ed215ec21d000a0b141e582bc858b001410e88a501a60b1415e89b4858b001410e88a5119e01dc010801909d612bc4d1897d011e01fc1e482c4857b00144678077084626ac1d683b10e0e4e0415088410832268c15e88f8843b001410e89b5079e4e04210886a879f00141e789bb043a26d41e88935237e113a1e7c005043a26d41e88935119e081c03b83cf05ce244c21090fd2aee113e0028077083245ba210c005043a26d41e8893500ee0a8411f841f816e45da10ec00500ee108c4d583ad075e13ac21a84af12fa262c10e89a287a3001403b842313561c1c28788090fb20f3c17089bb086e493c4c543cf80ee1c1c28788150f6600144678207073a445c1a382a10cbe106418982fb22dd06060be8180800b01dc2f0800484771a143438669124d04f61038d96800b001403b8443016e566a002c0770bc2001403b84eb095e25bc211899d134248f42cd813d004200641d7808f086a260c1fd9092827b01dc27584af12de48f411d4133875a0ebcacc400580ee108c1d683af0842001446288ad02661f643fe813d118e0f3c05b83d12b3222f21e8d211249e22e48fb88b2879f22b444080bf1102108c46288ad0222203c3988027003230840669239070222cc9d188b8827b001421088ad02661fc43ec80770042009c2a08019075a13ac45d813d1102033405f8d9f1d1904f645d8439086a232c45e85eb27e504ce03b865f07560ec4404874d0222231c275849902621c2c36486a1231e22e2088c6ff22f50016210807708460eac1d881570cbe001447781fb02221d044048133093204c41ab81708267108c2758511134d044603b84230842001447781fb02ae14043ca87f102221c740bc817b12ba50348ae894705de0d44936411180ee001424d80cf0972108c1d683af12e2500c4c294010861001603b865f02ae10843338501075a0ebc088800502660f3c3808357277605d488087410e8a1e5409e870b09d65004364868d0d4220741e8871d019e107c21889570702239a1e8c17d089d04f6479889d02fa04f438e4133800a044403b835702ae199c28086af08da0e84380820502ea4f6c88090e30e821d143a485550ae21fc43d69301073e11349948839107620a43b7871707a204cc2d083ef09ca14c443c843910f5139601083ab00320ebc34b881d0b7a17c4763903d19ee024c1448fe2826715c41d0857704ba04cc43a88170d2e20742f7896a87a31c0433385010742166c305881f0d2e21d429840058842199c28080770d5e11b41d083d10e821d143a487f10f5a21349809311089a016427280ed06ae1c04102839f0d0a1a2414185550ae20fcc1b28651107220fc41d87250e2e02142bb80050bd6205c34b881e89cb1fc4980844d2622199c357846d079e1c041ab839f0d0a1a24141855507e6194441d87170aee0bac44843d180ee197c0ab849b07560ec41ab911d02620f4424c444f82f20614470915d281a0bbc6e888dc86cb15541b2882288471394a94442180ee106627883ab0762197ca7f4417841e0324a6443d189d612e21e7c1fb0406220a0c1c3ad0762199c66e417f840e52e20a9c2fb062104ce9cc84371201044e1aa941a80ef01dc099815311e6044c4d384e7117d044e099807702a623cc0a589b7136a231c23683cf11e6190c46380210032044c064817f2656024c998417f841e152c01580c923460c64a0b830682270814321835709fe26dc37a957110f20e8444e813d2616242c18c941705de25246e887f70f3205fc0c187490f4e05d40b8803300ea1e0408943cf86ae1a4c1e686f50d0a42f442343cd875a0ec43338669133d054e099815305ed0f2e452898b01a256021a7c5f708610b161d68ed084770eac1d689a329a226820a9c3ad075e10cc0a9843911062244449949309da12bc44d821d1131054e219854b0a72151c2a083ad075e054c45688bb117a12bca4984ed1182231410ec3c907f6421a0a9c0ed086611b401083a1075600641d683af0762) (ReplayFast.packedGroup 6 0x82ca948cef12ba112ca239025204e0ad4186844920263fb417c8ffe84170af408880d5019e06041d583b10d8e25cc1e684ef0842257c105834d1bc10f36002802b0032053a15ec111079a0f4417b86c705ee0f441d883af18ee03540c08005075625cc15e84f528fa0c241a6900f201211bc80142bd800a00ac00c82bc87a30354002854b0a720f44331844a87a30ebc1d58cef01aa0ec41e8844a879b044406a85390a8e0f3420185e50846112e1d583b1205a409c237901a88470eac06a83b112e600140158019029e108624d800509de12d2201c0050a9614e42018662879b044417b83cd0807152c00280d507560ebc1d8936b19de0f4615a9183061a511a1e6c2f70d420ec408880d5000a0eac4b983cd0d4200ac00c948f029d0f36210802b00321c844a4870b0d920af6277814e84170eb41d8895b108224f20f0d05508de41920c1c6e30d9104461e582f7019e55e4088895d01aa033c0c083ab075e0b8448d9399247a255483c89568223044492a82b51055044617082eb0222060c9d18888830755e421a80d503020eac28b8943247a1392088c0270032033406a80052aee0b8401583ab0032236448f814f292a22ca06ac0cf03020014211895901aa266c08889970dfa0e844ca818305d60b8444a95771249060e1d883af18ee264c0c185e70bda48fc49241838a2e13fc1d783b1204a409c25f85b88223001406a85e11335035608881830a2e03520c1c111000a033c4ac86af07620ebc63b8993004e00640cd84f90806112c06684392b42265a088c005019e25640c086f50d5e0ec41d78c771326265427980d50222202c41e83872565035600281e0819f060c105800501aa0f2c06788e92926479c4c9423ba24a45848da420b8306060415e820b04760f3437a823b28ce556c4a4420b8302033c06a8183057a13c4a4985110c961bd434a86670cd20f440c2820a8a231bd4a33885b109226c4a4144f18dea3d84aae88dc857b060c0c0864b01aa152c29c8005019e198c1d58511057a22fc2b79082857b145c1d683b110820af2105c20b09e24762105c5390a8e0fecac8820a8a23060c0c0864b0a9614e400280cf0cc614441c1906a8a230eb41d888410306060400280cf09e60bdc32586f506be10cc288843928ce226c42d8861041221243d992d91189144632586f50a22260c90887fd10aa519a288c69510de13c63fe88550d65113e1018dd6857b001425a423b8d2a083452c4183819e0eb41d88183108226940c08005133608ec4d7886f088e20043fa930111a508ee06780051336035447e83ad0762060c42089a50302524c4db86ff0a1e203442488d3041a1bfc1ab946e8307033c06a88fd074226dca4989af0302001411d8953057a263c0c1844f137a145c830444f8dfa144215ec4ff03064e642198939137a0af437e88670e96234c21a955506a225fc95a88a8874314341e542bd8be617b44c78433137908ee1d783b10d1a1a6465689ae81ab08ec1c28695019e066c00280d509f2152c29c86630302009c00c82bd13260e84201844b019a42d421c8755132e217c6e5444b875e0bdc78d84331b35100e05f82f7087222521d0c23b070a060437a8005132a080493f42bd8dea0eac1d783b10c96425484c90830d6e10542388c2310bd08ee1c08005019e266c0c0853111a503561e583af07620354371851709a903561e580d50a2e4a7206ac3ad076207a42568005096d033e06795790795033e1e580cf01aa08ec150843f273248f40c080050742100c44a8925057a265a201c021003201da1d0c97b123e224415ec6fd15c50a860c08005075610d491e896b131226042cd83b529c908ee06a84f10796001420e83fb247a0eac1d683af0a2e41dc843909307de250c4b640d5819e13c41e580270032066c21c80cd086600141d583b107020354150823b112625ac4c180bf076a111c788423b87f648444028757231e04c428b854081ab06144c0953d1129033e1e580cf000a23a427781e0819f060438084f1030a1a641e5802100320eb41d8854f09de033c06a8805109e1664908886f09820544227884113620af43d68745074210d4219808f247a08ec3ae8473223a22ea1d0c1810e020eac1d68943117a082c1da820502ea07e49bd42bd83021c0400282bd1286082ca3c906113110af60c087010042006415e40d583021c04002802100320eb41d887b3096e16f442081511362035415ed399086a10cc450808f247a0e7c3ae8205117503560c083ad0762001425b88411362126c3a587b30f361c0427f83a107560ebc4a183b5057a41dc83e9071207e21dc45e820b0806112c1ae820502ea2c4c70b92e504ba0e7c02c82bf0af203522dec74b0f661e6c0c0870109fe00141d083ab075a0ebc1d884b70936210425689b10dd210c44a183b5057a41dc83e9071207e21dc45e820b0806112c1ae820525ca055470b825d073e15e402e8b13057e0352067c4f1030a0f2c0f880cf0b330f2c27781810e0213c438583ad07622014427886f089e210425689b10cca1b8c34286430d91113e227896e819f13bc10884ff0e16033a2bdc357040a5402067c1f103d6033c0c0800507560eb41d884b7108212b44d886e30af60ed481f81c5061e1b222bdc8bb127e081470b444f830200141d583b1076a0af483e8447130610cc9b0923d089d)) (q (ReplayFast.packedGroup 6 0xd9c47243258cc212041c382c307061bec0128547019222dc49d8963064a223a240c02512a223444df820502aa1c0433484810192229c192c2df064a0e7a240c0250446088446f844b06f20ddc4d6868d02f213fc119898d06cf16d458142318462254446889bf040a1c04974832589ea1eb2118c6610df608c416191370f5a1eac8a4822304421a3434a8379116e24ec27a896285870824102887f019222aa118c66101724f3c3d887ab0eaa20f411181af0902143a048c231004a152410f82c305ba024433080c911be20b4906409185860e2410f8090858708c401282b90446087c1108915120a130c37d85bd286e22147e78dab1fd63ff40688209034e0b0c1b387b10f52077c9938151064a19941a289028b7b198405c86fb019223540ff91ec8123024430f8ea68b6b10dc1c444c3922a0e0c482448182624bea132c6fb224908c601282230442112c1bc83770b6a1a340bc818b04ca24544a889ad11f60b741a481ff0462130c40287b3073e1c044df423184ca24542da895106be009411882dd0446087c110877b09023f3a132c22304420ddc0c585b506be009410f82650b7a17c411882dd0cc2183c3bd84819ef63f247e591450b86028c240877f0ef23cb43c88763061e182c7ec460f804a0b742258231043e35d47ea460b8f86204a2f8c38711b516f61c388d484cb0994111822106ee062c1bc868d0b6a009448185bd11b509962f8822304420ddc0c5844b120e235437d81ff04c917c6111822106f21a3401282dd0df60d2491483988b7b0b740ff922c8b6b088c10f822106f20ddc371940a8b33555c8f5455b81a603ea2a7c60f238e34b22a6c59f040a0d4c6004361a2ea12da0d3c38320a5009601280298d16087c94d822121da10fa012c221004a235c0ff8029126e1bec1c382b704ca02e4494844b034d099611082b7017206c20d3d1ed123100a62f08028804b151c48c80290a96221c104802512561c1c28a880b107a17848928936804b00142a6853b0a92150c00b81a709da13bc2718923218a24dc4948025070624741da905108660fec49041a7923a03b4111801f0442005c458808f00fe3a6475f83611d5500a62a682230052007c29d801704ca156c0d388d70632052c4588923218a153c495870b09de464c2348599110e4aa489f807f123916660d3854b11ad153e0d388d7125e09942cc88b1040a08848d9854e8b33088c2da41a78ab6150448c8265125e1c1411181ff02f60e0418c831302620d1c1cd87b10eaa069a2b7c69f0d91156e49b856f11ae0e1c0ff82650446156c9e687b10eaa0c6409885991232112cac389288b330e1c0ff817b034f069c05c86608ab7156c458456f84ca088c2da89370a8e246434a8383125e1c1445882052aa1153e44380c9056d099613283888a8f088c110958484cb099446b82230442460c48c817b125e153c38282b7017222c40ff8547034e449c3d5839b0ab70d5c4994265925e153c382854b110e0bac82987b10f5e1ccc418826505d6087c11082b701721844a5b80f684cb24bc44382eb0e0a414c3d78831043e23fc13286108a9f190c1118221230624641c088d7126622c41ab854b110e0bac3a8859b1239152e06486608a8f04d432f89228897065c2254541844608848c1453991fe243448288d5070247e2298c70101f5144638382e501f5143e35e86cb0d7510960028e1e87930f243ec87f1084a1b5c9c344f58cd205543a28797109205c46e8868502624bf2278c4a10339139605591fc897f186c310952c896b157c2ab8f988897088c11086ab06fd11265818660884749d44fa40fd834a03f2210c1650cee4f02201d27b05d60b9c4fe43d1a5824b8a1e7c5610bc90f361e68eb907e6415a1e6c3f107de3b021e5c0b70bed0ec610291c522390ebe2ad83ba875b0fcc81d43ab841e4b2a1d0ceb107de3ada17cc3f107ea411217bc51719dd0b2e28b8eda857b17b46c78a6885434f848fb4181816e1792099cd511a5504463da92130595035637286c8819f0fd47fd40778bda4702013c22f1c250086348868f1031006624e81d5230900161e5801907560ebc01080050a2e41da010c3af0762145c8484005804210cc06a83b512d610e444880d3019e55cc27f8181000a0eb41d8844708e225bc420893f1176080c0aa83510a2e4a4c0be90608033008406a80cf030200142a58539004e00641d783b10796044463b95792926198c4b4864b00ee10e406641118796008421980d5030200142a585390222198c099864b00ee009c00c85170872365406640778756145c03b4133935e0fec4c741118bc2008203bd083082a3c82015c669069a1a12010c0cf030200141d683af076204444b08c77135213fc010956f136604cc9b08841129a19a42878809005612fc40d85e72b3500ae0c080d502220084ab789b307620ebc067896118ee001409993610a1e203403b8797075a21044a6802b075641dc279947d05de3744465413382220ec401080d5075e033c4b08c77135200141d5807720fa41d427983fb131204cc2214077876a25ea010c111057a262415080d5004200644bd923d00ed0af608883b1075e033c4b08c77135203541e7897a805703540888005074226cc47a802b075600640a788cb292a25ea150c41d0541082e8548f028223035406783ab075e0ec408882bd05ee) (q (ReplayFast.packedGroup 6 0x160c1f4490392063d8c73d83f11ed5240e48183f507de39da481ce7507e63d72460c6750ce215422e8c5d10de11c8639088c09203008c0b3489f83ee12dc44f8167024e126247fc4ab0971238678588e11e0d23f605680ea91f7294c25c48f987ce4c5c254910d03ed23de5db834b153923d63309230919f0f8c25c40cf9d2a233c0678e96919f0fbc1f88e9a825f0c040974441a86211021e6c3cd119e413a479ce631e0923be2c6868e8d4f1a9c63448ed803e23ae0f581e50eea070219dc22f0002223c19d88e98b8a1542473c22f000207dc343889291cb09643bd868703ed06f600e877e836f06f40db81f68a971b942a586c891c7185c4478318919f41741fa8eba8bbb177438484bf0d7e233a470c3f51cc9237e361861691bb0a248f248db89520f9a46ccfab07ea3a1246bc35b1af5234e5478357179d2346443825a919f221c2a848cd8d461352390c0b10e41232e4648061011d23261a1857d0b61136e37384da918f157495c48c585be28c2460c12503ed22fe50682dd13f522f626981ee850f0a1c1cf48bb8d46136a45cc375056522de9d0911b234122d6679863e85634acc8eb918483270ac40c992348b2b140c2ca48b380d6019c0fb48b187ea09f4711481b8c4a206a456c555217d1ee61d787b90e2e453c296912a91574f14a118462910b06cc0fb4735982a3dda32cc6590f691a4605881f689b30d6c39a440d881e10342e884d88c631a441e7462f8cc622a43178631110922a6a66866280db363403645839b1a160a25fcd8d097d229e6c694088b8b36342e248a59b1a4ef2451cd8d1e0122866c692d6913f363457d489d9b1a336244dcd8d1b5922666c6953a912f3634a7c48959b1a531a31bcd8d0c6d224e6c68f169123363494a488f9b1a492a446cd8d2589049e6c681268d6f363435b488b9b1a4932444cd8d2265221e6c691628d2f363434b48859b1a43c2441cd8d22251a2e6c6868a9103363486846f19b1a1bc243fc347226a4b7c9c9487d8dea5192335c1ff0702553c8c7446b9b1a18dc235449d9b1a01b41f4444d889a19ac24e487b834a030243cc53f0a6e16ca43bc46d1c4521d63b287170aed0c8e0be8f8284c700d41318e0284d709ac1914873807a0eea191c3f50646214a279c48909e521c601a827908ad21ae2c085b28827357c209486380764ab2430c55d1b51217e2cd859f15ed216658c8b2a90ab0fbc711413d82ae04f2283c76f0a0d211e23486330d361b22282c38b0a0a1c2c35085828ee30efc1de801121f5127e33692971056127c316877119ed20fe26594d490770814a25454f86aa16742a74839870e0e0c533482b8cda50ca40fc293012920760b590de903704542388454903333cc18343f987f2055437647db8fb6447a403c1ed03ce3552036c06d2351201605f9120832f065c355948c88cf065c355930f08ce0dea400c0e700591fde06580c50cc11e0e2ae827b0f0632f22a1c5430b0215fc038802c8fd71bdc95945ab842e36122d4c581051a16ca292c5ab0a4a16a22c1c58329f51f662bc805d05760f6c8678cf68f87111c7194005800a4b823ddc005271d1ed600291888f37001494f4791800a4a32351c0050d451e060028c78832b00140ca477f800a53823bdc00524b5102e002840a8eeb0014a884773800a482a3afc0051f591d7600289f08eaf00146a04751800a34fa3a5c005277d062600281888e6b0014a894721800a545a2fec0050bf91c5600291fa8d97001494746bd800a4c3235dc00525ed17fe00285fe8d6f001494046b3800a480a34ec00522fd1a6600290dc8d2f00143ba4691800a2162347c0050d391a2e00290d28d0f001485c4661800a42ea328c005215900b6002802c8aa300142a846298b364c52313c387279e489c28746158b36183436b86808c1f435c80f92eb2a65182e01f91408be3167470d45c3800207de6c681f683df07b40f7423b8df608ea046c2090119069e37d81a68b7b17b430a42338466518a11ac387046916d600086168b33097c6a842f580860bd22a5c56329091526039919e8a8f00ec409453b8abe1c52246c48d1ad514e6106945a8a630824a8044c3800a0ae4012919a89030d5ca8a444b86ae3b7a224c70128f10d9e37d9466864b0d5c9dd426d86a249620c3c187159d08c61a59324812304cc7bd8f8f04da3a0200fc01f0a9608c200fc0910bc2007a046c2df073d007e39480250572007c10f8017064a023446694e9114626e410185ed2752112479e408d864a1ca40468910864b1ca4192808d110a0d9c486408d803e087c00b808d1d4d0d9e1048701004a198405c8734864b1c040128223043e0c94170836710fe08141ab8f3d0f5a212427a888b22ea0d6c44b947b06250d9e1928367068e0682224c347011e0a5a1b3c02501a20b8410f942f0a610c963808025043e227c46480d105be08241ab839f0f5a13d4298894b00e60d6c14b42c3a7420d4427a880c846311241188729058608c404882230442460c01282b90a72198410f810705290b0e330825d0462087c16181071d4d0b0e29d85430b6508ce16e802484631784048c0910462087c148822304660c4418984910b3108ce330801f002e42ba118c34704421984012822306b608c424086fb070e0b0c19288df115623dc46d844b06f20ddc0aa866911da1a340bc84ff0466) (ReplayFast.packedGroup 6 0x141c09789bf0a0e04bc14d81030216188430d84bb0bbe141c04485d9025e0684149822f1af6096c0008589097226f401189f109220adc4d5831090ab3e8c81f904310aa412a4f8c507025e0a4c11780010bbe17640d082b7062626ae4d5889c937f041c14d45078bc2141a22fc57d0afe12ec25c8661095a117c2a149b992de07da4b4c12903ed24664b48a8084cf0adc48c864684c3000413082671a850d261a983491545266e4cd80008a0f187c28348b191321d7a283c5071372041c064812f056a33cc4328d73116126ee0c7892a916313dc81f8eb51f46412c25d846d116126e600f82b70a0e188430d85df0bb204bc4d5c38b097612e4284837106221244189499995d60e1c5c1491986e20c42283c9991232032409780ed056a21fc8e588ff10ca3e7c81c8fef200225f47568ca31af61d8c2838fda9333041c48c491589721424371891492434edca294919825e26644d5861b03ce21fc31088ff0bbe176443288d5097123fe48c88fe91ab29bc49088d50a121a3451849aba59226ac4b6d1650a7e1ddc6e1804712d926662ec812f041e061c00f82b70816186c310950f25920acc01b877f113a011c188495592aa2ad249dcd6d056d04be2f08439025d24661c3838116e523fe5748af8825f187c09785d90bbe0d7430d8621020e0a5449d80b9019245b421b8e8911fe12e41178001003e031c06185090cc2246449582491297063c35948ff963a0f3459281ff11fd249e180837691ff31846158b250df647b2097c439025d1d2e4dc892724850c960ff8a30825f007c1ae82b7097612e42ec85df064a0e2c156812f270a186c21b861f0c420a542848e890dc60dc4256847b133104be25c84bb01161d2c328866128620514097432586ba177c2ec893b137e27c425c84bb003e2c7419281e7270a186c21b861f0c42142414a86e31d12401c1e643258bb20adc00f828f05120224045919113ea042c310861b2322191c06c82b726ce177c21b901900e62c7400f88ff0dce26ec0fb894b14b2054419248ff91fe26e40438e3b19f526fe4df835c94cf0e0c5184a5995822a64557946115a528c637d9550835f318459291ab279e49a40d749b598c22c948ed89b493e346ac4f849f58e96246a4f8cab9181220ec62f49c18df6349c89b49b5964a48bc61549ad8132238a49dc5e1135a24ec15a91cb0bbe176406380c3003e0d74286861f0c36188425c82950cc208bc6bd8001113214243af86e3049212b4a1886b2927b24f418c49ad820e24ee310861b0c3e10dc2ef85d906ba007c28682b7097612e449d81e7270a0a542848e890dc62264256875f259e11ec23e913d06e20c6249dc43706ba0adc86b850d0972270400f834700e60a2480c81030216464449d8647016226b249dc08b07163e9449d49ad8a1a26d40a881f70dce021c4dc89ac93830d7428689bf803e102c25d894d2a1d18de31b88cc936b08349c09199101a1d140ba88391369216642c8387070230ba4dec08b0ca2198409384ac93771b8c0ca86a311b6163248dc0b105651cd68b5891b231a1cd24dcd43509ed26de09388a2936b2ad49c08955870225524d9c40b2a1d26c60438e3b013126be37c95a6935b38ec68649aba322191a4d4c66f08ba07cc25649a785de48ea4d2d13b207d268e1f7904a9343042c08181f68a131424378499f870a3bda4cec5a5248e43022ccc1331f1e3a0c1348f7c826704cc2cc827504e63a424cdcda504be352a4ccc47d0631265e25c84bb132b11f44204939831a24e24c9c1ff073d263e0a0898d828e00b249cc1ed03de062c49c498b80262eb21ccc701073126267c086ac930b08bc12a88878002221a4c1d23108c64c1c1f2498186a60d5455e44db83da136a4bfcfa91d7e09f4834437386e604a4183497da06a3ab47cf8ad7207125ee41f8d7485e70bcc04c4973871a1a1c01681f702520d124b8c90103ed25be0ca954892db0d74183831092d70c648d1830692d30d2c5ae487f90fe4bc24b2c3571611258e30b86628083010477046738ce616324b0c1570649108621084b8903b1a1c1ae4033806620724afcde116f915ae2b590c292bb006c12948db80da236c0fb495b871a059433b81f706ea1bc24acd0151d3e0fd4808495782ca19dc7c04955907229d24a9c087197e0fd46df407180e21dea4a8c63d0625253e1808650929b042c083801f03124b2a4a5cc9918f6310ca308bf28e4f1af43934943820a250a4a4ca39046228724a3c5c70d59245689e92cf09592436502807f1701242695b90da920b185c48648d5920a24544848ef711a9251637e8688928703fc440865086ff24641bf4941815610c2441c2cf0521136633b84d88d4b0e2c37888830d4924fe0a2802c91ff1bc408588ff03ed24f69aa849892771d2c33081f69273171435649018036240249bc63722b5079e0f381f5021924d64598252926724ac44a8198925f221c449492d8cd2527a495c109020207da494c8c10de106f600d81bc923f247c73483f51e31249e27d84f708ee31da492d38116f9248e38584b892432a245d593891749247e7878f1507e6399a48eca211465246e39a847522d524662e386a58d4a15420dec0110379142628486730aa107e61fa81f8922f148425c489f8a42145c257889e922712dc29084ab03ed243631b849892172b241a58c12920f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c8258dcb1b070e0e0461e4b1385fe30ca57cd13d0b052bc636186bf12511b3ea6d870f0b8907060f481c081271b3c04948198a6e2062266c5c909992b7ea5382e705ba2a6a560c02d12d304944b44ab98cbe0c6a1b7c64706de0ada55ad0d7041526de13b8e22933722f44db496d870e45c246ec9fd2741217e2b98fd28ba310442e6c5cd0ba120be10791a28127406404946b589da1ad2391c2e11691024e04a8ab525923b4c39180930ace0f2c01b8647056e2b3c15786a10d86206e32f87778a1212da049c723012a024c3bb92c91da600dc1898647056e0c6c1b7810b0d6d1c8e049877725923b4c04a8ab516861c8c8bb9359016e0f2c15394db0a6e0c4c18d8307008e2d12391c2b71b86011c04a8b4301263b4c55a82a706361c8c4b6403b808600ea366c5170e6914d629a83ce86d33d6c7d5906d20ce415c419927d1035024e04a92c906d2332421a8bad012617a46934369812a042c55a85b7012617a4964807306ba2d7c1b4897511ba3bb43668517056e191c2e582fb22a22b048ba85e315ca2c4c5ac8a8515be2e9a366c35d087612ec25c884108fa1b321b4cab5012a4b24049835d16be0e3408581030b6e0d1c2f480ed0eee3b4c03982b9132210ec65889f115e23bb416c93590bce02dc1e5829d054e154c55c822705de0c241988767039207dc3c388ff02f20bb4382882f095e266c42f81ff2a4e1ea43d7879d10620da4306859b16e12bc61ae8b5f1b8e3a4a42fc85f14c22bdc578820521c5266e5bc8b81133629f2417c70519b220bc0ff95270f5e20c4306859b06da52545ca482f95ee2bbc57c864b105d33665c08aeb170651fc66c4cfb8d2a0c925afced3012a2ad469585db159d2c4e5728b1316b30b845ab8a7716a234045ac48dd9da6025455a8dc711ba14f46958e9288431b549164093812a2d7c55a85b72592024c2108cc9175a10d422d84bb10ca11b4801948122963e3a210c1db19de145c210886481272d7c9648fe50126076c677851719f62192049cb5f259201947f2809319de011c9f34d21989e2adc5e2879b180d2d7e9648d21175a0254664843516be349a695c72306b9349e22d835c9a432d7c677835d0a2e108241bcc63106e2af2210c42119dd34362139345262d2d7e9648fe519de2ad404a835d071a2d7c56d8cfb086a14748d885c50bc933ee5af838d00ca024c02392c9156a10ec38785c529b61b3267bd2cf012d24a61c6892899bb4bbc61145d58baa0accaac8cb49657028401d8224961b2c345368b330f362bfa584c5db11822b6a572cb0905ce2b9256dc0b711411c8e1c68567159e1b0c35f88c1016e1bc2366ce9306324a6c7ef45b386de1c8c18342ab85562b6a241c48316562a12241c355090514d629e85350b6501063669214807f00f4020403b807600fc7734cd9989e0b9c5bb4c7b8316246a63cc00d199d31860329406985f10ec615c431184732d4aac936692330b845ac434986922462610cb97070e2bba60ac5cb29b508ce0148232966b08840969355055a00b258dcb1b07062cd23bfc0470efd3026866933c90bf217c5a085a115e92dce57a8ba91742267c5b745ff8bfe0b625aec6a10c8d06065a1818123992d163bb86871b8653743bf4b2b86ae2e9a4c0c98129552ca623e93ae9633495c3654b1396120e1c5fc82dd17512c2657282dd16092c0e17d837b15f71b8c7c04ae9a27a221a56fc70113362e6256dc24d0aa12ae618c80471b8e207455c4acfa9b6172c15b486d8a8a21b2560c01f11824b243bb8ac1008e0c249d2802c9583007c4608e9306320bec17f86470aa2180c2c64ab98efe1ba41a24ab5825e0252557c32f14b3223c34e49f19f7a3ecc20a8ef288e70bec1bc41c183c60702019c4730065266e1ab94588f871c043e1454f85ce153a47ac6f514b11eee01487ba8f6b00a43da479b840a27c2318d4a111e9171e2e3863080571c0401546358c6a2062212c541084918a637e86288ea34c8c3cd423786ae08da35dc6770ea11a6601486ba84c300a434c419384c2266a070c0e1032518f602192f486e718f41b94887845e221a15ec2e1057929661a894ae93fb1bf4976489b871e226a4f8c5ed15bd18ee09793a682230b7c08840fd807e03f21c2c3850c7526fe1c29332935711ec9ae469d8bbe007c3af869d0b19245617f831081d703ac0fb48d5829647f245fc5d512de001230eccf31a4110e67df84388ab70b7c2ad443993fa0b7c5a7443785ca22fa097c4390c3a04bc21b84b9097645d47448841118611f474946078c0e26fa467c7110f6e0eea30ec8d5025e030c11180c70d0e177c2ec88c10bc20e3417e82ff05f61acc3af869d04a2233c30e857f1229233e467858c91ab10dc46a85df025e088c2ec88c10bc20e3417f82fb0ebe1a7431089ab270a0d0c2c58914935726ac09781032592191c12690da8c0f0d4c30349bf97460d5c54148d58c3e04bc197919106620d1c2ef82230bb223047078f8106121d7c34e82b70c8e163448d932b0036177c2ec85e1135604bc1c692c907ce3a9c31088ff11a926ae097835b135526f637a9564935704bc1c6861f034226ac123875f05fe12fc18949ab8c3e503a3b9d48b0ee5141e81f904307e23ad2182d08d07e23b72097c61f1356472c28380dd025e068415485df0d760a6c04585fb0efe0c149f583129357) (ReplayFast.packedGroup 6 0x924128835c9d93012c6d19272995732ac7454ea9a212452c74c8ec71d9256747544ed19f523b36884914b1d713b0644086b29d77031475bc0cb0059399e1178001066e1b3c7494d8f95e2363a589c5db0bc6007c58988c11ccd34ae06480c7045e000400f83090e3622048c186b328ee34ac2458cd09d6b1afc36186571cf5368e11780011b45235e46b84629d6727ec1758b7e9d0b3e9c6558e848e472b941c0872312620b745de472385ce1c8a758d07115ae3b2a6dfd4ad1b7d3a7e8dd80dd0c7503ae459833501d50ba658f88ff158a0ba44f24261a3763a2413094b305a519063c8868f0c811c9e11780008287050c0a487269d23056412b489382b2224a61ac4c305ad30967cb902b04fa3a92439ccf30c461042315cc65070e2c9a09bce910c563eac7bf8fa71d0a30d409b88728c5718ac55f8c249d37118c129944500ce10c252ccde118ba29645e54e97900210c2721c4b908fa0f7c256496b830e25aa71bcfbd1f1a3e74ace8fc09003038c4004c258452388c3b190571fc2309475c499588c6265474940d58dbe0352698ce431a624e7471b4e9592d222724c5c98b11153a467778e231e0d3a0e34d81831d062c4c49e4e8388fa0c243204d359a6a0c620c1c6dd03053a061ee8672969b17b42f58b4c9cf7221c3c841bba0c63c320dac1bb036a07da49ac255288a24d42c488a09cef15f44504dbf9b7e2f126c7c5091a59291e5918c4f178a363c51749eb948e0e1c4f54d4d810e388c6a64b09871a178c5844837979e318c2f6883686c30c241b0835c9cd341fc83d90312b3a3fe2733c7910bfa1632725c01f0bc61a3c36448ef803e178c36486e511dd370e0d28f1e981f386c6934abf8a7615742ac90848f372f446328c0f0f362afa574cae904ad34fe4f8862b014243e42ac90809a7344fc69f827d1a7136fe6278b230bda51326d4cebf20aa0fd483447f98ff24c425bbc97f0a9f3ea47119054889731446278b77156e16742a786d7089535f676c8eab1d7e3a64ace8ed49ae340bc7fa907d2b3a41da69fcfc52a723eca69cd09b210211bc84b41e183c241aa308c6111e79322e59883871915211e8c9884696b722d418c4a73840a29662f68ca6940f420478f8415212526e600893b0926b095449a8253288a16244dc853f1272004400e918a916b0c2445a87349373095449a8373110d267605f80f6925b0e0c9154611a38e1842492cee5082a3d52439c53b10e5248632a86bf0b061e4230ec3190932187449e49138dc61ba43758508916b22d49aa488b8b9210ac4dc46a986aa29ca239c6a908e51e96766908f20e60fcc842469196fa2d9c5c1909d15d5137635184dc8b87266449245998a2e392c27d42afa0023ab40798efc81e3222c15780f087cb406c75283f120410ee69aa86ab0c7d0ede03681f7093a038c01643ad80da07dc056802c87432e045ad8b8315d624b45bb426b815a1a42078c88b1a7101a62ef861f0532176403485990e1a007c219861b10ca0e34460833f1a822962019c67f0aaa00ca051c3e507ce14f43d2407b8dd6244a034c61f0b3210cc034807b0a2e14841058cc9016602bc89d83ac80f701a42cc861b0866187c14c812f0a2e082ca9a8437201501a630f89210b32186c21982990bc21c3409782b52722267487693fb1b56145c2908ff100d210e41da8eaf1fba399c81e8fa100f60aec05180f080d30be423684af07ca48c41f3853f0ada161c0348add12720eb403685c31ca60edc1dc826b198d0be673482f907410eb604390411d5e236c1d64a019b7e34fa452c4a3114927de0798eca938b370c69f4951940e0e0c4fc44b3805a12cc4a0c1631ae124064a88dac91e7240444a45998522166447d88648dff02944a04599825e187c14c89210dfe4fec21e84b92536294c4e288f30b3203cc7578eb707de36a42138eb08b3312e45298598938b178409780b91afa27dc5038a05138a280437a82c3840e0b0a37fc61f053224842f0812f13f629f45be8b8117061bfc0bf88150f6610f494d808d169526760978609056a267487684368b3304bc2cc8291140a2714500942b13ee1c041614da981e63abc20a8eb2933b400c7e6900d1f1e12d42b9899c99bb28044ef8a07133e27e205ac0b519b935f66d48d9b18fa35f26b8c0e71ae139d64ef8387140d39a682083ad1d5d399e75780571fb9399624584fa9cc716343524e4b8916122418d4e3395ba095a32dc6550cb6154270fc0cb018a1dca701c2151b8f22540664dab9b52271221bc4371b55370e6d483571b352dee5bd8aeb170636ac11a4dbf86a60d544ed4b198bf62c62157c2af0aa136b6189939b063536ae77a89fa9b530b7c53b4da382821a5a6cdc2df16ad365e03787729b2b17ec3a8495580220faa41cc83912a9363e3828ae29b1b00746954d8b817e247a6c2c14b063535067448d409abf04bc21e499baa5e0242099c99b03ed0246048859902664eca6aac8910aa1354646083429a83294c1f292310b0e0d0a69fc9c506ae281269cd2410aa134b637885830cf134ae00d819911652af655d859d1579194e44094768c9b194c294864c9a4f081479e493f829a24fa66cc48909f5142e44e850b060d30f679e839f0e02326a619cb8316bf0e0c5b34af995f20faa40ccbad10324d4a5acc38706492d26629838716452d1647f8b1f0b3a)) (q (ReplayFast.packedGroup 6 0x21c04c84930a86048c71184ad096124d60f3889691274a6c15b8647126a224a0dac1470cc206d249ec1eb086124d67f49366912702b421844c389860b4a41bc241005906ee0dd8f408cb324f48ea8d348c3b09842314553a1ae0ada28dc0e924f223ca19bcecb22963a2a194c8a111dd095e0c188ee84ab2bdc05f8a04846331941708bd0837739e40798ee8835f25244e6406780ce0d1c0d782b5052a3a9c118935914e506be03381af068e06ec118832f180908c60dd823100ce36fa118c06703c34a6c21f41bb80ce0a52035c1bb20b1019e0f08067046208bc0008329035e0564a6d8255066e147c2e2406784620784194838904ae01ac064815906b6235c12d8067069e10fa035c257056a08c42b381e1045e00041948389035e146c109815907fe536c9a9835b0616096c86a801d00d624cc26f847b1199146e0ac8add2759095e1188329159d08c60f08329035e0d1c28d82310a3203240ac825504ae29cc4ba8e671d2620dc4dc846d22963e447cc859d0c551466109810d01b63a42118c1e10a360ca40d78231056a2adc449423183c2146c19481af04621ad4108822f00020adc2e5844b0a3224d40ac83351d26095c03381b48463078428d84230652056412a825700360adc74982311371146e0f08329035e146c076825d045e00041ad85d5056a056412d85170a3e10d49c880c900a621b40ac865908da12bc30e8679061211f42e285e50aa63b447548cab1ae1196669089b916b51756109822f0002175228dc1e1045e000419481af06b6146c1088ab7056a172c35a844b02b221b412d896b00ce01ac4af451b83c20d6c19481af0cb2078419481af056e306c1ad822f0002056412d801b003a146c11883190b6614844594231891608c228dc01d0036306c1178001148e26e418c94ad0b66146c4594ab7856e368c749865891270564719465982b221b412d801d00ce01ac56e82111b46223490d45d5a662224a225c1c722a2246a118c3090baa33ba0f0c1e104620ca41c4835d049a1962197c21329910786118832907120d7419b8335065e3a4c0f091bb056e368c025871b1d1212b425b8edd018610fa0f0c23106ba092c1978ab706520e241548edd1d6607842254d399a7223fa118c24306520e241188659982a46ec1ff865901ba10fa118c24106520e240d782310422145ca3885c31d760ada2e1c2b5059e170a118c23f048208bc0008329071206bc55b8231095e301c15b861d029a051449f84c3014e227a603c2a7055224fc49e4231956e08fc120822f06520d1c25b823103c246ec15b88b51d120c64a3b8123023a12b437491cd1d91078615a8eb303c23c2480990691f523afc27880f315ae416a55bc517035d08c66278ab718a2301c11892e516921e5420b87a90a6228ba759c2b5054e0b3c2e18858931b0adc4b5818705522632742d29b22ee10fa6dfc34718091096212923e8eef3acc17282e7146d0ca619481af068e1ddc52c8c059d4e29ce4ba8a7d16fe29cc5a54a59a536107c21f48f3a37632d44c847778a2e1c2c00f8eb50d921a7c725858b0a7e035411780010a420d1c1ae8335049a09444ba8777045e0004290801f1d260f0444a893e8eef12dc42088a322d251c46df4329835e0ca414a8777003e3ad41ad822f00020ad438585170a42392c36482490d421a7c6ba8a59127a12bc479893e94b3348445a83191d92040469547778bc60ca415a91bb030210fa194c329035e1ddc14a49b58e16145c1e08e4b033a0f747444777803e3ad446b83c1856e1c2c28b85210d920354350864726ce02b4218810d087d0ca60d7870b071e007c2ed85e3052a0adc120824305520b3c34787911daa1dda0d7c329035e088415a84430976050c1e04329835e088415a84430976050c194829d068e0a9c3a589b48f3730dc76e474b8552088421d929b06ba197c1978edc87830ca41a38a6f12ea2962194c1af088612ec7768295180a088415a814308da0d1c46b835b056a1e6c387822f04ba4cc407685cb02b2179421d825b0aa6037c029801b0c8e1d2c2148cb50baa0f04177866506523b347424329a35651a440687970652506c585474b88621d2c0778cee82874cc40a1932a980b0a741a38417054e26d642c938113692c5e6028381162d3bb60d78295056a110c0f384bb0876037c2f185cb04423a8425c8eb511ae02dc127cee1049e10c424c8ee7a59e32d2750c5e304420a9c1548241059e3a8434c4ee195b61b144894edf9d62420276ec3191f8e24fa76ac93f11c53a8646f893f1d061b1447145c38b860722733cf93203a09f47504ac1974a2eac45b8a8892bf06d44dc48e783d602b4a0686468b8705040a386ca881308bc0008221059a09041548ac0849f178c1108309029a0514245847d100203540c184310c8232d4204802d049e17520d7c4bb056e110c06480c70186007c1a3843b020204248dd895f02b2170c46b88e703d206bc733825b04aa29bc1a784cd01de29621a7c86d02b2159caa2834e835f02e41a38131061211f40d784b91bc212b4a8486e306f221622e1c2951d4e170a4afc2b7088610ec8dd81090202007c05c83470cbe02dc7698099063225a435984cd052a3a9c4ba895e899b02e404c88d71d2622cc21884cd1aea33cc49e4ed3816e197c2f1801f06120514245847d0d66060c32083e10b1a) (q (ReplayFast.packedGroup 6 0x21cc37284b10a2e1e6c408c27504ee3b6a165c8ff06522d1413a82ca8bab118c75385190baa23fc28b8da88a330bec57d8378899b0da4127822d01de019c0bb822d02b20a5412e80c9056a1d241ad83cd019e096c00e84cd086a145c9c8851906be1e6c18590d529b51e6e7438abf044e1d8c3bc874ba28a1c8e83b909307de421a28ccb2129a22c7a266c0c301920ad41a384b10652172440c887286d3093c116801f02ee019c1a3938506d20d744d98ae5099a0f3448f81a512060c3c39185210a320434a8f836101b224fa391c4b909760ca44ca8956899b007c4d99331270a118c58184cd0bab243c194938086d3093c11680ef06d113362908435021a0564a62436982ee019c3a4829506b6247c2ea82b7097611b42e58e87079a03b4a6d843b157e037c6178309120631e443d422d803e05dc1c780dd168608b41ae8369056a04249ac94db04963b047494369845a05dc20b8067068e4cc419784cd06520f3425d819105522d0c06e801f0bca536c31d879b253508b600f8177071e03745a1822d056a030c0638109052a4734a6d82410eba24cc359422d82ee2d0c20b838f003e019c1a39331065e1c3c266832911c20f3425c84bb0322126c25384a108da0aa475e8295294a01bc11f86f10bca536c408893f063212f41b4850b021e114c3f7876d045a23647d344cda3ee0a9c919432996422c7c41c8b1d0b362372127c24f003e1d2c2ed85e302ee019c1ae80b716122bc44458723056a042408084cd0a3e10d419493911a563a4a266c2b502ee222c05b843b097613347698b128e470f349989567281a1c8a445c5db02ee02dc2f1801f15e22c240c08a59084a0aac15a8e8311cd093e3a5892301de093c491801f02ee0a541ad8eb5045e0adc00081090202133428f8517086a1b249c886a11a563a5418c44cd82ee0adc0808109018e030c1178001003e3ad421d84b9097612c43308ed3099a222a127c923052a05dc15a81e7003e176c2f18eb5136a10ec25c84bb01be093a491c5e302ee0e3c06e829503020ad475088e7865e12ea3a5c17704c21d2c47381770bb651240ccc4630253007c2ed85e306ba0e34a2f88c1056e032406180c70212040440e81f712e6383c1a2812903321e4434f83e3124624a2473c2610e911d2e3a48463056a4e1400f835d1c1e239c3c8810d0c76084c1ee84b884c3178c0bb838f01ba098415a832f0c7612ec94d8ea10e95291e2bf950c931b0a2c435498383221d22428cecf1dae0fbc7634799a2ea260a0bbc1770b6e1e6447581768f7752b48cb8b0d0cb312bc32c47b5a0b2417c1f88ec28f3310fc2218177051615842d8921f0afe1e642b085b10afe487c145895f061e0e2c04c80b911251e6628b835b087e1c2c00f8a470d922d6c34f8ca515ba35d48ce84310632029449f94768e93235c14a451b927207120bbc17700ce110c28d84230d1f145c16a451b82ee110c28d80668b87428c62343298bb6178c1c688c115e20ca228dc34706b60a5411788d7079a3a1c7518a1f17662ce40aa92e50f32145c3a492590e022a9c1c9817507ea3ac20c8d1bb032106d6a7180e501d20f9a0bbc44302ee0844347869b071e007c0ac886d087e46ec94d80e9056a0a9c9ca87bb0f6a146c61b806f033a0c640da85c28d1f08441ad82950482090c347801f10da10fc8dd80e9056a1ed44c6417780ce110c0bb869b071e007c0ac886d087e46ec94d860501d20aa415393950f761ed43cd8c370632148428b851f110207dc1ae84b7033219dc45e8da91a722c6a34dc01f0bc6176c385843f14b246ec302835d05561a6c49441778886019c1a3835b052a0904121868f045e0e3c00f886d087e46ec30280e9054e1ed429085170a3e3a546038319026236a458f8b21163620e437e859b27ae2c5c4f2864b00fe05da347c243071e007c2f185db0e163ad43478e4b087e138442886050a11201e15a8bf50c8d152e1c18b6e85ab5274815419184c23a2429993c680cf019c475819100ce158438582d509de4f642a585b10afe201c5ad8a47019210fa403c95f061e201a523c01f042213bc385919316b635d4065843128e2200216ac06705aa16da43bcf71082a3baa16acc050172019c16a895f061e026216acc0505aa06443858067243e15842d8825d0afe145c080828b14e6084c15a86c90dce1a7c6ba887712d224ce440831890ef1b2434f86e7020203b400f86b31266014ca858163233a12dc235846d066e441c71b8fa885ab301465282b500ce0a2c12e81910ac216c490f853f0afe0b5443b895f18363294385843f0a2e1b2434f8d75086202948fe94ad148e32ae25792a0980b019c15b8c050d8e257c043936f1c760bca602c067051606442b085b1243e15fc5adce8507812ade1c08c388323019c0c888ea90ef02e40438099092621dca3b48eb853e0f3a0dac2a911d606d2258c101259906460c885b700cd06462218067032212c4539c561056a030c063915303d207ac0c785430b6112c60c8806708860adc21d80df0962487ca86857f086224d665a92cf261d064625881911269257e2b089498d7e1b0c44b41918876110c08080c70186019c90f950d0afe10c46ba8cf703d206442a1493580ce0a2c21d921f2a1a15fc44944b180ce110c2b086c10d8a24d406380c30172097408085612a1a225c2bf857d03e6) (ReplayFast.packedGroup 6 0x21b4085801f000a1bbc37286df06b6019c1448261063204640cc82b7258603243a3850a83330ad40de820f12d504663028119033210fc15a820f030d098609480670512007c37786e5028206648ac8261056e03140d981b90d6d098600f8067037a0624ab384351a3906f603393370886084440341998c0a046421f82a90ca104ce55f853b1f6e15547da4119a6b24e5a085c0050dde019c0858ca9003e0224082837b03320c62085c067056e00141ad812910da046418c81330116022408581030eba0ab49634133856e4dfc221843f0c0a03bc28b87ba82330adc9bf801f02320224085810327f20984077848b19dd04669bf8443087e181407782f6800b04641ad80670512095c094886d071204cc18c80050886148428b947125320c1a0ccc0b9033104ce03381bd051204a41c4811906b6095c002407b894a128c09940058206042c083808922ee022c18c82b70b9627d459a8005087632c486b851f093201ec4d886f106e23a52002c2b7112610c41b88004837b04641ad8067051204a41a38ca9266e110c742843f0a2e148428f838910da05640398319006e191c15b836f06e222243788679095e128c25583e5261e262c3dd419981fe1acc04c896882330c24033835b0512095c0948119011245dc00f804704ba041c0858103056e172c4fa8c2f0a2e559c239846d127e227c31180870332117a08cc30900ce0a2412e8257068e011c047805f037a014c99b8443087e148420e84310b9202d42088add031a052c44484b7010e046424d90c10ec61c4c2539473076a3982253cc1b07aa36c2239c14f297600dc440432186420c1a1f4d01d1c463e6205ac0b5056d0dee061894284af019c630812906f6095c0338107159d0ca61c394f10c55095e033812906f601940ac83e9086a019c032815907d20e24436809304ae12a4250835b011612ec194849900ca041c085842712d613dc0ca92010dce2682194c067012612ec2368389051245dc12e83470612052c49f848b0186188c15b85cb13ea268422f83291bfd117e42c8d4c88bb19a40aa93da87cb39845d98b39143e170c37a866902aa192c10293da86f7019c032808f008e4b9c99b8093051204a40ac84431d0a3f949a083eb0a2e12bc1ff87351cc233ba1bcc2a909850986532893e84af056499a4177989e16746284129825202dc0bb41999ca60fbc715417782ee06640338257025105de094819900ce024c1448176845b38fc7058d9c833304a40338093051212ec25c81990ce6007c116419980ce12e425484a1094e12ec0498129051245dc04586af0876109c1ee82610dc2021c08b9363129a007c3c88199135a00f420a8d311bf1098608385db1342007c4fa82b6828722fc3509366825304a400f8143087e178c1b44143825229c422141298286019c049828904c21c2c99b801f0bb6178c03292e7025200dc742815f0d7e0de20a1c14300cd057e5ae86c88253176c2f181288287024c1449337003e176c25d84b9028619cc3c8866f08ba057c25693af005a07cc02388a10cb612620a1d33700ca050c973803686f3237c6c743698cae17f2182c559199d095e28b8103020e024c14491770e16176c00f82b713ea0c1432f8256860b007c28b870b096e01ec33988ef0cae1e42130c067003e1c2c0498289266e10fc28b826125ce32a402f84311aea55a4187919284c3176c2f1803711261a8428486c90cbe12da116c22d13521e42116c0670876041c08581030862024c044808b0512176c4b78893056e1a84156837b0e4219420ccc5e30e360c243204129806e007c0944177811645dc0bb810703da10d415b80371a3235b465884af1362559ca5d41778426019421a8107020623e415b4143803e019425d84b9011e129c250804711421264361892082531b0436285090b064cd2033c12900ce08b40a1851707c904a60948379025215840bb93850876037c0a185b1243e12e42be8431095a3b9c15b4143948e04a611680671d4605dc0a184350a2e3a240cc82b50192030c06382951d4e06444ac863106ba14643cc88ff06160354094419980ce08b47518177028610d410981e726620cbc086849d01b205642828646828708b40338ea302ee0d1c25c84a90286032400f8959087610b41ef86b303320ca41c589ba83330ad40c883050331050e11680671d4612e4253826102ee0d1c7518959003e12ec0a1836903ce12e425084a708761b3c19480df084e0f7c24c8fa5127d0da625c84a1196213dc2138c77065109860bb81e7045a019c75185db04c210eca248427114233ba182c2b5130508b611688eb045a05dc2b0898d06d20de438580b9060a1b9c04c830f27ed0c1611680670b6e0d6c0bb8561131a0da41bc843527221c2c080810914e6031c06482b5243e16c42be857f04ba1abc4af88a11d2a0c6438d888128ee11b4182845f08e63e6c7d78fb12b3a3e9a239cd7d07e23ee222fcf8b1d320fc47c4430587820c1473487b487831574113876910524ca4430903286f305dc0808177018e030c2b085b1003e117a1b4d21f22ee15842d8857f03ce257c1e085610b6215f490f81e711420adc998857f0876037c2188cf719690b2e4a084b8849f06446bd422d803e093c0bb8067068e08b41b482b50192030c06384cd06ba20742ea83cd1d0e0b2c23994db05f60d7c0678e8706f2)))) (q (q (ReplayFast.packedGroup 6 0x12c0a581411b46031425940a9887a012c2728e03019a2b7438d81e903e2188c26b843109522be2053c0b11ae6001430d85e108664e440538da3052a052c1b040a78a2e148402580b90612033456e871b1b8e49740528623014e02a426b889f11b60d6c19a8ea711fe0f345bd40b1891e00142f086210c3617642ef80b1026e097475384bb097205140a6835d1632265209bc48f000a1784310861b0bb2177c058843d091e001415b861b0c42178400f84bb0972052c0a2814d100204dc14e8347042a0d744ad8788826f05140a688010612206414a40b1891e148428b8433056e007c09b825d1d4e0d744608239016104de15b801f03de0d744608137047305040a38b19089504de1ae831d056e0c2400f80b122ea24243cc84b71cc611b447f83cd026d02c619a8239028a053458c80b111660b340fb42399d1226e425b82cd00f621020f7c2b70612007c1ad829503de05040a3853b089507be14a8e89056e435c304801f03de26e425b82cd0baa01ec440814f005e08e434d88590f6a1b2a34dc3cd1072133458d807f227d08e63048133003e0d7c352856d0d363a1c50381f91d5608e476c469b940e4d6c69f41ef852a0adc099801f08da05140a684af0a7602b4156802d00a6248c48f8ea30e46105434d81ee9247281c67789f11a7e26dc3b287170aee3b1478780f3221123961c38a3a903314ec3a48c2a8f1323fc3c447cd9bc22e823c4ca6f27022e945b68bbb15e51e166828b9884af118c3cc4181830204bc12b418183021e149c2812f124600146cf857d0afe43923c2c181025e46bc00246f3995612da239cd7300090fde2b4800486db304c646883b1591060609780050ad20a5400f835b079611cc2ed81810d821b1477088e48303248c14a835b08e604bc00283470306060446b8d73270a43920c0d1790bb61abc18c82ef0ad20f2c14a822f04ba04bc121818123ee51d472582b505521bcc72f9331012e407c8f0836d08da465c40c436d857229bc1d9825d025e03b421d91e12b3211b41e389250f0a0bb41b683f7297a144c40687971df22c2c1c08bfc86db0db49c68513101a1e5c1938c0307022c523c2c7890f0a1cf43b282251de63f047e28cd51e510fde2cd89fd07ee14543e687951df22c42492c25d20d63ea422b906488e704bc002856908e5248e109812f000a35cca9b91e129920adc00985cb05664d9436fc6a10dbd1dc63b884af1a490386070802c924312bc1f342cb825e0b2c21d48e7984a511c47348b9855a0ada2e9c86d1b590fae2c183ea83df3b7c7d940b1816207bc2e988b882ef52449fa8176922733a487b48fd8d7e1b0c69646cba0b641a43658fa891f3175425648e9836a23ca268c19d2aa60a52209cb7d11d2317a095c12b08250436097810c882702cc268841291df166c70d410da99e0432474c5a10b3a31722d9c1f712d216ca1a2c6b30219059e6528add02ce371a075c01f0d0e03ac1a2485f8da626f239cc78d0e7112d625a8f930ab240723e4c7c911d243043b187650e261c5c42f9023221e3f5a474c8e91f311f2680b8fd1221e1f244128577203923a67ca8f7b1bfa15da42fc5a50aee217a472c88711c9239e80d8e231f2d103620684d691cb238c33c88e891c33c7c735827d1de523762b38962919b0ce429e48bf89fa14042818c6e90071db440148ad910e096a449c20301e9222e52b8a1b249e290a430cd71229638da41bd1230aa520be5128a49149e288451e481d910e1d7a3e3c7c71b5902b6159891b015a25c240cd02b1f2e40b48138f410aaa391a403ca5514be28a45108a408f6b1ed480947bb8de2163435147b59d7e03cc78442cd859a23f23cdd0f306351d1e2ac935a8b4f15642d34721924a3d4232ac6550d7e1b0c73d433b8bae0cea31bc26f0c6d1c3e10f8eb48b6702c42d943cb825e0f2a36fc70b187d17fe01485fe8c03180474046dd819220ba24fc35b0125056e0ad849e8c2b087c47244f586a213d22eec6fd0c290cee10f85dc8447088c19d462f8ac618ba2a0c5410f211b3e00f87908d972b5c75f469b93ee3c4a34bc77b038d19be1c691e28adf1c2c270856e8c8308fc5294071a14242ac03881c68c6f19fc45646318a7e19c4943460da4ae092c37487728bef08bc00086968bab1b7448945c394ee0d5c5ab453d91821d5a29dc2a9106d14666e780bf1515142e37e860c89b7090c72544cd93ca28ac1c089f289630e0459944ab8a7e136c31b44a785d624c222fd0b313223a6a0afc45f0b6e117c14f83cf000a15a48618013243e0ef46b9828b08863a14275870b02bd117e002856908be11ce2f285cb1ae60ada22fc45f06ba095c00285691ae6430ca1280130c8e1a6c221445f88be11cc002445f88be0d6c00285692186004c0088d7304ae007ca60825b0a7a0564253815f0e16110a253c22f00021b0436288a1110e238c284867888bf001422f8473a0320a5222fc241048600142218d7307ca007c0028569071e0adc2e582a9059e17942a8870b1da90f968f0800486f72b149ee8ba886df233426b82510329098612086ca84af123c002406781aa17da002c067000a04a61478092800b019c049806704ae041c0028129159d095e033812904ae001408c8acf003e011421f8801069d06f628f870e8333416c83483ef20a9046600a93d282174ebc25b40058252) (ReplayFast.packedGroup 6 0x7480c849f003e001421e86210c3617642ef9523253612e406782cd0a11033e04a82890232007c1848047255202d44008065086102c613692af1ba102b600e9019093e01cc1a3801f000a1784310861b086602b405c82b52a461484876811925ce32a44448065031a05e40d9818b11c622743af8939063219cc33286430162033c40392a30412473c07a86d10df61cb438e8c67192e055c0a640cf8e02033c3d140b1816204b440392a3041203dc07d872f0df61d146338c2724b20532096c7010f1e033e34281d1039e08241028845026e20bc1e489ce816302c440382df177e0e0c5fd40b1872a0e4c342884d0e661f8405882df01ea076406993db152102c61ca8393105e222c5138383139502b600e9019000a10cc2ef85e10c12127c0398347003e548c28b8095266e097466480cf0c860c3c25f8663025a1d7c23d84af0ada346434e86650dc6135405693a3016220e4590820519de0e543428a2727b621340aa87a7162e2c3c60c911f182102b612e80ad04ba02c650389f10ab2066459540ad99de281c4f8855916561d9c3b287870e2e168c2d29105072a1a1442687e1015a0b7c058838702ce289c5f440b1828a289c58040ad815a02c2067c01d2032001421993371992177c2ec861b0c4218240674133894219ca067d3370232145c290849f003e0adc06782a723aa454409988e3059a14243794133812a145ca9192a90612011c38d8065137211b40998a070ae215cc7f3413384ba04ca0ccc7650e2e06642d24133826633bc50389f1044e1d9438b85a30b4a534c113876d042e0f043228723074e1d841fe840117aa0b7c51f4167870e507a0a2c9c314ea29ac53186f50ab5033e44e86470efe0c62058c9e305da27a471789ec815b0e1c445401d803a159c187830b068e007c05680b9056a4c6400285e1097e186c2ec875f019e10f48dd866308da122423d80b1052a1d2425c8589028a12b48de816710b22dda0b3c3cd163a2c8441c8c7d099902c698c80050bc2159c331801f01621d7a0a2c873127a0dda067c01d015a4c6400284bf003e1d7c30d86210bc20ad42b3830f0616190c21993910a42145c331847b095e051412e835b052a13442c4851b08da059c01780cf10c22dda0eecbd105be28ea067c0cf079a3a1c11287630ef20774266883900fe35f20eec35f0e9505162579391003e00143af85d90bc20ad41a3835d118224a416d82570d3a0cd412888a7112a24e4066802f028a08e45c089fb086e07745bc4239819e0f347438ea311fe39d41128dab06be1d8c03f8779228a21420a2c145086e239a0a2ce8710223a8a087c8c5178d02b600e85670616007c0568443087a178431084bf0c361d7c15b866308f6043c1ad8295048612e46bd8c230151043e21e80b189720f74461835c815b00742b3830f003e123400280510c12178431084bf0c361764219875f056e20dc2b685210a2e198c23684af016209741ad82950492090c26880ad117200b4087814513e2281c3a38d3e828b397c48f83cd12063a1c0d290e7165502c62f085670cc611ec00f875f0bb20c2c1ae88c101620dbc48487990d3904b635a866281d72d9c57589fb137e2e0a058c01f118224a489e82a7289e0dd407540a7951e0b7c4e6401d803a02e4053801f056a35cc18c800502661784310861b0bb2177c4718551016209741ad8295049e221c1b98145087a12ec25c846d12f6126c054843108ee04b49aa81e5100207141af802f14de08e42a783372356466440587d70836388c1dd8fb9213e3f0a11cc7a51d0e033c11c8722828b029c00e831901620d6c6b980050c42186c471801f0bb2177c2a88295110e0dcc15a824f048609742f084330a42145c9c88659038a22d40a282fd079a153a17ec9eb05be2f841c38afe84731d6440940b1814e39fc05841459d462d2480940b1803a35cc00285df0bb2186c31085e1014e0c6400f8ea7016210f41ae8331047102c6002861b0c42238c00f85d90bbe15442f08319068e148428b843306ba50941998929155e0d8489e868d096e55a425086cd05f902a64c8843103d607940f8872b125d0076053815f0bbe176430d8621003e02a4192835b003a12e428485d911c60b34121875e803b029c058832500a20d6c0af86210c3602a400f85210bb20c6415b81450812007416688d0864b02a40538e7e864323cc4ae84108153029c0af85df0bb2186c31085e1003e0a5405481c90382145c11c931e859b0adc18c88e306e20c8211cc35d047224a44608e0f131102a605380b102be0a542ef85d90c3618842f0801f059a02a217ecc2115de0c945cb40a98bbe176414a835d1182188430d892900a2509425484bb096e14848ba8165056e02a417e8aaf12360eb2254c5d90c3618842f08499120a1a7435684a1259e245c21983618bb2178424c8905095e1a7435683e709a601b2166c01f0a2e4c7c27b823986ba12e449481ef8c021a8a058c0a702be54dc00a861b0c42007c0a280b083d33b640078e6a829b2aa45688595158d0516471881d056e0c644718e9306e20c1a058c0a702be0a5475385df1ac60724a9b801123c217841a382b706320a741ae942501621e2209bca2d1446247451d40b18c361884219835d0666248455740a986323a4c17e8d94814f007c18480b11ae600142f086210c36029c21e8d1d0152)) (q (ReplayFast.packedGroup 6 0x110a1fec25d01250a3630f8294819f3cac067861f1ef1033e1468e7d0b1e033a146d0191eca04bc1d983fd1eda01945e6828d25ce3baa146c01f0c420a321fecf2b1eca0bb47bc86091e860fae021855904ee08ac9238aa4851b34f420a8f771ee21fb42e48427027e0a32067cf790c120bf41388f6d04c601cc0978f6521623dc420a8eeb0622033c14d42f19cfa3de4176c2ed051f0a3c18d42719e6602147b282638ad2358c7bb408584e215cc02b803504561d8c3b7823d0eca1c5c3b587250ab20fd46e4808505e2098c37e844e87c7109c9c843e18b92131495d9129004611a445185370d8a18849a943df958632b421886e32a990f260f4909707e642220f7c1ef0a110f062b0921f0b6239dc0ac43bfa5ce32a402f8061036d0eb60478098871b07ac0f281c2844743dc1118a52867b198447c414f82c20cf2055c35715ed023e047848f015602e40418324815702ac0978001045e005424782cd00d102ae0558001045e0e3417690c706ba01a2055c5ad1b3d023e0a7808f061e02ac6f58d4b0002331c6d283331565023e0478102829f023c04940ab811e1b9c370838f05da431c05585b6811f000411783ad061e0efc1d68491061e158c000822f0dd6012c148814f011e12ec016935c877f00dc14843ad861e0efa0a7c04b029e046401b83ac877f515400043a7806e0e9c4d043ad820a03fc32983a78e4e0b321cad2e700c60b32112c567044a25221c9c11925ce12eca3b806100be0844442437583020a6a17fc2ff0c610dce933886886df18942cb4369886a12ea1b0d42506b90d7e2d6829a812308b42c0809080a703b4359805322110d6623e915e866f16dc8c08068866b157401a827904510cce2b982f50eca1c5c3b1876f0abe097c1fa8de5261237d2198c0470e350c9600283128623118c185c2b503210c1e02c83f11fe50bf62ac827d19460fcc43a42ed806e025216dc4c519690a261448092851b14241f541939c3e42ac1a14189803e26ca086c193005a0a34086801f01920624ab38d1d26550a36049810d805a1784221802d041e03240864239a9124e820f6c02d0326083c06480370219064e01685e1088502ae1c6830f130a01a2038c7711d1201a2035c5652301019e1de83bf0a662552016c4ef005a019c8bc85e1087d019e035802d0a421c2c2778433003e07248de81c51ae607ac0f685e301ea176c065877b00ce007c0388369086101c6037842d07be354430b88fc80cf178c033807080d700b429084ef0b92429c0e2402d80d61724853852109de00b49c881c6805b01ac2e490a70a421c2c277802d0a7e071c72592451ae900b60358429084e107400f85c9214e123c0a585210e1613bc14685e30f22071c2b680b91aea02ac02582b512ce1a7c2b7812322be24a42848635005a126c00080870326124c02990c10ec61c4c3b783db047a377418f8dcc80e3392c1f0843080d7007c274852109de51c40a3814b047201ac85586970bb6178c16d80710e1e01bc0c1922485b7019447c84b680e3178c2ed85e109de14840e381ed003e1a5c3858071096e25042ea83e3087e392c20b868a80d713a429084ef28e208e40a58147051a007c0628da3005a032400f85e1087e12dc3fb806b12820b36149809280e3007c038428d891e03d2136c1e70301047608e892a84af350442042398e1613bc23e8485108d08b612e809310fd01460a38050844b1c242b186bf0bae186446f8d54840f0bac07d41f582fa470a0f9cd5f087504f617588ef0a61016e0ab81f30df2081c28a880d0fea4c4442487451cae199c0e7931d1b7604f4852805b00f215542bb8115280907ce03e835928a1073e0ab92b48333081433383570f1d059e2e0898682bf055c736414d8bd6329a0a2c357181d03ee101807f0e020d5ca8280fa8287050c381942882872e8437e8ba2826f40640024103871a219201fc03b007d01ae394829f0ac254343c09206806f024c146812f006e10ec083808901164a6c0978729053e1584a86921f0bca15fcacc8143056d00de097829f086a4d440838cb1006e20dc6774037825e10d4658829f0ac21794385950d0afa4dc40838093051e0a3403584b714a6040c0f681f3095a4d5cab38311297600da081c12f053e15842f288970d7e1a84480406b825e10d4658829f0ac21794385935100d604bc2f286e7106e1b2424889b080d712bc236812f086a32c414f85610bca1c2c35780930206487c9a88107051e084c12e88970d7e1a7c41b846b041627c41c8806b0aba089c3b488292652419208bc5cb1c961792085c5631151023e085808e803b145c6af8cb0802b00741c681f50dde0e2c000822f019e187c08b90c9087e00548d7861f1d1e367c183857f016a10c208bc0cf0c3e0012067c01d071a0d7406780b91ae6007404c8005010e124c05087650e2e1d8c3b787790c12045c6068001045e097414a9337255223540298065097612dc219849b272204dc3e787c8826f00040a28573026e16920a2c22d000104de000857307de348c6c9412d8026191a067c01d071a0d7400e8001045e0e2c1c78295266e191a00ec01d0c3e001426491b90cbe057a00ec01d015a033c221843d0c42186c00f809525ce0a2403080650972180445840cf803a033c80c80ad003e001421e84bf0ebe548c30084b881eb178400240cf815a) (q (ReplayFast.packedGroup 6 0x60e1c4834e81e3088415540a78fba0a6a045c4c10ffe4c0202dc05b026e060c02d812f12ea03c4118808b29ce0d5ca7a8205014e53cc89b883b29321eb4a778849037a07741ad829b0b1e12bca3694ec83bb541c60541bd825e022ca4c94ef00e6258425794ec8307016c09780f10462022ca738357299604dca0d94f281e3016c09780f100b604bc4ba81830bc635cc07a817e8307041c02d417f825e036a0b6c12f01e104de09780c901e3022415b40a780b604bc194823081172a3c1708aba80b7306c3048437228e1c040458ae101e21c242ef85d903ba04dc0b682df014e234c02d82c3021e1aec5d7416d81162b8460d80f10e12077409b86db041a451c38089e7014e0d5c0bf8743101a288c27a948f143904de60d80f10e1207740458ae1228e52d405340f182da0b7c0788afd183610dc0458ae1228e1c042f0861f002a2f4414d80bf070e01cc9e881d70ef903c60b682df183610dc928808b15c208348a38701003e17845e885df0c3e00541498515101620f41328bb9031603c41238137175d05b660d816d144609ac0458ae1228e0e0c0c1416d983605b44f385e101162b848a388e503074e24053416d81162b8460d843724a2451c00f818b188a09b400a875f0526091c50e8137a2fa029a045d1470e02306c21b8433044e060c5068a2d13ce140c2f9802d147604dc519924f0d261f7ca30808b0db2288c0b68a1c8307089c60d843724a21c3400f82df15fa00b45e881bd1772062c622818304da00543af936905360c6c1498249255109b62d785ad01e1089e60d8433044e09b416f85e117a109b660d8433044e09ae2f08a3a844f04dc1138a0d145a1f6c5194227870e0b7c5e1884b179106be1ad815282db199c1ad9439021d04de09b8a0d026e10dc12e9147014e08141ab826b13ce0e1c9e794990c4e1eb43d48a2f0c921d143cb879d09be40dc7d4835b044e28740d787631ba205546fa82bb0f1605b491787be84d7007cab490b70262052c0a380c5145e12dc26c88f5143904de60d82df0bc22f440de8bb9032e2ebc09b80a684a7138c23341bd814e10dc1c18695228e082416f8357026e4ba45d787b10f560d6c3aa883d22622bf481b887d28ad04de60d914705be06f409b8bb8837b05541ab82df037a2bf49e783870f5a1ec43cb875524da4c6c177817d2ab22f220dec2df041208440c5843303062f1447a8131003a4a620c1c21109da351a09bd219086d022e37a86690db1022604482f10b96022c1098183056a0a9ca64813710da0f3c049942d1b59060e045870b0426022417882b5299204dc28b80370126136c166408b811206f40448253056a4e1404581830552178c06e82f10b96088431d83ab04d612ec18d8e43127d09ae002848f1cfd022e2e59365000a022417882a70ba60bc418d808b056a094c04494c905520a9c2e5936506220a7411088430496093449f92ff268e08b447f8da90d21094e01b80892032094c16782ec84a7022406e82d90512022c0494183830602220ded29b03e5060e1c782f103020c0a045c08905520bc4110831b06260484328829b0522158412185b08113172c188808901164d940028598811706f404485cb056a022c9b2818305e253f44328253086a2ad2129c935041506f604485cb056a022c9b2818326ce10b4044808b0b960acc00d82b501264e140f3826b0426060c0de88fb08c6094c22d8ae88117060c178831304da022c181c29b055b158406d426d856a172c11082b31236006c136938505360a442b0853d0f8d09b61898037059a0e9c19c87c6830702242e583f70bc9022e11082ad129d022615a82f10b96178c044808b04da001424790c300260d8415940dba9b20a6a045c2b501124e1499882f107860c4411083130636123c090808b055a0bec1818e6f0f221c2c0c1801101b61c6c2a1930f053632d42164183927e12ea045c2f10636123c15a80890786178c2e593670566006c06c938501aa060c31d843101160a441a1842d90ca082a045c4630eae1f1a044c5e306220bc42e58221006e024c80c808b011200141768dd306360c4c49f82ad119a1f1a1e5d0371e0606947a643c3a696122c243800527cd0eae2ea84b886230c4406e838f041e088415a950f0552024c328888125a90c4618885cb18f60ad41d54311856a083c2e584bb0a2e112a178c5cb0ace17942b385cb04421b0c18885510cb60bc411785b506d2173a178c2f10ace08842e583110cb60f0c01b82ec86231b0c35f82f1006e221c80c82ec85e330542b386c30d7e0ad40f385cb04420f2c40d42ed800a0b32138cd6f098a15147c384692492049a131c4270039033e1318f6505da3de413883ef1eda033c0028f4307ea39f42f4829321623dc420a8eeb26ea3dda138c2ed1ef2098c7b28f2b0086157c17882290ed61ef43b187130c7a09c47b685712a96126c1e9841d003a3dda138c2631eca3cac1768f79019e00142168e7d053609c418890b110ed10b61318f651e56010c2af8f4305e208a43b587bd0c7a0bb406780050bd20a4c85884f11ee21cd420a93751dd50bb61768e7d0ac2033c1318f65085a0fc47b6857f0b6110b61768e7d019e3d0c21680ed01e610fc77582b523762b52216c2631eca3cac1768e7d0ac2157c0678df529ae3cca178cf2b1e8609d413b82f08837109c98b440981da) (ReplayFast.packedGroup 6 0x449c3d59527226e323a07fc0dd05ae180c169809303220cbc109950f08d209643598127269d03d604982a706e60b4c67982fb09f20d244bf93d9206d03be03d812f169e2e4c54080dd0e0a0814049950f15de03bc07a8b91086a0cbc5c280b9093e2e5c8f891ed171e49945b540f581ba024ca8780ef15de2a04102812f17261c14289880b102a20f43d9839b0692127c5cb87eb133e2e3c0cb8b6a81df2bbc6108381084a2daa043c5eb23e501ee03d8087047a037409b8b1b02da107c06180c701b2374c07f828b06e9036632e86570d31021e03d849f00f604dc11e823f025e0db404380d9159a29b467d8aaa81b30814a9387ad0f56212441e80d901de11245ff8dcb182d03be614826518a5036661d8dcb192101ee1b48bdf025e2f745e2859b1526051407780f503e6147c1098a93025e2f745e2859b0e0a0d5c5e9879317b217ac9af8bb1025e47840028d4104ae0be4489846101b201ea07ac0370b1e04bc5ee8705152608140bf834706b606045ef8bb10c86158c341884f0f66349c1cd813702da2bfc0638387218a03d46ad417f806e08e45ed84a9005a05b40638dd30cba05fa254c23917b62a4c5f084a9025e2f7421a8bd30bd6163c382813715fe34a49e7423984722f84259941b026e2bfa259c4a9152508e6549823909530d5c5ef42398b1e2a4c0f6816d018e374c321823917bd129e04491ba893f0224ac1423f81ba08fc1ad941122ee0b4c01b8882886f321c02c9426844b007c11242958a4210da138c29511ae0a6a000c00104e10f8600083e083df00040f7439380020e4a1bac00106e908960008224878300041e0418180020602056c00101591276000862e81530004054449380022372242c0010b6511f600087ba80f7000403d446b80023b820dec001037906de00081b6876f00041db446980023632233c0010ba1113e0008968889700042e6443d80022b6a21dc0010a1110de00088da885b0004483441b8002237a19dc00106750fde0008614879f000423543c380021272036c00100d90efe0008582875b000425f43a7800217121c7c00111310e2e00088968713000430b437f800222421bec001111d049e000812686f3000435b4361800222221a6c0010de107de00081f6865b0004384869f11210c961019222829b0824175814c863f0b9c48c411d800204720fdc1fb27fd008e00980228057374497e802a862b0bbc6e8430786ae4ba2179c7ad0f521e5c3ce9441065900a62ec85df0bf600a415391f521da07ac12185510d4a18e41bf426f8cae19742a8423d81ba00a411e426b847e4a2c154877284c30844276902924a63adc0e4402380460de2082c2610ea103fe000801f04d603fc082826e8147109c05142bb84ba024c75342ab90f217fc211427787e25472137c65112d20c62127c16d088509062e4843524de4e4431d421b9eb2000412782410d821b142f18897043639cc80c824101ea3d1436380cf1eb619fc79d82811ea209bc6308f530ae20fbc2d38f2484df000400f821b1ce6406412080f50d8e3d6c18a85db0bc61b14360824f1ea23cec45089290a12223c69686791ea616241f78e8500b5093e2f082419eb23c9410d8e732032090412787210b9220b2127c001043639cc01b83be8483086c7398f5b049e18240ac886d26ea3cec13b821b1ce640647a8801f0e42106caa28f53019e0fbc120424f9eb6086c73990191ea23cec1f58f53049e098c390424f843639cc08fc001023d086e10d856905560ef210dcf3b043609d4792421b9ea209bc15a8f351e763c9486087630e261de41278f5307e2016410d8f5527224ddc20e8c871b3e3d6a10dc77904360ae402d424f856a3cd479d83e31eaa086c7ac82bb069e3cc41279417115509be79d8f511e4a43043b587251dca0adc39080f3060e435c2138f52848300047a88e230e4211b423783e11ead08f615382d705a6090437293a312960df20f3c2eb2221040e10191c525690266153837703d60dca047c2410985021e5658357069a2a8a041cccb223900060478087010600041179019002a0a42047c0832032023a043c099010e020c24380150206379a04cc093011f020c6b981e6810f4784041c0010106026414c8da504de023c043803d0106000404c82991b4a09bc2c7822f1a8608ac3b28717059a026414c8da5010e020c2ab858f0002254c65f863700ae4e0c0424099847a026414cc005025e005204cc0830b1e000411782cd0106163c000822f071e0a6403481e70845020e043838b071e020c11e8d11082a38fc9b382b68107020c11e8099010e0e2c1c782b726ce187c9b98e3a8107020c179861f064908f605c83ac813300dc0f3408f800215cc043808305e6124c04c80430456023c3b18d1519ea1dbc18f823c85e70eb4179434f8a2e4df20d0c7051325036601b80d90126068432843399c0e0c1a194c12f15090c461d1805907e2233a178c9f9025e2dba176ce0104c637ea134c0590af209a469142d99b8641a2167c2e5094d0b0e0ff8bc08557121c7ac428983aa202c893927082cf059ca01423d8b76002c11e426d815e2004207411f820e0efa08ed477023e0474652426b811e250a124c557154908c610f8654807f0ecc01f418f831e249a044c12f0111089e0dc808f1109056e0ad93028443445c61e41dd806e232a0dec8a5126d))))) (q (q (q (ReplayFast.packedGroup 6 0x37da0decded032a06f20c4c1d300ae001402e81230312096472692050fde1cfc66a934d1a7506260e98057000a03f405082810cfe0624131953f04b238a20e9c0fd00ba028402b841502460a640218e551bd238f4140867f031224ec71641bd84c6377a07ec0570142017414c8ddb0246387400280430a0613fc70c8d53056e03f43c187630a5e18943e08e1505b6384404e84048247010c30f81231c32145c12741238142017414c861f0782105430f85611bd238f407f85b119b615fc0e98e2c80bb048c30f8a470086048c30f8cff1a06158428185010b6e16c412e856d0b0233b402e83db037a1f2a091c043053233e467f80a11a260a0409185c90b96341c67895410faa06f63b690c119d5048e02b8043000a33fc14c8cf91a26028414081bd024633ac33f8e270ed220a42f286af0c9906f633f81891a0614cc6758e230f060fd43128cb32682342a091c0431a260a6467c80570cfe177c2ec861b0c42007c68784ff0a0213f428b801d1932048c64a418987de302465d413387de0fd4716818919b5048e21d81ef09961a8c263858b0151001614c80a100ae010c0028ddb072237ca07ec55d04e64bca002c23f1a1e11bc72480fd024611b420a8e3d0b92028c71681bd000a08a46f4813303a610a466d840f066204dc99b41bd8c3618840de4229882a38f40518e2d000a37a40e98cdb066204dc22141d384fe03cc19c81ac81471284051419587de0ebc056d0ff1975028605680a100ad04ce236846f01fa3924091851f037902866a28dbd1ace36bc05093730c3e370430487650e2e157400a8da70cfe09ec29285a3076a164a050cd67014236ba056c16d0087015c15a81331b1235140218107198200d440987630e261f04aa08db507c636cc6b981ad1b5d010e0998d4500ae0ad46c480ad1ae6010c2218daf1b8202842b087630f8255046da8d75027f15bc9a94133815a0ad40998d73000a10fc8dd8423014e0ab465481ed11d504ce05682b509fa041c0998375027e07cc8dd890e827f041c0998375019202b415a80b90a0613fc0e986d1086a35cc00292df170e2bb4679856f16d247b45c64133815a0ad428184ff09fa04cc09f8c7505ce049c5c3413f89fa0ad4056813303e615bc0938534826746ec21a8127121d03f623a8d36815b0ad402b861f015a36246e080439ae635146d7804310261d8c38987c12a8236d41f18db301770fbc65d40ad856a02b40f991bb1ae6188430f861b025e140427e85df0bb2178405d8cf301fa292c16f8be281fb04bc00f843b03de1a8c2c586ff00b603f4065833d08c2133c74b40fd963a2f5c1e640bb825e13fc27e8a5105be2faa056c0570a0613fc28084330bc202b43538c6c815b17842ef84332722188430f861b003e0ad405c850303a61b442808cf3017602b45968c3123da31c2056c12f194a2b7430f84af01fa32a4a3b8133015a0a6a099ce7f063503f66b9861f025e0f64056806881770314271818d2ad2103445d84ab06b2048c2fb813281671aac8ee405780ae345c15a8da11ad2015c68b8dc51ae638840598ce30abe09d40c090c11c6a1d8c1f187c12a82391202bc0571ad102160f9813f0a3a10b202bc0fd1c8a17240598ce3042e015c6d080891ada32d471a80851c42065405d8ad71cba187c416856f0885021607e8e4500ae36846b68e350166338c2af823880af026c10b80fd1c8a02cc67181951c42157c72c82591ca2015c11e80b319c642c47f284271b0e006c8aa80851cb9015e1d180fd1c8a02cc671803108e2045412b831100ae08a471a425988ee0f820cac0fd1c8a02cc6718031091e478465c80cf08da38d41d28059032a095e8f781150e3103f627f84151c42123c8f080cf08da35a472c95311ca203f470440b384b2095c6db8e5d0166391480c8e211ad2010c15a8da12a82371440187d484b3345c0598e452032105471040b384ae02be7f28427015e02cc14a81f284af35a471a90191c42140c28082571cba158430f85a91b0e01742bc83db0f961db417a8dc484af38d480c8e2107de32ec38987b70c7a396411fc46d269508f671a823983023712114d0b11b0d06b6281850100b20fc41ea419588f239420c4d3371a19060602185030a0209d402c83f1045235e41ea417f8a06140412f87d881532104054414581260622093c037025e35cc00282ac81ff187c01b856126a6110c38593372a1a2eb434f837e81eb0df418b40418082100c15c80f481df118c15d402597be01ec5078bc5152600941038bdc804b12ec5ef8bc500f6283c0778bd3152603ec21c85df077a1c349288357287a2f64380802501fe163c2d690e1176219dc1ad86bb1a82095c28b844b122622f445d40ff802a0a6c05385d9266e103c28b820a81df12ec077843317b903be03d8a0f178a2f7c1038a9280f703d403d812f008203bc5498bdd17be16740a240f5893e03bc06e807b0126543c01280f501fe04bc0938ac906a63122093c0ef05ce049c566896d14d9049e07783531df503fe0978c8919160b9c27d901281eb03d404980dd2a1e2c6c932837323ea0a9c17d863f0dd2180c0c882d32772489207ac09301ba543c097808905ae03d42f38b23166629b4173854c81eb04bc06e80932a1e084c07a832f018e030c05c82d301fe049c343824b032a07da093c1ff025e0d2444d8179035a) (ReplayFast.packedGroup 6 0x114002400b8016010a022c47b094212da005c001007a002c08f8e2c808703f466d400f820e0e52005ccc30079002623891a710a5000e03692a8800303fc000811d007a002c15a80031b5e36446a9817f001235da001c005000611ec000936d07de3952005c00b07de0fc466f400b823a003a004c03d020e17d2001c001023a000c70a83ef01fe3932000c11d000600f40008e15001238e415a80ff1b323934aa087d10175002601e80010006357408e8e151b72157c0c08cd7020e4cdc00f8045078e001428085670b924e4415a833d2376043a000c11d0002002466680a10f961c7c3e287d3023a0014319803d1b5e0ad46c882692a8235dc708821f1aea1724aa284cf0312221a004c001023a00f40839337008a001423d8633019a002429092e7023251ac1b04009807a01140839337019a007c27f850109fa31540f98c59094a118470c8801036d0006002847b007a002c0228107266e033400081ed09390006021800b07fa3594002847b0a0613fc28090c10ec61c4c3e083d507a6002429584050001002e021800b01fe06fc3e5876d0159002e002847b00164d7428184ff09fa097409191c90b6e0cb462c84331899048e0218cdf1aca09d46e040ada1823592021c0ad01761c4c410800b000a11ec31983c7007a011408383fd003e010a056c0ad01761f2c3b6800508f6328c9b68d60815b001423d936d19b5010e1248609088610fc9ae802d0bfa1bfc0664001807a39040008e548017159c0024003807a000c026856b0009000e00180fd1c31000e001847108da002c0de87e70f1a010a005c03d0016015c002830d1ba9002e9a58d368007000c3db87130fca47bc0214003800a140c27f8501015a47bc0de845308a2000c00585290a5a0eec1ed83ef07e21f2c3b68123196e0c346624123824603fc69d4123800a024c186825d21823522056c7e70f1a02b4021c0bb008600f40028123025249dc01b8d1f09220e4a094c03d1a76360c0838464824706b407f8cdf07de06fa056c7e70f1a06b4056812301fe337a091c0ad0fde1db407f8d650126157c12e92b881ff001405ac61f0147367c1128158807b04a428b803d026602d40e98d370146048c71680ad01fe3952091c1290a3e04cc002842700ca501c68c91b1085a0e242578c690d3e198a051ccdb1ac202d469b81d30abe028c0918de904f24ae2051c0b51a6e00f409981d30ec61c4c3f281ad23de38b40518e48824700140e98ca31caa158ca908dbd05ea35fa01ec1d3027e11c4724803d1c5a07bc72a83ef19761f2c3b681231ac237bc6de41ef800a11b4095413f816a34da01ec03d0267095c28b812983a613fc27e813318b20ed427f84fd0266320c27f84fd0266316409f84ff09fa140c0998c73084e074c002848909fe13f42808c93000a230c60e8e2d07de0fc472a8cdb0252326456983511bd104fe099823904ad04ce0998227000a1b1c66c4133844e074c27e813f025e08f40f78133164908f609781d309fa28d4099c2570266187c72a41ef817e048a09fc22703a6001428084fd03e608f459b8b2511e2095c1da8407085204fc2b38b310312536c11881ee847b380405a8123034a34da113c0b50392001436384f3000a02d427382270d8e4eac221423983a6001427f84fd18b20ed4aaf40b5849e07cc11c824f016a095c00281d30d8e32bc27d8259047a007c2b3936d09ba0f741ef4259816a001412c849504ad096627f84fd049e320c0e983b518b1095e0e98123082a38f2127c0b503a6048c20a85171c7902d60028491000a172405a81898ace1b0c31085e4816b074c0028553085202d411e85c90ace062435f823f803e10ea11ec50109fa08fc62a4189800a154c21485c90ace06242f240b58b9200142b3823d0866536c00f870b0d7e106c2a88887016908fe28084fd076a31fa11ec30d000908e624880048453187c09780150525089e1d686c709124da2042c42700ca02120e9c005069e047470c41bf9976028466f41bd8c5a046c22c419587fe186c0c4c621092504fe2e48225105904ae112849c824703f4687411d891a0012056c3ef015a393a07ec34f0009028628185011fed01b6030805f044d01762578b9880af06fc245811c8087140c2809378807b128421383e7117e04ac290806c801f38741f98ccc800b010c0028569265a00f4a9b91e100262eb42438479001e04bc998809726a5003e02b80430142001401e805d0ad24cb42e48cb92a6e478423c800f01e6004c5d68487261e33242148017091e140427e80fd088617843108a4b146a23e421d89d7242e1a8c0408cdd002a0d7a007c00f19ad03f6219813e80bb15a49968cb31972340c02c85030a02123c6738ceb10661d8c389934307b6344c2b68d9e807b001402b8043091e4784236803d19ce33ac41987630fca481423c8d0a807b001402b91e108da123c01e8d331ab220cc3b187e5240a11e471c403d800a015c05091e12a6e15a4996803d001e335c23f8cda807b15a424791e108da00f423c8d631c9100f604e850309fe48143f787e90e7e1db43e984050a4e00f468d827525e500f666a88331a9d001614c80050142015c02e812301fa00f420a81891c82378c140867f032a3894a9f8e390f720fd466984f1052617a20c4c1d301fa017402b8005082a00f40918299037a0624702819505da)) (q (ReplayFast.packedGroup 6 0x47b49328b7082df34245d34103805a1c140768a5b00fe540c5b18103068e076c0b78e13034a08bc5ab85ed022105be1018b71034e1eb43d885170e8a1ccc0b780f7026202e40e441db840607640ab832517361cc4a1c87af27de4742081c07f2b2e076408141d3950a2a1c2cd8a7c83974f8c55e41bb950a280c03f8b7e835b0c6c0178dd2834b062c17d88ae825b052c36e410faa5652fc33a854082170fcc32740f98676124a027c0d101f21ccc41a85bc805f06ec0178561008e013c0de94f6809f00bc023804f036d03c630f8534805f004c025804f008e005c085802f008e013c00b8013009603c414d898082173a8c7f2934d19dd03c643f8e9d1f1e4034115876303b61c4c7f28cc91896401200bc04b02da06ec00880170026263c49f8047009604c40d2810f021606b40968d41036a0644abe929b02ca0f7414e8e5b01e2178c97f92df220a072c1bd41ad8096011c0088013002e24fc0dd81a5021e263c02781ac8397072c1c28af505d6277a0e5c9f905d62dba0d6c10b0c8e55f40e585330cea093430181ad0b19072e97f81bf0eee0ba41e641bfaa561e42085d3a329fa384c211870f02160a6a0d6c86b035a2322096c04b0259043e0d281bb0022011c0278303037e078408741bfa16616dc3bb886505f1069602381bb037a013c0348011002e004c49f85df034a0cdc96f81bf00b6118c4e282f8837f09343af949b1cb506962f08047037606f402780690022005c009898f127e0694a9790b310ca0be41d041bd8c3e0a6a0ddc04b02da00520dbc561066d06b60f882aa834b266c96f410f88460a6c148858104b500ee214810e807300ec77880391e4d068e097847302d9067e5d089312701062637d956327a9060653b8ce514fd05a636b850a82a70b04039413b8cfe43d209cc6bf0301049e1a58a1c823b047400f85e30bb6049c27583ab0879049e08e801f0bc6176c23584b6823b17849b9411394720bac631410986fe367a060c2d10dd2087c125834103c6030204dc09b2a1903060ae8344813f16046cf409d86fe15d204dd4eb0b6d019e30f8067053e4d92033c5652186005c0338715077a187c0518013235e1e442c08e8502da191c36f844280cf187c7474055947228ec51a811313cd00366b98d67001a123c80c810900ce12341d485692186004c72f91e108da07a402a8ef31f523ca47e28fc319aa045431285550e6e1f941518455097a126c5d6819d1f7a3e1404e8401024d015672f83c700aa086c4bf906b20d2045446384570c4a15743b18769267e1f9441482a308aa0dbc34993110cfa45243f9405580aa033c84d8f21022a0c1202ace5f078e157404d811500aa333c39d8f1f0ed2328a04dc55d0c4a072472f8ee91eea151c13e88630f061d8c22b867d0cf61de4358809f070604e479b809b054a453406085bf023a023209cc6af011206ec4f28e75054e09c204fc38708ad015631283a9022a43bc66a819f02760b640d188e102d2328c3b187e5255a0a8c22a84bd26222eb43fd8f1b00aa0182006d1e108da15a486190190212123c033848d21323f0484b81e91ee61554651876b0e7a419478e81a5199e04e4006816b10f64124076801480cf128423c806680ab015404f85aa824f086494841098aca15fc2ba40858ac20a6a029cf4d00a6359c7a340539e723c8c2af80531dc6021473880f302a6105413b8f4b015e3d22029c08507663c8c0938f4f00a618240348f3905360fac15a85df0c3a3d22029cf23010a39c40938f4f04fa0fd42af801f1e720a6c1998f2f056a1ddc07681090202014c13b844f07da3d22093c61f290e110c09385b683031b0c1a64085a0323d1c0c48f4f0302024c083825d1dc610547a68f4b010a3d241f78f231c4611b4a4384ba8303060480c8f47003e06242ef85d9266e02540538ee3082a3d347a586210c363324881843307560d32011c02325dd062601b861f0303521c221415384ea09fc79140ad8642117a037c58b00de0fda014c153068e187c097801f0302029c31085df0bb2186c2ea834d031202b401488ed0d320e24480418994a6091c11141818c3e054c1a3829b0972177c1a38153025e187c053810d04521ad403192a90f3502b6310834702a604bc30f80a7003e08a414d80ad266e018c4c7826682a7024c1a3886502a601a42b4801f0bb235cc0e581c11aa1054e1a3886503020bfc231801f0ebe177c128862102a6052c6d184b7122642dc25d415388c604341a381530f362ba4130845a83030d1c432824b049a007c0c082a9131e24543af41818bf6007c16b81f11cb61d7a0bfc35506ae2a220a7c157284104fe122814e8267360447b412981124732091c9ef14ba28dc4ec8d011499047e097812725fd006e00d8d96823b1ecc022410f869a1a8c2334003800632a207fc2eb27c903f61728d9a8177148410a40ad85260a6c03188ac800300042dc40a18002385a039c00103bd01b6000871c80c300043ad40458002219a021d1bb0c1d00f603092a88017430c034400988f60d8a002c56307121542000c0ff000200f4002804300124c6470640098002010c718800b007a0014716848900ae34bc004936d1c51010e07e8e55008a03f40e98043001601cc01e82b5053636f445583331afd011607e8d608087074c07e8e55000a0c3c07e800b008639240048d368087) (q (ReplayFast.packedGroup 6 0x12c5c98329004e2dfc680805c8293012c5c9814d09061f32096c387245502865ce80df15ea1c1c19491b500962e4c32f874f16de10945aa817d101a1e5c3a28815040a04b41c8814902620c6417782fb16c2028415f83268293024c19481fb03ba4362096c70703da0c8a095c19716e5037e086812b16de007c0258b9301be083c06492a701264cc4a8781c302921af206fcba90d2a1bec0258b930652081427684e717422e740c28df11712037c049950e8257012c0968b928097056c5b0812b1742009c025802d1752192c1098329003e077c5b7948f03160bec36d86e50d560ddc5ce87c31732102c4ad41df82562e84013804b005a2ea43258329090608140edc695070626f20adc12b1742009c025802d1752192c1948701090608143348dd70f4604c41c186dd16dd012e194812b1742009c380848315ea012c09a870b0cd62dbc05b86a1069a07bc5b0815b1e7d04ae194870703b60d1c9da813715ea46548bd8b6f101a2024a1c87f50ffa04ac5cc41db865214341028093026e2bd40cf81352836076ca2e8ba903bb02e45b09331281904ae19481570e0e465409591ad16de2e740cb93b4839f0e0c1b5414d804e2dfc257814c839308143fc8bc0837303b421186fb2ac10606387929a81ff03fc97c41259ae605b202fc12f011206441e38125150a2d541028181086a084c6a08b8916c2035c67287e30f6602840bc83c302b2009c08685051262017a0c0c12f011206440928a850126118ca0a8ba10e0e4e7c40687f503024ed45b081b9001a2ea408e89a4830304bc54283c714a62e649888026824b02240c881c9078e02240c88181040a024c231812f04660b840e78d4114a6037c21a8b51121e055c7dd86650686006c19f81e3024a0d120e7c2e1078e02240c88181025e2d1c0e7890f236a20344248449004d073e21a8b4d2962009a0e4c3c7030208140e48435169a35044328ca6839306040e4820516a617b43038ca6839322dc0134181825e29dc56f85ed14d220d488c87e1030210d49fe8a82837304bc54280ed0476506c6f0945d05e22b9409886dc83670d5c63141b18ab2182a0d4c35108b9056e32181a882374a5c415811b02b506a608e86c882df052cab44153826255a20a6c12f0f0a0ca20a2c357029904ae0fa86d3029d040e9e7838724d5012e097832915ea52645d44003829612dc0648003037206cc00f87f703ee012c081835d0282368c1468801087d040e1848da322e90046008860c811f17841f2403f8022023a01cc03f0071006e008801a80bf0814183404d809a0f22024c0650595011e02481e8807b019c9ef4013802a4aa403182cd002612440954013808e4aa40318015059a187c2b081dd266e00f400983130ac2024c30f805f0b96432c2ba82b3090a15f41b8838b0a4612ec59484b88027000c15b400b8b92002c208801300d20034219861f0bf2007c1d5862108f9004e30f812f103d002e0978013266e002a07ec621110d021e1c49544804f009c5d3808705c22d5c52d81e1093e0372043c0fd010e040a07ec1431746040c0168af70e16009c2db8b8112220e045b886a101fa1b242ed85e30cae197c6b585510a0a482207ec10302862e8c0168af709d613845ca8b9f02fa051412a8a8701fa46dc9384145972a050c5d18103005a2bdc1c08b7103fe009c5d38705093e08345438b57034204d42f687a902a6020c89681d90591040e5c08027174e050c5d18bab01ba2a1c081814482231084a0c4087804e2e9c0a18ba3005a2bdc8e987b10e662a1c04380fd940a24344ce4087804e2e9c0a18ba3005a2bdc21a80871715009e0a18ba302de2bdc0168bab03522d5c0978a0501fa06c49f780d1150e10cc4868b8b2b2e17cc1a38865004e04420d8c12f140a03440a18ba3005a2eac37d8a8704120e743d88733064a2e020d4c143174605bc57b802d17562a1c0978a050412077c0148093226e1eb43a28b81121a073c5cd84af172a47841da8eb882df066c2f08bab035205bc0d88a8682df04bc0cd82550df608d4885816e835317845d5812f033609541c386fb140a47fc5ab414383522bdc0a18bab0392267c5b841c98392050c0d48201140a04bc06e420196ae050c5d581a915ee034407e92be8393050c5d581a915ee03741c3812f140a45c40e48a868287050c2f08ba704020b842128b56840317840d48af7040214340a1820d228608820a9c0b723ee2d5c3d687970f620834543829d22a6460ca2f817905de2d8c193815502a508361a3810f10c907be33a86710a81050e0a18b9516e206a457b9195150d050e5b881a915ee05ec28685e102860e047c181eda70204c41a38ab8828b051450241a983da04340d48b5703be45c20d4c20d03da06a403b8ba683db06a40f0cba714b60b845ab8093082d06a6086812f140a06a407e81df00524e020efc91127de026491b830101ca3aec47641a9805237820b8c80d10161d14893817103aa06a20edd43b051246620e4c0ed14b617ec91f81b181ba04bc50280fd0bf62eac57b838703fe1bec48680bf03922dc493281b1173d072605f91310d2a1d343a9879d0e62488444940dd950e2e9c5d58af7070e081406e8ba322e20b845ab899f25ba05be5b89265173d03765d5816f140a10d40b78a05174e0e1c8fc8b5701ba1bec1028b8b23e22e7c049863b0172) (ReplayFast.packedGroup 6 0x4d64008875d018102166b98ea280f70054023829b0522160408f402b840a055492f802a80a700740294073803a281a023c10702d900c630f83c10047082c01b8053004600c430f843f084e141a018c023006e44ec0184023808e014c00f803704161724805808500e6110c21f85e5085210ac385805b05ae008c1218087022d01ce01b81bd008f014c01b820b201601cc01887770c1201a4858804680e7187c3bb4053a016082c2e4926f011200dc31d8e9f084e141c02d403782da082c01a820b084e014c01b903f00e6268c82140738416172499b841100a6110c85b900b00260f2c030cb2705d6279a029c61f0c12082c213804da07e011e8058fa320860fac8254035a66e3322018c20b1dfe3abc018804d006a01a430d9003216203cc17c80472a6a016a026ceff1d5e00c410585c901da49bc31d80479d5e410420e842720760be421b8283200500d67579041087e00d43e5876d19463e8201ac41d084e321c81d40339ace00cc6b991e12a6e11e40234033a3c2019c01a848f002a11e42438fa31e523f147e080331f8500d603380150a92550c01a91e0807b005414d4035890e00d400a804d00a600f4033909a80a7019c84b404d80ce412a01ec55d090e11b401a848f10e21abc0268f75007a05ac99f404d8ad2338201ac0352032123c0068d73002a163c13e85592a864784236848700e654dc02680610c4a014c19a932f1979014e0298f03017a391a039d04d211a042c0674061809a01840298f6907e604ea030c217118e01843b1404d809a412409d908880c30ea408a80330e220164821404580e6012c0308045159101ce08d8061148a01ec59981fd1592323404b87ad0f2e01cc0a4810280e7323404b87ad0f2e1ec45648c8f01620184522807b166607f40a4835b00e502c65648061148a01ec59981fd0292056c039cc1302aa034403940978e020184522807b166607f416193cf0736398407b8c8e80f72b240308045009604346478c4f148a323407d8e61002a12dc3208c1306da02c41c182ef013230e2010c1c923be01640104061896e025c03d811b00c2323c1ad813721ee50e459982ef18721e7c9e7409780f60184647813716660e1c1b6407b80c2323c37d8ac9040a046c627807b0082012c1cf80810f5a1ea43a288490f3a057c6408c8d02ee33f40ba82870d12304c0a881d5045e19947c0917518720bbc0e74061959203340868b33159208140308c890e0e378428a9381008220341c0816d187202e40b88131035e323427a8c1280c3313c0868b331592081403d843518d6035c28b80971902055c4c38e2f0fc6304c0a68060812f01ec06b85f30e1602dc564820502ce321434f834d094619dc04b8cd1182605e41fc416780f6035c2f980b7159208140be83fb28c21bb461c815502ae1a84609866f190103de2128ab6808b29141728353008a059c07b8b33148a01f41a982e5041200b49428c8e82cf03dc5998a4500fa0d4c17281d90a2232240169597191d03de52280bf06a6291417280f70e621ebc1618c8c81ef291403e82e501ed040e05f810282b72b24646835702b6043c61c415b821a2ccc0ad810d096240020adc04106b6066c0d6814f8cba02d438782cd01b505360bc817b281a30e2068c1d103ae2914068802501a631ac9448c39253608bc8dd829d029a2ccc18e838112160bcc9748c8c829b046c0868c8f0df60e0c179839a829305ec0be8c39190a065caac8315182504ae1c1922c82372b24066c357191901166f08c8880431beca3693110332199c2aa85770ae2191441087170e26205c01088230bde0112051c243253500560d180148143024c751408f80b62e0c5be80e923ea2d7c9c0408d8c3e00da02ec6a914c1013e171804e806f00dc049801301460a3a025ca8500ba2d840aa808d276a023c542804b0df606ec907405d811a02845b78483011e012c5018a85040601745c991370f5620f41b38026814302340508af5011e012c5018a85040601745c981a5032e108c5ce81890c96009a046c0a115ea023c3578a8500ba2e4c0258a030df60e0c5b780cd034a065c17d8b5508462e74ac280d1053a046c04687ad0f521fd489682c9058e1b5c117814f12ae2e6208dd48f0dc60bec0d2834702b24a1a066ca8516c205549da808f07062dbc37d80a115ea01740258a0316fe4ad4a81874108460b7c3ca87f1013248dc15393e902360ee40f881910dc612b45cc40a1811e2a1402e8b932932009a047c0a100ba023c5d440a1950a012c501805d17262ea40868af5090604d40299167297604ac211801701420334157412b950a012c02e8b931752043457a8483004e1c0409a81bb02e5017602e804b0885037e9e581a680bb017402581bb01bd017627684eb00b9037e04980de80bb017457a40df81be2bd4108802d1752052c94c854b1d7d037e0258ea50846017475f80a18336012c5018425059d01765d480a1173a137c02e40a18096280c5d48387033605f40dc931b0e9a1e743fe911f171203a430291bb23ea0a74968405d80960e1c501805d16de4994211901280bb02fc37d81fd23d9012e194804b172601740508435095e009c5bf8b891732059c24f8b54814301740a48ba10142037c044848319e6067a02ec0df15ea0ca45d4805d1742506c9da814d02562e720a6c387040a4b7202ec0df15ea)))) (q (q (ReplayFast.packedGroup 6 0x4bc97384b900d20e3c05484a3259e0d344a3829b2872117a003c035002a06f400a801d0bbe002c03d85c9086618842fc812f003e004c99b841107560d3401b80f9002a187c310801d086601ec0978013003e172401a93370bf2177c1d5834d014e002c01d82470ada440c00380630062182401c8017025e3a34014812f0a3100e6236803904ba482425a83e90b4a209441387bd0eda0eec1158f92806f20fc25d4007803a01ec01a85c90866188430f85f9083a00c4097801f0c1200542ef800705f24cdc05383ab0046440c1a6400784ba005c801900d200a092441088270e261db4003822b1f1d00d6049801d0866187c018801500f600dc17c8035007a00a4732403d8062187c01b807b002a0be401480310c3e00dc03d801d002a00d403484330bf2007c27b84cb01fa011a01bc981002e187c0188609002a3a74806900505fa3e3a01ac21d03f2422a00ec035006e005c01886090c3e00747cb8ea520560bf4810403780f600d401886090c3e07cc7438517043a422c1fa82fd20e100d630f9019025e005401b803d003a00d41ca8cee806f00741ca8036807b024c01e80490c3e005414980630c3604bc00f92a9008e091c16f81328093187c00a829300c6186c097801f009100f630f80150526018c30d812f003e4aa46e78247008d00c600a80311d1200340349371059900c6018803d0bf2162c09780652552007c00a8046807b00c41148092806300c430f803c80630054018846300f601a2018c5f9002a06d494d83dd216618842ef8222802f004400a801700be024c00b805f0062015415d805b21da0a74153804d01d6436c0f281eb003e01a43ba83c50635015600b805f0062024c0338068809b178400b4031802e01342f08030809b0134030801700be260403580b509760154172941b1b0a2baa02ac6af13f6361402a406b8d5e005c02f8981009a025402d85fb03e621fc0474061802e017c51a82e516f9013600b805f012a2604026806b036d0136304843300e2145c03d804c8063005c02f8b8305ca28ea00bc08100ee01cc175801718ca1a5404b80310366082451840178102043403080bf010201dc039810d00c205ec1758097002e0adc14e809918b61e848f4409981020bac086806100ee01cc0bd8097002e005477e83970efa31742708f08802f1ddc02d8015002d025e1c1838118ca0434593408180b628dc04087050132018404b8a23084a49949d18a3b146602e45584017802e036432e80e525ce036a00bc3130636048400b8105023a035204bc77700b6025c51d8015023a053c189831b01aa048400b8104812f026403080310d2a025c5ac40998eee016c00f809b0132288a04dd3a3019600fa04cc015021a28ec1c18695006202043bb805b0132005c0a081050dd209ac0938a308133043451d83830d2a00c4040831b0c86270404bc357022502061028030807f0a9c0c7803f01c101de02d9289087d01ce1758c2c80bf005430f805b0bf6007c14d829300c601269548243008f18843af83ad01e900c655d82eb139900ae00a809a802300ac018801126c500c600a8137035a11b400f8313063604840b686b30056011c05b807b002204bc2db822d004e04a408e8031132e29e442a40318022118c024402b808e017c018814300e604dc008807715122b040bf938927420c7c47f880d01321d143cb884905f600ac5b2407780be00c40a18137025e01dc47f838714c222dc1ab93a115ca203404c87450f2e212417d802b15cd01de02f8031028604dc097938914c2506c1a38a7922e22b7c04082a100ed0206018813700be050c9c4899f14c101de53d9389028501ce02f812f008e012a02fc01100be129c0f9405f80be00c409b807305ce0d4c03b8a9f12da298a03bc05f05ce04dc0088a6f00ee00c2039c05f05ce00c402f8703026e00445378515102a1ecc79e405f825e097401881370906017c039941b16822b9445b407399422fe416e88b680bf04bca924031826e00c4023805f0022181c097807305ce2bcc06e93cf0f5a1ebc424883116fa02240b4894480e700443038a6f025e01cc6008089082501ce0088a6f0c0e3cf436a85e70bda01cc5f991f7239a310c14e8dd9167901ce00886070be223bc5be405f8022181c5d28b3f193e0b9c2f881a0808f005402380538522027c14d4031802204bc64e8ad900a600c41ab8c9a8063011c008812f026e2cec1c3805f052208bc64d812f279e1ea43ce838715b2120425c94390061017e0978ad906b6326c41d8c1e80a700440978c9d026e2cec1c38ad900960d4c008812f15b231740408015008e3ab2018d0f7134e3102008c0470022005402f803100a604bc28f81090b8e52a202fc047007a014e09785b7024a014c02f8011086a011c09784830112090403940898b36167c0134053802a004421a812500a500c6033803080bf017c02d807b0022011c12082f680f71234019405f8022084c02394c88023005403d8435008e03240088089045a025c02f8084812f04bc0258aeb14fa2dd410285eb2832513499d8999021e2a82044cd7300f6011c0db40119ae601ec02381b700f608b4008830b00be016a008c07b045a03246b98089008e03b400882f900b625f4ac18998802301ec432807b045a04bc02580c7018635cc0808213008e004402d851729a2009a008c0890252) (q (ReplayFast.packedGroup 6 0x61c0a3804501ce0af403b403f83164a0c04f80cb007e039c07b8077057a02cc022403f856a063a000c09f08da0e0c04a802d00d217b410886f7111a00fc06580c501ae02a402f825300ba19b40228693000100fe1088383012a223404f85ed0dee42dc0228693007e058c0b0805f00ba19b4000403f8422468c45c80f8805f039407e88ec805b062c95e86e5115e0c041539237186a032c476401f817e033c00f80150241008e04f86f70d260ac40e68185245628c404a80bf019e0d1c153928b0185007604f806101da144a00cc209073e1eb442487f50e8a055c8ef946d033202c498083b100b201e42c883d70e7243ba009c85f0f45002622387f10ffa0062002c517000a011c00986cf07ba008a002c005005e005400e8009122612da004c6a10d7e0054480400580261b3c00e91e1002a0014385802d0d92027444383bf0011004e2ed870b0a7e004c725402f808e178c34f856f005e10a4a6180bc805f1c2c2b7869f013a00748f085e30bb60054002802d069a03641c4823f0cf2161c38780098526031c05082bb00162bac039811f15c62d2a002c0050ade06040234005800a00542ed80472536010c474802f007e03fa002c0150bb61c2c02380a30c0a392c0028008807b16840824023896e007632f8015005a007401e80530149007601684eb0e1601ec0328015004602d404980571302036c6c5801c816b005436486a11c96240412380b480cb1c2c275804700f615bc06a84af005a02ec00a8427033a10bc94d83cf0932019414880a5018e33ba091c50d006104860ca831a820b022401c409d8ac60272021ccb50085001e0038104823f001ca7a40f5800e03d2079c00701e504760038e848237001c2414041800e0102068c00701a1033e00380ce8183001c06040bf800e02fa04fc007013d04660038a9a822f001c5f24113800e2fda024c0070091043e0038bbc8217001c5f84109800e2c12081c0071769034e0038bf8815f001c5f640a5806200b46b982b5015e034c052940105ae031c01540af802a2ae202ac2112531012e025800705ce0b9402a404b800e012a02bc0070b6d00ae0578057002a0044015829b05aa260480540af80220054018851705ee402c057802b05363a8c4c0402b800e00aa01dc103007609f401441079706342457541058396074a081c8d902050146065805081630d5c0e440ad800e0562017d0b30159007e017801e80cb0194058400980120a6a05ac01505220a4c00880b48063001c018410380f63e9a063c007018d0406257806a812f0bac04c4047800e011a025c097009502d605a831a812f0bac04b403f87ba264200fc01f007d004e00f826e8023004400940ff803e06fa07ec01f1d7502ee00880ba800b007c00240fb8022441207cc01f131d03de00f826c81eb004407f40f380220dea076c0110a7103ae008811881cf007c40040e3803e0eda070c0111ce90376008895081b7004450040d9803e24a206bc01f0fed034e00891fc81a3004452d40cf80220f42066c01f0ef5032600f8774818f004421140c38022373a060c011165d02fe0088b38817b007c2fe40b780224cda058c011255102ae00f83788153007c34340a78022274204fc01113b1026e0088a0a813300444ff40978022277a04ac0111395023e0088a12810f00444f0408380222822040c011143501f60088a1480ef00444e7407580222772039c01113f501c600889cc80db0044506406b80222842034c011138d019e0088a1880c300444eb405f8022274a02ec0111391016e00889da80ab00444f7404d8022270a024c011142d011e008843e808b00444ea403d802232a2004c51f016a004408c801f002a159c166803d0012128c4d583a702721614137403d816a005416680070a2e147c008801f007a551c21f94db0d7e33444438429010d00f605a8015059a018c00883950026001c99c9337175a00f438783fe807b001c21f8517016a12bc0ce88e90462060c1c68cef140e005c5d980ff0b363a3405f81228077001c00893731d7d002e003800a8073001c0254035842206342718035038a052c9554035838e0714a3885f7032500861a991a48017318c3808035164e00540108045002e2aec005813512ca020c62b8155181650e43358c2c806b002c6318021008a005455d810d18ca192c00b84b7040a1e3c01a86690706302ca1c8c2c806b0084022864b1576005c1cc82050f1e1eac369883d10f9008601080318022110a010c011146e318c00b8021164e00d400582c30f5a21243fa87450f522aec0ff803118b605f4a7a846d095e315c0ab81990392477c226946d00da01d40698364806b0084593803118b6005c01b4021806a318c55d8017001600b4632897712f200842578c56804308145e087ad10921fd43a287b323be01f4010403783fe04b2018c0370062319434f82c4806300dc2578c5700622aec63186f502ae005c1ab8153010500c60188aba806f102401ac011146d00c600b8b27040a1bec357862b073a1ec40088805146d00a600380110886145c834401d80ba0d4c055400baa32001e2f0801d0bf200c4003843103e210cc00f85df0bb20eac005802f08822002005c01d0bf2188400f84330bb2177c1d5834d0016005401880070862038c4c882668017007403d8621002a17e401880070862039c0f884330c3e) (ReplayFast.packedGroup 5 0x81c5e5401382462fca005c00b01a6001401b400b8232008408480370016044c1ab84ed0422012410486b502de052c05784af253207143498117006605e40458383088a004c6b9864329fd002e08c86fb00920824012811306ae192c005803b03b600ca01dc0250226007c00e864b0d5e048409888f52716040ca1f81168017007c00e8119004a044c32586fb009208241ad8103035201fc00540218016048c08583870232008401294990225008608c804900fe044c4b08020806f048c0854033977e2a34087809b040e2ee2017c2fb289e06bc09f80f8803f097400f4021895e045a00fc01d004200c4002807b018e007a015ca9f1a12298a010c02b003a031c049801500422a3a015c06d018e01ec00e8031000a007e07880ef014100760918b5301260014063807b01e21a3c5a54011803a00540088052803b00c400f80570126007400a92de803b007c06880c7002e00f409880cf046e024c02b800500560264257801b019248dc06e801c80570b941758038803f007c24b802a803f00cc015400d801a184200ec0290076041200dc01b0081002600488448037012c06880f32932033a006c01b003a067400680570126046c06d898109720bac04286b4803b0034257803080370d1c00d8a5310c9006e006801b00ae0d1c049811b10ca036c4c084b9003a082404486b5068602e4374804f050a04742e1400d80360d1c0498865097612dc108956914a640a4489800d2ada0144037401b868e052c0a0814710ca12ec25b8211006a19dc52981651226006c2c580cd01c500760ae816101fa0702000c031000a01d404f801f008a00040268387006e47c405f801d00ed007e01180750002013400f80bf22221eac41e87a9225a1ec43aa87ad0f2e0e1c07d809f0dee01a42f6802f012a33cc0cb9559053a017417782c903ae076428781ab0d72190c09886d306360d1c195402f804601d4000804d003e02fc88887ab107a0e1c6e5809e803f007c03a8023800a00c200fc01f24ca025200fc001009a027c37b9187053a46ec023401d8c0a03a404f86f7000201348dd91f5053a461c04a40018002043403a4001813e016c37b8001014e052c011801d003e203c36a86930d2a20c43098045012a499405f40238002029c0a5809f0dee08442769569095e4a64022805f012a199c1c182651f52086c011885b022a06c442b88490d01007e04f805b00c203b400e9173102a26bc1c187b30c86025418c82fb060201740618419222e01a4017801e8003027c000864b2886216c42e884910621774038401fa46e02fa000c0310706025423686af013e084400f802d00d2000401f91a3216e))) (q (ReplayFast.packedGroup 4 0x199c0048628802f1c140f383870c961eb43d58849107a1a04369887c8027001454f800380620014001800b00420202001c1230026002c00b8d0900060074005801705d6081400c8207160e13b40a58055125a00ca00ccbcf003a002c00b857b0f5620f401b8afc8007007400b801f000600bc257800b040e0d5c175870502de2c040a28018805f002c1038bc8803f005c684800a803b002c00b8d09004a002c00b82eb040a00bc0018357040e192c3c78669175e2f2457e801f003a0d6c01a40038016005c1758205003e00745838bef042206342719569216e51c40628da3000602ac14b80350b1e04cc308402f8016005c175870500762c1c0178bb72a062f3a017c00b05d6007c00e835b007e2f9c020802f0065010606f886e807f007c00e835b00160baca1f90f700660bbc1c19115034d00ee00580170e0a15ec32587ab107a546a00bc20500161c1400f801d00ce0d5c00b80252932192c043803b011e1a4c3e189bd00d60e0c04d943f010613d442d951a807755a485b8131000623d401a8082802f019c1ab800b002e349c3d5883d006e021c0808d0100d900de10884ed02964a641328032802f019c1ab8205002e03d410884ed02de052c04792990d26299c019401780ce12bc00b8d01018100865fd820717a1004e005801300fa) (q (ReplayFast.packedGroup 3 0x3740144009804e008c001800100e600f41ab8031040a00e4070801b1aae12bc04b4007800600040138357040a00e40638f3d11de01ca001c007004e00e4000820700462e0c2bd87af10620bac10287052562000c088802d1865001e01c8001004e081c0118106800300c40008209019e001454480391a122984003800c8007002400181231531002600180050026002400080bf153e08240058a63042213b40a5816f253200cc556812a8017000c000800b000a066c015401380062a72004c00300160024009813d0001004e0018a8e801304cc1a380250026192c001800b00022a3c2cd801714c600d454b803f152a) (ReplayFast.packedGroup 2 0xa80110006000418d40038006014a000c003000221fc04891c88007004400a8031000a02341fe800101d602dc166800f00c6000c0d793a3015a096a001c6472822528a000c001040a008c01c802706ae000c003805700e600f400580e1001223bc8e8400b805a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35353 : (runProg 6 (evenMask 217) (s35353,get4 s35353 0) p35353).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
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
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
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
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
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
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h32 h38 h46 h76 h82 h86 h88 h90 h94 h100 h102 h104 h108 h118 h124
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u96 := (R u32 Z1606 32)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s35353 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3737,(R (R Z7501 u88 88) u94 94),(R u1 Z3 1)⟩,⟨(R u15 Z762 15),Z4780,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1879 38),Z5594,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u127 Z2849 127),(R (R Z6519 u46 46) u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z161,(R Z3976 u76 76),(R Z7763 u46 46),Z161⟩,⟨Z988,(R Z4930 u76 76),Z988,Z988⟩,⟨Z2168,Z5840,Z2168,Z2168⟩,⟨(R Z3092 u44 44),(R (R Z6750 u82 82) u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u104 Z383 104),Z4196,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u90 Z1267 90),Z5096,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6066,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 (R u32 Z3271 32) 63),Z6973,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4624,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u32 Z1503 32),(R (R Z5275 u100 100) u124 124),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u113 Z2624 113),Z6282,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3524,(R Z7178 u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3793,(R (R Z7535 u46 46) u88 88),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4836 u124 124),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1999 u40 40),Z5649,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u118 (R u104 Z2899 104) 118),Z6567,(R u118 (R u104 Z2899 104) 118),(R u118 (R u104 Z2899 104) 118)⟩⟩,⟨⟨(R u1 Z211 1),Z4040,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1045 u22 22),(R (R Z4981 u76 76) u100 100),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u108 Z2217 108),(R Z5872 u124 124),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3154 127),(R Z6796 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4338,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1355,(R Z5136 u124 124),Z1355,Z1355⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6110,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3335,(R Z7033 u46 46),Z3335,Z3335⟩⟩,⟨⟨Z682,Z4684,Z682,Z682⟩,⟨Z1659,Z5307,Z1659,Z1659⟩,⟨Z2667,Z6347,Z2667,Z2667⟩,⟨Z3595,(R Z7228 u82 82),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3849,Z7649,(R u1 Z44 1)⟩,⟨Z949,(R Z4881 u124 124),Z949,Z949⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5702,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z2961,Z6619,Z2961,Z2961⟩⟩,⟨⟨(R Z268 u22 22),(R Z4098 u76 76),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1141,(R Z5032 u76 76),Z1141,Z1141⟩,⟨(R Z2318 u46 46),(R Z5975 u88 88),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u118 Z3211 118),(R Z6836 u94 94),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u90 Z491 90),Z4440,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1390,(R Z5190 u124 124),Z1390,Z1390⟩,⟨(R u113 Z2532 113),(R Z6174 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3432,(R (R Z7091 u46 46) u88 88),Z3432,Z3432⟩⟩,⟨⟨(R Z718 u94 94),(R Z4732 u124 124),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5453,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2718 49),(R Z6391 u88 88),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3642,(R (R Z7279 u46 46) u82 82),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3879,(R (R Z7708 u46 46) u94 94),(R u65 Z116 65)⟩,⟨Z972,(R Z4904 u76 76),Z972,Z972⟩,⟨Z2122,(R Z5785 u100 100),Z2122,Z2122⟩,⟨(R u90 Z3011 90),(R Z6714 u82 82),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u79 Z340 79),Z4144,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u32 Z1191 32),(R Z5055 u76 76),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2377,Z6026,Z2377,Z2377⟩,⟨(R u127 Z3252 127),(R Z6884 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4504,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1452,Z5244,Z1452,Z1452⟩,⟨(R u118 (R u113 Z2568 113) 118),(R (R Z6219 u46 46) u82 82),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3467,(R Z7133 u46 46),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z742 79),Z4753,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1810,Z5493,Z1810,Z1810⟩,⟨(R u118 (R u86 Z2794 86) 118),Z6462,(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩,⟨Z3686,(R Z7343 u94 94),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3758,(R Z7506 u88 88),(R u1 Z8 1)⟩,⟨(R u32 (R u15 Z766 15) 32),Z4800,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1912,(R Z5613 u100 100),Z1912,Z1912⟩,⟨Z2859,(R Z6531 u94 94),Z2859,Z2859⟩⟩,⟨⟨Z173,Z3992,(R Z7783 u46 46),Z173⟩,⟨Z1004,(R Z4936 u76 76),Z1004,Z1004⟩,⟨(R u108 Z2174 108),Z5847,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z3096 u44 44),(R Z6755 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u104 Z394 104),Z4238,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u90 Z1317 90),Z5101,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6078,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3292 127),(R (R Z6988 u46 46) u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4640,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5289,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2635 113),(R Z6295 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3550,(R Z7192 u82 82),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,(R Z7556 u88 88),(R u65 Z31 65)⟩,⟨(R Z887 u22 22),(R Z4847 u124 124),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u104 Z2006 104),(R Z5665 u100 100),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2926 49),Z6579,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4048,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u86 Z1052 86),(R Z4990 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u108 Z2224 108),Z5907,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3165 127),Z6808,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4350,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1363 u31 31),(R (R Z5155 u100 100) u124 124),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u49 Z2511 49),(R Z6126 u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3375,(R (R Z7049 u46 46) u82 82),Z3375,Z3375⟩⟩,⟨⟨(R Z693 u46 46),Z4700,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5311,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2672,(R (R Z6358 u88 88) u94 94),Z2672,Z2672⟩,⟨Z3614,(R (R (R Z7244 u46 46) u82 82) u94 94),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3860,(R Z7674 u46 46),(R u65 Z65 65)⟩,⟨Z953,Z4889,Z953,Z953⟩,⟨Z2089,Z5706,Z2089,Z2089⟩,⟨Z2976,(R Z6659 u46 46),Z2976,Z2976⟩⟩,⟨⟨(R u86 Z287 86),(R Z4110 u76 76),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R Z1153 u31 31),(R Z5039 u76 76),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2328,(R Z5986 u94 94),Z2328,Z2328⟩,⟨(R Z3226 u94 94),Z6842,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z503,Z4456,Z503,Z503⟩,⟨(R u32 Z1399 32),Z5210,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u113 Z2536 113),(R Z6183 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3437,Z7109,Z3437,Z3437⟩⟩,⟨⟨(R Z722 u94 94),(R Z4738 u76 76),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1770,(R Z5468 u100 100),Z1770,Z1770⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6406 u94 94),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3649,(R Z7293 u88 88),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3883,(R (R Z7727 u46 46) u94 94),(R u65 Z127 65)⟩,⟨Z976,(R (R Z4911 u76 76) u100 100),Z976,Z976⟩,⟨Z2134,Z5818,Z2134,Z2134⟩,⟨(R u63 Z3025 63),Z6722,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4164,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1201,Z5061,Z1201,Z1201⟩,⟨Z2384,(R Z6034 u82 82),Z2384,Z2384⟩,⟨(R u127 Z3257 127),(R Z6897 u46 46),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z567,Z4512,Z567,Z567⟩,⟨(R Z1468 u31 31),Z5250,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z6231 u82 82),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3493,(R Z7141 u46 46),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z747 79),Z4760,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1814 u100 100),Z5498,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2808 63),(R Z6479 u46 46),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3701,Z7374,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3762,(R (R Z7512 u88 88) u94 94),(R u65 Z19 65)⟩,⟨(R u79 Z788 79),Z4807,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1922 u102 102),Z5626,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2882 u40 40) u54 54),Z6539,(R (R Z2882 u40 40) u54 54),(R (R Z2882 u40 40) u54 54)⟩⟩,⟨⟨(R Z190 u100 100),(R Z4012 u100 100),(R Z7804 u46 46),(R Z190 u100 100)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4958 u76 76),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u108 Z2178 108),(R Z5852 u124 124),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u63 Z3126 63),Z6767,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4246 u124 124),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),Z5123,(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨(R (R Z2477 u44 44) u46 46),Z6090,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨Z3317,Z6995,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z657 79),Z4652,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u32 Z1617 32),Z5294,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2652,Z6311,Z2652,Z2652⟩,⟨Z3559,(R (R (R Z7204 u82 82) u88 88) u94 94),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3829,Z7596,(R u1 Z36 1)⟩,⟨Z922,(R Z4862 u100 100),Z922,Z922⟩,⟨Z2029,Z5681,Z2029,Z2029⟩,⟨(R u113 Z2943 113),Z6591,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4062 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1063,(R Z4999 u76 76),Z1063,Z1063⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u124 124),Z5954,(R (R u108 (R Z2289 u100 100) 108) u124 124),(R (R u108 (R Z2289 u100 100) 108) u124 124)⟩,⟨Z3184,Z6820,Z3184,Z3184⟩⟩,⟨⟨Z459,Z4360,Z459,Z459⟩,⟨Z1370,Z5174,Z1370,Z1370⟩,⟨(R u49 Z2524 49),Z6138,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3395,(R Z7057 u94 94),Z3395,Z3395⟩⟩,⟨⟨(R Z697 u46 46),Z4710,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5436,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2694 u100 100) u124 124),(R Z6366 u88 88),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3618,(R Z7251 u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3866,(R Z7689 u94 94),(R Z87 u82 82)⟩,⟨Z963,Z4894,Z963,Z963⟩,⟨Z2104,(R (R Z5772 u100 100) u124 124),Z2104,Z2104⟩,⟨(R Z2990 u26 26),Z6671,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4118 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1174,(R Z5046 u76 76),Z1174,Z1174⟩,⟨Z2339,Z5998,Z2339,Z2339⟩,⟨(R u63 Z3235 63),(R Z6852 u46 46),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z512,Z4466,Z512,Z512⟩,⟨Z1404,Z5216,Z1404,Z1404⟩,⟨(R u113 Z2540 113),(R Z6194 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3454,(R Z7118 u94 94),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z728 15),(R Z4744 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1774,(R Z5472 u100 100),Z1774,Z1774⟩,⟨(R u113 Z2743 113),Z6426,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3663,(R Z7310 u88 88),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z139,Z3902,(R Z7737 u46 46),Z139⟩,⟨Z980,(R Z4918 u76 76),Z980,Z980⟩,⟨Z2145,Z5827,Z2145,Z2145⟩,⟨(R u127 Z3057 127),Z6736,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z359,Z4174,Z359,Z359⟩,⟨Z1247,Z5067,Z1247,Z1247⟩,⟨Z2393,Z6043,Z2393,Z2393⟩,⟨(R u127 Z3263 127),(R Z6907 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4572 u100 100),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1491,(R Z5256 u124 124),Z1491,Z1491⟩,⟨(R u49 Z2597 49),Z6246,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3500,Z7151,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z751 79),(R Z4766 u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1822,Z5503,Z1822,Z1822⟩,⟨(R u63 Z2821 63),(R Z6494 u94 94),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3716,(R Z7430 u46 46),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3767,(R Z7525 u88 88),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4811 u124 124),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R (R (R u38 Z1948 38) u40 40) u46 46) u54 54),Z5638,(R (R (R (R u38 Z1948 38) u40 40) u46 46) u54 54),(R (R (R (R u38 Z1948 38) u40 40) u46 46) u54 54)⟩,⟨(R u118 Z2886 118),(R Z6555 u46 46),(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨Z194,Z4028,(R Z7839 u46 46),Z194⟩,⟨(R Z1021 u88 88),(R Z4962 u76 76),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2187,(R Z5864 u124 124),Z2187,Z2187⟩,⟨(R u63 Z3140 63),(R Z6789 u46 46),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4322,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),(R Z5128 u100 100),(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨(R u108 Z2492 108),(R Z6102 u82 82),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3323,Z7006,Z3323,Z3323⟩⟩,⟨⟨Z669,(R Z4668 u124 124),Z669,Z669⟩,⟨(R u32 (R Z1628 u31 31) 32),Z5300,(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨Z2661,Z6327,Z2661,Z2661⟩,⟨Z3578,(R (R Z7212 u82 82) u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3842,(R Z7640 u94 94),(R u1 Z40 1)⟩,⟨Z939,(R (R Z4866 u100 100) u124 124),Z939,Z939⟩,⟨(R u104 Z2076 104),Z5690,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u113 Z2953 113),Z6607,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z247,(R Z4076 u76 76),Z247,Z247⟩,⟨Z1129,(R (R Z5017 u76 76) u100 100),Z1129,Z1129⟩,⟨(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),(R Z5962 u82 82),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124)⟩,⟨(R (R Z3201 u46 46) u54 54),(R Z6829 u94 94),(R (R Z3201 u46 46) u54 54),(R (R Z3201 u46 46) u54 54)⟩⟩,⟨⟨(R Z482 u26 26),Z4368,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1381,Z5184,Z1381,Z1381⟩,⟨(R u113 Z2528 113),Z6158,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3413,(R Z7083 u88 88),Z3413,Z3413⟩⟩,⟨⟨Z708,(R Z4722 u124 124),Z708,Z708⟩,⟨(R u38 Z1725 38),(R Z5444 u100 100),(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨(R (R Z2699 u100 100) u124 124),(R Z6379 u88 88),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,⟨Z3633,(R (R Z7261 u46 46) u82 82),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3875,(R Z7696 u94 94),(R u1 Z92 1)⟩,⟨Z967,Z4898,Z967,Z967⟩,⟨Z2109,(R Z5779 u100 100),Z2109,Z2109⟩,⟨(R u90 Z3001 90),(R Z6699 u46 46),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u79 Z328 79),Z4132,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1180 u88 88),(R Z5051 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2344,(R Z6014 u46 46),Z2344,Z2344⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z6870 u46 46),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4488,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1414,Z5221,Z1414,Z1414⟩,⟨(R u49 Z2545 49),(R Z6203 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3460,(R (R Z7124 u46 46) u94 94),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z735 15),(R Z4748 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1789,Z5488,Z1789,Z1789⟩,⟨(R u118 (R u86 Z2783 86) 118),Z6454,(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩,⟨Z3680,(R Z7319 u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z152,Z3958,Z7745,Z152⟩,⟨Z984,(R Z4924 u76 76),Z984,Z984⟩,⟨(R u108 Z2164 108),Z5831,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z3068 u124 124),(R Z6744 u46 46),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R Z377 u40 40),(R Z4184 u124 124),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R Z1260 u26 26),Z5072,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2399 u102 102),Z6055,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3267 63),(R Z6947 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z618,(R Z4579 u100 100),Z618,Z618⟩,⟨(R Z1495 u94 94),(R Z5271 u100 100),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2610 49),Z6258,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3517,Z7171,Z3517,Z3517⟩⟩,⟨⟨Z758,Z4772,Z758,Z758⟩,⟨Z1871,Z5507,Z1871,Z1871⟩,⟨(R u127 Z2840 127),(R Z6502 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3722,Z7452,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3739,(R Z7502 u88 88),(R u1 Z5 1)⟩,⟨(R u15 Z763 15),Z4781,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1880 38),(R Z5596 u124 124),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u127 Z2850 127),(R Z6522 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z162,Z3980,(R Z7765 u46 46),Z162⟩,⟨Z989,(R Z4933 u76 76),Z989,Z989⟩,⟨Z2169,Z5843,Z2169,Z2169⟩,⟨Z3093,(R Z6752 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u104 Z386 104),Z4202,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u90 Z1268 90),Z5098,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6067,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3272 63),(R Z6978 u46 46),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z633 15),Z4628,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u32 Z1504 32),(R Z5276 u100 100),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u113 Z2632 113),Z6283,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3536,(R Z7180 u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3794,(R Z7536 u88 88),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4839 u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2001 u40 40),(R Z5650 u124 124),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2912,Z6570,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z213 1),(R Z4042 u124 124),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1046 u22 22),(R Z4984 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u108 Z2218 108),Z5879,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3162 127),(R Z6797 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4342,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1356,(R Z5150 u100 100),Z1356,Z1356⟩,⟨(R u108 Z2499 108),(R Z6114 u88 88),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3352,(R Z7041 u82 82),Z3352,Z3352⟩⟩,⟨⟨Z683,(R Z4688 u124 124),Z683,Z683⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5308 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2669,(R Z6350 u88 88),Z2669,Z2669⟩,⟨Z3598,(R (R Z7234 u46 46) u82 82),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,(R Z7656 u46 46),(R u1 Z45 1)⟩,⟨Z950,Z4882,Z950,Z950⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),(R Z5703 u124 124),(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨Z2965,Z6626,Z2965,Z2965⟩⟩,⟨⟨(R u86 Z276 86),(R Z4100 u76 76),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1142,(R Z5033 u76 76),Z1142,Z1142⟩,⟨(R Z2319 u46 46),Z5978,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u118 Z3214 118),(R Z6838 u94 94),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨Z492,Z4444,Z492,Z492⟩,⟨Z1392,Z5191,Z1392,Z1392⟩,⟨(R u113 Z2533 113),(R (R Z6178 u82 82) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3433,(R Z7094 u88 88),Z3433,Z3433⟩⟩,⟨⟨Z719,(R Z4733 u76 76),Z719,Z719⟩,⟨(R Z1762 u100 100),(R Z5465 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2719 49),(R Z6398 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3644,(R (R Z7287 u46 46) u82 82),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3880,(R Z7711 u94 94),(R u65 Z117 65)⟩,⟨Z973,(R Z4906 u76 76),Z973,Z973⟩,⟨Z2125,(R (R Z5786 u100 100) u124 124),Z2125,Z2125⟩,⟨(R Z3012 u124 124),Z6719,(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4152 u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1192,(R (R Z5056 u76 76) u124 124),Z1192,Z1192⟩,⟨Z2378,Z6027,Z2378,Z2378⟩,⟨(R u127 Z3253 127),Z6889,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4506 u124 124),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1455,(R Z5245 u124 124),Z1455,Z1455⟩,⟨(R u113 Z2569 113),(R Z6222 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3488,Z7134,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z743 79),Z4755,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1811,Z5495,Z1811,Z1811⟩,⟨(R u118 (R u86 Z2797 86) 118),Z6463,(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩,⟨Z3688,Z7354,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3759,(R (R Z7508 u46 46) u88 88),(R u1 Z9 1)⟩,⟨(R u15 Z767 15),Z4801,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1918 u102 102),(R Z5614 u100 100),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2866,Z6534,Z2866,Z2866⟩⟩,⟨⟨Z179,Z3998,(R Z7791 u46 46),Z179⟩,⟨Z1005,(R Z4953 u76 76),Z1005,Z1005⟩,⟨(R u108 Z2175 108),Z5849,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3097 u44 44),(R (R Z6760 u46 46) u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u104 Z397 104),Z4240,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u90 Z1318 90),(R Z5117 u100 100),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6079,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3293 127),(R Z6989 u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4644 u124 124),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5290 u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2636 113),Z6298,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3553,(R Z7193 u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3826,(R (R Z7561 u46 46) u88 88),(R u65 Z32 65)⟩,⟨(R Z888 u26 26),Z4848,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u104 Z2007 104),(R Z5668 u100 100),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2930 49),(R Z6586 u46 46),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4050 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u86 Z1053 86),(R Z4995 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u108 Z2225 108),Z5919,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3166 127),(R Z6814 u46 46),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4354,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1364 u31 31),(R Z5156 u100 100),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u49 Z2514 49),Z6130,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3378,(R Z7052 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R Z694 u46 46),(R Z4704 u124 124),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5312 u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2673,(R (R Z6359 u88 88) u94 94),Z2673,Z2673⟩,⟨Z3615,(R (R Z7245 u82 82) u94 94),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R Z7682 u46 46),(R u65 Z66 65)⟩,⟨Z960,Z4890,Z960,Z960⟩,⟨Z2090,(R Z5707 u124 124),Z2090,Z2090⟩,⟨Z2977,Z6662,Z2977,Z2977⟩⟩,⟨⟨(R u86 Z290 86),(R Z4112 u76 76),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R Z1154 u31 31),(R (R Z5040 u76 76) u124 124),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2329,Z5990,Z2329,Z2329⟩,⟨(R u63 Z3232 63),(R Z6844 u46 46),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u90 Z504 90),Z4458,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u32 Z1400 32),(R Z5212 u100 100),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u113 Z2537 113),(R Z6186 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3439,Z7110,Z3439,Z3439⟩⟩,⟨⟨(R Z723 u94 94),(R Z4739 u76 76),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1771,(R Z5469 u100 100),Z1771,Z1771⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6410,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3651,(R Z7307 u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3884,(R (R Z7729 u46 46) u94 94),(R u65 Z128 65)⟩,⟨Z977,(R Z4913 u76 76),Z977,Z977⟩,⟨Z2135,Z5820,Z2135,Z2135⟩,⟨(R u63 Z3030 63),(R Z6727 u46 46),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z349,Z4168,Z349,Z349⟩,⟨(R u32 Z1202 32),(R Z5063 u100 100),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2386,(R Z6035 u82 82),Z2386,Z2386⟩,⟨(R u127 Z3259 127),Z6900,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z579,(R Z4560 u100 100),Z579,Z579⟩,⟨(R Z1470 u31 31),Z5251,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2575 113),Z6234,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3495,Z7142,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z748 79),Z4761,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1815 u100 100),Z5499,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u63 Z2814 63),Z6482,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3703,(R (R Z7400 u88 88) u94 94),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R (R (R Z7518 u46 46) u88 88) u94 94),(R u65 Z20 65)⟩,⟨(R u79 Z793 79),Z4808,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1923,Z5635,Z1923,Z1923⟩,⟨(R (R Z2883 u40 40) u54 54),Z6546,(R (R Z2883 u40 40) u54 54),(R (R Z2883 u40 40) u54 54)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z4020,(R Z7812 u46 46),(R (R Z191 u76 76) u100 100)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4959 u76 76),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2179,Z5853,Z2179,Z2179⟩,⟨(R u63 Z3127 63),Z6776,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4248 u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),Z5124,(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨(R (R Z2478 u40 40) u46 46),Z6091,(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨Z3318,(R Z6997 u46 46),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z658 79),Z4656,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u32 Z1620 32),Z5295,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2655,Z6314,Z2655,Z2655⟩,⟨Z3560,(R (R Z7205 u82 82) u88 88),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,(R Z7619 u46 46),(R u1 Z37 1)⟩,⟨Z934,(R Z4863 u100 100),Z934,Z934⟩,⟨(R u104 Z2064 104),Z5684,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u113 Z2946 113),Z6598,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4064 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1075,(R (R Z5000 u76 76) u124 124),Z1075,Z1075⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z5955,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R (R Z3198 u46 46) u54 54),Z6821,(R (R Z3198 u46 46) u54 54),(R (R Z3198 u46 46) u54 54)⟩⟩,⟨⟨Z460,(R Z4362 u124 124),Z460,Z460⟩,⟨Z1371,Z5175,Z1371,Z1371⟩,⟨(R u113 Z2525 113),Z6139,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3397,Z7067,Z3397,Z3397⟩⟩,⟨⟨Z702,Z4712,Z702,Z702⟩,⟨Z1712,Z5439,Z1712,Z1712⟩,⟨(R Z2696 u100 100),(R Z6367 u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3619,(R (R Z7253 u46 46) u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z88,Z3868,(R Z7691 u94 94),Z88⟩,⟨Z964,Z4895,Z964,Z964⟩,⟨Z2105,(R Z5773 u100 100),Z2105,Z2105⟩,⟨(R Z2991 u26 26),(R Z6690 u46 46),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4120 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1176 u88 88),(R Z5047 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2340,Z5999,Z2340,Z2340⟩,⟨(R u63 Z3237 63),Z6855,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4468,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u32 Z1411 32),Z5218,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨Z2541,(R Z6195 u82 82),Z2541,Z2541⟩,⟨Z3455,(R Z7119 u94 94),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z730 15),(R Z4745 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1786,Z5481,Z1786,Z1786⟩,⟨(R u113 Z2744 113),(R Z6434 u46 46),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3665,(R Z7311 u88 88),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z141,Z3922,Z7740,Z141⟩,⟨Z981,(R (R Z4919 u76 76) u124 124),Z981,Z981⟩,⟨Z2146,Z5828,Z2146,Z2146⟩,⟨(R u127 Z3061 127),(R Z6737 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z365,Z4176,Z365,Z365⟩,⟨(R Z1256 u26 26),Z5069,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2395 u102 102),(R Z6046 u88 88),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3264,(R (R Z6913 u46 46) u82 82),Z3264,Z3264⟩⟩,⟨⟨(R Z589 u44 44),(R Z4574 u100 100),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1492,Z5257,Z1492,Z1492⟩,⟨(R u49 Z2598 49),(R Z6250 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3505,(R Z7159 u46 46),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z752 79),Z4767,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1828,(R Z5504 u124 124),Z1828,Z1828⟩,⟨(R u63 Z2826 63),(R Z6495 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3718,Z7444,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3771,(R (R Z7527 u46 46) u88 88),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4812,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R (R (R u38 Z1950 38) u40 40) u46 46) u54 54),Z5640,(R (R (R (R u38 Z1950 38) u40 40) u46 46) u54 54),(R (R (R (R u38 Z1950 38) u40 40) u46 46) u54 54)⟩,⟨(R u118 (R u104 Z2888 104) 118),Z6558,(R u118 (R u104 Z2888 104) 118),(R u118 (R u104 Z2888 104) 118)⟩⟩,⟨⟨(R u1 Z200 1),Z4032,(R Z7850 u46 46),(R u1 Z200 1)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4963 u76 76),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2189,(R Z5869 u124 124),Z2189,Z2189⟩,⟨(R u127 Z3151 127),Z6790,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4324,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),Z5131,(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨(R u108 Z2493 108),(R Z6103 u82 82),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3324,(R Z7012 u46 46),Z3324,Z3324⟩⟩,⟨⟨Z671,Z4672,Z671,Z671⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z5301 u124 124),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨Z2664,(R Z6334 u46 46),Z2664,Z2664⟩,⟨Z3579,(R Z7217 u82 82),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3843,Z7643,(R u1 Z41 1)⟩,⟨Z940,(R Z4867 u100 100),Z940,Z940⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),(R Z5691 u124 124),(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R u113 Z2955 113),(R Z6614 u46 46),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u38 Z251 38),(R (R Z4084 u76 76) u100 100),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1130,(R (R Z5018 u76 76) u100 100),Z1130,Z1130⟩,⟨(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),Z5966,(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124)⟩,⟨(R (R Z3202 u46 46) u54 54),(R Z6830 u94 94),(R (R Z3202 u46 46) u54 54),(R (R Z3202 u46 46) u54 54)⟩⟩,⟨⟨(R Z483 u26 26),Z4422,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1382,Z5187,Z1382,Z1382⟩,⟨(R u113 Z2529 113),Z6159,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3417,(R (R Z7084 u88 88) u94 94),Z3417,Z3417⟩⟩,⟨⟨Z710,(R Z4724 u124 124),Z710,Z710⟩,⟨Z1736,Z5447,Z1736,Z1736⟩,⟨Z2700,(R (R Z6386 u46 46) u88 88),Z2700,Z2700⟩,⟨Z3637,(R Z7262 u82 82),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3876,(R (R Z7701 u46 46) u94 94),(R u1 Z101 1)⟩,⟨Z969,(R Z4901 u124 124),Z969,Z969⟩,⟨Z2110,(R Z5780 u100 100),Z2110,Z2110⟩,⟨Z3008,Z6706,Z3008,Z3008⟩⟩,⟨⟨(R u79 Z331 79),Z4138,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1181,(R (R Z5052 u76 76) u124 124),Z1181,Z1181⟩,⟨Z2345,(R Z6015 u46 46),Z2345,Z2345⟩,⟨(R u127 Z3248 127),(R Z6878 u46 46),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4492,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1422 90),(R Z5237 u100 100),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u49 Z2549 49),(R Z6210 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3463,(R Z7125 u94 94),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4749 u76 76) u124 124),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1791,Z5490,Z1791,Z1791⟩,⟨(R u118 (R u86 Z2788 86) 118),Z6455,(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩,⟨Z3682,(R Z7332 u94 94),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z156,Z3962,Z7747,Z156⟩,⟨Z985,(R Z4925 u76 76),Z985,Z985⟩,⟨(R u108 Z2165 108),(R Z5833 u124 124),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3073,Z6745,Z3073,Z3073⟩⟩,⟨⟨(R Z378 u40 40),Z4186,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u90 Z1262 90),Z5090,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2400 u102 102),(R Z6058 u94 94),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R (R Z6955 u46 46) u88 88),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4580 u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1496 u94 94),(R Z5272 u100 100),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2621 113),Z6270,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3519,(R (R Z7174 u82 82) u88 88),Z3519,Z3519⟩⟩,⟨⟨(R u15 Z759 15),(R Z4774 u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1873 38),(R Z5508 u124 124),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2841 127),(R Z6503 u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3724,Z7458,Z3724,Z3724⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3741,(R Z7503 u88 88),(R u1 Z6 1)⟩,⟨(R u32 (R u15 Z764 15) 32),(R Z4782 u124 124),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1897,Z5597,Z1897,Z1897⟩,⟨(R u127 Z2852 127),(R Z6523 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z164,Z3982,Z7767,Z164⟩,⟨Z990,(R Z4934 u76 76),Z990,Z990⟩,⟨Z2172,Z5844,Z2172,Z2172⟩,⟨(R Z3094 u44 44),(R (R Z6753 u82 82) u94 94),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z390,Z4206,Z390,Z390⟩,⟨(R u90 Z1271 90),Z5099,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6070,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 (R u32 Z3273 32) 63),Z6979,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4632,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1510,Z5285,Z1510,Z1510⟩,⟨(R u113 Z2633 113),Z6290,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3546,(R (R Z7184 u46 46) u82 82),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3799,(R (R Z7542 u46 46) u88 88),(R u65 Z29 65)⟩,⟨(R (R Z885 u22 22) u26 26),Z4843,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R Z2002 u40 40),Z5651,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2920 49),Z6571,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4044 u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1048 u22 22),(R Z4988 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u108 Z2219 108),Z5883,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3163 127),(R (R Z6802 u46 46) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4344,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1357,(R Z5153 u100 100),Z1357,Z1357⟩,⟨(R u49 Z2509 49),Z6118,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3357,(R (R Z7042 u82 82) u94 94),Z3357,Z3357⟩⟩,⟨⟨Z688,Z4692,Z688,Z688⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5309,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2670,(R Z6354 u88 88),Z2670,Z2670⟩,⟨Z3602,(R Z7235 u82 82),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3858,Z7657,(R u65 Z62 65)⟩,⟨Z951,Z4886,Z951,Z951⟩,⟨Z2083,Z5704,Z2083,Z2083⟩,⟨Z2966,Z6627,Z2966,Z2966⟩⟩,⟨⟨(R u86 Z281 86),(R Z4104 u76 76),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1148,(R (R Z5034 u76 76) u124 124),Z1148,Z1148⟩,⟨Z2326,Z5979,Z2326,Z2326⟩,⟨(R u118 Z3217 118),Z6839,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u90 Z495 90),Z4448,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1393,(R Z5192 u124 124),Z1393,Z1393⟩,⟨(R u113 Z2534 113),(R (R Z6179 u82 82) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3434,(R Z7107 u94 94),Z3434,Z3434⟩⟩,⟨⟨(R Z720 u94 94),(R Z4734 u76 76),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1763 u102 102),(R Z5466 u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6399 u88 88),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3645,(R (R Z7289 u46 46) u82 82),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3881,(R (R Z7719 u46 46) u94 94),(R u65 Z118 65)⟩,⟨Z974,(R Z4908 u76 76),Z974,Z974⟩,⟨Z2130,(R Z5787 u100 100),Z2130,Z2130⟩,⟨Z3018,(R Z6720 u94 94),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z343 79),Z4158,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u32 Z1199 32),Z5058,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2380,Z6030,Z2380,Z2380⟩,⟨(R u127 Z3254 127),(R Z6890 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4508 u124 124),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1456,Z5246,Z1456,Z1456⟩,⟨(R u113 Z2570 113),(R Z6223 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3489,Z7136,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z744 79),Z4756,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1812 u100 100),Z5496,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u118 (R Z2800 u102 102) 118),Z6470,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩,⟨Z3697,Z7359,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3760,(R Z7509 u88 88),(R u1 Z12 1)⟩,⟨(R u32 (R u15 Z768 15) 32),(R Z4803 u100 100),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R Z1919 u102 102),(R (R Z5615 u100 100) u124 124),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2880 u40 40) u54 54),Z6535,(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩⟩,⟨⟨(R Z188 u76 76),Z4000,(R Z7793 u46 46),(R Z188 u76 76)⟩,⟨Z1006,(R Z4954 u76 76),Z1006,Z1006⟩,⟨(R u108 Z2176 108),(R Z5850 u124 124),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3124,(R Z6761 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R Z400 u88 88),Z4242,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1324 90),Z5120,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2454,(R Z6086 u46 46),Z2454,Z2454⟩,⟨(R u127 Z3298 127),(R Z6991 u94 94),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4646,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5291,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2645,(R Z6306 u94 94),Z2645,Z2645⟩,⟨Z3555,(R (R Z7198 u46 46) u82 82),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3827,(R (R Z7563 u46 46) u88 88),(R u65 Z34 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4860 u100 100),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u104 Z2009 104),(R Z5669 u100 100),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2932 49),(R Z6587 u46 46),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4052 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u86 Z1057 86),(R Z4997 u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2241,(R Z5939 u46 46),Z2241,Z2241⟩,⟨Z3175,(R Z6818 u94 94),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z452 65),Z4356,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1366 u31 31),Z5166,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u49 Z2515 49),Z6134,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3392,(R Z7054 u88 88),Z3392,Z3392⟩⟩,⟨⟨(R Z695 u46 46),Z4706,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5431,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2680,(R Z6362 u88 88),Z2680,Z2680⟩,⟨Z3616,(R Z7248 u82 82),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3863,(R Z7684 u46 46),(R u65 Z68 65)⟩,⟨Z961,Z4891,Z961,Z961⟩,⟨Z2095,(R Z5763 u100 100),Z2095,Z2095⟩,⟨(R Z2988 u26 26),Z6663,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4114 u76 76) u124 124),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1167,(R Z5041 u76 76),Z1167,Z1167⟩,⟨Z2330,Z5991,Z2330,Z2330⟩,⟨(R u63 Z3233 63),Z6847,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u90 Z505 90),Z4460,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u32 Z1401 32),Z5214,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u113 Z2538 113),(R (R Z6190 u82 82) u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3451,(R Z7114 u46 46),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4741 u76 76) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1772,(R Z5470 u100 100),Z1772,Z1772⟩,⟨(R u113 Z2738 113),Z6414,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3652,(R Z7308 u88 88),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3885,(R Z7731 u94 94),(R u65 Z129 65)⟩,⟨Z978,(R Z4914 u76 76),Z978,Z978⟩,⟨Z2136,Z5823,Z2136,Z2136⟩,⟨(R u63 Z3037 63),Z6728,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z353,Z4170,Z353,Z353⟩,⟨(R Z1205 u22 22),Z5065,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2387,Z6039,Z2387,Z2387⟩,⟨(R u127 Z3260 127),(R Z6901 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z586,(R Z4564 u100 100),Z586,Z586⟩,⟨(R Z1471 u31 31),Z5254,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2594,(R Z6238 u88 88),Z2594,Z2594⟩,⟨Z3496,Z7144,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z749 79),Z4762,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1817,Z5500,Z1817,Z1817⟩,⟨(R u63 Z2815 63),Z6483,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3704,(R (R Z7407 u46 46) u88 88),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3764,(R (R Z7519 u88 88) u94 94),(R u65 Z21 65)⟩,⟨(R (R Z810 u76 76) u96 96),Z4809,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u38 Z1931 38),(R Z5636 u124 124),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2884 u40 40),Z6547,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z4024,(R Z7814 u46 46),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4960 u76 76),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2181,(R Z5858 u124 124),Z2181,Z2181⟩,⟨(R u63 Z3128 63),Z6783,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4250,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R u90 Z1337 90) u94 94),(R Z5125 u124 124),(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6098,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3319,Z6998,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z659 79),Z4660,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u32 Z1621 32),(R Z5296 u124 124),(R u32 Z1621 32),(R u32 Z1621 32)⟩,⟨Z2656,Z6318,Z2656,Z2656⟩,⟨Z3572,(R (R Z7206 u82 82) u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3831,(R Z7634 u94 94),(R u1 Z38 1)⟩,⟨Z935,(R Z4864 u100 100),Z935,Z935⟩,⟨(R u104 Z2065 104),Z5688,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u113 Z2947 113),Z6599,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4072 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u118 (R u86 Z1112 86) 118),(R Z5001 u76 76),(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u124 124),Z5958,(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R u108 (R Z2291 u76 76) 108) u124 124)⟩,⟨(R Z3199 u54 54),(R Z6825 u46 46),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z472,(R Z4364 u124 124),Z472,Z472⟩,⟨Z1375,Z5177,Z1375,Z1375⟩,⟨(R u113 Z2526 113),Z6146,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3399,(R Z7071 u94 94),Z3399,Z3399⟩⟩,⟨⟨Z704,(R Z4716 u124 124),Z704,Z704⟩,⟨(R u38 Z1723 38),Z5440,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R (R Z2697 u100 100) u124 124),(R Z6371 u88 88),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,⟨Z3620,(R Z7254 u82 82),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3873,(R (R Z7693 u46 46) u94 94),(R u1 Z89 1)⟩,⟨Z965,(R Z4896 u124 124),Z965,Z965⟩,⟨Z2107,(R Z5775 u100 100),Z2107,Z2107⟩,⟨Z2997,(R Z6691 u46 46),Z2997,Z2997⟩⟩,⟨⟨(R u15 Z314 15),Z4122,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1177 u88 88),(R Z5048 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2342,Z6006,Z2342,Z2342⟩,⟨(R u63 Z3238 63),(R Z6859 u46 46),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4476 u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u32 Z1412 32),Z5219,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u49 Z2543 49),(R Z6198 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3456,(R Z7120 u94 94),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z731 15),(R Z4746 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1787,Z5483,Z1787,Z1787⟩,⟨(R u113 Z2745 113),(R Z6435 u46 46),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3670,(R Z7312 u88 88),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z146,(R Z3934 u100 100),Z7742,Z146⟩,⟨Z982,(R Z4920 u76 76),Z982,Z982⟩,⟨Z2156,Z5829,Z2156,Z2156⟩,⟨(R u127 Z3062 127),Z6738,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z375 u40 40),Z4180,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R Z1257 u26 26),Z5070,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R Z2396 u102 102),Z6050,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3265 63),(R Z6914 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4576 u100 100),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1493,(R Z5269 u100 100),Z1493,Z1493⟩,⟨(R u49 Z2606 49),Z6254,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3506,(R Z7167 u46 46),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z754 79),Z4769,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1834,Z5505,Z1834,Z1834⟩,⟨(R u127 Z2834 127),(R Z6498 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3719,(R Z7449 u46 46),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3773,(R Z7528 u88 88),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4828 u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1977,Z5643,Z1977,Z1977⟩,⟨(R u118 Z2896 118),Z6559,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u1 Z201 1),Z4036,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1023,(R (R Z4964 u76 76) u124 124),Z1023,Z1023⟩,⟨(R Z2212 u44 44),Z5870,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3152 127),(R Z6794 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4330 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,Z5134,Z1341,Z1341⟩,⟨(R u104 Z2494 104),Z6106,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3325,(R Z7023 u46 46),Z3325,Z3325⟩⟩,⟨⟨Z676,Z4676,Z676,Z676⟩,⟨(R u32 (R Z1630 u31 31) 32),Z5304,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨Z2665,Z6338,Z2665,Z2665⟩,⟨Z3589,(R (R Z7223 u46 46) u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3847,Z7644,(R u1 Z42 1)⟩,⟨Z941,Z4877,Z941,Z941⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),Z5692,(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R u113 Z2956 113),(R Z6615 u46 46),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u38 Z256 38),(R Z4092 u76 76),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1132,(R (R (R Z5019 u76 76) u100 100) u124 124),Z1132,Z1132⟩,⟨Z2295,Z5970,Z2295,Z2295⟩,⟨(R (R Z3203 u46 46) u54 54),(R Z6833 u94 94),(R (R Z3203 u46 46) u54 54),(R (R Z3203 u46 46) u54 54)⟩⟩,⟨⟨(R Z484 u26 26),Z4424,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1388,(R Z5188 u124 124),Z1388,Z1388⟩,⟨(R u113 Z2530 113),Z6166,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3418,(R Z7085 u88 88),Z3418,Z3418⟩⟩,⟨⟨Z712,Z4728,Z712,Z712⟩,⟨(R (R Z1759 u100 100) u102 102),Z5451,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2712 49),(R (R Z6387 u46 46) u88 88),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3639,(R (R Z7268 u46 46) u82 82),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3877,(R Z7702 u94 94),(R u1 Z104 1)⟩,⟨Z970,Z4902,Z970,Z970⟩,⟨Z2112,(R Z5783 u100 100),Z2112,Z2112⟩,⟨(R u90 Z3009 90),Z6707,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z334 79),Z4140,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u32 Z1187 32),(R Z5053 u76 76),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2347,Z6018,Z2347,Z2347⟩,⟨(R u127 Z3249 127),(R Z6880 u46 46),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4496,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),Z5240,(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨(R u49 Z2550 49),(R Z6211 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3464,Z7128,Z3464,Z3464⟩⟩,⟨⟨(R u15 Z739 15),(R Z4750 u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1808,Z5491,Z1808,Z1808⟩,⟨(R u118 Z2790 118),Z6458,(R u118 Z2790 118),(R u118 Z2790 118)⟩,⟨Z3683,Z7333,Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z158,(R Z3966 u124 124),(R Z7755 u46 46),Z158⟩,⟨Z986,(R (R Z4927 u76 76) u100 100),Z986,Z986⟩,⟨(R u108 Z2166 108),(R Z5835 u124 124),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3082,Z6747,Z3082,Z3082⟩⟩,⟨⟨(R Z379 u40 40),Z4188,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R u90 Z1264 90),(R Z5092 u100 100),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6062,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3269 63),(R Z6971 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4584 u100 100) u124 124),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1497 u94 94),(R Z5273 u100 100),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2622 113),(R Z6278 u46 46),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3521,(R Z7176 u82 82),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z760 15),Z4777,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1874 38),(R Z5588 u100 100),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u127 Z2846 127),(R Z6510 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3733,(R (R Z7490 u88 88) u94 94),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3756,(R Z7504 u88 88),(R u1 Z7 1)⟩,⟨(R u15 Z765 15),Z4783,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1911,(R Z5610 u100 100),Z1911,Z1911⟩,⟨Z2855,(R Z6530 u94 94),Z2855,Z2855⟩⟩,⟨⟨Z165,Z3990,(R Z7772 u46 46),Z165⟩,⟨Z995,(R (R Z4935 u76 76) u124 124),Z995,Z995⟩,⟨(R u108 Z2173 108),(R Z5845 u124 124),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z3095 u44 44),(R Z6754 u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u104 Z392 104),Z4234,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1287,(R Z5100 u124 124),Z1287,Z1287⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6071,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z6982 u94 94),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4636,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u32 Z1516 32),Z5287,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2634 113),Z6291,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3547,(R Z7185 u82 82),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3800,(R (R Z7553 u46 46) u88 88),(R u65 Z30 65)⟩,⟨(R (R Z886 u22 22) u26 26),Z4846,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R u104 Z2004 104),(R Z5652 u124 124),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2921 49),Z6578,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z225 65),Z4046,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u86 Z1051 86),(R (R Z4989 u76 76) u124 124),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u108 Z2223 108),(R Z5899 u88 88),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3164 127),(R Z6803 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4348,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1362 u31 31),(R Z5154 u100 100),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R u49 Z2510 49),Z6122,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3359,(R Z7043 u82 82),Z3359,Z3359⟩⟩,⟨⟨Z692,Z4696,Z692,Z692⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5310 u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2671,(R Z6355 u88 88),Z2671,Z2671⟩,⟨Z3613,(R (R Z7238 u82 82) u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3859,(R Z7663 u46 46),(R u65 Z63 65)⟩,⟨Z952,Z4888,Z952,Z952⟩,⟨Z2084,(R Z5705 u124 124),Z2084,Z2084⟩,⟨Z2968,(R Z6658 u46 46),Z2968,Z2968⟩⟩,⟨⟨(R u86 Z285 86),(R Z4108 u76 76),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R Z1150 u31 31),(R Z5035 u76 76),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z2327,Z5982,Z2327,Z2327⟩,⟨(R u118 Z3220 118),Z6840,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u90 Z502 90),Z4452,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1394,Z5209,Z1394,Z1394⟩,⟨(R u113 Z2535 113),(R Z6182 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3436,Z7108,Z3436,Z3436⟩⟩,⟨⟨(R Z721 u94 94),(R Z4736 u76 76),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1765,(R Z5467 u100 100),Z1765,Z1765⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6402,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3647,(R Z7291 u82 82),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3882,(R Z7720 u94 94),(R u65 Z126 65)⟩,⟨Z975,(R Z4909 u76 76),Z975,Z975⟩,⟨Z2133,(R (R Z5788 u100 100) u124 124),Z2133,Z2133⟩,⟨(R u63 Z3024 63),Z6721,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4160,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u32 Z1200 32),Z5060,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2381,Z6031,Z2381,Z2381⟩,⟨(R u127 Z3256 127),Z6891,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4510,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1464,(R Z5248 u100 100),Z1464,Z1464⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6230 u82 82),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3491,Z7139,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z745 79),(R Z4758 u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1813 u100 100),(R Z5497 u124 124),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2806,(R Z6478 u46 46),Z2806,Z2806⟩,⟨Z3699,(R Z7366 u46 46),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3761,(R Z7511 u88 88),(R u1 Z18 1)⟩,⟨(R u79 Z786 79),Z4806,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1920 u102 102),(R Z5616 u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2881 u54 54),Z6538,(R Z2881 u54 54),(R Z2881 u54 54)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z4002,Z7795,(R (R Z189 u76 76) u100 100)⟩,⟨Z1016,(R (R Z4956 u76 76) u100 100),Z1016,Z1016⟩,⟨(R u108 Z2177 108),Z5851,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u63 Z3125 63),(R Z6765 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z406,Z4244,Z406,Z406⟩,⟨(R u90 Z1330 90),Z5121,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),(R Z6087 u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨(R (R Z3316 u96 96) u124 124),Z6992,(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨(R u79 Z656 79),Z4648,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5293,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2647,Z6310,Z2647,Z2647⟩,⟨Z3557,(R (R Z7203 u82 82) u88 88),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z35,Z3828,(R Z7593 u46 46),Z35⟩,⟨Z917,(R Z4861 u100 100),Z917,Z917⟩,⟨(R u104 Z2010 104),(R Z5671 u100 100),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2940 113),Z6590,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4056 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u86 Z1058 86),(R Z4998 u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u108 Z2269 108),Z5943,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3177,Z6819,Z3177,Z3177⟩⟩,⟨⟨Z455,Z4358,Z455,Z455⟩,⟨Z1369,Z5169,Z1369,Z1369⟩,⟨(R u49 Z2518 49),Z6135,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3394,Z7056,Z3394,Z3394⟩⟩,⟨⟨(R Z696 u46 46),Z4708,(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5433 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2686,(R Z6363 u88 88),Z2686,Z2686⟩,⟨Z3617,(R Z7249 u82 82),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3864,(R Z7688 u94 94),(R u65 Z70 65)⟩,⟨Z962,Z4893,Z962,Z962⟩,⟨Z2096,(R Z5771 u100 100),Z2096,Z2096⟩,⟨(R Z2989 u26 26),Z6670,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z300,(R (R Z4116 u76 76) u124 124),Z300,Z300⟩,⟨Z1168,(R Z5044 u76 76),Z1168,Z1168⟩,⟨Z2338,Z5994,Z2338,Z2338⟩,⟨(R u63 Z3234 63),Z6848,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4464 u124 124),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1402,Z5215,Z1402,Z1402⟩,⟨(R u113 Z2539 113),(R (R Z6191 u82 82) u94 94),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3452,Z7115,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z727 15),(R Z4743 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1773,(R (R Z5471 u100 100) u124 124),Z1773,Z1773⟩,⟨(R u113 Z2739 113),Z6418,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3661,(R (R Z7309 u88 88) u94 94),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3886,Z7735,(R u65 Z130 65)⟩,⟨Z979,(R Z4917 u76 76),Z979,Z979⟩,⟨Z2144,Z5824,Z2144,Z2144⟩,⟨(R u127 Z3056 127),(R Z6731 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z356,Z4172,Z356,Z356⟩,⟨Z1235,Z5066,Z1235,Z1235⟩,⟨Z2390,Z6042,Z2390,Z2390⟩,⟨(R u127 Z3261 127),(R (R Z6906 u82 82) u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4568 u100 100),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1490,Z5255,Z1490,Z1490⟩,⟨(R u49 Z2595 49),Z6242,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3498,(R Z7148 u46 46),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z750 79),Z4765,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1821,(R Z5501 u124 124),Z1821,Z1821⟩,⟨(R u63 Z2820 63),Z6490,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3706,(R Z7423 u94 94),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3765,(R Z7522 u88 88),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4810,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R (R (R u38 Z1945 38) u40 40) u46 46) u54 54),Z5637,(R (R (R (R u38 Z1945 38) u40 40) u46 46) u54 54),(R (R (R (R u38 Z1945 38) u40 40) u46 46) u54 54)⟩,⟨(R (R Z2885 u40 40) u54 54),(R Z6554 u46 46),(R (R Z2885 u40 40) u54 54),(R (R Z2885 u40 40) u54 54)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4026,(R Z7837 u46 46),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1020 u82 82),(R Z4961 u76 76),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2182,(R Z5862 u124 124),Z2182,Z2182⟩,⟨(R u63 Z3138 63),Z6784,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u1 Z420 1),Z4320,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z5126,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6099,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3320,(R Z7005 u46 46),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z660 79),Z4664,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u32 Z1624 32),Z5297,(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨Z2657,Z6326,Z2657,Z2657⟩,⟨Z3575,(R (R (R Z7211 u46 46) u82 82) u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3832,(R (R Z7639 u46 46) u94 94),(R u1 Z39 1)⟩,⟨Z938,(R Z4865 u100 100),Z938,Z938⟩,⟨(R u104 Z2066 104),Z5689,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u113 Z2952 113),Z6606,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z244,(R Z4074 u76 76),Z244,Z244⟩,⟨(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R Z5014 u76 76) u100 100),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94)⟩,⟨(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),Z5959,(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124)⟩,⟨(R Z3200 u46 46),Z6826,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R Z480 u26 26),Z4366,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1376,Z5179,Z1376,Z1376⟩,⟨(R u113 Z2527 113),(R Z6155 u46 46),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3412,(R Z7078 u46 46),Z3412,Z3412⟩⟩,⟨⟨Z706,Z4720,Z706,Z706⟩,⟨(R u38 Z1724 38),(R Z5441 u124 124),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R (R Z2698 u100 100) u124 124),(R Z6378 u88 88),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,⟨Z3632,(R Z7256 u82 82),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3874,(R Z7694 u94 94),(R u1 Z91 1)⟩,⟨Z966,Z4897,Z966,Z966⟩,⟨Z2108,(R Z5776 u100 100),Z2108,Z2108⟩,⟨(R u90 Z2998 90),(R Z6698 u46 46),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u15 Z320 15),Z4130,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1179 u88 88),(R (R Z5049 u76 76) u124 124),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2343,Z6007,Z2343,Z2343⟩,⟨(R u63 Z3241 63),Z6860,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4484,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u32 Z1413 32),(R Z5220 u124 124),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u49 Z2544 49),(R Z6202 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3458,(R Z7122 u94 94),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z732 15),(R Z4747 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1788,(R Z5486 u124 124),Z1788,Z1788⟩,⟨(R u118 Z2781 118),(R Z6450 u94 94),(R u118 Z2781 118),(R u118 Z2781 118)⟩,⟨Z3672,(R Z7317 u88 88),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z150,Z3942,(R Z7744 u46 46),Z150⟩,⟨Z983,(R Z4922 u76 76),Z983,Z983⟩,⟨(R u108 Z2163 108),(R Z5830 u124 124),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3063 127),Z6739,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z376 u40 40),(R Z4182 u124 124),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨(R Z1259 u26 26),(R Z5071 u124 124),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2398 u102 102),Z6054,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3266 63),Z6929,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4577 u100 100),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1494 u94 94),(R Z5270 u100 100),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2608 49),Z6255,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3510,(R Z7169 u46 46),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z757 79),Z4771,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z5506 u124 124),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u127 Z2837 127),(R Z6499 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3721,Z7450,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3774,(R Z7530 u88 88),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4835,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1996,Z5647,Z1996,Z1996⟩,⟨(R u118 (R u104 Z2897 104) 118),Z6566,(R u118 (R u104 Z2897 104) 118),(R u118 (R u104 Z2897 104) 118)⟩⟩,⟨⟨(R u1 Z207 1),Z4038,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1044 u22 22),(R Z4965 u76 76),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2214 u44 44),(R Z5871 u124 124),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3153 127),(R (R Z6795 u88 88) u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4332 u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1343,Z5135,Z1343,Z1343⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6107,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3328,(R Z7031 u46 46),Z3328,Z3328⟩⟩,⟨⟨Z677,Z4680,Z677,Z677⟩,⟨(R u32 (R Z1631 u31 31) 32),(R Z5305 u124 124),(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨Z2666,Z6346,Z2666,Z2666⟩,⟨Z3591,(R (R Z7227 u82 82) u94 94),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3848,(R Z7648 u46 46),(R u1 Z43 1)⟩,⟨Z948,Z4878,Z948,Z948⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),Z5699,(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u113 Z2958 113),Z6618,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4096 u76 76),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1135,(R (R Z5020 u76 76) u100 100),Z1135,Z1135⟩,⟨Z2312,(R Z5974 u88 88),Z2312,Z2312⟩,⟨(R u118 Z3208 118),(R (R Z6835 u46 46) u94 94),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4432 u100 100),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1389,Z5189,Z1389,Z1389⟩,⟨(R u113 Z2531 113),(R Z6170 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3420,(R Z7089 u88 88),Z3420,Z3420⟩⟩,⟨⟨Z715,(R Z4730 u124 124),Z715,Z715⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5452 u124 124),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2713 49),(R Z6390 u88 88),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3641,(R Z7269 u82 82),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3878,(R Z7704 u94 94),(R u65 Z115 65)⟩,⟨Z971,(R Z4903 u124 124),Z971,Z971⟩,⟨Z2113,(R (R Z5784 u100 100) u124 124),Z2113,Z2113⟩,⟨(R u90 Z3010 90),Z6713,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u79 Z335 79),Z4142,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u32 Z1190 32),(R (R Z5054 u76 76) u124 124),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2375,Z6019,Z2375,Z2375⟩,⟨(R u127 Z3250 127),Z6882,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4500,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1447,Z5243,Z1447,Z1447⟩,⟨(R u49 Z2551 49),(R (R Z6218 u46 46) u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3465,Z7131,Z3465,Z3465⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4751,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1809,(R Z5492 u124 124),Z1809,Z1809⟩,⟨(R u118 (R u86 Z2792 86) 118),Z6459,(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩,⟨Z3684,Z7340,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z159,(R Z3974 u76 76),Z7758,Z159⟩,⟨Z987,(R Z4929 u76 76),Z987,Z987⟩,⟨Z2167,Z5839,Z2167,Z2167⟩,⟨Z3086,(R Z6748 u82 82),Z3086,Z3086⟩⟩,⟨⟨Z380,Z4194,Z380,Z380⟩,⟨(R u90 Z1265 90),Z5095,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6063,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3270 63),Z6972,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4588 u100 100),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1499,(R Z5274 u100 100),Z1499,Z1499⟩,⟨(R u113 Z2623 113),(R Z6279 u46 46),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3522,(R (R Z7177 u82 82) u94 94),Z3522,Z3522⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4778,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u38 Z1875 38),Z5591,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u127 Z2847 127),(R (R Z6518 u46 46) u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3735,(R (R Z7497 u46 46) u88 88),Z3735,Z3735⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35353 ok35353)
