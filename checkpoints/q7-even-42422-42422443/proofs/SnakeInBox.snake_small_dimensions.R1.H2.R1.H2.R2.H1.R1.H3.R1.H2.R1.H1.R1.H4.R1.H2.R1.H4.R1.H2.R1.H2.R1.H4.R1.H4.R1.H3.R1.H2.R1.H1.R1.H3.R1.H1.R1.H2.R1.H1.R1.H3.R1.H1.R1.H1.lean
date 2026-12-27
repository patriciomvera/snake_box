import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s32820 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457353) (lf 945859281344299068) (lf 57349)) (node (lf 15302230148) (lf 85769423585308) (lf 15302230148) (lf 15302230148)) (node (lf 6241738765) (lf 6375899148) (lf 6241738765) (lf 6241738765)) (node (lf 7584194605) (lf 93465736462348) (lf 7584194605) (lf 7584194605))) (node (node (lf 5033517067) (lf 3506553) (lf 9003002015344788996178) (lf 5033517067)) (node (lf 59927477723149) (lf 11543363628) (lf 59927477723149) (lf 59927477723149)) (node (lf 51132995624981) (lf 122607492284464) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986667575) (lf 81368424251412) (lf 7986667575) (lf 7986667575))) (node (node (lf 29138736029715) (lf 79172353589264) (lf 29138736029715) (lf 29138736029715)) (node (lf 30239992635415) (lf 7516782644) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725718605909) (lf 1004418178912763974) (lf 68725718605909) (lf 68725718605909)) (node (lf 1153060609606975708) (lf 891803992932794406) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 51129237020685) (lf 1008892084880637976) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100906021037) (lf 15033303136) (lf 139100906021037) (lf 139100906021037)) (node (lf 1990891) (lf 7305712368694143107080) (lf 1990891) (lf 1990891)) (node (lf 3293461) (lf 114356457701424) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1409359877) (lf 3473749) (lf 990895279363031100) (lf 1409359877)) (node (lf 1035927981128999046) (lf 954848890426392604) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 100949364644900102929432590) (lf 14966161420) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 70926084153393) (lf 97863783038988) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 3154255887) (lf 3539327) (lf 3154255887) (lf 3154255887)) (node (lf 1071961176664260750) (lf 1116987273641574444) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704470319253) (lf 105015306387506) (lf 134704470319253) (lf 134704470319253)) (node (lf 13872528070710259417144) (lf 828743702544842772) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 116558702747780) (lf 774698305979777040) (lf 116558702747780) (lf 116558702747780)) (node (lf 9076653868811560468630) (lf 138546787516468) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103322218715) (lf 120953527591004) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105567) (lf 7674692304856976687146) (lf 2105567) (lf 2105567))) (node (node (lf 846764701413228692) (lf 94565516541976) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 614467) (lf 136347495825486) (lf 614467) (lf 614467)) (node (lf 7986815079) (lf 846751503984590856) (lf 7986815079) (lf 7986815079)) (node (lf 3440927) (lf 7674692309255023198258) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355786375) (lf 3490145) (lf 114356457701444) (lf 13355786375)) (node (lf 15637749927) (lf 11274928168) (lf 15637749927) (lf 15637749927)) (node (lf 6510223377) (lf 1004413777510744084) (lf 6510223377) (lf 6510223377)) (node (lf 16577880275) (lf 1044938474622779404) (lf 16577880275) (lf 16577880275))) (node (node (lf 44533509398541) (lf 107213927071788) (lf 44533509398541) (lf 44533509398541)) (node (lf 1466419) (lf 819750797209681966) (lf 1466419) (lf 1466419)) (node (lf 15101255893) (lf 1004423675531460664) (lf 15101255893) (lf 15101255893)) (node (lf 2056315) (lf 8117459186528457113620) (lf 2056315) (lf 2056315))) (node (node (lf 31337759301641) (lf 1008885487811067920) (lf 31337759301641) (lf 31337759301641)) (node (lf 136351858475176) (lf 136351925076026) (lf 136351858475176) (lf 136351858475176)) (node (lf 794719) (lf 990866690986311688) (lf 794719) (lf 794719)) (node (lf 8658067553) (lf 846777889042399280) (lf 8658067553) (lf 8658067553))) (node (node (lf 1564833) (lf 15033171992) (lf 1564833) (lf 1564833)) (node (lf 44535120453701) (lf 105012487651336) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500755017) (lf 909801898767892488) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359023) (lf 846777889579302968) (lf 3359023) (lf 3359023)))) (node (node (node (lf 79791760605864921497911300) (lf 3375473) (lf 8560280150977884684358) (lf 79791760605864921497911300)) (node (lf 129205167055019) (lf 9150539916047970631720) (lf 129205167055019) (lf 129205167055019)) (node (lf 102158438002440724053245970) (lf 1044957720237375526) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104664576213) (lf 111057922768908) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1812111379) (lf 15033983072) (lf 1812111379) (lf 1812111379)) (node (lf 31339638579221) (lf 12482723892) (lf 31339638579221) (lf 31339638579221)) (node (lf 104576584825608357357895706) (lf 122609103093828) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329366077) (lf 1098959680724369428) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6107127819) (lf 954842291477479440) (lf 6107127819) (lf 6107127819)) (node (lf 7010609527555859234970) (lf 16643981390) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 17248821457) (lf 9002758780282980319240) (lf 17248821457) (lf 17248821457)) (node (lf 3178761) (lf 111055641018416) (lf 3178761) (lf 3178761))) (node (node (lf 6509830169) (lf 756690504137375772) (lf 6509830169) (lf 6509830169)) (node (lf 7181295691) (lf 122604674187272) (lf 7181295691) (lf 7181295691)) (node (lf 128108541542568) (lf 936830091722391564) (lf 128108541542568) (lf 128108541542568)) (node (lf 3522871) (lf 891813888537444408) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138821) (lf 3457357) (lf 1098981670956597308) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 10469572636) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436383245) (lf 111063492804620) (lf 5436383245) (lf 5436383245)) (node (lf 7584211023) (lf 4563795980) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624369291) (lf 3375485) (lf 1099005860212736104) (lf 13624369291)) (node (lf 1433647) (lf 123156845821996) (lf 1433647) (lf 1433647)) (node (lf 64327672045637) (lf 12818350128) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130743) (lf 990873288056373268) (lf 16712130743) (lf 16712130743))) (node (node (lf 29138736029701) (lf 7822122127965194256400) (lf 29138736029701) (lf 29138736029701)) (node (lf 93696104730989123407757334) (lf 123151745400884) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605853) (lf 122608834936902) (lf 68725718605853) (lf 68725718605853)) (node (lf 1139548161054572732) (lf 9003056034351061729318) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 85837127537679366701088780) (lf 92363808899096) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 138551150198956) (lf 16912449648) (lf 138551150198956) (lf 138551150198956)) (node (lf 1876069) (lf 6936804508817045258248) (lf 1876069) (lf 1876069)) (node (lf 3424537) (lf 1044956066809086000) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630683653) (lf 3424599) (lf 990900775847247940) (lf 4630683653)) (node (lf 26940786663433) (lf 774711502401011752) (lf 26940786663433) (lf 26940786663433)) (node (lf 7583965263) (lf 860280997248581652) (lf 7583965263) (lf 7583965263)) (node (lf 111225898279995991998988336) (lf 891813885987192844) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 5301985295) (lf 9664225296) (lf 5301985295) (lf 5301985295)) (node (lf 62125695688749) (lf 8043744281021662281772) (lf 62125695688749) (lf 62125695688749)) (node (lf 134705007206549) (lf 1044940128856637490) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905775554745) (lf 8560136008302017871892) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3691192343) (lf 9150359758868735950864) (lf 3691192343) (lf 3691192343)) (node (lf 66524279136309) (lf 123157516910646) (lf 66524279136309) (lf 66524279136309)) (node (lf 139103053766813) (lf 134148204101695) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056415) (lf 1044928579018194986) (lf 2056415) (lf 2056415))) (node (node (lf 990895282651873428) (lf 426008) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1728707) (lf 1117012562409291866) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 936823494653018120) (lf 6912794663) (lf 6912794663)) (node (lf 3211559) (lf 891810587452407858) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355901063) (lf 3195235) (lf 115455969345604) (lf 13355901063)) (node (lf 15637881001) (lf 123156577386536) (lf 15637881001) (lf 15637881001)) (node (lf 62127843385361) (lf 1099000914557960212) (lf 62127843385361) (lf 62127843385361)) (node (lf 16309182643) (lf 114354578554892) (lf 16309182643) (lf 16309182643))) (node (node (lf 82209907429036952849072140) (lf 1116999921515298860) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 92487031319406406334308386) (lf 116559910174766) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 136354475983060) (lf 1099000916973879352) (lf 136354475983060) (lf 136354475983060)) (node (lf 8255135803) (lf 909808495837659156) (lf 8255135803) (lf 8255135803))) (node (node (lf 84626873552489231146975240) (lf 819734304535265296) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 67624059232307) (lf 14227767368) (lf 67624059232307) (lf 67624059232307)) (node (lf 1843423) (lf 6789068426640514777096) (lf 1843423) (lf 1843423)) (node (lf 17249050873) (lf 945857082320945200) (lf 17249050873) (lf 17249050873))) (node (node (lf 1564827) (lf 116553870278680) (lf 1564827) (lf 1564827)) (node (lf 44535120453641) (lf 860288693024784392) (lf 44535120453641) (lf 44535120453641)) (node (lf 66528037642281) (lf 8117513223126915891208) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244337) (lf 846777892263657528) (lf 3244337) (lf 3244337)))) (node (node (node (lf 92918464454789) (lf 3482023) (lf 1098987168515063878) (lf 92918464454789)) (node (lf 1053944578930204810) (lf 95669054717996) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 133605361361107) (lf 122606955397162) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104664461525) (lf 1044949469739221004) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5570453523) (lf 16644595832) (lf 5570453523) (lf 5570453523)) (node (lf 64324987412501) (lf 639028) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510733373595) (lf 122609640030276) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672658419772) (lf 91266713255974) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10537361547) (lf 1116971880479064080) (lf 10537361547) (lf 10537361547)) (node (lf 9224227823600260169882) (lf 123159530176596) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942183) (lf 801715503818473480) (lf 942183) (lf 942183)) (node (lf 3293449) (lf 127550328700976) (lf 3293449) (lf 3293449))) (node (node (lf 15100813457) (lf 774704901304713244) (lf 15100813457) (lf 15100813457)) (node (lf 58829979607051) (lf 105014500835340) (lf 58829979607051) (lf 58829979607051)) (node (lf 1925227) (lf 81371108376588) (lf 1925227) (lf 1925227)) (node (lf 3506491) (lf 8560226100085774745656) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204359) (lf 3440975) (lf 891816087560699964) (lf 1204359)) (node (lf 127005338443943) (lf 119857237147676) (lf 127005338443943) (lf 127005338443943)) (node (lf 7315628101) (lf 122609640030220) (lf 7315628101) (lf 7315628101)) (node (lf 16040943791) (lf 120952453464076) (lf 16040943791) (lf 16040943791))) (node (node (lf 1946263563) (lf 3473789) (lf 1946263563) (lf 1946263563)) (node (lf 91277957943850287122137102) (lf 94563235069996) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12544200348022960848916) (lf 122609103093808) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577650871) (lf 6789203541226405904404) (lf 16577650871) (lf 16577650871))) (node (node (lf 83418980840614172431630340) (lf 92368640737296) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101717107859607) (lf 116555749425204) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389402717) (lf 111063493083210) (lf 8389402717) (lf 8389402717)) (node (lf 1056879) (lf 1044928579018031146) (lf 1056879) (lf 1056879))) (node (node (lf 85837127663781805736230924) (lf 92366493253656) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516155) (lf 963886874261880904) (lf 516155) (lf 516155)) (node (lf 7852630117) (lf 8560117987306438590472) (lf 7852630117) (lf 7852630117)) (node (lf 3244315) (lf 1099005860212703280) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1006706695) (lf 3359067) (lf 936859778536783940) (lf 1006706695)) (node (lf 57727112241161) (lf 92363808997416) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535523123217) (lf 1004400583371014164) (lf 44535523123217) (lf 44535523123217)) (node (lf 7852679251) (lf 1044936275599491084) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745222795) (lf 548888) (lf 11745222795) (lf 11745222795)) (node (lf 26941055115281) (lf 1116987273641852972) (lf 26941055115281) (lf 26941055115281)) (node (lf 12618104422856248672278) (lf 1004406083345154104) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303956283577) (lf 909808493555908628) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12282159251) (lf 7895990169053459496976) (lf 12282159251) (lf 12282159251)) (node (lf 66524279119913) (lf 954863182198407222) (lf 66524279119913) (lf 66524279119913)) (node (lf 139103053717661) (lf 747672307484426248) (lf 139103053717661) (lf 139103053717661)) (node (lf 2023615) (lf 936842188229836842) (lf 2023615) (lf 2023615))) (node (node (lf 270351) (lf 100063074762776) (lf 270351) (lf 270351)) (node (lf 47834058006599) (lf 122608834625599) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257831) (lf 74774039003144) (lf 15638257831) (lf 15638257831)) (node (lf 3326247) (lf 97863783186482) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13745036271623) (lf 3178857) (lf 1098999263142838340) (lf 13745036271623)) (node (lf 90068884478223274941366282) (lf 92364211814440) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712272) (lf 1004403883113906214) (lf 1712272) (lf 1712272)) (node (lf 68727597867061) (lf 7248314380) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 114909770817673) (lf 13087752250) (lf 114909770817673) (lf 114909770817673)) (node (lf 133603213631667) (lf 11677859886) (lf 133603213631667) (lf 133603213631667)) (node (lf 16644833494) (lf 1004418178241675324) (lf 16644833494) (lf 16644833494)) (node (lf 16980598971) (lf 8117513229723985657876) (lf 16980598971) (lf 16980598971))) (node (node (lf 10330428900450345598984) (lf 9664315408) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 103916399648939) (lf 917576) (lf 103916399648939) (lf 103916399648939)) (node (lf 12987084341976450695248) (lf 7674512142180183867400) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3162371) (lf 1098979471933243440) (lf 3162371) (lf 3162371))) (node (node (lf 1564815) (lf 7516831768) (lf 1564815) (lf 1564815)) (node (lf 57729259970569) (lf 122604673859592) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807456308923179341512744) (lf 1044909887589253128) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3309875) (lf 936849882932084792) (lf 3309875) (lf 3309875)))) (node (node (node (lf 92368641532038) (lf 3277173) (lf 990902975944425546) (lf 92368641532038)) (node (lf 26941055131661) (lf 981879282806980652) (lf 26941055131661) (lf 26941055131661)) (node (lf 8929206034056162730178) (lf 105014769516586) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1117027414004498644) (lf 1044956066809085964) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 14161191059) (lf 756683904919994384) (lf 14161191059) (lf 14161191059)) (node (lf 64325524299797) (lf 15033172020) (lf 64325524299797) (lf 64325524299797)) (node (lf 9224371956933029675162) (lf 127558314950724) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792886373586534460) (lf 828753598149492774) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14698111123) (lf 783712100156669976) (lf 14698111123) (lf 14698111123)) (node (lf 68723570860085) (lf 119861129461846) (lf 68723570860085) (lf 68723570860085)) (node (lf 106994141370981130044981282) (lf 891787497708060680) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293453) (lf 990900775847247920) (lf 3293453) (lf 3293453))) (node (node (lf 417827) (lf 9150359765465805717532) (lf 417827) (lf 417827)) (node (lf 1053962173196812426) (lf 12818186252) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943787) (lf 846767993437601804) (lf 16040943787) (lf 16040943787)) (node (lf 3195205) (lf 990893080339775544) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597587) (lf 3162451) (lf 936852083834486844) (lf 1597587)) (node (lf 127005875364007) (lf 138548935098396) (lf 127005875364007) (lf 127005875364007)) (node (lf 12249124504285802479628) (lf 127556167467020) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 62129722695761) (lf 828760191729549324) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3020038157) (lf 3383707) (lf 3020038157) (lf 3020038157)) (node (lf 131403384971407) (lf 1135001672419442732) (lf 131403384971407) (lf 131403384971407)) (node (lf 16443416787) (lf 14966161456) (lf 16443416787) (lf 16443416787)) (node (lf 13872528070710259515496) (lf 828743699860488212) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 85771907383428) (lf 774698304234946576) (lf 85771907383428) (lf 85771907383428)) (node (lf 7010591510958326464662) (lf 119854284357684) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241820701) (lf 122609506025552) (lf 6241820701) (lf 6241820701)) (node (lf 115457138689183988937637950) (lf 7305739408983605051434) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 103914654638229) (lf 94563234840600) (lf 103914654638229) (lf 103914654638229)) (node (lf 1564855) (lf 1135023662652096584) (lf 1564855) (lf 1564855)) (node (lf 1908965) (lf 7305757404690416893960) (lf 1908965) (lf 1908965)) (node (lf 3473693) (lf 8117396152626348228658) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4765048839) (lf 3375457) (lf 1098989367538040900) (lf 4765048839)) (node (lf 57728185999369) (lf 92366493351976) (lf 57728185999369) (lf 57728185999369)) (node (lf 6510223433) (lf 105013293121556) (lf 6510223433) (lf 6510223433)) (node (lf 16577896691) (lf 891816085010481164) (lf 16577896691) (lf 16577896691))) (node (node (lf 26939175854093) (lf 107213926858796) (lf 26939175854093) (lf 26939175854093)) (node (lf 11215841098488869093392) (lf 954858784151732270) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430134423) (lf 1004411580903374904) (lf 14430134423) (lf 14430134423)) (node (lf 17249018089) (lf 1044916484390289428) (lf 17249018089) (lf 17249018089))) (node (node (lf 14429905047) (lf 79169669464080) (lf 14429905047) (lf 14429905047)) (node (lf 12416630952) (lf 12482838586) (lf 12416630952) (lf 12416630952)) (node (lf 1135030266232520860) (lf 74771354189832) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445859000902036996286) (lf 891810587452260400) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 86441664369572614215221262) (lf 639000) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 126458200121538) (lf 1004384089891045384) (lf 126458200121538) (lf 126458200121538)) (node (lf 16577781927) (lf 8560181037701221892104) (lf 16577781927) (lf 16577781927)) (node (lf 3244331) (lf 936846586276347954) (lf 3244331) (lf 3244331)))) (node (node (node (lf 22541666230281) (lf 3342697) (lf 909835983628353606) (lf 22541666230281)) (node (lf 129204361732267) (lf 954855485617061928) (lf 129204361732267) (lf 129204361732267)) (node (lf 1728595) (lf 1004411579695415334) (lf 1728595) (lf 1728595)) (node (lf 112434528969722038816768052) (lf 108858899480588) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 936836693155233928) (lf 1597518) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 133053122240658) (lf 1008901981559586862) (lf 133053122240658) (lf 133053122240658)) (node (lf 51133398278171) (lf 1099000917242314812) (lf 51133398278171) (lf 51133398278171)) (node (lf 16846250171) (lf 990873289130475540) (lf 16846250171) (lf 16846250171))) (node (node (lf 1946378251) (lf 123154966773776) (lf 1946378251) (lf 1946378251)) (node (lf 138001394393259) (lf 14362001486) (lf 138001394393259) (lf 138001394393259)) (node (lf 12987084341976450596896) (lf 666607518889443336) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3227907) (lf 1044938474622779440) (lf 3227907) (lf 3227907))) (node (node (lf 2214830105) (lf 1117015860944044056) (lf 2214830105) (lf 2214830105)) (node (lf 12101532530700077023240) (lf 1004417075240370184) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 136904835915945) (lf 828743699054886924) (lf 136904835915945) (lf 136904835915945)) (node (lf 3506485) (lf 101162318069816) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2885787659) (lf 3408249) (lf 990906274479308880) (lf 2885787659)) (node (lf 59926403964941) (lf 7822239236948668891180) (lf 59926403964941) (lf 59926403964941)) (node (lf 8929206034056095482002) (lf 105014769844266) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147495) (lf 747678909252026388) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161240211) (lf 79169669234704) (lf 14161240211) (lf 14161240211)) (node (lf 11363716799950966136852) (lf 5235081268) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 6510321755) (lf 134153237332036) (lf 6510321755) (lf 6510321755)) (node (lf 141304224719069) (lf 936839987327434790) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8043618171440365453450) (lf 85766739034136) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570810925) (lf 123159932829786) (lf 68723570810925) (lf 68723570810925)) (node (lf 1876163) (lf 1098953083654111240) (lf 1876163) (lf 1876163)) (node (lf 3457297) (lf 936859778536783920) (lf 3457297) (lf 3457297))) (node (node (lf 11544100996) (lf 85766739230748) (lf 11544100996) (lf 11544100996)) (node (lf 6241738821) (lf 105015708942348) (lf 6241738821) (lf 6241738821)) (node (lf 1126030764498567338) (lf 93461709930508) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3162439) (lf 1098979471933669432) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 155655) (lf 3490121) (lf 990895278289092668) (lf 155655)) (node (lf 1368103) (lf 1134992876326256668) (lf 1368103) (lf 1368103)) (node (lf 7315480589) (lf 14965833740) (lf 7315480589) (lf 7315480589)) (node (lf 8389500973) (lf 97859890708492) (lf 8389500973) (lf 8389500973))) (node (node (lf 11476787339) (lf 3539321) (lf 9003056058540317540434) (lf 11476787339)) (node (lf 11068532865973856059404) (lf 116559775957036) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 64327135158341) (lf 105015708942384) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130803) (lf 891794094777827348) (lf 16712130803) (lf 16712130803))) (node (node (lf 29139004465171) (lf 702640710196887568) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424633258023) (lf 116553870327860) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398294557) (lf 1004423676470984774) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153060609606975676) (lf 909818391442309158) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 51131384569877) (lf 85769423388696) (lf 51131384569877) (lf 51131384569877)) (node (lf 139100906021021) (lf 136354475212896) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925315) (lf 7674647250169005228040) (lf 1925315) (lf 1925315)) (node (lf 3326229) (lf 1098992666072973360) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630585349) (lf 3490133) (lf 1044938474891575356) (lf 4630585349)) (node (lf 1035927981531652230) (lf 1116978477548830748) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1712209) (lf 134153237331980) (lf 1712209) (lf 1712209)) (node (lf 62129454063665) (lf 1098976173398310924) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5301739535) (lf 774698305241579536) (lf 5301739535) (lf 5301739535)) (node (lf 1071961176664227982) (lf 1135001672419491884) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443482325) (lf 122607492431922) (lf 16443482325) (lf 16443482325)) (node (lf 13872528070710125199416) (lf 9002839851673342902292) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1237015) (lf 7895981161854204739600) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 12214403126) (lf 1515577) (lf 1515577)) (node (lf 123709890977949) (lf 122610311331932) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105535) (lf 846770195682263082) (lf 2105535) (lf 2105535))) (node (node (lf 990879889489084564) (lf 1135001672419213336) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 680003) (lf 9150548947436481200212) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 9002857859474782650376) (lf 7047274567) (lf 7047274567)) (node (lf 3490079) (lf 8117414167024857743410) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208351879) (lf 3514795) (lf 1098992666072973380) (lf 11208351879)) (node (lf 101716168335497) (lf 116559507521576) (lf 101716168335497) (lf 101716168335497)) (node (lf 7583965201) (lf 1004418175557320724) (lf 7583965201) (lf 7583965201)) (node (lf 16577880243) (lf 103361341259788) (lf 16577880243) (lf 16577880243))) (node (node (lf 44533509398537) (lf 954870334929666092) (lf 44533509398537) (lf 44533509398537)) (node (lf 32439284441139) (lf 102266258800686) (lf 32439284441139) (lf 32439284441139)) (node (lf 16711868629) (lf 105015709368376) (lf 16711868629) (lf 16711868629)) (node (lf 8389615723) (lf 8560181044298291658772) (lf 8389615723) (lf 8389615723))) (node (node (lf 18143619751945) (lf 79172353818640) (lf 18143619751945) (lf 18143619751945)) (node (lf 16644513960) (lf 138550948364346) (lf 16644513960) (lf 16644513960)) (node (lf 778331) (lf 1044909887320064008) (lf 778331) (lf 778331)) (node (lf 8658034801) (lf 101159633616944) (lf 8658034801) (lf 8658034801))) (node (node (lf 1826977) (lf 917528) (lf 1826977) (lf 1826977)) (node (lf 57729259987013) (lf 122604673695752) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500754985) (lf 8560226073697495678984) (lf 66527500754985) (lf 66527500754985)) (node (lf 3506479) (lf 7305757431078695960632) (lf 3506479) (lf 3506479)))) (node (node (node (lf 79791760605869319544422404) (lf 3408241) (lf 990900776921169990) (lf 79791760605869319544422404)) (node (lf 837765199746654346) (lf 9298113868637915480104) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 102158438020455122562727954) (lf 105014501408806) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104933028069) (lf 1098989367538040844) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3422724115) (lf 917539) (lf 3422724115) (lf 3422724115)) (node (lf 64325255864371) (lf 981886979388424244) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510733439179) (lf 114362027737156) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329235005) (lf 846767993437683750) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6107389979) (lf 79172353982480) (lf 6107389979) (lf 6107389979)) (node (lf 9224227824150620029098) (lf 16912449614) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101206689) (lf 765686708007419912) (lf 15101206689) (lf 15101206689)) (node (lf 3211529) (lf 114354578554928) (lf 3211529) (lf 3211529))) (node (node (lf 6509830161) (lf 8264898035527627112476) (lf 6509830161) (lf 6509830161)) (node (lf 5302214667) (lf 1099000913752653832) (lf 5302214667) (lf 5302214667)) (node (lf 1117020816129425576) (lf 945837291111350284) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3359035) (lf 9002902921859335503928) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204357) (lf 3490125) (lf 7674737350748855124028) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 10469621788) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7315628113) (lf 114354578513932) (lf 7315628113) (lf 7315628113)) (node (lf 7584210991) (lf 108856349163532) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624500363) (lf 3391869) (lf 13624500363) (lf 13624500363)) (node (lf 26941189349415) (lf 11543642156) (lf 26941189349415) (lf 26941189349415)) (node (lf 51132995510293) (lf 14965833776) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880279) (lf 1044916484390125588) (lf 16577880279) (lf 16577880279))) (node (node (lf 46732801155093) (lf 6346436645261274316816) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107957927) (lf 7516831796) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321749) (lf 1099000917913403462) (lf 6510321749) (lf 6510321749)) (node (lf 1153060609204125884) (lf 1098969576329019430) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 85837127663781805736280084) (lf 92364211552280) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138551150198940) (lf 138555109113976) (lf 138551150198940) (lf 138551150198940)) (node (lf 7315726437) (lf 828737102790721544) (lf 7315726437) (lf 7315726437)) (node (lf 3473689) (lf 120953527566384) (lf 3473689) (lf 3473689)))) (node (node (node (lf 10000343173) (lf 3473751) (lf 1044943972181000260) (lf 10000343173)) (node (lf 57727649128487) (lf 95668786282536) (lf 57727649128487) (lf 57727649128487)) (node (lf 5436465169) (lf 1004396185324437524) (lf 5436465169) (lf 5436465169)) (node (lf 111225898279995991730552880) (lf 909828284765110284) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 9731956875) (lf 13087408144) (lf 9731956875) (lf 9731956875)) (node (lf 26941189333009) (lf 9298122878036193493036) (lf 26941189333009) (lf 26941189333009)) (node (lf 1098999269653364884) (lf 105015306715186) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712130793) (lf 846758101054357524) (lf 16712130793) (lf 16712130793))) (node (node (lf 5838675991) (lf 9297933711458680799248) (lf 5838675991) (lf 5838675991)) (node (lf 31339772715033) (lf 12214730806) (lf 31339772715033) (lf 31339772715033)) (node (lf 139103322218709) (lf 134153237332076) (lf 139103322218709) (lf 139103322218709)) (node (lf 2056383) (lf 93465736675370) (lf 2056383) (lf 2056383))) (node (node (lf 990895282853224596) (lf 4832264216) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 5704851525) (lf 1135030259722092640) (lf 5704851525) (lf 5704851525)) (node (lf 16040927463) (lf 945830694041976840) (lf 16040927463) (lf 16040927463)) (node (lf 3227943) (lf 936846584397201458) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13356032135) (lf 3228003) (lf 1098993765584617540) (lf 13356032135)) (node (lf 15637749897) (lf 11275206696) (lf 15637749897) (lf 15637749897)) (node (lf 62128917192721) (lf 1004396186532397094) (lf 62128917192721) (lf 62128917192721)) (node (lf 9224480056519836713138) (lf 115454224400396) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 82209907429036952849072136) (lf 13087653934) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 92487031301390908245950482) (lf 117659421818926) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 15034138836) (lf 122608163520572) (lf 15034138836) (lf 15034138836)) (node (lf 16980599027) (lf 8560226080294565445652) (lf 16980599027) (lf 16980599027))) (node (node (lf 10330320810210796666888) (lf 102264245534736) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 94905178124558541550665754) (lf 14362001480) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827035) (lf 6936642379230459625480) (lf 1827035) (lf 1827035)) (node (lf 17249050849) (lf 990893079265738800) (lf 17249050849) (lf 17249050849))) (node (node (lf 1826971) (lf 7516782616) (lf 1826971) (lf 1826971)) (node (lf 57729259986953) (lf 1004403881100640264) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129453998121) (lf 9002956938666584981512) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162419) (lf 9002857885863061717048) (lf 3162419) (lf 3162419)))) (node (node (node (lf 756683911430455428) (lf 3506545) (lf 8117504252211544850506) (lf 756683911430455428)) (node (lf 1053944579064422538) (lf 11543150636) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 133605361377491) (lf 860285396771553322) (lf 133605361377491) (lf 133605361377491)) (node (lf 9298276040563618513108) (lf 114356457701388) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10134659219) (lf 16913031292) (lf 10134659219) (lf 10134659219)) (node (lf 33538930286613) (lf 14227767348) (lf 33538930286613) (lf 33538930286613)) (node (lf 138003407855819) (lf 120952655151172) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658288700) (lf 801732000385220646) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12550643867) (lf 1134986279256981520) (lf 12550643867) (lf 12550643867)) (node (lf 1548349) (lf 14227996756) (lf 1548349) (lf 1548349)) (node (lf 843843) (lf 828737101985349640) (lf 843843) (lf 843843)) (node (lf 3326217) (lf 7248314416) (lf 3326217) (lf 3326217))) (node (node (lf 123156108116112) (lf 94568469331996) (lf 123156108116112) (lf 123156108116112)) (node (lf 128657491845314) (lf 122606686879756) (lf 128657491845314) (lf 128657491845314)) (node (lf 7315742763) (lf 1098959680723648524) (lf 7315742763) (lf 7315742763)) (node (lf 3350935) (lf 936849884811231288) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597575) (lf 3457359) (lf 7674755365147364638780) (lf 1597575)) (node (lf 100616656707719) (lf 123155772080156) (lf 100616656707719) (lf 100616656707719)) (node (lf 6241689613) (lf 120959097602060) (lf 6241689613) (lf 6241689613)) (node (lf 16040911023) (lf 127550328537100) (lf 16040911023) (lf 16040911023))) (node (node (lf 24740152582149) (lf 3506557) (lf 24740152582149) (lf 24740152582149)) (node (lf 91277957943849737030778894) (lf 1008900880974020652) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12544308438262509879316) (lf 122609505796144) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2039929) (lf 6936777493816350752788) (lf 2039929) (lf 2039929))) (node (node (lf 83418980840616371454885892) (lf 756683907067609104) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 100617327796375) (lf 1135023662652096564) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321693) (lf 122609103372362) (lf 6510321693) (lf 6510321693)) (node (lf 1007735) (lf 93465736511530) (lf 1007735) (lf 1007735))) (node (node (lf 103914386186389) (lf 94561490010136) (lf 103914386186389) (lf 103914386186389)) (node (lf 516151) (lf 981901273039798344) (lf 516151) (lf 516151)) (node (lf 7315693637) (lf 828737105475076104) (lf 7315693637) (lf 7315693637)) (node (lf 3375389) (lf 134148204101680) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1543577607) (lf 3391835) (lf 990902974870536260) (lf 1543577607)) (node (lf 31339370061833) (lf 954855485616848936) (lf 31339370061833) (lf 31339370061833)) (node (lf 62128917192783) (lf 860288693830090772) (lf 62128917192783) (lf 62128917192783)) (node (lf 7852679219) (lf 101162317971468) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745222791) (lf 1597464) (lf 11745222791) (lf 11745222791)) (node (lf 62125695672361) (lf 9298276000423524368428) (lf 62125695672361) (lf 62125695672361)) (node (lf 12618104422856248573974) (lf 105015709040696) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712114409) (lf 936830091722784788) (lf 16712114409) (lf 16712114409))) (node (node (lf 14429642899) (lf 8043564121643404345360) (lf 14429642899) (lf 14429642899)) (node (lf 66524279119897) (lf 100063074910262) (lf 66524279119897) (lf 66524279119897)) (node (lf 1135030266232520916) (lf 74770012012552) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1958111) (lf 1044928579286925354) (lf 1958111) (lf 1958111))) (node (node (lf 221207) (lf 12482723864) (lf 221207) (lf 221207)) (node (lf 43435608825863) (lf 105012487356424) (lf 43435608825863) (lf 43435608825863)) (node (lf 16040911047) (lf 1098953083654275080) (lf 16040911047) (lf 16040911047)) (node (lf 3424553) (lf 8560181060790966075442) (lf 3424553) (lf 3424553)))) (node (node (node (lf 22541666164743) (lf 3211625) (lf 127550597431364) (lf 22541666164743)) (node (lf 90068884532266470469812234) (lf 954855485617012776) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15034097808) (lf 1004406082137194534) (lf 15034097808) (lf 15034097808)) (node (lf 66528305913909) (lf 134148203773964) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 87970662170760) (lf 589859) (lf 87970662170760) (lf 87970662170760)) (node (lf 133603213598867) (lf 136351119769646) (lf 133603213598867) (lf 133603213598867)) (node (lf 16644833492) (lf 103361341284412) (lf 16644833492) (lf 16644833492)) (node (lf 16846315739) (lf 8560235087493820203028) (lf 16846315739) (lf 16846315739))) (node (node (lf 10330428900450345582600) (lf 116557896908816) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 103916399648923) (lf 16643981384) (lf 103916399648923) (lf 103916399648923)) (node (lf 12986944728738600452128) (lf 7748299118475156291592) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3187075) (lf 103358656905264) (lf 3187075) (lf 3187075))) (node (node (lf 1826959) (lf 981901273039798296) (lf 1826959) (lf 1826959)) (node (lf 57729796874249) (lf 891817738707189768) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751456828358694338600) (lf 9003056017858387312648) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3375413) (lf 945857082321043512) (lf 3375413) (lf 3375413)))) (node (node (node (lf 92368641532036) (lf 3309941) (lf 1044946171472969802) (lf 92368641532036)) (node (lf 59926672416811) (lf 94565516607532) (lf 59926672416811) (lf 59926672416811)) (node (lf 8043744303020015894674) (lf 122606955561002) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1135041812513980628) (lf 120953527566348) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12013723795) (lf 774698303697911824) (lf 12013723795) (lf 12013723795)) (node (lf 11363464596172608782356) (lf 917556) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 9224371956933029609626) (lf 12818677828) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067245789) (lf 846767993974652966) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12550627467) (lf 85765396856856) (lf 12550627467) (lf 12550627467)) (node (lf 33539064438813) (lf 14362214486) (lf 33539064438813) (lf 33539064438813)) (node (lf 1892581) (lf 936823494652854280) (lf 1892581) (lf 1892581)) (node (lf 3375377) (lf 1044943972181000240) (lf 3375377) (lf 3375377))) (node (node (lf 11611218053) (lf 783712100559470620) (lf 11611218053) (lf 11611218053)) (node (lf 5436432453) (lf 14965669900) (lf 5436432453) (lf 5436432453)) (node (lf 16846250187) (lf 936839987327189004) (lf 16846250187) (lf 16846250187)) (node (lf 3260741) (lf 9003002001051137835064) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 873778601320824964) (lf 3375445) (lf 9002947960054632546364) (lf 873778601320824964)) (node (lf 819750800968704134) (lf 954848888547246108) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 12249124504285802430476) (lf 127558314950668) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 62129722695729) (lf 846774590507466764) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1946263557) (lf 3441023) (lf 1946263557) (lf 1946263557)) (node (lf 131403384938639) (lf 963864884029276204) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916693) (lf 134155384815664) (lf 14295916693) (lf 14295916693)) (node (lf 113643749955258445950943288) (lf 7305739396888977145876) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 116558702747794) (lf 6715389541134645952528) (lf 116558702747794) (lf 116558702747794)) (node (lf 9076653869361651925158) (lf 1135026961187029044) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718556701) (lf 122609640243282) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105595) (lf 8560118005998136262698) (lf 2105595) (lf 2105595))) (node (node (lf 121506840682645) (lf 954857684640038936) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564847) (lf 123152819290184) (lf 1564847) (lf 1564847)) (node (lf 2007269) (lf 7674692286165279014920) (lf 2007269) (lf 2007269)) (node (lf 3490077) (lf 8560118010396182773810) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9597689991) (lf 3408225) (lf 945870276460675140) (lf 9597689991)) (node (lf 10920940896786848227336) (lf 100066832859176) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 7583965257) (lf 122605479165972) (lf 7583965257) (lf 7583965257)) (node (lf 16846332147) (lf 909830483788398604) (lf 16846332147) (lf 16846332147))) (node (node (lf 26939175854089) (lf 11543085091) (lf 26939175854089) (lf 26939175854089)) (node (lf 11216124826914795126824) (lf 981880382318608430) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 16577650887) (lf 909832140437930040) (lf 16577650887) (lf 16577650887)) (node (lf 17249018041) (lf 81371108769812) (lf 17249018041) (lf 17249018041))) (node (node (lf 963870385950048390) (lf 79170072117264) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136351858475176) (lf 116560715481146) (lf 136351858475176) (lf 136351858475176)) (node (lf 1135028616763703452) (lf 891787497707765768) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2105473) (lf 936846584397054000) (lf 2105473) (lf 2105473))) (node (node (lf 1319067) (lf 14227767320) (lf 1319067) (lf 1319067)) (node (lf 117661100425350) (lf 1004393985495842824) (lf 117661100425350) (lf 117661100425350)) (node (lf 15503777959) (lf 891787500258377736) (lf 15503777959) (lf 15503777959)) (node (lf 3309867) (lf 9002947954557074407474) (lf 3309867) (lf 3309867)))) (node (node (node (lf 40133852274697) (lf 3178861) (lf 8560226107782356140102) (lf 40133852274697)) (node (lf 102815948431499) (lf 92366493564968) (lf 102815948431499) (lf 102815948431499)) (node (lf 50033618231379) (lf 1004413778718703654) (lf 50033618231379) (lf 50033618231379)) (node (lf 112434676543674628493180980) (lf 936859778536783884) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 114359947894920) (lf 14228676692) (lf 114359947894920) (lf 114359947894920)) (node (lf 133053390676114) (lf 12214255668) (lf 133053390676114) (lf 133053390676114)) (node (lf 67626072694811) (lf 108864469516356) (lf 67626072694811) (lf 67626072694811)) (node (lf 16846119099) (lf 9003001981259928535060) (lf 16846119099) (lf 16846119099))) (node (node (lf 3959660571) (lf 9664593936) (lf 3959660571) (lf 3959660571)) (node (lf 102816351084699) (lf 14630469710) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101305041) (lf 9002677715489687502856) (lf 15101305041) (lf 15101305041)) (node (lf 3285391) (lf 103361341259824) (lf 3285391) (lf 3285391))) (node (node (lf 2214830097) (lf 136347495825432) (lf 2214830097) (lf 2214830097)) (node (lf 12101532530700077006856) (lf 1004418174752014344) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 136904835899561) (lf 846758097832804364) (lf 136904835899561) (lf 136904835899561)) (node (lf 3359031) (lf 1098979471933341752) (lf 3359031) (lf 3359031)))) (node (node (node (lf 5033271307) (lf 3424633) (lf 1044949470007853136) (lf 5033271307)) (node (lf 33538393350157) (lf 7896026213243641315372) (lf 33538393350157) (lf 33538393350157)) (node (lf 1744981) (lf 122606955888682) (lf 1744981) (lf 1744981)) (node (lf 8121147479) (lf 765693303735009300) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161436819) (lf 79170071887888) (lf 14161436819) (lf 14161436819)) (node (lf 1499191) (lf 116553870278708) (lf 1499191) (lf 1499191)) (node (lf 68725987057755) (lf 134155384815684) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224719037) (lf 1044926379994939430) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1286173) (lf 85767141687320) (lf 1286173) (lf 1286173)) (node (lf 68723570810909) (lf 14630649946) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925351) (lf 6789203534629336137736) (lf 1925351) (lf 1925351)) (node (lf 3522833) (lf 111057922768944) (lf 3522833) (lf 3522833))) (node (node (lf 15302230184) (lf 954848888547082268) (lf 15302230184) (lf 15302230184)) (node (lf 7315480645) (lf 122607894986764) (lf 7315480645) (lf 7315480645)) (node (lf 7315742765) (lf 828755793682972684) (lf 7315742765) (lf 7315742765)) (node (lf 3293511) (lf 891816085010546748) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539273) (lf 1044938474622844988) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 100066027552796) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6241787973) (lf 108864469516300) (lf 6241787973) (lf 6241787973)) (node (lf 110016824881924623630630956) (lf 101158828245004) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13624270987) (lf 3187075) (lf 1044956067077619804) (lf 13624270987)) (node (lf 12684992683) (lf 117659287601196) (lf 12684992683) (lf 12684992683)) (node (lf 46734814781461) (lf 122607894986800) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130791) (lf 936830091722620948) (lf 16712130791) (lf 16712130791))) (node (node (lf 29139004497941) (lf 85771570872336) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730989123407855654) (lf 117653516173364) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8389369947) (lf 108858899480639) (lf 8389369947) (lf 8389369947)) (node (lf 9445872513900345000124) (lf 936839989206581286) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 51131384569869) (lf 92362466721816) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100905906333) (lf 138553498501216) (lf 139100905906333) (lf 139100905906333)) (node (lf 1990851) (lf 8560090965708674318344) (lf 1990851) (lf 1990851)) (node (lf 3375385) (lf 990907372917112880) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1409392645) (lf 3359063) (lf 1098981670956924988) (lf 1409392645)) (node (lf 1384489) (lf 774711498374479912) (lf 1384489) (lf 1384489)) (node (lf 5436465225) (lf 134155384815628) (lf 5436465225) (lf 5436465225)) (node (lf 111225898279995991999184976) (lf 846777889042399244) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5301723147) (lf 79168327147536) (lf 5301723147) (lf 5301723147)) (node (lf 26941189365801) (lf 7896161321232462676012) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832803989) (lf 891817741525762098) (lf 14832803989) (lf 14832803989)) (node (lf 136905775554793) (lf 846758098370002964) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1677910035) (lf 8264916043329066860560) (lf 1677910035) (lf 1677910035)) (node (lf 31339772813353) (lf 116560447045686) (lf 31339772813353) (lf 31339772813353)) (node (lf 139103053766869) (lf 127556167499880) (lf 139103053766869) (lf 139103053766869)) (node (lf 2056439) (lf 891806189405896746) (lf 2056439) (lf 2056439))) (node (node (lf 8117414157133615939732) (lf 95661001654296) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1630403) (lf 9150566961834990714964) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 891787497708224520) (lf 7047274535) (lf 7047274535)) (node (lf 3522847) (lf 846774593728774194) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355835527) (lf 3539297) (lf 990907372917112900) (lf 13355835527)) (node (lf 128105521160359) (lf 117659019165736) (lf 128105521160359) (lf 128105521160359)) (node (lf 62128917192777) (lf 105013293449236) (lf 62128917192777) (lf 62128917192777)) (node (lf 16846315731) (lf 108856349327372) (lf 16846315731) (lf 16846315731))) (node (node (lf 82209907356971112272592904) (lf 963877534184423468) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 30240126951443) (lf 11677532206) (lf 30240126951443) (lf 30240126951443)) (node (lf 16711950551) (lf 122607895412792) (lf 16711950551) (lf 16711950551)) (node (lf 8389615707) (lf 891794097328144404) (lf 8389615707) (lf 8389615707))) (node (node (lf 31337759285257) (lf 100065222246416) (lf 31337759285257) (lf 31337759285257)) (node (lf 1531963) (lf 954865381221662778) (lf 1531963) (lf 1531963)) (node (lf 778327) (lf 74774038544392) (lf 778327) (lf 778327)) (node (lf 8658034785) (lf 891813885987192880) (lf 8658034785) (lf 8658034785))) (node (node (lf 1269911) (lf 16643981336) (lf 1269911) (lf 1269911)) (node (lf 40136939708425) (lf 860285394489851912) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500738633) (lf 936823496532164616) (lf 66527500738633) (lf 66527500738633)) (node (lf 3178801) (lf 8117414170323392626744) (lf 3178801) (lf 3178801)))) (node (node (node (lf 79791760605869320014209028) (lf 3441009) (lf 1044943972449714246) (lf 79791760605869320014209028)) (node (lf 1053944579064430763) (lf 1134999473396514856) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 120410953392339) (lf 122606687453222) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028053) (lf 945870276460675084) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5570207763) (lf 917571) (lf 5570207763) (lf 5570207763)) (node (lf 33538661834773) (lf 102262098051124) (lf 33538661834773) (lf 33538661834773)) (node (lf 138003542139091) (lf 114355585286212) (lf 138003542139091) (lf 138003542139091)) (node (lf 68726792364093) (lf 91264028901414) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85232590957988797898440714) (lf 1116971880478736400) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 9224227824150620029082) (lf 117661971955796) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9445746397716005126304) (lf 7305676339897124077576) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3227913) (lf 115454224400432) (lf 3227913) (lf 3227913))) (node (node (lf 10805813393) (lf 756690506821730332) (lf 10805813393) (lf 10805813393)) (node (lf 7181393995) (lf 105013292728332) (lf 7181393995) (lf 7181393995)) (node (lf 136355080093864) (lf 990873288056143884) (lf 136355080093864) (lf 136355080093864)) (node (lf 3391803) (lf 7674755362948341383224) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597573) (lf 3359055) (lf 8117459208518689669180) (lf 1597573)) (node (lf 100617059377319) (lf 116558702215196) (lf 100617059377319) (lf 100617059377319)) (node (lf 6241787917) (lf 114355585286156) (lf 6241787917) (lf 6241787917)) (node (lf 7449960527) (lf 111055640854540) (lf 7449960527) (lf 7449960527))) (node (node (lf 909820593553129611) (lf 3416479) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 26941189316623) (lf 136350985551916) (lf 26941189316623) (lf 26941189316623)) (node (lf 64327672045589) (lf 108864469516336) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880247) (lf 81371108605972) (lf 16577880247) (lf 16577880247))) (node (node (lf 46732801187861) (lf 6420223621556246741008) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107957911) (lf 981901273039798324) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725987057749) (lf 1004418179181199434) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056891) (lf 828755793683021866) (lf 1056891) (lf 1056891))) (node (node (lf 85837127663781805736280076) (lf 954855485616750616) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1135011022429847708) (lf 123151745400904) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7852597349) (lf 7305739390291907379208) (lf 7852597349) (lf 7852597349)) (node (lf 3490073) (lf 1098999263142838320) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1122437) (lf 3490135) (lf 108858899480644) (lf 1122437)) (node (lf 31338833174537) (lf 819747494782468136) (lf 31338833174537) (lf 31338833174537)) (node (lf 53331750412361) (lf 105013292957716) (lf 53331750412361) (lf 53331750412361)) (node (lf 111225898279994892218925104) (lf 936849882931986444) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 9731956871) (lf 107213926793240) (lf 9731956871) (lf 9731956871)) (node (lf 62125695688745) (lf 9150566939844758159404) (lf 62125695688745) (lf 62125695688745)) (node (lf 1761367) (lf 122607492759602) (lf 1761367) (lf 1761367)) (node (lf 16712130745) (lf 9002857866071852417044) (lf 16712130745) (lf 16712130745))) (node (node (lf 3691175955) (lf 783705503489703952) (lf 3691175955) (lf 3691175955)) (node (lf 66524279136281) (lf 136351656640566) (lf 66524279136281) (lf 66524279136281)) (node (lf 123709890928797) (lf 134155384815724) (lf 123709890928797) (lf 123709890928797)) (node (lf 2023663) (lf 8560181056392919564330) (lf 2023663) (lf 2023663))) (node (node (lf 270363) (lf 7516618776) (lf 270363) (lf 270363)) (node (lf 97926681115941660810297348) (lf 122606687084582) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577798375) (lf 990866690986770440) (lf 16577798375) (lf 16577798375)) (node (lf 3260711) (lf 990889780730953778) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7305658333200028598407) (lf 3309923) (lf 1044956066809086020) (lf 7305658333200028598407)) (node (lf 1044936279962468488) (lf 136350717116456) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1835217) (lf 122606686961702) (lf 1835217) (lf 1835217)) (node (lf 2007157) (lf 120952453627916) (lf 2007157) (lf 2007157))) (node (node (lf 82209907429036952849055752) (lf 1597492) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 92487031319405306755432466) (lf 119858445107246) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 136354475983060) (lf 1004411581171810364) (lf 136354475983060) (lf 136354475983060)) (node (lf 16980599019) (lf 936830093601931284) (lf 16980599019) (lf 16980599019))) (node (node (lf 10330428900450345598996) (lf 837748703044780048) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 94905178124558541550600218) (lf 14630469704) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827031) (lf 666607516205088776) (lf 1827031) (lf 1827031)) (node (lf 17249018081) (lf 1044936275599491120) (lf 17249018081) (lf 17249018081))) (node (node (lf 1237135) (lf 116553870327832) (lf 1237135) (lf 1237135)) (node (lf 57729796874309) (lf 1004406080123928584) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500509225) (lf 8560280116893024223240) (lf 66527500509225) (lf 66527500509225)) (node (lf 3195187) (lf 891813885987291192) (lf 3195187) (lf 3195187)))) (node (node (node (lf 79174032212100) (lf 3539313) (lf 936859780415881290) (lf 79174032212100)) (node (lf 1417261) (lf 94563234906156) (lf 1417261) (lf 1417261)) (node (lf 120410953375891) (lf 860288695306485802) (lf 120410953375891) (lf 120410953375891)) (node (lf 1135043461982863588) (lf 1098992666072973324) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10403094675) (lf 13087146062) (lf 10403094675) (lf 10403094675)) (node (lf 64325524332597) (lf 14362001460) (lf 64325524332597) (lf 64325524332597)) (node (lf 9224371956933029675210) (lf 122610311200836) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672121417788) (lf 828753595465138214) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698127515) (lf 756690501989793816) (lf 14698127515) (lf 14698127515)) (node (lf 33539064504365) (lf 136353669906516) (lf 33539064504365) (lf 33539064504365)) (node (lf 843811) (lf 846751500763267080) (lf 843811) (lf 843811)) (node (lf 3178765) (lf 134148203774000) (lf 3178765) (lf 3178765))) (node (node (lf 319523) (lf 7822194192156302082076) (lf 319523) (lf 319523)) (node (lf 119860392116362) (lf 105014769303564) (lf 119860392116362) (lf 119860392116362)) (node (lf 7181262891) (lf 91262686642188) (lf 7181262891) (lf 7181262891)) (node (lf 3547567) (lf 9002947957855609290808) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204363) (lf 3490127) (lf 909830486070214716) (lf 1204363)) (node (lf 127005875314855) (lf 10469900316) (lf 127005875314855) (lf 127005875314855)) (node (lf 7315431437) (lf 120952655151116) (lf 7315431437) (lf 7315431437)) (node (lf 131407344877742) (lf 7248150540) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 24740957921293) (lf 3539325) (lf 24740957921293) (lf 24740957921293)) (node (lf 96218744414351) (lf 94565516771372) (lf 96218744414351) (lf 96218744414351)) (node (lf 12544308438262509764628) (lf 122609640030256) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 70926621122665) (lf 7674647256766074994708) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 117108525670547) (lf 756683909751963664) (lf 117108525670547) (lf 117108525670547)) (node (lf 135801968418983) (lf 1008923970718318644) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057693) (lf 1099000918181838922) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007727) (lf 1098971775351783466) (lf 1007727) (lf 1007727))) (node (node (lf 121506572230805) (lf 11543085080) (lf 121506572230805) (lf 121506572230805)) (node (lf 516143) (lf 116555749425224) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 9002839845076273135624) (lf 7852564549) (lf 7852564549)) (node (lf 3391773) (lf 6936804531906789441586) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617319431) (lf 3490139) (lf 1044946171204288580) (lf 2617319431)) (node (lf 57728186064937) (lf 981877083783725096) (lf 57728186064937) (lf 57728186064937)) (node (lf 53331750412305) (lf 1004403881905946644) (lf 53331750412305) (lf 53331750412305)) (node (lf 7986896947) (lf 1098979471933243404) (lf 7986896947) (lf 7986896947))) (node (node (lf 783705509597364358) (lf 878296495806578716) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 62125695672337) (lf 11677368366) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430134471) (lf 122607895085112) (lf 14430134471) (lf 14430134471)) (node (lf 136905641238713) (lf 945837291111743508) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12282159239) (lf 819734300642934800) (lf 12282159239) (lf 12282159239)) (node (lf 66524279021593) (lf 1008906379606097974) (lf 66524279021593) (lf 66524279021593)) (node (lf 1008927827197329564) (lf 828737101985054728) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1958079) (lf 1098971775352274986) (lf 1958079) (lf 1958079))) (node (node (lf 221199) (lf 981886979388424216) (lf 221199) (lf 221199)) (node (lf 98531217785703672605851654) (lf 122604673400840) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911015) (lf 7674737322161552801800) (lf 16040911015) (lf 16040911015)) (node (lf 3162411) (lf 909824988512075826) (lf 3162411) (lf 3162411)))) (node (node (node (lf 40133852209159) (lf 3260777) (lf 1099005860212703300) (lf 40133852209159)) (node (lf 102816082665643) (lf 92366493515816) (lf 102816082665643) (lf 102816082665643)) (node (lf 15034097808) (lf 105014501081126) (lf 15034097808) (lf 15034097808)) (node (lf 68727329169461) (lf 936857579513495564) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 114358941237384) (lf 589891) (lf 114358941237384) (lf 114358941237384)) (node (lf 102266796662930) (lf 138550143057966) (lf 102266796662930) (lf 102266796662930)) (node (lf 1794139) (lf 103361341546556) (lf 1794139) (lf 1794139)) (node (lf 16846315707) (lf 9002956945263654748180) (lf 16846315707) (lf 16846315707))) (node (node (lf 1269787) (lf 117657408552976) (lf 1269787) (lf 1269787)) (node (lf 138001394393267) (lf 16912449608) (lf 138001394393267) (lf 138001394393267)) (node (lf 12987084341976450695200) (lf 8117233999950018412552) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3195139) (lf 936852081955274800) (lf 3195139) (lf 3195139))) (node (node (lf 8191210140627507527822) (lf 1008922871206674456) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12101532530700077023300) (lf 1004411577682149384) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 108807751488355205487591464) (lf 1098953083654602760) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3391797) (lf 990893079265837112) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1138699) (lf 3252619) (lf 1098989367538319434) (lf 1138699)) (node (lf 33538124898317) (lf 1135001672419278892) (lf 33538124898317) (lf 33538124898317)) (node (lf 8929188018558074372242) (lf 1004411579963850794) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135043461982748884) (lf 127550597431308) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 14161207443) (lf 79168327057424) (lf 14161207443) (lf 14161207443)) (node (lf 11363716799950966136882) (lf 16643981364) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 9224371956382669815962) (lf 7248535620) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067245757) (lf 846767996659007526) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14698111115) (lf 837755296490422296) (lf 14698111115) (lf 14698111115)) (node (lf 68723570860061) (lf 136353804124246) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925349) (lf 1044909887320358920) (lf 1925349) (lf 1925349)) (node (lf 3408145) (lf 108858899480624) (lf 3408145) (lf 3408145))) (node (node (lf 15369347241) (lf 95667980976156) (lf 15369347241) (lf 15369347241)) (node (lf 7315529803) (lf 105015306240012) (lf 7315529803) (lf 7315529803)) (node (lf 16846250155) (lf 1044926379994693644) (lf 16846250155) (lf 16846250155)) (node (lf 3293509) (lf 1044936275868319800) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1089541) (lf 3391829) (lf 9002956967253887303740) (lf 1089541)) (node (lf 1035927981531660455) (lf 85769423749148) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 100949364644900102929465414) (lf 12818677772) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 70926084186161) (lf 936846584397053964) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 3020136461) (lf 3473791) (lf 3020136461) (lf 3020136461)) (node (lf 855780147877691534) (lf 1008900880974069804) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134705007206611) (lf 860288695843356722) (lf 134705007206611) (lf 134705007206611)) (node (lf 13872528070710259515448) (lf 8117396136133673811988) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 116558232961156) (lf 94567664025616) (lf 116558232961156) (lf 116558232961156)) (node (lf 9076653869361651925142) (lf 123152819290164) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369885) (lf 1099000918718709842) (lf 8389369885) (lf 8389369885)) (node (lf 2105591) (lf 828755797172748330) (lf 2105591) (lf 2105591))) (node (node (lf 121508719763613) (lf 963864884028997656) (lf 121508719763613) (lf 121508719763613)) (node (lf 565315) (lf 136347495825480) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 8117414143935113560072) (lf 1892455) (lf 1892455)) (node (lf 3522845) (lf 828760195219259442) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10134560903) (lf 3440993) (lf 990906273405468740) (lf 10134560903)) (node (lf 12416524455) (lf 102265856147496) (lf 12416524455) (lf 12416524455)) (node (lf 5436416017) (lf 891817739512496148) (lf 5436416017) (lf 5436416017)) (node (lf 16443662547) (lf 936852081955274764) (lf 16443662547) (lf 16443662547))) (node (node (lf 26939175837705) (lf 11543273516) (lf 26939175837705) (lf 26939175837705)) (node (lf 91882494582086001678942224) (lf 1008901980485484590) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430036119) (lf 945860937456959544) (lf 14430036119) (lf 14430036119)) (node (lf 16712016057) (lf 1098959680724041748) (lf 16712016057) (lf 16712016057))) (node (node (lf 13745439023113) (lf 954842291477315600) (lf 13745439023113) (lf 13745439023113)) (node (lf 16644513974) (lf 123157785346106) (lf 16644513974) (lf 16644513974)) (node (lf 1135030266232471708) (lf 909801896485683208) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8658067577) (lf 990889780730806320) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319063) (lf 14362001432) (lf 1319063) (lf 1319063)) (node (lf 126457193447558) (lf 860280996443275272) (lf 126457193447558) (lf 126457193447558)) (node (lf 9076870068535266164902) (lf 9002902895471056437256) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326251) (lf 1044932977333436466) (lf 3326251) (lf 3326251)))) (node (node (node (lf 40134926016521) (lf 3195245) (lf 936857581392625734) (lf 40134926016521)) (node (lf 129205167038635) (lf 7896161319033439420456) (lf 129205167038635) (lf 129205167038635)) (node (lf 63228026216531) (lf 1004418176765280294) (lf 63228026216531) (lf 63228026216531)) (node (lf 139104933028083) (lf 990902974870536204) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1204243) (lf 14362894422) (lf 1204243) (lf 1204243)) (node (lf 1089973376620322962) (lf 954863182198259764) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 104575551798932480008470554) (lf 122608834625604) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2072701) (lf 1044916484659019796) (lf 2072701) (lf 2072701))) (node (node (lf 6107144219) (lf 136349106503696) (lf 6107144219) (lf 6107144219)) (node (lf 138001260109995) (lf 15033172046) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101304993) (lf 747672309497905160) (lf 15101304993) (lf 15101304993)) (node (lf 3293443) (lf 1098981670956531760) (lf 3293443) (lf 3293443))) (node (node (lf 6509830173) (lf 756690502795198492) (lf 6509830173) (lf 6509830173)) (node (lf 1663051) (lf 1004423672310235144) (lf 1663051) (lf 1663051)) (node (lf 136355080093924) (lf 81368424022028) (lf 136355080093924) (lf 136355080093924)) (node (lf 3424567) (lf 7674737348549831868472) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2885804043) (lf 3449251) (lf 9003056057440805912656) (lf 2885804043)) (node (lf 59927477755949) (lf 102266124582956) (lf 59927477755949) (lf 59927477755949)) (node (lf 51132995625029) (lf 1099000916034355242) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147447) (lf 828743699055116308) (lf 8121147447) (lf 8121147447))) (node (node (lf 7748434236364146507923) (lf 954842291477086224) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 117653516124212) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555816989) (lf 1004413780866187334) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224522429) (lf 91266713419814) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 15944730714125) (lf 954848888546885656) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570745373) (lf 136354072559706) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990887) (lf 6936777487219280986120) (lf 1990887) (lf 1990887)) (node (lf 3178773) (lf 990906273405468720) (lf 3178773) (lf 3178773))) (node (node (lf 125355869667460) (lf 981870486713958428) (lf 125355869667460) (lf 125355869667460)) (node (lf 5033730061) (lf 122608163454988) (lf 5033730061) (lf 5033730061)) (node (lf 8389533805) (lf 846770192460890124) (lf 8389533805) (lf 8389533805)) (node (lf 3375433) (lf 909830483788464188) (lf 3375433) (lf 3375433)))))) (node (node (node (node (node (lf 1106053) (lf 3391821) (lf 103361341325372) (lf 1106053)) (node (lf 88859811120685952419553314) (lf 102265050841116) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 7315529797) (lf 122608834625548) (lf 7315529797) (lf 7315529797)) (node (lf 1957999) (lf 103358119936012) (lf 1957999) (lf 1957999))) (node (node (lf 11476885643) (lf 3219847) (lf 1098999263142969436) (lf 11476885643)) (node (lf 12617883818) (lf 119858310889516) (lf 12617883818) (lf 12617883818)) (node (lf 64327135158293) (lf 122608163455024) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130775) (lf 945837291111579668) (lf 16712130775) (lf 16712130775))) (node (node (lf 46731190542357) (lf 702640711539064848) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407855638) (lf 119852807864372) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241869853) (lf 108864469827654) (lf 6241869853) (lf 6241869853)) (node (lf 1153060609606779068) (lf 1044926380263669798) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 85835946946058649289785356) (lf 11274616856) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 103916332482716) (lf 16643981424) (lf 103916332482716) (lf 103916332482716)) (node (lf 1089999768121016514) (lf 801715507710803976) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3408153) (lf 1098993765584617520) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630618117) (lf 3408215) (lf 936857579513495620) (lf 4630618117)) (node (lf 31339370061863) (lf 94569274638376) (lf 31339370061863) (lf 31339370061863)) (node (lf 6510223439) (lf 1004393986301149204) (lf 6510223439) (lf 6510223439)) (node (lf 111225344864161882050265136) (lf 101159633616908) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 5301723143) (lf 9663963152) (lf 5301723143) (lf 5301723143)) (node (lf 26941189365777) (lf 9150539918246993887276) (lf 26941189365777) (lf 26941189365777)) (node (lf 16443416725) (lf 1004411580500721714) (lf 16443416725) (lf 16443416725)) (node (lf 16712130805) (lf 7674692292762348781588) (lf 16712130805) (lf 16712130805))) (node (node (lf 1677910023) (lf 774698308261478416) (lf 1677910023) (lf 1677910023)) (node (lf 31339772813337) (lf 117659958689846) (lf 31339772813337) (lf 31339772813337)) (node (lf 121510733455517) (lf 127558314983528) (lf 121510733455517) (lf 121510733455517)) (node (lf 2056431) (lf 936842186350690346) (lf 2056431) (lf 2056431))) (node (node (lf 990895282853224602) (lf 11677319192) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1663171) (lf 1117009263874408532) (lf 1663171) (lf 1663171)) (node (lf 7986798631) (lf 909801896486141960) (lf 7986798631) (lf 7986798631)) (node (lf 3162407) (lf 9002857882564526833714) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208417415) (lf 3162467) (lf 1044950569250865220) (lf 11208417415)) (node (lf 12416524425) (lf 119858042454056) (lf 12416524425) (lf 12416524425)) (node (lf 53331750363153) (lf 122605479493652) (lf 53331750363153) (lf 53331750363153)) (node (lf 16846315699) (lf 111055641018380) (lf 16846315699) (lf 16846315699))) (node (node (lf 82209907429028706310520840) (lf 981891932693938220) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 63225878437907) (lf 11677581358) (lf 63225878437907) (lf 63225878437907)) (node (lf 16711950549) (lf 1098983324787834936) (lf 16711950549) (lf 16711950549)) (node (lf 8389615675) (lf 7674755343157132083220) (lf 8389615675) (lf 8389615675))) (node (node (lf 31338296188937) (lf 8264961079325340647440) (lf 31338296188937) (lf 31338296188937)) (node (lf 33539064487979) (lf 639048) (lf 33539064487979) (lf 33539064487979)) (node (lf 778319) (lf 666607514862911496) (lf 778319) (lf 778319)) (node (lf 8657969249) (lf 936849882931986480) (lf 8657969249) (lf 8657969249))) (node (node (lf 1269903) (lf 16912449560) (lf 1269903) (lf 1269903)) (node (lf 57729796874311) (lf 1004400582565707784) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642313) (lf 9002947931467330224136) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211569) (lf 8560136028093227171896) (lf 3211569) (lf 3211569)))) (node (node (node (lf 92918464454791) (lf 3457393) (lf 9003056051943247773766) (lf 92918464454791)) (node (lf 1053937981860438154) (lf 9298275998224501112872) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 133605092925651) (lf 1099000915765919782) (lf 133605092925651) (lf 133605092925651)) (node (lf 136905641205973) (lf 990906273405468684) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3422773267) (lf 1597552) (lf 3422773267) (lf 3422773267)) (node (lf 64325524299827) (lf 589876) (lf 64325524299827) (lf 64325524299827)) (node (lf 138003542139083) (lf 122609505796164) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672658419804) (lf 891803990382477350) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10537361555) (lf 1008885487811280912) (lf 10537361555) (lf 10537361555)) (node (lf 9224227824150619963546) (lf 119860995244116) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 843877) (lf 8560054936911655288840) (lf 843877) (lf 843877)) (node (lf 3260681) (lf 120952453627952) (lf 3260681) (lf 3260681))) (node (node (lf 15100813469) (lf 9150341751067296202780) (lf 15100813469) (lf 15100813469)) (node (lf 6107521035) (lf 122605478772748) (lf 6107521035) (lf 6107521035)) (node (lf 136355080077480) (lf 1044916484389896204) (lf 136355080077480) (lf 136355080077480)) (node (lf 3440955) (lf 909828287046959160) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1138823) (lf 3408207) (lf 8560181066288524214332) (lf 1138823)) (node (lf 96218610196615) (lf 117658213859356) (lf 96218610196615) (lf 96218610196615)) (node (lf 7315529741) (lf 122609505796108) (lf 7315529741) (lf 7315529741)) (node (lf 7449731119) (lf 114354578391052) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140957195) (lf 3441021) (lf 1140957195) (lf 1140957195)) (node (lf 91277957943850287122169870) (lf 138550008840236) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327135043605) (lf 122608834625584) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781943) (lf 1098959680723877908) (lf 16577781943) (lf 16577781943))) (node (node (lf 83418980732527781374738436) (lf 756683905725431824) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 135802102669491) (lf 1008922871206674484) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332555767837) (lf 1004423676739420234) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056887) (lf 846770192460939306) (lf 1056887) (lf 1056887))) (node (node (lf 85837127663780156267462668) (lf 963862685005709336) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 138551150084252) (lf 7516831816) (lf 138551150084252) (lf 138551150084252)) (node (lf 7047258181) (lf 7674674271766769500168) (lf 7047258181) (lf 7047258181)) (node (lf 3522841) (lf 127550597431344) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1220741) (lf 3539287) (lf 1098987168514752580) (lf 1220741)) (node (lf 57728185999399) (lf 11274715176) (lf 57728185999399) (lf 57728185999399)) (node (lf 62127843434569) (lf 122605479002132) (lf 62127843434569) (lf 62127843434569)) (node (lf 1990771) (lf 990893079265738764) (lf 1990771) (lf 1990771))) (node (node (lf 11745239183) (lf 286744) (lf 11745239183) (lf 11745239183)) (node (lf 62125695688721) (lf 1008900882047959084) (lf 62125695688721) (lf 62125695688721)) (node (lf 12617996332616565440534) (lf 1099000916571226162) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 17249018101) (lf 891794094777991188) (lf 17249018101) (lf 17249018101))) (node (node (lf 5838921751) (lf 95667175669776) (lf 5838921751) (lf 5838921751)) (node (lf 31339638497305) (lf 138550679928886) (lf 31339638497305) (lf 31339638497305)) (node (lf 139103322218653) (lf 666607512983797768) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023647) (lf 891806191956049962) (lf 2023647) (lf 2023647))) (node (node (lf 270359) (lf 12214255640) (lf 270359) (lf 270359)) (node (lf 1630279) (lf 14965792816) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 1044909887320522760) (lf 15638257863) (lf 15638257863)) (node (lf 3309863) (lf 1044932977064706098) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122313) (lf 3342691) (lf 120953527566404) (lf 1122313)) (node (lf 1400875) (lf 138549740404776) (lf 1400875) (lf 1400875)) (node (lf 15034097808) (lf 1004400584578973734) (lf 15034097808) (lf 15034097808)) (node (lf 68727597867093) (lf 127550328700940) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 114908697059465) (lf 13087719478) (lf 114908697059465) (lf 114908697059465)) (node (lf 102816619585683) (lf 123156980039726) (lf 102816619585683) (lf 102816619585683)) (node (lf 16644751572) (lf 1004413780195098684) (lf 16644751572) (lf 16644751572)) (node (lf 16980599003) (lf 9002947938064399990804) (lf 16980599003) (lf 16980599003))) (node (node (lf 10330428896601853558792) (lf 9664266256) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 94905178124557991190806554) (lf 15033172040) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1843297) (lf 7305577260705321746440) (lf 1843297) (lf 1843297)) (node (lf 141304157634784) (lf 101162317971504) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 1826967) (lf 123151745400856) (lf 1826967) (lf 1826967)) (node (lf 44535120437257) (lf 105012487815176) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751488355205487820872) (lf 9003001974662858768392) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3277107) (lf 909828284765208632) (lf 3277107) (lf 3277107)))) (node (node (node (lf 92368171745412) (lf 3178869) (lf 8560280153176907939914) (lf 92368171745412)) (node (lf 33538393350187) (lf 954857684640104492) (lf 33538393350187) (lf 33538393350187)) (node (lf 133605092909203) (lf 1004406082405629994) (lf 133605092909203) (lf 133605092909203)) (node (lf 1135043461982863572) (lf 1098993765584617484) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 12013707411) (lf 702640708586242064) (lf 12013707411) (lf 12013707411)) (node (lf 64325255864341) (lf 14630469684) (lf 64325255864341) (lf 64325255864341)) (node (lf 8191345281055680184474) (lf 127556167467076) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852565098911132447113276) (lf 8560118003799113007142) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12550627475) (lf 774704900767711256) (lf 12550627475) (lf 12550627475)) (node (lf 33539064504349) (lf 138552693194836) (lf 33539064504349) (lf 33539064504349)) (node (lf 876611) (lf 74771354484744) (lf 876611) (lf 876611)) (node (lf 3244301) (lf 936857579513495600) (lf 3244301) (lf 3244301))) (node (node (lf 352291) (lf 7895981168451274506268) (lf 352291) (lf 352291)) (node (lf 128656485138570) (lf 122606955347980) (lf 128656485138570) (lf 128656485138570)) (node (lf 16040943819) (lf 828753594659684364) (lf 16040943819) (lf 16040943819)) (node (lf 3178821) (lf 8117513249515194957880) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597579) (lf 3539279) (lf 8560226102284798001212) (lf 1597579)) (node (lf 100617059360903) (lf 136349911810076) (lf 100617059360903) (lf 100617059360903)) (node (lf 7315628045) (lf 122610311200780) (lf 7315628045) (lf 7315628045)) (node (lf 70926084186217) (lf 134148203610124) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1946296333) (lf 3359103) (lf 1946296333) (lf 1946296333)) (node (lf 131403384971431) (lf 1116987273641525292) (lf 131403384971431) (lf 131403384971431)) (node (lf 14832804051) (lf 12818677808) (lf 14832804051) (lf 14832804051)) (node (lf 66528306077753) (lf 6936804515414115024916) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 117108525670533) (lf 6420241635954756255760) (lf 117108525670533) (lf 117108525670533)) (node (lf 135801968320663) (lf 1008926169741606964) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389369941) (lf 114356457824336) (lf 8389369941) (lf 8389369941)) (node (lf 974959) (lf 828755794488393770) (lf 974959) (lf 974959))) (node (node (lf 121508719730843) (lf 94562832187416) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564859) (lf 1117009263874179144) (lf 1564859) (lf 1564859)) (node (lf 16443580645) (lf 846751501300236296) (lf 16443580645) (lf 16443580645)) (node (lf 3440925) (lf 7674674294856513683506) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4764803079) (lf 3318163) (lf 111057922768964) (lf 4764803079)) (node (lf 57727649128457) (lf 1008898681950601256) (lf 57727649128457) (lf 57727649128457)) (node (lf 62127843434513) (lf 1004406080929234964) (lf 62127843434513) (lf 62127843434513)) (node (lf 7718199347) (lf 103358656905228) (lf 7718199347) (lf 7718199347))) (node (node (lf 1187857) (lf 13087506460) (lf 1187857) (lf 1187857)) (node (lf 62125695639569) (lf 95662746533934) (lf 62125695639569) (lf 62125695639569)) (node (lf 16577650899) (lf 891817741928415288) (lf 16577650899) (lf 16577650899)) (node (lf 16712114361) (lf 990873288056537108) (lf 16712114361) (lf 16712114361))) (node (node (lf 14429642887) (lf 9664102416) (lf 14429642887) (lf 14429642887)) (node (lf 136901614297257) (lf 1116992771199991862) (lf 136901614297257) (lf 136901614297257)) (node (lf 9298167940976811344028) (lf 846751500762972168) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1827007) (lf 97861098684464) (lf 1827007) (lf 1827007))) (node (node (lf 188431) (lf 589848) (lf 188431) (lf 188431)) (node (lf 98531217821732469624815622) (lf 860268901815189512) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 8117459179931387346952) (lf 16577781959) (lf 16577781959)) (node (lf 3195179) (lf 8560226096787239862322) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13745036271621) (lf 3309929) (lf 134148204101700) (lf 13745036271621)) (node (lf 96218878664843) (lf 1134999473396187176) (lf 96218878664843) (lf 96218878664843)) (node (lf 15034097808) (lf 122606687125542) (lf 15034097808) (lf 15034097808)) (node (lf 112434676557187077582389332) (lf 1044943972181000204) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 114359947894926) (lf 1597512) (lf 114359947894926) (lf 114359947894926)) (node (lf 133053390700723) (lf 981880383795314734) (lf 133053390700723) (lf 133053390700723)) (node (lf 51133398278219) (lf 122608163848252) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250203) (lf 8560280123490093989908) (lf 16846250203) (lf 16846250203))) (node (node (lf 1946378259) (lf 119856431841296) (lf 1946378259) (lf 1946378259)) (node (lf 103916399583387) (lf 14227767374) (lf 103916399583387) (lf 103916399583387)) (node (lf 106390194929471084095471648) (lf 8559955857719852957704) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3219847) (lf 990895278289027120) (lf 3219847) (lf 3219847))) (node (node (lf 1318945) (lf 123152819290136) (lf 1318945) (lf 1318945)) (node (lf 12101424440460528091144) (lf 1004413776705437704) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 108807751488355205353373736) (lf 81367081844748) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3424565) (lf 1044936275599589432) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1006739467) (lf 3375481) (lf 945870278205522000) (lf 1006739467)) (node (lf 59927477723179) (lf 100067101294636) (lf 59927477723179) (lf 59927477723179)) (node (lf 8929206032956583854226) (lf 1044940128319766570) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2023543) (lf 134148204101644) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 9663873040) (lf 12013756563) (lf 12013756563)) (node (lf 11363716797751741530132) (lf 16912449588) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1810525) (lf 14966161476) (lf 1810525) (lf 1810525)) (node (lf 139105067049149) (lf 891803990382641190) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14698373275) (lf 10469212184) (lf 14698373275) (lf 14698373275)) (node (lf 33538661785629) (lf 138552827412566) (lf 33538661785629) (lf 33538661785629)) (node (lf 1990885) (lf 74774038839304) (lf 1990885) (lf 1990885)) (node (lf 3440913) (lf 1098987168514752560) (lf 3440913) (lf 3440913))) (node (node (lf 15369314437) (lf 10469408796) (lf 15369314437) (lf 15369314437)) (node (lf 5436432397) (lf 122607492284428) (lf 5436432397) (lf 5436432397)) (node (lf 15772246187) (lf 91266713174028) (lf 15772246187) (lf 15772246187)) (node (lf 3342661) (lf 9003056044246666379320) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 872488965) (lf 3424597) (lf 8560280145480326545468) (lf 872488965)) (node (lf 1035923583082487942) (lf 1116978477548503068) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 100949364644900102929465358) (lf 7248535564) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722499121) (lf 1044932977064558604) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 80999653353768227677749252) (lf 3506559) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1071961176664260774) (lf 94565516820524) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510330785941) (lf 1004406082942500914) (lf 121510330785941) (lf 121510330785941)) (node (lf 13872496543863466164280) (lf 8560117993903508357140) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 954848892909928580) (lf 774698305577123856) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651826838) (lf 1135030259721961524) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709890978005) (lf 120959097733212) (lf 123709890978005) (lf 123709890978005)) (node (lf 2105583) (lf 846770192997908522) (lf 2105583) (lf 2105583))) (node (node (lf 121508719730837) (lf 981879282806915096) (lf 121508719730837) (lf 121508719730837)) (node (lf 581699) (lf 138546787516488) (lf 581699) (lf 581699)) (node (lf 7449944167) (lf 8560136001704948105224) (lf 7449944167) (lf 7449944167)) (node (lf 3359007) (lf 9002839868166017318962) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208302727) (lf 3473761) (lf 1044949469739221060) (lf 11208302727)) (node (lf 11342766217) (lf 11274879016) (lf 11342766217) (lf 11342766217)) (node (lf 7584096337) (lf 1004411578487455764) (lf 7584096337) (lf 7584096337)) (node (lf 16443662515) (lf 990895278289027084) (lf 16443662515) (lf 16443662515))) (node (node (lf 44531361882121) (lf 13087637548) (lf 44531361882121) (lf 44531361882121)) (node (lf 11216124826914795094032) (lf 100067235512366) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9076798001593970114710) (lf 1004418177973239864) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445854497302812360888) (lf 7674737328758622568468) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 31337759301653) (lf 981863889644191760) (lf 31337759301653) (lf 31337759301653)) (node (lf 136351858475176) (lf 12483166266) (lf 136351858475176) (lf 136351858475176)) (node (lf 1826911) (lf 936823494652559368) (lf 1826911) (lf 1826911)) (node (lf 8658067569) (lf 97863783039024) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319055) (lf 14630469656) (lf 1319055) (lf 1319055)) (node (lf 1035945575395639430) (lf 1004396184519131144) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1908841) (lf 7674755336560062316552) (lf 1908841) (lf 1908841)) (node (lf 3391789) (lf 1098976173398786098) (lf 3391789) (lf 3391789)))) (node (node (node (lf 40134926082057) (lf 3285391) (lf 9002947965552190685254) (lf 40134926082057)) (node (lf 102816082649227) (lf 954855487496159272) (lf 102816082649227) (lf 102816082649227)) (node (lf 50033618214931) (lf 1004423674323501094) (lf 50033618214931) (lf 50033618214931)) (node (lf 136905641320661) (lf 1044946171204288524) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1543675923) (lf 14631329882) (lf 1543675923) (lf 1543675923)) (node (lf 33538930286643) (lf 100063074762804) (lf 33538930286643) (lf 33538930286643)) (node (lf 104576584825608357357961242) (lf 111063492804676) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329366109) (lf 9003056024455457079316) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3959644179) (lf 138548129792016) (lf 3959644179) (lf 3959644179)) (node (lf 138001260109979) (lf 917582) (lf 138001260109979) (lf 138001260109979)) (node (lf 141302345474257) (lf 747672312182259720) (lf 141302345474257) (lf 141302345474257)) (node (lf 3350935) (lf 108856349327408) (lf 3350935) (lf 3350935))) (node (node (lf 2214797329) (lf 92369446043676) (lf 2214797329) (lf 2214797329)) (node (lf 6107553867) (lf 105012488142856) (lf 6107553867) (lf 6107553867)) (node (lf 1117020816129425576) (lf 909808493555515404) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3506487) (lf 8560181064089500958776) (lf 3506487) (lf 3506487)))) (node (node (node (lf 5033385995) (lf 3473785) (lf 1098992666073202768) (lf 5033385995)) (node (lf 59926672416781) (lf 11543314476) (lf 59926672416781) (lf 59926672416781)) (node (lf 64327672045651) (lf 105015306240048) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986896951) (lf 846758097833033748) (lf 7986896951) (lf 7986896951))) (node (node (lf 1220629) (lf 1008885487810838544) (lf 1220629) (lf 1220629)) (node (lf 65424767508531) (lf 123151745351732) (lf 65424767508531) (lf 65424767508531)) (node (lf 6241869909) (lf 1004417079401119814) (lf 6241869909) (lf 6241869909)) (node (lf 139104664395965) (lf 8560181054193896308774) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 33537050976269) (lf 981870486713761816) (lf 33537050976269) (lf 33537050976269)) (node (lf 103916399599773) (lf 138553095848026) (lf 103916399599773) (lf 103916399599773)) (node (lf 1892547) (lf 801715505026449416) (lf 1892547) (lf 1892547)) (node (lf 3277077) (lf 1044949469739221040) (lf 3277077) (lf 3277077))) (node (node (lf 15302197380) (lf 1008892084880834588) (lf 15302197380) (lf 15302197380)) (node (lf 7315628107) (lf 12818350092) (lf 7315628107) (lf 7315628107)) (node (lf 68727060930605) (lf 936842186350477324) (lf 68727060930605) (lf 68727060930605)) (node (lf 3424585) (lf 936852081955340348) (lf 3424585) (lf 3424585)))))))
set_option maxRecDepth 524288 in
private def p32820 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15f433647b390fa1eca416c84310591f7643e87dca34f05ac0d051a584360874003857303fd468e32c83ad10e71fd443951a1894a01ca8cfc78110e516e62dc85b10d7d467602585bb077d466e05980b1003546668889180875b0e741d64f579d123d5c0bf8e10a32f0ac4159895aa32b26dc591832b147d11d61d48474a32700b48b891918ae607f28c7c5b1223a001c1105045890e4112823c48f090e411a8c6c175015607528c5c7450a1e46048c4c1dd108a062c3cec7ed0f39461e0b186c908b6137a8c2c6d106c515662a08558a30720f443dc87d10f546062a081dd0a1e15528becb6b16e6116c5bd4d41a2fa35040c181851a5d35066aa817f1a8145fe2d885dea2fb352c69b81811b39398e1fd84151cc5420676d9051090a42028bdc71d0e4a1c028bcc39d005204446e783ac88eb192423a501d989234742428cfa9f0f3ab480e84852011213e7b68e8f090a3e1a23ac0fb08e90d961cb83648f7b17ac03c857104a2213c3f587bca2ef45b48b851758a9a152426651738e3e1c1a8b8c03f044145be2a5854d08e145b62dc85b50e7145ae12a8362859707c41655169855e2b4a8b3c3a901e211d28b2c6d106c9458e1d48474a2c3168c01b85d300c6457e42b8769906e1da23fcc3a50b5e0ef23e0c5b1043918d63fc87c08b4f028414843038b4e18d4181857104161d7c4274367872e0d9a8aec3970da20d9a8adc16b034d45662fb808b04d1455e2978456a2ab1cf432886ea9c03079406b42a387360a8a6fec59b040137e66fc826f1bfa09cc721426fa11609bc7004df99bf2381c13b8e14a13f09ec84f51538b1e174a8a8c0bd1221453e14f91498c2618442c3425383de01e41294e5d9cba452472683fb1ce5452672e914907f239428a6c3d10b1e0eb28a5c23d063a088a8a4c3ff1cbb398472e84111c8d451e850914715b60cb457a5147a14226a28a2c02f023137d611b82291be9357e6af8d77045637428a1c73f0dd5450677282311ed144fe20083fd209d44f61cb863b0c7e0d8a89dc1ef0102094a3fac8370fe944e62cd866c8f0320dc3c051378d6e0d0a89ac6ff2153128c3374dcf8fee1e0e3f587829b9310442098d448f731ee424684811b951ee66e484871b9d1de62dd90a88cff04340c5412d8896078c3a385410c160e540508345107220fc44c88690f3e1f0444b877910ce44cc14880c9019618a4315824f0b4a00d403c801f0bd6162c12987bb0f7220dc43a875d10961eac0028571041604b433f81b90e3205543608366a267182c1ca82af01420a3a898c73f0d8a17f428286ed0c52218e445888d10c544be05780d6a25b15043a3844b0aad44ae06d877ca25344343a48738a2170e942a683be8f9707a488540db910a1f2a06ac0db037e0352893c02f03fd4496156892ea24703ec23c430787260c1a890c7630fe1447e011801f1c9144762cc81fca2370e9402283bea2330c2c854511782da05a41f6511591321f02889c5410aae0624888c83b221f22343ca510d8d9a1b2c2c3510b815e0362884c5ef0c293de67c083fb1ef143fe884904121fe40c2884d10907fa0fec7355109a0da105472d51078be60fac36985869b7f36a46e283fb1b7d44160da80c8a2071b3c2948706a203057427050ff88060fec72450fd8c160ab431550fb8a520e1438450f99b52371420a8d3ea1ef43dc82084131cd543de20884171c9140f67339079082a40f2420c843108143d63648163069543ce3328704a1e3192407d82d8835718e42c386850ce106a60d481bb035543be174848f01c6044a876c5a900720eda875c0870afe15ec135816f00351d8e4438762a1d30534873c82511321e12872c5790ae60ef2871c35703a9438634881390639437e2bb835105b5437632386db05b5436e24380e5022543660ee81b90aaa1e7c44c88388eff217c3bf50d7825619ec0a890d58d42434e3c68843110143462538072a19f06fc0de82a30e5a0c7a866c393025219f418486a10fb6226443b41218d9e13c208dc59903f501ce090800b023501c6039800700e1432e2ee90c98d561ae439c50c3874e430a863c047044143164298118a18717dc04583ee90df3f2411e8ef490a703b407581d4901308f40fc47b18f96221443747a790121e9a385c39b05411c26384871b0e151d7e3af87b08ff720dc3fd47f9913221823a9c7530ff1202644288508f9f1e6443488088f6b22143da47578eae214a3adc75b0f9d430639f862a8f53221c3d450bf8b32414a14ec39b053942f63d488870f6d42ee44287a6a17321d43dc50b78b4a174a85ac0f10936047a859c83f216321a43bc50af83ca068a09bc133026e006a856c1350262006a855c6cf02da13c2854c04b0441429e3f188991111429607782d8a147019c034801a8ceb1c8c38f8257054119be33a85770cdd42868508333065226ba850cb2d064e271284fc27f04e23c8a84ec6230c3e3fd284dc0ef213318fc16c5097837a07140d3509582d205b41f84fe7a12a3f9c20a8fcea12b100c1fe8fd8a12710547fe5091837e071c0d34e3f9c7e390c20990209c7f10542088e3ea11f15f41688222973703bc00d858505b52e365c6861f0c323d625c6cf5b0c46408a4b3cb8d12ce2e6c220896292cf10e421e842512cd2e3621d843f08522e32846c7230e42010c02381d4a1170a0413e82771bf1) (ReplayFast.packedGroup 6 0x4996193920aa4c71d5c3f85261809e080c2df824ca4bf214c08e525d8056452c00d525ba3661552919c1dd020e48cc8c0525982da148c0d3525781de04727bccf791ec549562ba85810ce1494e2cd81faa4a307e40fd8009249f15d4133524584b64912926c8331075492e05180c8a493166c33851e18e964782923c72723d94916167801aa487059c0b490a2869b056c1a6524182ce05a400d434d86ea0d3291fc12902a148f6101831ea47720cc40751b98b9601748dc523982d6457291bc167022a069291ac559246746b40a952318e3a1c94383522f894e0472915c74b245548b6078849b023948ae3688706a45309048d8522787fa3daa912c3df2447183c20f46438c861ce2147c60f051d48860178200a42b05ac90a521f8bea09aa90ec6d906cd486e36792198a421c1a87ec5150e82155a2d3c2550e361c7c1b381c723d9032e41f8867216220e488a82b70142182c87e85a70462032a90bc12121e24592096c2af0259485612a91ed24271c9c1b3434d8d8e0d32908c801107d483e41484b2a41b016c065520b83c6016c904c559235a0542903c29d0546184413447778f121dda902c15b24070634900d10f1076154a8ffc3df206147f636483df09c147ee856831ea3f302a421051f78db613d28fac15703151c460ee844b056a02548968711107e06d485880c8a3e70ec4340812f0965474e30491d2a3e31b540b782d306d147be05180c4a3db095438551c58bfa1cfc28e815d0d8a0f7c37691c509c147ae4188792912b1bb43cec79d11291e663cc80c8a3d3058c27051e7859e0c628f2c0af1c01478e01f821ea36b46d42ab51e183ce14bc2b251c7a38e052a8efc16d09e54776243903aa3af1b1427051c59006224a388c1dd23ad18b68e286288c4f18b43888626a3b702bc38551d9805a07fa8ebd12d23ab44440c651d38146107a8e8c4071c11473e0c691110aad473630483b10841472e3a887eea39300b48b051c7a21e1e1a8e2d1c10ab1470e1d883d889bf116c26f51c1908221aa8dfd113019546f64068420a37716bc2f151b98196444c3154799a1621e628dbc555236b1bb48d9c871107546368969187a166032a3d0c7f50f4145ae01791618b3207fa8a7cf4f1e861054702514d908e20e28a5c03b007a075289fc1b910954496064862922271dec43651078b2a468a880c6c510d143de05180caa1e700b40fc50ef89063a02788ce131f1e09e478847e98fd21d0428a88410aa94366058829ca19f03ec32482daa19b001c008811e825b0e5c09647bd83de1ef281ed14b043d22862a090d8860707b4181489f8736453a44ec3cb22c1226e0ee911284df09ec1374899865a433244bd0f7207922362a5918c9117150c8c34887880644fa442c0232299169e1ca85a690fb0e6c8b54875856e4492434c5432201210e0e090ce906f0e9c8834835805243ba3f6c74921e50a3e1ca828e84a307bc12845578a82155a1dbc39f076d0c261c98308841707b4105420783da081a104c1ed041108160f6820485230e54148430587260c12149c39505250b360f882cc859307c41644461874611821dac39f076913762a184dc89c3150c270441f8a8e107a3cfc7ed0f3d1f863f687e08f1f1fb43c7477b8fda1dea0dcc8430371208e42188228f37210c3cd480b9086202a40ac8431029200e42188348fd7210c401478d90861e323b5c7eb0ed5001641b80048ee320dc3b8486790d2219a409c869102520064348800903f21f440f47d790fa1f5a414c87d10511ffe43e87fe90e322344454833911a20ca40ec88d1039201e44688068fcb22343f247d5911a1f523dfc88d0f7d211e44c88468ebb22643ae4831913220c2412c8991049203644c880c8fc722643f147db91321f6a42fc85f10e1059643a81648f9321d43e4476f90ea1dba3e3c8870f8d1e8e44287a28ea322143a84819910a206238cc89d0e31213645087189097227c38c484991361c62423c8970e3115c642585708f4b21242b847a3908e15c23d0c84d0ae106e63d181b88f3f1e940dc47918f4206e23aec79f037105963c88164800b1d7400247598eb200123aac75500091d463a880048f2b07742a08557107622343ca815b0316222c36386eb107222643f182e906950d3e1c8834e86970e441a5434d87220d3226fc54309bd12c62a284b0895f151425744b38a8a12ca20ec547083910862a3842088c70e8c23145558a8215522a8c5410aa1154e2a08552a32708fc8c9518f8482463a8c2c397230904862a58120a2e71c9c8b95165872e459288cc5bb223144b60f1912ca27717b489d5117874e445a891c6492245439602090e4a1eb0e4487a50ed873e43b2855c529215520260178808853f0e6c14f44ed8a9613b21f6c3a707d90fae1d383ea86370e6418d431f87320c7a190c399064111c61d4847086d30e5c1b44363872e0d8a1b0c39706c111e61d4847888e70ea423944bf8a9a12fa18cc39906310c761cc831c8ceb02c433a43bf874a0efa1dec3a507790ee61d283b887770e941dd43ef874e0fba1f8c3a707e111de1d4847689eb152c27a44f18a9613c2277c54b09dd13ce2a584f2a12b0e9c84a45658a9215928cec3a5233945be1d4916ea363166c89350e1873243828d7c14d235b20f43c4c87d0f110a8610d82210b6a0a82035c0af00d546ae01483aca353)) (q (ReplayFast.packedGroup 6 0x17b631981f1073a038c24783ad0fde1e8c3a8807507c70e5c1cd826b18da17b41f78cba811f0e641cd91a526a22edc0478bb3082a2f7a047d33726524d449ab81d10382023c6468ca51a0e186c0698c05017a0e5c1cc8943129a0b0c4a4408f843a4cdc112935126ae2edc42c935303a207041f18c7f01a62fd404780bd114d0f8e5db935326a24d5c112821d10b207c4047c02326522f4c61483ad011e0f8a614c5a307321fc43ab8c2887c70e6423d935d006e168c011839d07320e6c988889d10a205143a98be5076a047406e801500221d4411183e30af60fbc604408f8b464ca45e98399011e30a69ae9152811f00dc011839d10a2215c3b487f5268a01841d68145017a023c23d8c2d0ea2037408e4bb7a6ae4d449948cdb179e00dc1e5823917822edc64488570ed22ffc00f934097830e641cd91a490b30e641cd800703e6086a10ed35726a64d449949325043a089411e88591966336c5e7803707962edc42b8769178200740178063028a30e25e0cc71191232cc39187311bfa33e435f869719e6186c1398ab0976f4ca466d9351179e0f2c2d18c89044a4d4c2e8861b19e5216610e823d044a4d449948bd310b22edc0118bc126524d445e98859043a08f45db8c291879320e1968a76987b1c8c1cc87311bfa4642614c02326524d445e9821d047a089499283990736001c01782230b3a2f049af869322a6215c3b88c3d1906025c04c80bd18524ce46464c8397ca4ce46024c3d80c2019401b814518792f0665b8c8317f200dc9a0421d87320e6c10d800704392ede9a88bc926aa166c100935117824c945de802f176e2ecc99b8271178a0b845355355a6a22f2439183990e62464635f9146843b0e641cd919104392f4e1e183d117a521663b5885926524d549ac8225047a4ccc3b5885926b54d7e1cc9146a6b70e649ad935d8d26451a9add359044a0e641cd91530b3a088c0038200a6ab4ca439183990e620e6c2b9859b043a089411e86bf228e4cce6618cb70b464cca692d3551a494d661cc839b0436001c0fe53579a4a33bc9aac41518314c961cb8399073609949928262a6a74d4c67785931a494d4e2c5858f19e54d4611f92faa69f204c415534d81d21d429a5c12b25864d26869814ca68f0abc56444e389c611c29a2c03700c54d0e34b8af4a68302f4030533f8b0219b299ec63d094303c4250916298532f946148c2d017a01e404f533b800e004408e5339806e05140315337872e0e641cd933585ae0b542be8011044532861cb839919f231546505333996e320c1e1932ea66317dc045826aa65f186c2e8532d8bd61e8a995c23d224d4ca61cc839b264f16ec0258222a64b15ec0078222a64701041df5321806e001298fc55b09a54c761968b2a98c704448cf865898ab18fc16b4be998c6315420a8be8a637005408e53198d7a0cf298bc5970ce14c5635b833ca6270f2c2d18037076d4c461e185a322a5459e25a9166a61f12d4986c5af077d4c2e31b80e908c14c26250930781e20472982c72307321cc419c86bea60700b4980c59b03fd4bfe1cb839905ae0b542bb92fd801607fa97dc39907364be601f821aa537182c94d52f787221b1c42352f595ce0dc459c52f38afa0ef423784be8c87191c32152f18d8e1bb2977c55b089d49ae00d919b24d54bb604b81db03194bae330866922914ba638582a304b208442c352e78cf61a62972c7510efa0442971d1830d45488e0549222a5c319ec09584b2a51b078c051928d0ab14b7e0bb86db09e14a063a09280a5bb078402d844724694b6e05580ad00354b66048815903194b5e0ad86c706954b561c0915ca5a71a3c190506b89f20f7c213906aa11b1c7c84682a2a5a3078c2238558a59f04ac33d84b08fcf1f743f352cd8a3a2252965cf73078a3da244ac3751129211641e883f10f6219c35087170c491f862ac83090fc221128eac1dd02ba13f48ea8554a5830cb49604309865a04a433e830894cf171c53352c9827212fa963c6c523694b160f08150a58719ec34e52c182524aea07cce5d110e40cc20a907081eb03e407a81d4a57f119426852bd8012003c03752bb8e8a48260f09208a5730e5c0b581d4a56f05ac1b3523f80b648fa95ac8730cad49de0979276a56706644295239870648e2958c6c923d14abe21f842717414ab60b59164a55718fc33845e782ba140c33f45e58bca15cc2f352a9a1660322953c25506cd02ee0ad839103b602ec0c380b9017a05263c88789029102ee3cb87930f121d7405d8148a52f4a5c0b882d4a54b00d410552a380b6054294bd0f1252e0b5a950c5f504d14a7e08281d903154a7636286eca5370abc31452998f1a1f7a3f2c7e50f0d437616d90dd0c9213c294bc64709e14a56015806ca5270a7412f90aca523452c036528f859e466a946c41f2517204c41f528982ce04540d15287858643d2942c50d03c24a0293fc12f24fd4a0e07782d4a50315548d9d1b30dd549fe2a283910d020b0c183884d8fc2213293ec479095546d63a091b4a4f7466c151527987520e9c27752778d020c1a932c44724c949d60088118a41f483c40852738f3e205a938c71d0e3e49a244ac15b0d8e22540c6526f8f121e423cac5150f2949b630d8fb6a4d7095c3855267841a0a7c14e872d24cd49a610682a324cf073418f51f5800a1eea081c10323e9) (ReplayFast.packedGroup 6 0x4eda8bec54d197246746284c758a9a4daa3b0d0bb0ec12fbe35b85490a9a129c2644bab86160b5a56cc5490a962b5e252853490bb1c0c29c46058c0a094c42e8be69583067c039485d9842306c5f9861b093e30442a6854b094a45f242dc1ef0b164cb2302c25318361ca4390854d039631d456086dd0e021c1c8d88d27050a089413692d5070a2fbc6108bf3278e17ac2c5861b17ee181442d885d21761d5c9c48bfb15ae2fac8ce823f180e2ed42d183cb265d2b5e2d2828b05fa081a560cc7504a62eac5608c1b0e66074c2a4854b182e308436f86e5184a2ff42cd8d27050a4cac3858bef17e62fac145861b15ae13ec56c4ac198361ccc0e981cf0e5e4e3418f8c1718422fec5f586df0dca30945fe8d2721360a145fb870b17de2fcc17e828b0c362b029c6d38d1a4e166c25386730afa18fc01787370e66074c0e781c303961cbc039811d002240f43858285034d4e366128c170dbe30825d5c25318362fcc9c68bab1a46186c5c4538d8a962dfa5d5cbf31756186c6104bab8a9213e45d54c7584a62f9a620c49926e9094e1298c41082a30ea24ec49d26e9310612993d927b514de63a919d1895094e60d82530b1e33da129cc1b1882311c9d18d1b272e31ec9c686370a960fac2f4857519ee009c12987ef075a104c2418d231a5a14dc9cd425383de094c1369220a7bf0a2c89553dd802a047a32cc6310cb118de2a685a50b464f4a129c3a30f6a1e8c12986370c620d1465693c71a594e369c68d09078633da9edc415082e33b2670c0ef023131066708c4127b312949dc53d782f614d29eac5a5006a08c410453d39a1246746324537833e15242a584a90a6d4dce1e883c3079a33fc9d38bd8893f127c9b94c419882100c6234d0f8a9a16942d18c27233a30fa670cd0f0826338267ec54d0b4a168c62d919d19f94f4611b8c94a4e749cc20f4ce1880233829e7c54d0b4a168c9e6cc57233a33729e5c03f00dd4f262a68c67233a342a687cd0f07fa33b2681c54d0b4a168c62f919d1a0547068e08628a78f18fc9e2c0ef05b54f0e12391d8a78300b410053bf8dfe14ca678c6dd0a650ed601c85a90769306e60d8cf0a77b152422653bb88f64ee62a4854d09954ede35f84d0a76b460c35044a181de00bc25053b390521e429d8c12b03c21d049d7d1af0aa94eb619a90d6a757001c1dd510b8082442a9d4c6b722e94e9e2a69368a733128c9cc53a58afa0b629d1c54d0a960fb41f580150b0211e29d0c00f20794e7e077939d86d20e2a9cdc2871a4d4e662a4854b0a654e5e2a5935981164d6229bc6ff0a6d4e5631f82daa7271b7429c40a7887e2742052c0a5014e1d429c8c87b0d414e3e2a6854b26e14e362a6854b07720eec2bd800f07e14e2e1a88386a71301cc39481cf0e421cbc8a2870101de166c332932b270f0c8419e53858a921534268519fa33e196a147c0a9051d4e0e18f82d69a4f00bc6fe4c1b983610546935381870a1c1a9bfd1c10c554df61458208a6f715342a580dd01ca038c6088bf70c9211e29bcc69309994dce2a6854b26e54dde0779144a6eb18f48b7537381e211ca9b8c3a9224532962e88ca500c14dbe2a4854d26db1a4c268536b980e46745f5536980820eea9b3c7410de14d9636d817706cd4d8e288869d230615529b0d1830d394d7e2b180d108a90f8e07a83e2a65f08dc997535d80720822276c6cf09d94d6e2be8220a6b317dc1f853558ab611329a9c4d30d0e132a9a8c5a5006a08229a0c30b04414cce2d292a4a6531ea43aa532586160b6297fc08901160d9a905c691259146462ba8573077a454e00783eea257082415e87c90f55448617e8bf89a0f10e49054cf990ee1a82663c6b7226932f617e8cc299770fec60e4cb3a3ea44ea652c2af041130e635b867098471adc337411181c600a4088912b059530661458abe8ebf1d7c3fb4bed8ea21df25f2cc3d18460e5c1cc82d505ae16041cd801504d630cc0478c1917ca2fb45f8828b05de0e6c55a4c1998662f941cb839905aa0b5c2c0839b002a09ac31792ff183a30e45ff848f073a023c0f68bf917da091c12485eb1766306444285a50f4132860a283d122f130e661c85950b2233ca61cc397073230e42c98c551a55323631782d698ff156c06b434187321af41a04c3d872e0e6462a4c3985823282619c39707324a0a15dc28b057530b634b865898530f4c2d180370ba2018421b83b497d3168c5f44c0580c2457c2e84be9878e188c2e84bd390a217425e0c2a715a12ede15789a6843b18f48b1408f97d20e641cd821d011d229e591832d16a5216635985dc8f8344841d645ed878a2b9a250c4a502390b1e01183ad2242018210ec2410f81023e5f4932907320e6c9a8935326ae0874136808f1782089411e8cb3179232dc99b839d17a6168c01b8c9d03e221643a983b7095a0b1c2f4857b0b021e8c11186330c6e00446638cbd07c712648b142c7a65232dc5e480370ea60edc25681f11966008c1ce8399073617b466382c700ea003c3a8822301d215f465e84a101c630ca163c7b503e20e5c1cd826b07c60fbc63687a31976020489d82c70ea117b69948cb7179200dc3a983b703e232cc011839d0c6617b461987a307c612b40f88bc9265232dc01b8cb300460e741cc839b00ea003c00a82230afa1d440748cbd0936458a42cc8512665))) (q (q (ReplayFast.packedGroup 6 0x1d5c1db456982fe044a129c033078600c42c785bf04a600949dd83ad0fe21d5c9b785d2876f00c42e985d10e861a4c07f864d0a92070c0e58037268a30a41db8143258645d444084a31082068c2ac89e3020a28da29bc0330786163c620864d08ba00c42df8c1104a600949dd83ad0fde1fdc3f887530ed61d5c29b85690ba617443a1807d17b600dc9a283b7259e15b6961856b904a21da2b4cc4100fa4f445ed45378b7e094c01280330786163c9dd83ad0fee1dac22e8569047214da2b4c025267214de03e8bda8a131d148ea44c9847208d426444d988ba321411b807d1795132603e8bc288bb16fc302856b0a6e319c2b4862f08ba1a4c924445d8a12315c2c793bb00660f0c2b691790ad214dc633856b0b7e13641d687f10eae132462e854d0a964c442ce8ba308ba2e922cec1cf0e5e1adc628831f064a2cc22b6c53718ce15ac9dd803318ae0f0c2df84d90b1e0eb43f88757039e1cbc2b691750d261adc9888c51063e0cac56e456d8a6e319c2b593bb0066315c1e185bf09b2163c1d687f10eae45d434986b726220cbc6284569a77600cc62b83c30b7e13642c783ad0fde15a462d83fb18c914de2b593bb0066315c1e185bf09b2163c1d687f310be132462e85490a9a18c429b86dd26f2195a29bc56b0a92152c299853718bd15ae63284c918ba4eec0198c57078616fc26c858f075a1fbc29b8c5f0946319c318856907f6316a2b4c033073e00c49cb8c4b10b6319229bcc65082e2faa264d3bb006616fc62b858f09b20f0c62b854d0a960ea48918c4f0a92132424c8c6705d218cc9b691a28993315c2a6854b0752448c627854909924dd48b7869318ce18bc17491a28a1315342a580e501c631749b88c4e89b7091c03744d98052181226bc25525a9113e2bb81fe8487090c2c58cf6860b166c61c424397a2008465a917504720514349889c82c333045ee80a580424ce2019c0330b1e0292019c1610a9a090c8ce80a5073a4ee423d8033177622143f8875707a200c49978c4c848702941ce93b908f600cc5dd88850fe21d5c1e8803102c24cbc64741618a9a4f4a052c54d279901de2a4844e80674e9c62c80330ae608fc8ec40338e421cbc2df910b18b200cc03b80a522fa181403e93c90d7e040617793428067442c62c803f039e1cbc1608033063a08fc1104033a21628d2018c5bf0b3a16942d180311776442c0198604814b442c12140338b4a168c0188bbb060a167462c823f23b201f42bb93c905de0bc4174917d006601da03ec23f2605019600882d880671ccc0e98c59199a0c2c16c82d700220d4438582228063168c2d285bf0062094c63a40318b46169403293c9279e0f440118305175a16842b385690a9214fc2a5848f05d20eb43f787f70fe620643c1876b10be01dc9c7932d00620394230810f08c605ec0ae80330b86195c36e85090a72340a018c5a50b4601949e4830505d201dc9c7932d279e0f440118567091e0eb43f788190ad2040423181430b4616949e7806527920c14247810100622eb409e853f0b4215a41e880230ace0eb43f7881905d201dc9c7932d08c212cc417879f10521fc43ab859f0ad615b40b084db0ea2212402986950c6e185c2eb40778a9a2f52018c3d10046159c1d687ef0b4616942b5856d00621d4403b8c7480cb02942d185a5279e0f440118bad0b42159c2b4856b0ada153429f8bef1a1e019423d84a309320eb4681932d0fde039440c846108c6135c26c8cfd272e1df40a1813d096620bc3cf80310ea201f429b477d8b4a168c0328499265a128c681856908f602945f78d0f01ca4f3c1e880230ace0eb43f7881908c6136423087f70ed61e0c35b8bad0b42152429f810f09fa00cc2e189d880cb4ea4052403380ca018c0ed803300624ecc25940a58b7e18142d185a522fa1df49e493cf07a2008c2b38569028a029423d84a309320eb4681932d0fde1fdc07288190f06118c283810e814b05142d185a50efa4f2411c93cf07a2008c5d685670ad615b42a4854b26ea45d49968693090a03941d689d5139a274c3f787f70fe202943c1876b0eae043c03185d702ba13f4019874711411df618285bf05de1812182d3cf0b4616948b8830508f6123c24293c926ea4cb2182c77d0b46169418293c9194f1adc9c243058b4616943be859d0a9a0c141e883b9177628d662c8247145b00b49e54305a2e200a42d185a50efa16842cf85670ad216742a691a30d2a170c18283b918b10c1601483ad0fe6217c32d91a306462eb42a6853f233a08f451a88490fba2ec46538305061628b25d8c029075a1fbc06d80e305960c248bc4a35847a152c3628a34975b15345d8919d1759090e62c8243007e4d025eacca7233a313a3bec5a50b4645f42a4854d17aa4e3c3be8bbb22e24cb4072936aa65b153462e919d1a0145c62df86048efb1c842a4854d0e5e16fc9db8bd5265a343c9c785a3274e34049c4917101ca16942d185490a9a134426586650946340c3be8113030231d23bec5690efa206423184f90a0a2c7a9c4c485279d45c62df860500524f3a5eac5a50b462f5462c81cf0e5e0c742ce9389047e45c29c4d32d1a1e168c2d2917d17aa329c07185490a9a2eec9b5c4cb0ace11ec65093ce97ab16742a683b8977715345ea919d17754cb62a4854d265a129c265532d8b7e1c842a4854d0e5e) (ReplayFast.packedGroup 6 0x7dc57a82e305de3e9475580ef278a0b645d6801b02e60d9c12f90d9970e3c8e1548ad29e071dc438f85bf0e5a166c35f8a8b1a972a342e38a7e97a729ac53e8371151d21365458a270b922a323b8c771109a21bc13e827f0aea08f45e98d4b1c7738ec1fd8e3697a709f413f8e3721b20fec71d486f8c362a2a3b8c59b0ee22134393871f0e0608942ba823d048e21bc6a58bd31dd74964803486f848e08f4112832310de2f4e13d9225056a0aa46fb8e511b463512437c2250b12401c4378da1250a43942d28f2305162f4c90a47718ee221325f6cbed02252ace007806c8ee315d42cd823d048e468c7818d4b0ee236c46e083fd1a891dc60fb859b047a468c7758f030e4e1c7c38185751a9615dc5358ab320ae394481b82e705e2007c05e807b1f623aec85280ef05f636948a287af02f61dc404f4ab3806a15dc1e8907505ce0bc455983fd1c4237a485280ef05f6369408e87af08f61fd44424ab3844a15dc2c48e611f6a3b2405e90a5058e0cdc32a865315654a360dd81c701a541d682b907507fa39da781c57714d64364781928d07fa415c17382f11f624f1475d528d9cee0b9c1788e21278a37a286cc5750ae6456430a90d907dd3c0e83a82e705e23ed49e28ec89dd715dc2ba8f0b1dfa3bac6a58f0307fa37da775ca6b05ce0bc477593c51cf1468e12382250646401c4378da10aea468c79192851a964962942d15924b3390c1fe9014a3470a2c6d180bd1c852f4e6d190bb056a2f4a6d1c02307a235f601a93d50ec201826a5c72725fe0fba66ac1e5034128a6203840f1c6d2136426861b145209f45454a29909a186c393871f0b361c0c514827f19aa08ac6f891771bf133563018a649453186c514822b046e335477984151be133568fe859b22e232840fc8a73005a368c6a582e91af9334e1e18e38909b1c9c38f859b0e0649644268cd305664892669ca4f06f228ba426d1fd0b36162480390251d564394014848f075a1fbc3f890bb0eae468c4268ef50b4a485415485d0909b401c8fe8eab005216242cd9025091e0eb43f9885f0fde036c66a8cd30c0e080c8b88ca11f4a18cc17480e3109949665458a270b9629fa91fc12b241143961e883c321ca36825d8c0410779213688382cd0596196c34a867d17621b1c42652358c66038c16651718aee15d4393917722e20d9c18580f705b1468e11b91a2a44b2e241bc8af2a42b4f544f18da1007243968729010a2ef15d42b99176a3fb00bc0fc51cd815e47260f280d2a34743cc6d0517d81c6094a652c0350fde1fdc3f890bb0ed61d5c6525177852e087c0078266a2e31c9c1b18365052e021c1334ca18aee15cc185934100220b72620c58f19410f8e62083e2a2df4524974516783c248d23dec2790f7930b62c68c2ca2a3162c997512d89f64b1a891c4352519442e3a09284a1fb077c91f479586e21e524ecd2fb22ed274e4ec89d28caf077432b45c383c6170a121c58f04854236059908ca15702a49124eff86fe48526dcc16323f936d621791cc98cb09e46324bad826a2eb23a9c6910ea5369611893329a1f0dd496b4d038936459a67ec1e724b133060ee90fc910b0e744424c39805a30e2642c0ff0c0931862a590aa88bb11746304c7587120e3c0b5836898cb01e42f58250823f00bc0cf811e98bf214c08f4c5d8056047262dc5ab0b5a1ce2625c52718950c1e33e830698af16641264c5186fe09549b24c4d8aae4a2c2104c4b88ca30a261cc24b223930a60b684f097df01241dd4beb838a06f40d14133802204cc9794bdd8bde0fc25eac5b307792eee02281d4975b084c18f4ba5823a068a56ec1e5015a075251bc2b514fd275651b8add13b20f2c4ea4add946e274c6d483c71b5d28de51b8adc9747091c0384a3793b228dc4ea4add93a6369251bc9d907a6409a4eac9d5207d27661e789d8946b28d41e183c120f928d683383cd20bd278e2d2820893b30f441e2905a93ab0f4c1e4902a93a7274c6e183c31b69274e1e683c11b7127361e883c51dfd1dfe12591c88efb190c16d4767874a16ec886475389324b2232bc4fd0aa918de31b865715d604144dd4657821a041c4d4463792ee27dc0858a0c8c2f17dc045852907e1170e15780a108964aa489645a18bfe1cfc314459f814610dc304842089d3022427483f08b3b1c7c39387008ad3056c1b7874503ba13f42aa883d107220ec43d87e3221e1a8c87a82e9031514de27c912c89b307740c544c98e8a4b0a129c6330595090e1e191aa82c318fc336410f8b7e18149dd825302c2310422e803319d2039403e8bd1079600842648cb5028a4ce43b3877f021e300c0c08ced0946090a264c07d17a2074c0e1823d1806322c069915084a7058422e807d17a208dc64541618a6e094c0b084c9047200cc1e1858f08ba16fc30293bb0052039426c44c982c2094c29b80330786163c22e85bf0c0a4eec01480e5099213661d687f70f0601f45e68bb505d615a2264c02300660f0c2c793bb0f824ce20b0c4c904a60c8c29b80330786163c22e80310b7e181403e93bb005203941d687f70fe21e0c3b587572672174c5da8693226a05840c0810f0666044a264c253099211721dbc2850e15094e1db86b704a608941a143b789b2094e01983c30b1e11742df825317f6181403e823d277600a45da83ad0fde1fdc3f887530ed6)) (q (ReplayFast.packedGroup 6 0x11548bb51bd83c246f25e0cbc112b547be0949264a37b19f4094874527f5328665093daa2ef45dc4ad8607170e2d445c0874513aa111c96883af16be20e405191bca2ef0c8c19b895b16a22e044e18b2b03c6111c02d90fd1b8a1e2c5af827f216247ba158c5990ae61cb40fc800705624d0c94681bd037e079419c838722ee0c841a8829d12c7292c1528ad085630ac4974896285630ac452a92e988aa0ef44ea4915a5d2465c48a54058c0202741ef8e60a7f7156441e87890fba21ec9fd4d7d804235f29edc7350e660efc88d800f27b54fee183814d05d21a729fcc61b20814fde28b8ed8a7b3501ca024ca18e6a1ccc25e8bd5001e02cc9ec4827904e08d430e93f9056a16642cd85750ae64fdc30a823d0e5a32829fbc5750e4e1c7c49b895d129e171c4a893fb085e257c38093f70a420fac22890fea7ef253c4ae8951085e171c22a860120f5209e30e93f90b32166c19183370ae608d41b5861d056a4fdc413540d83d24d0aa05c44d01a9502641e883b0f12443c0a681b30252062c50254078c46187c76e54059d9a186c765540383ca500622680d8904f24dc4a7894511ee04a44a89401098a131c4aa83b912a60ec434089d5021612cc2ad88270b3a1f544af865505f150064a78951085e256422a874703c215644ea883d07721e24261814d0216254a9fcc2b3056a4fe29ffc10b0ca60be29fec45113a94fee2ff865121114fe648893f7a6864fd606a93f383d211329f8c4cb08ee12fa9f7c73d0ca21a729f6c03f007a0c829f5c74527d307842ac53e782620b6a9f2c32714ed4f8e5138a6b065e26529f0c12924114f6e02493d9a40e438c14e53d3a17a0822876c7af0ff643b29e8c28b0f792a662fe8a98a79f156c38053cd8b3a0e3a92ec85324b94f2602583bca76f28dc48f4ab380122aca9d9c3b1238612cc41287fca7532a0453f83b1150948469088558944b0d5c04392068ee31d149ba461d951618743b88a250b324ea44ca8a6b06664e269c48fd6a75316642cd872d0e3e1afc546538d866a289a9c4c4151c61437e39a873305b20b5c1a980f303a929d62fe8a748c3b08d43b88a2521be091c2cc861d1b5e10546a1461da71208d43b890df047a091c30e86930aea15cc396938c8c3b437c30e861f271229ac5468995048e0c8c19b8a7702524d0c0eb81e503d227ac54493a3820a4e6e8d78558a7230ec42595389932a247402d8a36a1bf07e4016800b000e1cb496b8339251a4d0c0de81e5070e45dc19090df24b242fe51382ad14d12896437877092170fec20f4771846a1dc42cc890b1fea166c84485770aea15cc5128a6b05c60bbc7de8edd01de0b6486f92670c2928967fa81f9005e00b476e8dd105de08cc512490ba71202dc4858247047a166c2ba85730e4e1c7c396934303ca29ac1c78701217e4e366508614a17f16641238dd1047a3c1c01a82250b36422485f85770b1215cc19b91a11dba123c17482c71f7a0f1416c906500220ef29c4c5991216091c6e88e75017a2472872d0e510fd242e2cc859b211215cc8fe81f91dba001c0168e751ba202f4485928d268607941c391771e0e08a451351778ae61c9c8bb934106d1242e485891904520ba478393411f79457e0e680d29cf30f2c1e8902c8ee31dc45454d87a2be01826a5c52b0e011dc63b8859b0b321cb438f86bf1a951dc611a87711a95328692c80af01a60cf40de81e527160c823b8c771048e08f411283230b3615d42b983371942185405b87270e3e0a2405780d303ca07a41c78701234218843118a6b057229dc4ca89eb15121f140948105241242ec9ea8e789943166c2cc871f0c4615d42b9872726f20a246508d87151e1c0448e8a6b132a4e248d089eb020a356405e8de8a71314a429783eb08a643fa9bcca69055e2472782c3df20e1361e3118d87098e130c22a83b920823c146e289d5146e368a6c3ca6b0caa2a0a3b8c5990b3615cc8fe81f9000e00b43b84d5f846e357a650d0571e1639dc6ea822b017a368a3b8ca2714d608dc6ea8d591abe0ba49a08d86846b08d46508770a6eb4ed42ac536f951a4dae5358333132932862cd8ca093db042c4f653438aea15cc06980af0c294ce625184d28edf1dbc3d5532f8d6e134a97fd2ff0ab14cb633e86a0a5ff20f433e9390a5e701043fc52e98562292a96bc91d056e289a650c7270e3e1c0c6505225a3061562650c599194209fc13e8e409e133c241148dd299432a2c2fe8a8e8ee308d43b8859b194216648448ff505da489453552d586ca03cc8515215951a289c19a8994994308d43b8921519414b263a1867d258f189435092a990f62192942c52d08a94966057829ca42b1c9c38f87030b32422490a922584f639d290ac5990aee2a3c53582f105ce194476e8fbd151a0cdc8524ca1846a1dc4650827b0b3239d2650c23519421dc28b8c83f21cb219c3124ca18b32289c6508f07045243cc6e84ca18b3245dc8b88f33194229f41a38fbc8ee3166481142358b3608d43b8886f0e4e1c7c38185bf0e5a1c7c35f861b21ca468e5c38af30666270a872c5bf0e5a1c7c35f827d0c363c0c7e54b218c062c82781cb89170e194457942358b363c0c3b885bf0e5a1c7c35f87270e0608d49128fa506f22e2c2e38b549f4b2bd42e38ae6846b16fc396871f0d7e15e42bb8727204a3f2434b8235149a) (q (ReplayFast.packedGroup 6 0x41c5884a21821628824f6c12b017527a653789ed13d129be082810714dd35f66be939aa8df07842ac883b221e04149cd9167036602f40c35189a312155aa36c747247d51ae03d9328a8d339a434b8e6c94f7076453d52c98b8e4b22a33cd3f1cd20f4472454658c4a4aa43514a7b820a053253cca79098229eaa22c445288943b6876935ca87304a43a192c1258a188c94cc78d11024cb2907c445287140ce5b984c116d50ece907842081cf13fc1ef9032818b116c25840938e1e4e4203fc95b0146151c0ef88e511c62cac94c8393025243f43c2878b0fb620343ae90b1060e107c21080e700fe03141d9935d01264ca2415c3b128b6470c41581b110261082a1fc1050872459a8e1c12b28b6439e87381508fd710bc3a185c70c4a1fac8e1543983c250e29bccbc126f120be09483b10d0212cc415882f10261e3c6da81b102a12e9600a816917494fd6a1f93f4a8c710fc549842f1539518651a9042a8b704aca2d47638366226a3aac0610ec61d52a2fc333145d51763a29456a533256c59592991385516e1d8867b096551664388878a8af07843f054558e8e1562963c743258d514e5918b2d15b62c942e3865307564152a28c3ab0a32041c75b544f83b22822a26c52109e5512e544899503c226545448a7715022a343a384330fc122662e38898a8932f049bc8a8aa17f258c85f8a8aa87f0aa4a1e943f159d511e082818ea88b171ca1c544393864fd615489a682cb05940ea4dc5a7ea3712a20c853027550fe0f08607287650e2a1ec2a92526171c569543b888a10cc5a354398e8e45c42ac54378a2e1bc2937d26f029950d607b81d4a1a7434c0a85389a7123fd2a19c3ab09293f9e7f38e331c4e0fec715542fa85e3f3c7ec83ff1fa950bea178fe71c6550c637286e11fe550be20a8e5ca85b17f455552bfa57e134aa15cd391b62100c6d3542982ee05bc23b5299a1fa4a64184542782720c7a3fec80d0ff950962528ac091331d0c44c4f33802201b23f5c7eb10d53cbe7998f2b07863cbaa11ce751ca20f0c72c541f9502507c5425421928610c4585541f8762167aa0ecdd120a60f14832492192422a4421b891ea8371c9c38f83830e0d4fd682083c520b94f9e0f18559216742cc062535d8b524d729a1c05b12392486224842f12414b8e7e88d8f078a3f72837c55b1cba221c8399035082241ba179c0f705e54b5e1a18fd6a4bb4fd4069511b8762171c8324759a042156c80c418f831e06b40c841af8ca21cfc3cb879b10f6224c8aa86f10e261d620a9c6a311021e340a7c153035e053a888d2e30ab126c60d9818a8fbb1f7418347958a2a330488881908eb3186c34d461d922a4b5c54545798e821e52284d19d22360a72158c3bd01660a7211ad34313620ac430e82350e3e1cb42cd8599005a08fc35f875900ce4f9c2bc9147282e05942844579819e03442ba85730c2a2cdc2bc816526aa1cd4399859d071e0e240d1825f24b94f9e9f385750ae644bc30a53e78e5a1c7c35f8727037a07940f4838f0e0215cc1de935f89a6134424b84be8eb31664396871f0b361afc11f802d1782059428489350eb24d7c03645098af215dc3968843063e1424948d3e706351d6639a873328364a443ac8966a83738b413f8fea926b276c15a893527e5504e15a8952a7e70ad44ae53a182de428a9a1d0f313612b7e4c38a3b064e28ba4d8c2b10c3a26c411a493591ee0cb4199893493632b7c9f9859918ae15d42b987350e3e1cb42cd86bf13624d0c0de81e5070e504ca0b8b3706a24e841335413841a0a5c8a38b3693632f04106829728262bcc4d88b37966e38cc1388f1ca8270ad44a2893712ba0ca471a86510ca6257c4a9884708a538d671a827f1ff14fce56f891527e64d0a59bc27f04e637ea56fc0d5122a315c2cc941293b726c457a8adf065a26b24d8c9db06660ca44d849db966e0c9c4ed5419891e0bf4319811097832f0415a82a9125d505e8d182a91e46269c1998ab4a82b42747f5861b1fd1504e9fe89d52823012c5ea540f866a270aa06ca4d05662e1aa04cff51b260f447ec42b1a5d20ac2a03c9e30f561f2415f535f8e6a1ccc0b2935f22954ff65a882b5129d4fee8678320a7b700f425f53cd9462262408289e0922b24548cb82b512214ba612390f2a5272d44947c2a91589258e4b182a9056628aa8bbcb51056628fa86ac17706d12e7e3018b9e9a97012c10f4ca18cfa435487e47a78b4a4f543d385d0944b10c45af48478e4e1c7c6a548278ca24d842ac475983ce15749e644bd97022d7c5c381e3014610d43a28421251615620b2c1c7144a0a72084cdbd1ba60f0c6d940518ca21cf4051854703be1a7444088770f1a20540dc92f7108e05340a8841f01c201fc3628105021201440b2875886a7012425e83be85e70d4c16d42b18562209c11a861d281a166448a8bc1047a2d4417993fc8a1314240e692928a131cd4399872d03aa4a3c19042f38b3615cc393871f1942079c1c7855d0e010ac611a859b0b32209c30e82b1047a45dc284842315e62e049748323067a4d0c1b587270e3e1cb40eb81bd03ca0c841c78a1505821c0404e82f2a5d30c8c1b583372686075c0f289c3142a041428994090aa5142611a861d0b32209c15880d522ed0bce27b8b87142a0bcc284852516f50bce50a863703220bcc3eb8796a2ef) (ReplayFast.packedGroup 6 0x268e393871f0e05266e1bd899a933b07642aa883d10761e2488789b10299266e28a8651295215524cbcfed0ab63fca490ca83151a08d43388a6b0ca62a3411a8a7f0b8e0eac4629054918f3b7c462c5ab0bb922b63a3864f0a1a22b434f87130c361b9a461c71f0e4e1c0c54748b9869e4de245ac1df290122b639e864f0d390d3e1a78a8a88cf143c0838553080346b40a543e38272119c905434f869e10042638401069e08d41f186110c261c9c38f84c51332483c4cb899b0772267421783b10756409c456855b0cba1c02456c92113450f8e1a788ad03d202bc20086110c2608d439a87270e3e13141dc8a7f13de10ec46288b50a5e1c0432e83e3117246bc461858718c2042c1d8800d0032231c08e84ff1d8122d630984c5077207a405788b50cba31fc2ce48b58c22184c8d788c30b0e0ec400688b51216041c1d58eae918b18442628aa5118a2a6c8a483ab0cba16742ad852107d647fc55449ef869e10042628a7f150a184c1dc8a8f15022a0c1d883ab124317f4816490b8e6a1ccc62f48ad869e10045418a810c264edc4908451075613141dc949f15091c3e750861b1d3d11ae1bd89ea8803184c11a890b069e1c3c2ee846b151a10044cb85c7115a266496389a3098217f41dc94af133923062348c28880311ec30985dd03d21d0c53f85c726d627bc260852d11821d0c2e3843b0c0e29e4551820d24b2430ca169073210a100473a49ef8b8e181c26089ef0e3e14ac9638565074e41ba4f7c43b0b8e1d0c55189ef285a2aac83d851d1193156c842446b869e518c54b8aa1085e2a9c11a86130c2223242ee872707564d0c30d90410ab6133c827851909fe27c4556846b1851518e11a834f0c26177453f85c708762a0c9a1c3ab20a640fc2ad904d082e393a964c55b27b14b1e97588469183211c97588c11326231253cc43b0b8e1d0c53c8aa38cf6264c96385fd154529e653c942d2591267e4cf89a29247043404b8dea8e1f26545468743276e171c540834f26d61c3c541899309824d0c49149939326516a9a1c1df29051c3e535936b0e86171c9a1870e933f47144cf48b99172161a9a8c10b0ca651f2233c64906410d3e5448995046a29fca31846726a2242c1a794b913d644be0f2844d225d52e63a38a6b274704a40f0832727450d3e0f094550e5a22fc8a48839101a1f8c41e8829150229dc1068337296e496418f831b150a093c09182c105a236d49c88a7d036a1c4c1a7541fa4ca13429a8c995046a119c45f9149151a2a043098a7f016e0a24a31890b044a184439681e128ee20f4414887b28b62a149328c8326a1499610694b502722ec419093a92415119e3a38a7f12161cb448e92d110722034a0f8467132a52dc53b812924ca29aaa5bc20d066e509a233ca8114fe24743a392d1107220342cf83af283e2654546823514fe518c02d84d32582119c53b54b5815e083410080d3001206f490382d1064152ce10683370499525627a8a86a8970c9c5354c8399062a32a1cc1292872515c6becd7d26594d463a382b914ee512c3e29439265a42ec9a853a9875219242c3538d852e0932930d45725824984996520f915a161a464c8c90b0d46be46085869187230c2c3505b8cf61d1c9ba86a10362220440a8db49217242c5454cf987560f5a485c2350c2629fc2f089951216289c2e58a81085e33e4a4a84c507724ea47ef905b098e1adc2ad8a8320ce4184244902a99f329fc5138a81085e08d44ca805f0b96242c30985e10c0e2a349c6882b150a1304541834307563f5a485c99514fe181ca318a270b96017c5448a8103c21d1ca2a920f107a20e43ff880d07b6525490481b7121527a60f08107235e46024c9c67b104a33e2233d20b0752119c8a4496f88ce134a387c10b0ca6054a351c9e91326266c086896e8d3f1a8c387869ea9631bfc33753cf8e3e1c9c9e754af87624192a55c741295552b6077811f894a047a9b0c7450ca6142c9b054ab8a221542a54c83d107621ec438869d0e264552a53c3830e0552960418266a9474a2c85554a19b7248ee91d90aa93e7042c08389f28767443c26c412f815204bc1d9549f8762409aa4ec65515e951fe39e947f0d45526e0948a3aa933109c21c8b469047145c1d5810b0caa525c24a88231125525e28b86550de10c0e1818292a88f0274a2343b387621a041d954878a2e0eac0858655290e0532152ca3f054a2b12a4ac32f14d5524e133808301a53f764e68efa953b1d049044a91952210e42128a9c95273fa47ee83c31fa128d651a9055078e40ba548ca93084e2a429b0d3610aa14bfe0ee92fea5031cf428881e125021c4c9b154918ab6413aa47c59b20ad50de39e864f286d1e7604e837d020e1e72a46c3ab0835522e095814aa913042c28b83ab029e521e24a881d0f0d521629491dea90729fc542948180b6470aa3fd4590de151f69a4869ca8f70274082879ca8f30d44132479d8c0614740c7879d0de12c460828b10a8ef1d142ac5475802a004405a5473a35e154a3cac10503be0dec3ca80bd198151c628781df06661d143b180bd24651d8e08283330e8a1d8c9cd525b83be041404b8b10a40304e41904cc1820a0dec6608515107a20ec3c4910f029606cc26c41918a260ddc082809d24020642588c37b0f2929be92d9366944311149644a0194de28845004a6f820a))))) (q (q (q (ReplayFast.packedGroup 6 0x2dd225ed40d0101015625e8bd3154a089447680550872109c5c74055a63a0a2405b805516660cb43f048ed954a2f4c25e82350a9e1844309872d19662d4421688ed283e4522659caa5046a231425e8d7d064624545e986110c261cb465980d524ca013c95d812b16e532ce5e9823511ce452202acb2b03c251dc41e887b0e8a4b04a2b932d00aa501a3f0c7e116652f4e25e8235118a02046598bd306460ccc1968d7d15b52f4e48a8235010212f465981e1287651dc41e887b056602dc46286110c260a243968bd31d5233e42e3833d1fd13aa62a7941e9afb08341268069040133e67548b2297a71d148a488d70b8e33e49968bd3119d32ce0f082b30c0e28fc3009444922b153c22644bd83c208d4462854f0102181c396896708aa4ff46598d7d122a153c5798333237a2cac4ad8b5f041a22d425e8b73075e0f8a6bec0810c0e171ca22827f1cd11f860f09477107a21ec3a281290fc235f4960502ba13e37e2754c1e128ee20f443d8747287127a64f481b31d513fce29388c09d53041c8c548bd865a22f267cc74511b222cc46e843303c251dc33d93b49967020411a914918bf239c15a88aa97a72f4c90583a522912f4e1d4914887af10c40ef805b07ad2ab60948a76954b08d40fd44af8e822a921ebc3b1025647e440887890ffe20a40a583d7090a12ba1d9c50f020e077c02d84470aa6119c41d81b3076528d651a94609557078c21a8558954f041457a4a718e2621c48aa4a6d94da0f7c5384a9b825219f4a3e49ef884e42aa040c08115151f763a0810513dd1e463ee8790933704ac9374921820a4d22485c1cd01ad22f60f0947723061d1493048b98e7a22e2040c081132922ee3a186510bfa439434d48b983ba266a040c9210102131c38f88b91242020453f82350e5a2a0c45d83ab121614bc2ce84c50d6e1acc5428a81117a0ec49b4902d0c3640aa485c08114fe2a0c21d89eb00e6230e08383ab28a2156c75948bb9506020453f8a8f0bfa0eac28b843b11435244820434f83d2242c034925c81030d3c53f8a6901022a240f0843f0e8e156441c880d12422a040548db509862a12040c08114d50a4e2c1861481030d3c5418a8903c2020421f87470ab220e441e881f0f1222e42a08921046a1c7c396810b114222ec191832714d229dc28582930296013c45e85ab14fe230c1c18a7d14d20e543938a81221202a4a42875d02c62a1a461c7270e3e1c0c3269432917b079435f9221251a068437f90ae85270c8c3968a8903c2020421f87470ab220e488a883d0ffe181c0db81230256050418e831f150a080c1498a7f049e48e4867920b075e33e245dc8a1069e2a0c0858a8903c242fc040843f0e8e156441e881f0f122484393871f029a04a453b833714fe142c1d584951d323f54326819f0e0522861a78a8302162a240f08081087e1d1c2ac883b10e220f440f8789117207943938a8f0a1a1954249845911420c8c1938a7718be052c02788bb06d62f4c55592b6917714342fe936691430d3c541810b15122a3c28681e1217e10fc3a38559107a207c32a849308b224843968aa5276204a45428a7724160cdc5d68bd481032a240408a6b13d607843a38921020a228433289a3087e0dac2ac883b221e167427b852515361362450c34f13d604140f087471172181c3968a8f071e14541bd8555133a20f441c883b06460c9c3c49115221e29a453b84d9036a05740ad8a8714fa4d94556824f037a48f41494081869e27ac54481e10e8e22e4303872d1506041c2879181107a20e441d8789222a203488788c306462a9c53583271552020453488bb117a29dc45084d9031e040c0da81b302b2052c027801f01aa034c21181cd063e2a0410191f924460a4c01b8cb291430d3c28787472302041c461832314d60c9c53b8a691072203441e881f0e4e0bb4249845918be2a041ca8747086602a491188a107ba05540ae949498bf0d3c85f872d175a04ac5428bd524152ab60f0872709b206cc0aa814b06ce013c555c5f1292502060de81bb11860c8c3a391811076443c41c880d222a20f43c4850f020e07841a782350e6a1c9c399871f0c0e1cb41938a69117e22ec45e8a77063a0c7c101916d155229f416885870be22a048ae8433015247e4911836b052613640c78103010244ec0d987bb0296007c9904aa982b60dbc33f4aa7951227ac541810712422a3c5358747230220ec438850f06f619541c7807326ce3ab430d86b31d51230e3a39181107a207c2878107069e42fc49088b9046a1cd439387330e3e1cb491989e9133a013c094812b06d629dc542833721c2509c946916d2792482c22c93a9092617c4326836711860dd453e4aa583c2042c28693ae92430d3c4908aa38afa160430a4aa18e4e1c7c29886610e012a6e0ae8a86952f4a640a64a7989363b62463cee10c36231a4f7c515133924861a78921151a27bc2608a8514fe29a454080a928b64d3c6da49ef9512078454689ef12424dac53c853103c22a5c2ce4a7994d62a34547865114f127be11a892113de27ac0ec8a8d0e864dac53581051536211c32684c126962a1254dca6b13d62a341c7866d151e19441bd85fd204927be5468a8913d607649b589ef152f193453cc74314fe10fc2e3911093e3460c34f49ef8e8627ac0ec936b14d6266c547810513460dac4d8c5131339) (ReplayFast.packedGroup 6 0xaa402a860104c90ace02a80810c024fd203fc05501023c8c04082a900aa01fc56a85ff0e86181c159928f287a10ec31284c110ca2b2c3618ac685670204154805515aa17fc132c23515924a3c462943d0756414a073c5f104c901fe02a808105522b542ff93f480ab01fc4e1807f00aa184c0408235116627144dc89c1118a26dc2e3842f05664b1c07342b3937226dc21785c7138e17fc07384c1119226f2073c9b7268626ea03fc2b30ae2106403f88e7258d01fe11a807f0ae21064159861101020afc474940d174e2e748a483ab069e14bc2ce863d18c22e845d483eb01cd0d3e5d08b9d084a2e9c0578a23069e230a15fc2b3046a231403f85710832020405780b70c220a244728b5f11c6239c5b58b512292109431793430b9a17042e28a4b057e1f143d185fb09fe0d3c4618a1480ff0acc5c3808127fa1cb430e823518be45243e791970c260a243038b5f12b6289402d88b500fe2dcc106813907c60c841de82d1001e02cc90344ff96be14bc2ce863d18c22dec1f584fe8ae308d404082b3083215c43ce46c39052516a2b8c0b70c260a243038b8711ca2d7c47188e71712151c8a4873d0c5e23145a887e109822dcc1dc86030cf6516c1d8882920ca341442485cd0b82171436182bf0f9215c23f0cb5116be2dac301851707561094450479d81020acc5c387cf08322d7c4ad879d27fa130445a8b728f9f0ccc579479d85662d7c4ad8b8901022dac215860327fa11441d59040897b04ac33d846986664d4220cc2b300aa2e02159c46908320acc96388e911b2235c46687430b8e1304199899311b90ace11a84bd01021844309872d056623a4a068b6d16a645241d58601099e49948a3833d1fb10ace11a8469097a106446281e9015e184c396879d22920acc297859d099e18f409980d318ba2ec45f584be8567020415980af069e1f3c3f0860101011f863f08a090b8e4d0c2178a0a8fc3041c28c89208f9f2d242e386010c6e3b723cec8d911b610a446287e111ad1066234808100aa08d44708b5d2292134c9758aa113461674509836b09ee14940ec8b7902ba0f7c3008429013a06343e78418897b11a404082b500aa317c4ac92c701020ad49f9823518be452402a895912a211a43088953097a2414297859d0c7a31844ab83eb0c0213fe27f8f04897b020415a8953046a317c8a4874312a21874308872d03b2041c25e859d0a42255c1f59404897b12f4326863f15364d2c4a28955041a480228dc67b02564d2435044bd866624da234c08100aa184c11a871f08d212f40f2851b112a130429688c507721594211879d17162d8c5aa8b770c02446a3cec61309820ee4462852d0e4e17fc3ce88e916c22d4c5ba914907623fcc831850516f91e7629687270f3a2d1c46c85c7229242147f9850516b51e762608613077214b4393879d0b8e419484283b10a0a23745b888c122911e76308872711ae45247f98b4d0a0a1e7244ac469046a020402a851b112a2e2c5b18b6f085223143f08b54912b11a411a808100aa146c2ff889516c22db45a984290a2e25be1d588a0912b08d423484bd0102015428d85ff118a0acc44a8b4716ae171c21d9342912b231421488952292235c3f088da912b2314214873f0c22184c39386070e5a22542e38625099e2194932887b0cde514c8a3932c912b2d2432785170f3a148c614863d210d1e761f58b4d07be41c42ad906c85670acc5208a4312de45da28dc6110e4e23845ae8b85229217fc26984291fe62de41ef83eb089a41b225ec23501020ad402a861327e625444ac895f0bfe12f426088c527fa25541dc911a897b020415a895f097a0de449b44bd81020ad44af85ff27e6254ca1b888f0fae193c49b833302160be2234c08100aa08d428d879d118a12f44748b611716285c8a485ff0e7e07641be809d0a3a471444a8b7d08d22d0225ec0810c2612f45b18b550b8e18042608b7711930ee4a5744bd8102184c2ff84c1077212f45078a092236282a25ec37d0bfe1d0c1c790230b8e12f457348c7919241ea3ceca13170a0df42ff8a13170a2e0c578838f020a194475590d12049146e55280af046a020402a879d118e50345c58a1716da17fc462834f0a35231e11a808100aa0acc552879d015e231c5278a1916de041c4628b55069e4f642ad94508a37041c28d892192424f62463c0810bfe08d41c7863700e619bc75588c706f2193c575479d9706284c5c2879d16d12a9604082b500aa4fcc4ac895f120a1d0c3ce9413120a07644af893706660414328934b098225523cec7430c9e1e72510c5c720dd25be2e3842f268524862ad8ed8922b193c54d44698a3e11a496f48ed83b224823f0c5c7268512f6328947a80ab01544e280551386015411a88c501020acc15a943b130e22cc47b9149097a26bc8a3867d136e171c3a2854f0c0e28849ba85ff03ba134c4e38aa112ed12f64db85c7116645244dc86110c261cb46be92650646416c4de405580aa2e1c02a92af03c208d4462854f0c2602043968747097a23a49f98b5316c245240578559107a20a43f08b2d23e62dd44768323154a2ec44b781bd122a035a552c72d015e09341078bd512de06f4a00496f92de12fa476d2af03c21d1c3f08b2d025202bc2a792092736013ca018aa7142d1f8695788c50c22184c3968d7d296a4994191804f247e)) (q (ReplayFast.packedGroup 6 0x1c9c38f83850e0e1c0c29886708d871f3c15f91a3009e048c20c8423170e4aec5c042bf80aa05243e7806900ce0afc8a3832311661b0c09887ea932719ec32892f710ee4b9a3f5c72d154608fc18d8b5905b60dfc14346c38e5a228215fc7eb083207343e7805502920afc14992431546079403480670e6a1ccc3968993048e08fc2ad81a325662ccc08e831b0d85264e2ad90968fd71f3c0a482932486079439a873303aa033c5c7470f8e4e1c7c2979380857f1f3c2268b8e829305248d1814913860afc551884902921c3c3e78b87009e2bcc5a88a1516be076408291c3029e2dcc3c387d509824ffc5b5470f86d630a4552456984b602320a4c2bf10922a8c3e780550e5a15a46148381165a1f3c0a488950e1e26dc2e3824727111c3e15f81490f9e22540f480690c0e091c5c7909d019e2a9c38786370982264a2b4c1490f9e013c303872d0ad2451c450813916f20ccc4db89bd13721fac4e34b7995ce2bdc5748aed0fd717f43f545698ad2052415f829315461f3c44a81e900aa1c9c303872d17a62f741c58247047e0a145c7909d019e23a41b490df284e264c4d489b7137a271c2e3867b1175264e0278993020a2824505882b141d264e3a18fa515ce2ba44c98aec91d305cc9d0456985262a8c02a87cf00d2019c396836b050e091c11f88e90ad2451a474c7cf00d2019c02a836b050e0afc2f8861521d6091c55188490cda0a4c44a81e90e6a1c9c3998b8f019e2a9c0ea90c316f22a8400a82db11d23e948374b7984b64b520a4c2bf10922a8c3e7806717aa01a402780550e5a271450b8b7917d630a41c08149165b0c8c8a3823f252222820a4c1d916a62b4c5b08b41072a151c21780a902b60524094812b165a2dd490584c1216a230c5b64c298e4e1c7c38187070a5619c25f5c7cf16f2019c5ea872d17ba0c8c8a38b5317162d8411f942706362dd49bb83b10bfa3b125eec7cf057e22540f48069048e2e3c38780cf154d2f4e3bf82471f92186c7e342bf8f9e013c5e982bf2346270c59b8af317022d44a1f8a149143091c5ee42bf8f9e0afc8a383230e5a08fca1384d08ad32d6418d42bf97a61d0c02a88a1138226a44db8ac70b8e11142ac883d10f61a7c3268653057e2fac2ce838112ee26cc4dd85690a4a26fa5f5c7270e3e1c0c99c870691431f3c4508b8f8efe091ca0a48a18f9e2f4c034872d0846033c0688aa70efe091c11f870f09a2509c4508b8f020a46f45094bd397062de45638b870f9e27145c1804f0e5a1d1c5e98323228e2d4c2228559107a1e240a5812317bb08fc18f4bd38e8e459c2228b52975348245c043d9a4220f625d0d0190c36405a5cec3fd1d752e3e56d810514092de657a89c5020a285a5b8c5fd22592d762fe91b496b7144c4ce4b59a48a29ec5504aa5954a2bca59bc74517012cce9bb837f278922e619988b8958f07740f08976954f1cd439990c4954b2e241bd8a14954317c41354a9b8b2e231253dc01505b526763a3899c944b16cc1dc4a21837a457a424c57310911f3e3e780d491d31f64474870f05e226c61728f9e91d32e2450a8375167d1f667e58e9705d23e523e7d40b00aa07cc3e78895052607a439680d3039a02b496d80fb11921cd4396856b207a09323e7c9b1281607a439687cf099e457c25f47cfa81601540f98aa30ab607a43e787270e3e1c1c89c84ab0e4e4a340698287212202ac2f8937711691f3e260889505262a8c2ad81e900aa1c9c1b58285251a034c27881cd01564b6c5ee9289144a1934868913901fa0e0416087cf11d2288450b87d916f928861998a208f9f108c47487cf14422712474c9f715de1f6628380f88f9f0bd43ec87d30f1a20543f187cf11d204ac53d4a21936e28844e14a258e4e12ac2ce939e9363502c0f485b30f3a034a450c8a115e123a650390f5142122ce46688e9066622ca4a8c8d7084a2362490cec71d660fec76642bf857e2712485c9c103b2284a464c33d047a0c82460c7270e3e149438348b5850e0d9413548a18e8a2b9c5798adb13ee171c97f48958e6a1c9c399871f18b62314424c5750c290a4e2bf8292908f17bc1f747e1a0c20f1482647cf95962d648558b7082cb1cd4399829705320592073c7350e66039ca5290e28f3b01141de45fb8be2099a2dac08703a915ae2d585b5049901fe27d8acc80ab020402a807f28850d3e16d8320857f26a44e388b912ed01fe02a90bf069e01fc15f8235089a17ea15fc08100aa15aca0b91e10a5e506c07380810f3a2cda03fc08100fe01543e78b8715e6505c50a82bf17011f3e3e7808100fe01542608b8715e6505c50a929316be2dcc0ec8105025643a4a2d47cf80fe020402a8b8715e6505c50a8b6b06ee1464a2387970f8b1f5c9ff456b810201fc02a8b89170e2bcca0b8f030e7a0de43e2856b25022e022b5c4c125262dcc095867b25862d7c2b593908f8b2bcc5c48379170e1cf45b5860310464a4a3cec34f046a156c91092e9251a42ba361c4c1027518bea4c8b5d084a2d3a2fdc20100d203522e2d49911c11706a4c8af08ae31dfc06a437d86fa2bda27fc73d0a22155220cc1bd12150f8e85392f0869f01545e08080857f1d141bb810513610ace287947284cb144c8e7407f80aa0204a0b808100aa01fc15982650552180456987430c0e211c947943d0c9a10eca3242658102) (ReplayFast.packedGroup 6 0x6a48488853094e0c0a02bc38503be08943a2844128ee20f441c881f10f620c45ac833305ee0d1c47288e316d6194c08593610a161a7c96e939b22ce1c4c33c8495092606cc092812700ae163c22c85d118c221445bd875107ce13821a3c3330e8a4d1c085834685ef1c9c38f85310e0a129c0d4407f82ce05240c588b3137a01fc5ac82f707ca2f4c328873d066615145b5884900b652222a2c1df09822124596805b09ff04ac86992c287cb2d644de82af17a62b0c1f2934702162d645e986510e860ccc424805b0b8e054a1f2c7430c0e13044248b2d0b8e264a17bc1e700aa1c9c0b5837f22b60d940d0852d01de0c0a03fc149031622cc0b389bd112a01fc5e98b592346194417b8f0525010d1e96e884885ef052402a818b02ce2254393837f256e110422990c321fd01fe3a281df0e4e0abc2258bd328ee20f441d887b10e22d64199865127de22b4961869f0e264d1c553861b0dce312c03f41678e3e01540c581490e4e13fc1c282f7112a079c29781a703521c142538167060707cc08e42f78292256c0a4871f00aa062c4de8c5f09fe195c4a588b316f224dc2a28bb7070a089439386070e5a24bc45482f703521c1484b93c711920c7217bc1e1087e51dc41c8831222a20f443d881f09ee14c429482f712a6255c329810b092a4d840b186c90d3e4e6c3e2858f09c206dc093834707ca0c0a32bc71f116624dc1c2872702d60d94160843f0e0e0bde0f09477107a1f5c29889530ca6042c17b4545887e46f227fc14900aa062c62f84ff06d60dfc4ad89bd126e257c3288b790c0e252c36385450dd2186c30f906c8a8b1944447887b214d13fe0a4895b031605244de8c5f09fe225467e893712be15144a5837112be255c32885fd0a0a3c8ca3f45458316052402a89bd18be13fc44a8cfd03ce24dc4af86510e4e4adc12d915b0be214b433783f10bfa41d227fc93709fe22ca0c5c149137a22cc0c58b590fba15140398b6b17d6195c08280970a32427447646578666225459b9233018651c22a2c18b029219fc4598beb0fba26f432b8b59029222cc08289bd0666015483084c106d60e045968545167d195e5ac8beb020a0ccc44a8b370cae2dec460844128dd23061b588c08caf077c27e815d0cae20f441d8789221e053c05e81888fbb0524459818b0cfe2d641578beb020a1f744618073268e110c491c0970a3223b66f0855b1bc9230e5ac8149116604144de833300aa41841b5838109822b0c59685458a8a27b23eec105137a1d0c19988950896459c05e8b328cff0524459818b03be26f45ac83330cfe2f4c552873d0ca22fac08287dd2696225455384c100e619bc4918b6a8cff22cc4de8b590666077c3a18bd317d619441bd810526961f745538895098201cc3378923268d06be02d84490b8e19ec09593b2831705244ad8149031624dc62f88b3207a26f448288c3035e252c0ad88ed12a61f143cb85190cfd23b60a488b30316317c4828937020a230c4f489bd09823c8c47649e996b622520d7c905116624dc0828c5f137a01541c081af20c201cc4a986531d5a2a6c83241af80aa0e0448289bd16f222544f481af12a5230e48288b3126e041462f89bd06d629c4830807312a6194c781909f118621e4853cf230d3d230e4a98519207a443c40e8189092a10244614f038e4e1c7c90c4a71920a0dac08289bd16f222540d789532466143c8c08653107a207c43d84950d3e0f444a741af920a40f45bc88c1213e255c27e8657107220ec418910f0312255c27e8b790c0e3c0c4a794450b8e4dd4201871310d1062e0a488b3137a257c62f893712b6194481e8b79120a04141bd90a7035e062c0d9814d28fa29c43c347dd86661f721f1c5fd25e10d361f1834c976f2edc4a250df86de0dc450c50b386e22d02461c953129e230c48250a78a3a241284fc95702ba241284ec43d109141c6311861f21114146821855b20a141be83f855b210d41b6328869f10fe219c2fe8624a0cb1c9c38f92c90e0d4186393871f20bf14ac383505ba68e2daa81ec1d9120940ce43b93ee9fdb43b47854fdb83c651da7d2cad5156a0dc45614f9f8c7e128c3384f238b8e253a782c371167d13fe0f0874512b6257c32884ff0bfa14449b1883b0e2621c43734f03887e256a754c10b0caa124a6bed0b30aad20ae5a9882b136d341607d847699f314843804cb39b2a0f147ed4c5f926e257419988f69853410c82f83c51b8d2ede5db8b2a97d728545eec2af13e92f4e5c482af15a92cce5998848976f0abc55f4b8f837615925bcc74312b52d6657982af1569264e2a2899296671d1402d84471a0e06dc9f3484990922d424aac5fd15a923b64aa867b0256256c3a18905126e23b43504b2d954e255244ac89512b12a9e56582af16e5225644a8b80937b25748b48b869167270c5db88f6912b0abc5674849855e2b12415c33315cd1fae1c285328f9f069c25281a08e1f0f0c74c46c386de2d0215fc36f16710a4e39a873301e650d20a4c2bf13861f3c15f80550292468c0f28067009e1cd439986c30e1e22545ea8aa3052621243369243170e1fac0ea80cf16a23c0c51a47eb8c0e10642118af316a22d7c5c48f031056522481946c38f9e0afc02a81492346079439a87330d862a8c1498849048e490c0ea80cf0fd644e47818b8116a22d7c2168fec8fd7))) (q (q (ReplayFast.packedGroup 6 0x4abc15e4cdf99e60e5c1cd933119bd4b0e3bf8ceea5830b7c57952ad99e60e5c960915919bf4ab466f52c199e63224638909d04e60e6c53452bb802a002408c52af816e03042288ce2a55b100c5ff509d811e0a2c6384405912e10242028e7290a7214c62e412f8c1e04ba165d09d1bae060c70340038b4a0bf411785d310a242ec06d820b00060b2a819c1ef00f21d42676c327176d305e60b8cec9a4702f460241758a9a05d260bcc17082a348a3c8c43f0f2129be3a08a6e947318c42314991a7a60942445c99113ca041451c426586520b0c33e86c720661f6c3f18264834b05b40f3852303491406280888aa3d7016c0a545e78a06179c8f5888a829b042c0f0814ca553199c32f8586a5470e6c3098738a54307940d341758b5e0ee20b8c17502e14a663a6874b0cdd4a4629e92dea51f05dc36d8364a503165c335417182e2006a650c32d194147de36784f4971f05dc8fb46d78e9614845c790648da71b4c36b8586a4e700249ee526f85124c9a26dc02d09b530b61778c2ca4cb49942048407183d4996600840f19e9478e016806e8f231d1c2ab429181520a42070d1d90ae6478a06fc0e101be038c3c8526187321a2439c522583be01649d64f2980964892792c6870d7d358e7928f290796358a91ec90f00b6261291cc9ab00b224e2912c5bb0779486602f805d11e948461ac92a08bc715ec2ba85e2a41f190c16b52058c9e5272320c6450c821ce2901c0b10e1547fe14291f98492046a8ddc6bd237547ce31d86390e71473e2cd8672a3871b441b451c18d8a140437351b3822a045c8cd4b058e82143432a86c723661542581c54d0a962c14583845b160546f63e187170d4146e634286830b0d46be30484370c5146b60ef92a2a3171d1c8c551978e921c028c5c1e3089615628b4d1691495416e82d895294c329845295183877228948c0c5b70e7145c697a8b549fc721244a74cb399663f8a5accb59126d45a651582af1221457e63086cf267a1c028aad19d144a0a8a896c01b233600fc151511ba23644b449c842f127544b6224843715f1446ea108b008fbb0dc459d47c38e861f72148c60f24461f0c148508ba8b21ba251bd08b1d95247e9fe891f146e2a52888ca8328262daa427c84f20a943fe54693f3170d43be57982b5126d43b62be879c9da33b447b38f8d091e3a227b2c48b1ec9298653085c714bd3e167b38f85090a3a22875c5f307d543a633290e58a621c22413c743088a209a7a5cf431e9610447a750e3971a3d52147c28f24461f0e40a87c2821f043c60d50d38b5e1782602c0370c36162c11b85a307963012853c3df0c121cfc2fe85050d8a18944358803102a138484fc1b5083d42760c081851cfd422e75983c31d7d420e3a38741171141b67c48f7107863d9a833c5cb0c4d2a4e31292a90d31230654988c11fae0f047ef4a9b8e962a6a81ec1df20792cde3a18b36a0cb1b3ca2650618d1252da345c60f23f104ce34581329fe71b4c7f94fe98d9e52127f2c691284d352e2dd8d4a9eff0e0c9564f738a8e49ca7b7c44923713cc67188e290786389a791cf4d1e860f0c7a24f1380824f6a471c8e328a9398687f8e479cc2101c20783f51c8d3c3e7878f13080e103c7134f139c5a10547e84f0f9fd63f642048e329e0b07a42b2440183c21002781c00b002201ba730ce6107ee102481b4e619ca20fcc73046158b56185276fca3f16a20ab45624c7f83d231fa725c3c1079a403a5bcc4871c95213e84184851dbd19e65bc8679109d3b467688e8f09123a02768c48d09163db272ec0af01a513263a384c89cb717c41434e578e8e45c42ab4dcb8b5636ae2cc85e08567077408382b29b4716cc30a4d739a6a0f447134d6b9e9a3d0c1e88d6a82a3017c0a84d3b9a760f0c6a14d7187a20f148334ba78b9a172c5d34d5b88263e22682c0e5090a45e2641cdbf07e6101c6e04c5f8462368a625cc4b1a9a354c2418d5a9897312c24784851b95312e6d984871b552fae25f84cc96f3213c243848f1ec92cce318865a958f07749014aa7954e35cc7bf83d11ec52a9e55383cd07a635ba553cd75079e3da252aca551aea35c41e18d6e94ab4b2c1e583d11ebd294652a842914a12a967e88d8f07a23fa254dc52b0ac929c675c83cf1aad27b64f68d9f1b2e0f346cd49ed93da0f4c1e88ffe93db40141e7901693d30a5c2fd49938052123c88349578c923412316c1dd0c59242e1fa84071ec1195e48586571ed20f047b9490b9ec63dbc1e18f7e91db3c3c13c8f5a84eb09d48458f1291cb320c4ca48e38e8e4dfa464c1dd2409230e21490aa91832a4c1e683c71f9918b63a3862c915b2b1c48548a99cd6406413a8f30910f03d4239462d887e18043164827a8aa171c9bf47dd8b8e18aa3ebced109063ada3e2ca01138519fe0ae84fd09b119e68778e868caf0f1c1e68f5e8a8b0f1472b450b8e8e18b2264d1c10aa5124e12a816b06fe0d9a1f3c0f10c950f961fe8fe486970e1488143478e8a209a183c745244a1322181c5ef07d50bde5e9837b17d5099618381b30695062e292870082cf078c0b340f99cba03e44438417082640da0b3c09704c9052625c813a824f0f7c72d412592be0dec49b4051866619ec095805080ff00e410540578292015439a87270e661c7c0c589bd1166059c03f838500ae22540f3852f0e0a) (ReplayFast.packedGroup 6 0xf2c77b48e19b1a0f0c6c848df878a0f447ef48dd8a1e2aa246dc53301f1236625180f891af1a2445048d19e4a132a21ac0a3086a461c55548cf87a23cb2466c689063d232e83a8e632072100c729457f8e8615fa45fce491cca120c73648b79b5a36dc1e18dcc91571d2c82f467f820a19fa3d0c1e12735168e2c782430b461e823acc3c31d011c3e3878e9a8dd70cbc19a8af48daf02bc96445c5856e3dba2c2c815100610a41ef909f23ad15fe2e38ca0885b0f7c88043a983961ce21d3c68906350e960b58360825b04b422580ca86030904110407f8b5201fa00cc6bf002f1c943814013878a3952006c00d0eb21132006c8d70eb2238400b88eb074e2364216800d116e3fa446f83df20d640c429883ab11b500363ac88e111ae0e941d388d9085a003446580a90c1e150400b88eb072a161400c80130afe0ea40ee85130aa620e4406842121560ec446f88dd171e49e429285c524160b7446d81550446233c1d5875d1df20c047d545c5874e0ea48fb401791ce22dc2e286d7002e4e24375852711b6195446646eb91b2237c2e2800d238a232a36bc8ab11c2239c45b84f709f61b5a2e2c8ab0b89005e00b93888b0709ac1434017a25e234445588e10e82254436e800d002e160c1d383a90a66180c5c788bf23ca09ac41d828710e20dac375512f91ce22dc00688cb2712149c89751c5a9464792468c8ab0b8a2342897c8df225e4792468c8d1238a479645594ab11c1471600688cb225f20e440690ab11b1234646f88ab11c214443a089510aa220ec43886ed07520e9c5c788d106e22332455c8e7116e4ea446f93890a5a236c46c83df115525461d383a90d8e4e82473c75911c207743a0851d001a232c1d383a911b217142ab88391076203488788712156488c46f8b8f11a24b1c20192f08eb30e9c644400d919a00344a883a9074e1d645c788df116e23ac1bd88d9238a239a3acc00d12a222dc475837b071644bc4a8800d11d622dc46c88e70a3a17f42148758a25f00344a888d111d622dc47085c50af1254646c912f23ca237c1ef93890a56236c455c3a711ae254445551e58a4249e2897c3a7089a3982853c4cb26a612fa82cc1e10f2100360069059271214bc8975059a3ca237c47588e711b20e941d385fd07be429c82c90370786235a8f2c00d23ca4ea42265279874e0ea42764dc58c12142a455c3ab0ab640c236bd27911bd00361d3800d024f114c730400d915623644738437002600341d2845111ae049c47585fd00da3712093c8ab074e478436b88b711be025c09353a98a4649e2978c37525e14e8646886c5171e237a93cc16d24f14e7e8268dad20530f2c8145389874e03e29c0c64508e1132621f85fd09914dfe19a89c6a6f31abc3a74197832e03e29bacbd5054513ae39c84eb0c8211da8d3c37f234d4c8e18f85b70d224c8a2b4c1730ad10f663a385c707b14dae0ee84fd23114d9e2e683d89a2310541fe8d10a6c713149b450738e921afc33284caa06b40d420a9072a6c34af41f751e38082478a58ec42d16394d461938a3aa69f4d3c85f52c582520cb4962534f8c3a0154975450d8caa1432500ca0115e529be4c382b711ed280649b82b7145d14362868a6e935b28044c1810d13594d264239348a67f15d499f534b87da39829a4d0c3053d4d1e59589c3064e2bca9a1c65d0cc6161a30fc61f0c464fe230fd03f0c3e414a99ec1e901ad4ce65268b87056e2572994c2b714852e861bd8b42971b2e345d053218e4e0a7a98ec28525d14bfe123930299e733cc73a8cf325fe39a2676cced11654bfe67984071c9d4bce56482ad16d51f1e2c087c690eb073415142ab90ea2b44155895aa5c302ac1f750e78256439c97052eb815e0a8a973c02d00d94a6e0518db52516462a853c429214d09d6221929a800718cc171800284df0dac6fc826f04e9480634892009e2b3e4c70b82791e291f9e36c83688f8f096444f47b786e20b0c94387e724ed0af63db87c705790aee115861b04fe49343db87c705754b9611f8a2c9a47007c69152d5810a0fb27d6d2d5082a103c7d584170ab63eb296ac415081e11347d552cb8afa15dc2ee44e789ce43aa964c20d05454b1e0ad837503194b0e52782b712bd49361458c649f2b27dc86f8a0698c70a2c9ea4b7185863e524e7c511236906c609c869121c20c841068342819b18c40728c62818f031c0d880cc8f3f0e4c094879e884f10fc5b840a7814e275c21489ce814f109c05345558aaa125440e883a89c3155c92684e082cf11040b343e38e7e0f8a957c58f255b0f44163509d8ae615f4339426586e209922dac263010616d27e7c2af0c161d1c8c5844b26fd139627284709c5738ac73b8e53080e39b2206c9572415102e206840b1ca138ae7158409082a41fa715d057081e410a679ccf30812105483d4cf3a0a6103c81f43c7a00a3ffc1e38ffa99df17642ed858687ef51040ea43e587ca389c71683f31c550f961f28fd107ee3f3a1f2c40907c9101620384048b27164c2c785952111338e2bd85750bb9337e1cc8131286a336e344831c99133984638c55b01f10826994820897ff07b401a814525c92f3e5ff8c89011e31c4114822b25862f3a638ccf303a207042078ce318e2034c2284c7199be31c46798c89213a31943db87a9011e4d7466d87c7255a09b49798cef0c36)) (q (ReplayFast.packedGroup 6 0x74c0e1877f049247e48ff8bb9253a1c2c6158be7185e034c1458229017a243222fd1f524990ede0039274847344a4664421f809a32c461b91290c0901de01784a924ad0136191804d0472073c397821f063a01da10fc04d0472166439b87330e52074c39083b709c209040fd81ff000e002c10f91ed27290ede0268239039e0c8c397831f00ef1acc850404d84721dfc39981d303860edc1018c2710920a8c22f82e305da0134069849f00ee320224fd1b9295a305a03bc54900ee05d44b38fe317b233fa026c323005e1cbc0e7831f0efe1ca40e5804d193d117e1918239109246e460b849f005e309c39781cf076e080c18f877f0e52072c68e845f19b20b7c657804d81de4a0c1b3825b003605d4026445f87462f8c01a8c9b0406074c39982a303da15340e1854b050a034c6128c7d1a5a007c05e8079249a0a2c3dd89331262117c002484986460edc11c877f1092314c5f1926b045a261a629c2ef188f30ec5f38415188d313e5f18cfb078a342a424c2390efe0c8c1db82030e66074c2a4854d044a0a8c0ba84cb08f6313c4248be319f649ac68583c5136d212611c877f05de30ec5dc8c3f0b2a0f1401a8849058d313e61782ef1935309e1db820304721dfc39981d30386034c151944919250ede11c8599076e046c910824118ce0bbc61343b7847246e460b83b705de0b8c176929d24f2313ca568c52a53b166439981d3184e30dc12085b1050a07fc385927b800e087a1dbc2390b321ccc0e98c6724f209042d88c4903fe0bac0038cd9076e087a11cc73303a6306c642860505de0bac93d810f08ba4eec0198cd904720a146128c9b0e1634b469180e117c508e60e7872f19f60f0c12187f70ed608e48c988a121e508e6191926b04722f8a93dd27b0e5e0c8c39086bf039e080c18f90a0a4f7181417082eb0b36080c19191b9182e15242a584a324f64a749df8c9ea53b46e460b84a30b361cbc0e7831f0e661ca40e5863f239e0b6416b86ff00160d9c10081ff04ba003412693a7166149ee8dc8c17296219c431f8c9ea3af129462e4ad9a372305c0cf8ad8847308e40108063014a475a935ccc924d6312293cc5990482449a935c14517c54996932802900462ee2932cc3b00422f4292dc54d26190c062d883009927152422a8c92a48b0c9c594524380560462920c5b10bc148ee8948c84a42f2f341e28ccc97b3485c67383c517b1486e67b861b1915485e1e083c917a1480e2a4854d0d7a1342607c1d30a92070c60780d712cd03660e98549038603644b38bd893cf171c2e589e69927259c64951fb99f634b41fd8d14a3ef1acc8ba51e986a232b28f2c6bd0685032641f90b10191475e01a80328f4304ac3d051c5995a0ba469651bf806a00dc0194ce999d24e3c65151b9a37233dc20b8c02a37310442098c20a253166489451b385de0514066446181ca1214230519b8a22141458b518d882e3daa13ac73f0bfa09d2183c44b060d03260f180c88c571d1c3155189a4020efa5ddc4c70239101691d8404809b073c0e9804c809301245dd518182ee1b6c96f847506c945be2888790a2d305dc90b5149a12a068a897c08b0bee099a270c20322da16c408741dd82ba0774270512d8896078c8c64be9806e030c6c38be8a253092489342bd84e20af4632446381ca118a892c6cf0e0504be55a8ae715d22b6c0978aeca21b1cfc2fe929c8f871cb438f86be8993144426445d783be016c8df87c28bab0e140d445678bae159c2ea51018b664602006c00d268542b6006927a8f8f00343e34cef801a33ba855c00d25511b4e00686d282e300340b850a3801a44b284fc00d236542560069240a0eb00348dc506b801a47ea82fc00d248923a600688e8a07300349215031801a49aa7f7c00d25b53fa6006916e9fbb00348a4489f801a227a7e6c00d225106ae00681aa9edf00348864f61801a42b209bc00d026d3d5e00690a28037003400d4587801a161a2c2c5050b093cb631287170d31161630485fd0e7e1b142c288930dcd3bde86183ed0606480a46ec12107150ea60e483a8885b077446e44058a0a10b20c5c42308090596367818a81cf059407344e58c8a1392070c23f01c133969328ce4981b49946064d17a4ca345a74dc00d2335398e0ee918888cf07642334cc183ba33023b1c1e10ec5039e2f880e6962307645884e0d8882496a6dbc33327fd343e0d3909501f12e6622180990c0244923f4c74b24351eb690084d08f4b0ffc6d6475b8e82156221ac1df00b21d1c21a470da3860e1a378c15b02cd1bbe90084ce8c1b131c1a144218d8e14141ef91e887c345ec19043b583ce14b40d142c98de21c34377425383b21fa4687415f8762203441284210e2e4e420a3d0c324b1050631983c50b521654011839d006a07b417182fd00fe1ebc3d687a90ff61da43ad87a5076a4d140308253059218341f0842b0146051c0a0815f1ee52e4e25a919c97231a9c357873884e709cc9ef4b45891612147f74b318d0a16f23dbcb93168a2e645c887b71661367e0df81c703450b2e1658f5686eb0dd457b4d7d83ba144c22080971af90aae15591689b1b04e4348935e994338347b084151ef52e3e5b5932912a529be53789c291f7110c21488fa95572aac6cb83cb20092aae1e283c31b3d27362ca83ac92a30f2c7e648eb83ca1f3a473cfdd139a) (q (ReplayFast.packedGroup 6 0x152c9808305001216041f841cba776479460d860501b608241e880310a9a152c44287f10eae45440e580dd08e632520e5c8850fee1e0c01480332372305c2a4854b0395087e02c893c841300a401991b9182e15242a580e5090a22143fb878303974f5c08940dba3ca306c3028029006646e460b847b0946125c06d8bb526f6309460888850fee1e0c089817b043d036e23d91e51836072c3fb878301b5072e442823881b74794302923b183646e460b84a30396082406d8239882a2f8206dc03308f600a4072811302f60dac8dc8c170946163c1ce91bf07a222143f787f301b640cc42f82391a5a31ec3188b33050a264c36e873d069a0e3416691e8847311ec44287f10eae00a407283d10066044c0bd91b9182e128c01891511936087e44287f310be163c01991b9182e15242a59393166508268dc8c17092e11ec8f28c1b00622f6c68d83d1110a1fc43ab91511929072e8dc8c170a96070c0e581a10a921c84394885c81b315f4338404d866e1342019c21f0a9a00cc1d793a7009a0fa49d58200809b00cc2a68573077100ce0268033047248ec39981d3039e070c39782090aee036412392e9263a469c385833901c20c8478182da81b308242cc8589043e074c2a481c301a6114c0e181d301a6306c2a48967192603646078ce7237e118a104c033047248ec0e781c30e5e082435e91f90492469c0ff833b001645fc2ef857d069d082611c93c3043e082460d82431a5a342464c8c2117c233dc2c6803708c702f411b92ac848708e49e180330486306c8dc8c1703a615240e180d3250a259c2d18cfe848708e40e981c304864ba410080d3001215242a584532695090e02691b9182e00cc2a4854b0fd500ce8dc8c170a92152c019847b0a69087e11c923b0412087c2a6854b048632bc9b8901c848708e4026836b2476127c10f8487091e33a2019c243047201341b5923b093e082410f873303a615342a5846323f24ba460d9265006200cc10181ed05461f4c64d8c8119322f0c645858d26e246fc442839d192a1fbc07286310f46216c3a885e918d201d413347d383a61ccc10182a304724ba40e981c301a65122231c243047201341b5923b093e1ccc0e982850e16118c123877f274e038460d8d09191e316430d822b1115118e12183e988c6306c0198031047248ec104926507d234b45f08c9919ee163439b43e9847248ec9328033009a0a141b5849f043e0fa45e88c8b19d2300c63983a301ca117a1f4c0330386074c0698c93073a162c018804d050a082410f873717c60fa45da8bbf0c624f4239bc22b1261118e0ba8d09180e105466e42438472090c9018c1a8487090c2c693bd047201341b5923b093e074c0e180d708c61cdc5f08c991a3200841e5823717d11cde9de81d30386035c23185a383a6070c06b8c0f1926348c06c4463974608e2121c5bf047201341b5923b093e082439981d31a5a326c30d8243050a30943858d2317c6091c070888b04561172121c031075e08e4026836b2476127c10492e917c6313c67d915124c6090a1f4c54d0a962f1c9b88bda85eb00e40f680e500620e7c2a582430b461fbc65285e910321d44231807507d20fc45eb4209809a1cdc11c410fa372128c60b404d843e46e460b8849009a12749c78cae809b013410f8ca317ee1054656404d909208e439481cb0a9601341b3810f049216640ff800900160b6c9ca8581184a33ec1f883fd1a29043e39481cb009a0d9c42482090c0a009417a8c1b047248ec0878d1d18fa2f8c67d901d074603940f78079237e472c44242f584724bfc67d84151a59082639481cb009a0d9c4248c25021f08e48dc8c170c7e166c48b404d809a212411c923b0386072c0d082091836181401882f50c7e4bfc2cd810f0fa608944658bf3176a30440108c030b1e1214498c3d1194a2212465c1d30472070c97f80d3272e232c5eb83fd17a1232e9cb893111963242498c60502fe02f448248cb880632623e9c1ed0406181460d93970e66074c0e181ff24ca002c16c80d305460bec1558bc3192a2fcc64891bf1b4a0e8c072946a85eb4e5c8fd4209a72e212446582392372305c31f8208809b212411c923b2372305c6688c3719b20e8c072863f009a082635a84a3262d01364988bfd272e333c03d8239247630dc4248cd925fe2f34010821f009a0bd43e987db03a615340e18c1b021e00c48df823103da082400282890f5e4a9493b8c8701a62cb2498c84919b2166c31f82392372305c39481cb06ce245e9ca82d7001607fc19b8f9e909308e491d854d0a96245c9b888490c0a0bc45fe854b0a9a08e491d891726e2212430282f11996105466b4917843e327c1788c309093166411c824903fe001c92d877f2476499442482f119a22f346658bfd199a485c1d180e5090e165401b83ad0fde335c8198c6f272e100c6674849847248ec623445f80f207bc01a845e858302f448b4239809a2fec662804d082a32d210fc21f05ca013417382390582181461a91b9182e12a48fb4239989208e464242c1a372305c30286b5094645d210fc04d043e0ba41608cb1194e3362160c21f058201341748cc92372305c37f939885830b0410f47bb9166042c82d44e18516186c15e42c185d20b0439b84e118491cde8dc8cc7182d13868e2841519f5087e026821f15b230d424fc6050e66) (ReplayFast.packedGroup 6 0x8d45d892eb2846247a5dcc2a7126209f413d8e51047e08346a283d1176b2b9c5918327136d2ebe0e6876b13110a9e13d827d049208f41238e511cea0a9c1e88d44973f0aa455f4b91a02209fc71c4b71a00e09fc71b4b339b123f041e28fc2963b34d471383c51c512c0e7ab8fef01190f1e1e38e4b202e0f0c80549039206510a57fd19f02252bf6474836695f3507456ece791b620f0c6dd48cf9ac62b744678d6495bb0f0c1e28d6690b7216c7204ad988a24d247304ab9957209fc72083d11c6d2ae681183d1200d229e45389b6955741d435f485d955621747fd4a99a8d238b254acd731c61000e34b858d000528e62de8f6e93c74a3466a49db9b4209fc69b498fa1863982445c98f1c790a9e13e827b1a8a39d46fb8e5111160aa415349d99be209fc77a498f818202f46cd498b84fe02f46d04931926209f413d8e3293134d1c49982b5128a0c9c49b493391ee0ad44e149319c4a09fc7e449039206276a48bc33321b1242e775827f1c75240e86c82a9120524263a4870292070cb455f48fd8022428a47ac4c3233923be392871b0d7d188e31180c312b5232e0208f2926e9222e15382b518bd221e09d803290bb403c1e88d9890b7334c71b485387a234da424c2d30b0d20d68058d9b078a3ffa2e8c2f50b0d0a9e01a85a5046e008c2c787a70ba20a9c6c347f781de006a3f9c7f30fee23d408688ee8fef041c08589028fe723f449e810512111fae0f2816b03451f5e0e381cd01f91f4e9ca82d702621daa3d8c137097d1e8e04480328f0705c4278477d8af609aa3b5c8cd063e16b42ee420984120b62399c733085e2c72399c733161611145844739819a1c041cb838a8e672c0457c843315fd05ce0b9816f00351cbe7bc890b1ef60fcc7b5472981561152390c5af06a51a563a281e300ba4d9a338c32716e1192612f817324261c2a023c047008600ca321c0fb0c924c92320c58d216d18162ca91aa8bc30ba48be45d3891e20d46e789cc8b9f00ac06f45c58b8a173c76a84891d69173e23e847f1d7917163eb8eda8b6b352c993833721c1168e05186090b8915362a68a99152915363008b9e8a970fbc1f685f309e10126019909501bd009e01380488a93009c880453f804e2e42275c027241d127e01384ea87ef009c1fb449d804e497a231c0272191118601385b488bb009c95143e9804e214a1c6c02719bd0d3e0138886869b009c3be433b804e190217ac02723e50b360139182858f009c9304243804e2b7211cc02718b50826013864283ab009c95941d3804e4ae207ac02701e9073e013914a8397009c8b641c3804e27620bac0271f99050e01390ca81bf009c86240cd804e1ce2019c02703a900c601380490779009e0e18027080e1024610402782ea070c01381431835009e9c280df0d26070c01991b9182e1c842a4854d0e5e00c435f84cb08f6129424b81cb019a310c624863117ce009c88340cd8386033401981cf0e5e08244c9863103a632fa104c0cd039e1cbc66481d3a32a28b418f41cb84960332018c3230d26070c2a4854d09961af423d8c1b0c0a00c42c78029075a1fc43ab85cf019a013c01985490a9a2bf457f946d1355070e0e193bd19cd070e67b840f180505d63bf80cc82b315f42bb85e0821f05749b540db8aee177a066c0df01b603349dc8bcb199200cc8dc8c170e4215242a6872f092e12942688cbf186a1a4c35f8631196a05d44c983c5197103369dc847b01be036c8dc8c170e421cbc0e18497094a49949c286bf02ea03341198c9b0d2600cc0878c3b188630fc31883c5220d043e1198693191608cc2ca91b31929033606f872f01b61c849c286bf02ea4ee434981592372305c2529265092e043c23d80330a9a263c4c58989189e0ec461f8d0119ba16540664159a77246e460b84a524ca125c0e1847b01be036c01985490a9a051493586051876310c0ba863102b230fa0e1c1cb17a105661e2936d220d04f631982fd22fa1ec4616410f81be036c39981d30e421cbc09e86bf04820a8c087413da372305c9dc849708f6037c06d8033039e1cbc57a9147063e090460d86050d2e2f8c67d8d1d01ca3102087c033021e074c2a481c32801043e5ac8c9281bf15242a6810f0995036e8dc8c17027a128c8dc8c17027a127406d82250492181411e845d0412037c60d81d30e660a8c019854b02b22f6c2428b03161a2ae41458bbf272e0f7c5eb4159a372305c24e858f005200c42a58737090a0c142c08d1b07d60fec686413da772036c11282490c0a08f422e820901be306c2c78029006211ec39b8be30412036c1248c1b0b1e08f422e82250c0a037c014803108f61cdc19191b9182e125c5ed813d02874ef49b9413d8c6203942c7802900621cdc01983ad05ea45e44c987ef0fee20643c1846121b6076487340df9836163c014839d03da00c419180332372305c29f8bc3175e46fc1e88ca71936123c4e682c70fde1fdc3f987f1217620643c1876b10be1d5c4f18da500c6174c2e8860b014219f40a1813d0d261a5406f91750ea2044c24b8159192a44fc59986c51471082606d82490411036e8f280db04132f446018c1b0066074c0e180d31916486c05e894281b7036c0e5cbe1082a2ed206dc1cb1842036c1fe8d1281b7072c61080db23ca181401981d303860824696848f01a6326405e893c8413)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x178c1c383970da221d45ea80f90dfa0aa42a483bf0d0e0cf243ac007001e493c10047eb81fa4a4c5e0928d01aa01ac136854507120e3c1cb81e5006215cc91093550fd5216e37b86cf21d603e218ac315061e093241ac72506aa0c823efd347064e2e7a3edd0f120911efe2a580f88bc728848e481e50706074423042a98dee1f7a0e1c2a9159103f607e8835038609b430e8a2d24b1010e1cd829f0e16010c2f146a980860882184c00f06111516354850d8a1a34ec1e8854486af131418bc0270775070e07e826d0c3a02bc0e181e501ae0c5c07e826d0c3a02bc0e18a2d23910c5e0a38874838703f4136861d015e01ac3ed8835131e0c5c3a492bd24220d5c14b82c703850d5e151844d0c26184442d4317906a09b407e861d131e0344057839b00d61efc95e9211062e00cc1ab915910eb3224226483581fa09b4429861c8fb709b41c7806a862f04e402a934f09a20c5c2b080cc8f7f09b48c9934e8d5309fc57c469d8e920b1a325c295064117ee0f089ce8bc7072c110450d9c8a393c1e58d38899b122c2e243598b8a123c840432995e249144e04309800e23f217cc1b51af90a9e46884d2846b078428641fda6a612ac25b84d083ab078447b419d867612aa07ec26d01fa07f40ce8235054e499c136898903a908d68e681fd805a08fc14f82350401067613680fd073601ac1c3838f0da20a9c933824d04220be48ed870b21de071c1b4819d0e920824077898903f9067613690ff033a07560ea891e85f30154308800d0f850a9e07e823d24b20a740588ad884c347c41b4825f8db2161a0fec5e303aa07f20fbcde71a5e0f446ee41d5952a09fca04419d865217ea0a4c499060903f6153819d01fa09b4035838322b203e48ab8e6081fb0a9c136806b07120d4413081d501fa001c005802d03ee093443a833d0d6e09b4035838904c20cf483a835906ae097c1a8839b02860a647ee864b02920a0e42380f881fb0754035826d07120d641ab8351054e1f6c1128201046a42b400880fd00da315a07ec26d040208d415181cd051242b4008859b0ae624cc877824f00d60dac191931d06120cf487f81b106421cf432883bf0cee1a744408879105a1f5417c80ff01fa116414192cf04fe2be448542838ca21cf434e888110f220b43df92cf050617fc5b9430984da080411a883483ab01ac136838906b20d5c1308351054e1f6c0ce893321de080c11e8211041a083c14a898903aa00bc0fb85e30b0e042c88883b5061241d432f864b1c6a125c1748f990dbe3e720eac25f00d60d44877826d0736080400d859b03aa0f8655c8e34833b0a9c136806b070e0e3c1a8826106ae0d641f08007001600b40fb84cd049a21d419e86a9033921d6a59868d00aa21d4190419d87360cf40a1907505323f742ce864b029306740a48032899b0f840fb826d054e01ac1c3835904c20d441c7839b040608441068297165624d42e843e184da0a9c035838706b20d5c1a882010b3608d459590ad002201b41368201046a166c59582a3039a42b42bb806b071e09341f080fd0736050c19e8321036245ec24b84cd08e2138c83243e185460734035826d071e0e6c0a191a107c20cf2595c06b04da0e3c8778203047a083449a89890e0238d48d08ab98bc60ba47ce827f1c310a9e13680af24ba00b411f82a704012766242848f1cdd24d63a4874b061103d607a9162861324cc13690ff126a0c242fd49cb9bba37ac2418de28fbf1bf4066478d973a3b22311cddd1bd20fec6ef45e39bb209fc750419d833a15740f5430986121f7c3c685e30c464b124c5ce2704e23c5a498cf1b04e238c2483c549077923e647c8eb91aae0f1476148f991f20f441e18d4e91f335341e58eae8d1b1a3c346858683fb07f447c8105143a0ad4483490b9fda41a247cc8f9056a272a16ec58105b91aa63a486a908ba003243bc5f301991f6e4af82b51711188e18487db10ee2cdc2f1932d0c4651722f1c5e31701100620093e890b700349e746b18d521ac406648358736050a09dc015027517ee4a282b51655178e15a8958854b03f474d427d83aa06640c9888684c70d5c01941fd96020ad449c41438d5a1aec066406b84da050c03581fd223a002481585fb04ce098c2fa85e3072e118a0fec06b04da050c815827d005a07f42ba92bd04cd09f6035814313b20a92035c26d0286046c035902b2186242a035c26d028609f441a802d03fa08d485682a3002201aa41ac143131645da153c235054509f60a19177145a262a13dc83504f636641e08d9684f70f241e78ffa828709b4153902b04f61664100800904c60e5c13385f50af617ec0a1427b84da0a9c815912f10b600b412382011262166c485827d04f639dc17689db95e60aa455a485b90b627664c58ab913b5262e13e827b1ca235141e88e7490b74a4c153c26d044a0a241538b7110b6166461c82410492080491089db13b224c4003801d0ff200d45c883c526ba1ebc3b480a500c2262c6ed485b854e09b45b88bb9005a08fc1008573046a2ec49758b91123e0f0c42d827f20452ee65dc8931054e276c1268ab9041a2ed25dcc2a7048e276c55c93fd10a702bc92e45ed9c82214c71b42a784da09f413d82a7126239445dc8599187208049108d45000e37a43fc82eb0bda39625dcc27b04fa39d4153826d1772093401682010ae6) (ReplayFast.packedGroup 6 0x6a2620c033052a233261fc08b050d30ee525940f170d30e66188286986f4bcc5214c35a57a3c0c8518ede98634d649479330985f3d7473f848f1ea5288e2ad89f281b715f406d49e79e8639f42428f48838307040d049e593ce288c2e689e4985b3f741514c2b9f863f1c1e18fc085030a0451f4c278b96171c52642ad93be0ab44fa42a19ec63cec7c185d31d0900fe97d803f25f202bc1504c258d1a41aa2ddc72d064114266a585bb0a11262e0de81a0827b0bbc09e460f890e262a0eec4fd03b90f5e30783d6865b1cf41964a758c0229d2485c0551e2111ae485846a8d2b111c34a45d38052174a610c505221918b602a862c8f8f15d43e345a180aa168215cc0550571113e017844e8c9302c43244bff8262479a5ccc43723a529ee1a88577050a15d453d82688397080c0e5491580422ffa15ac2b517310cb61968914908b1d0c4224c1d80aa44aa1ecc44507b126b623d89ac8bcf0dbc2f34b0586e22c1260dc52922bd1e9e11887a6810301540404c17866a2572424c16f1091304e145839f0b5218cc3de4ab9a7da2ae2608cf6106392e0e5c18a48981f26dc0828a08889f113c9e24b9b805e2e6a266c481099a412a601cc031c2a47447074c039806301e7b184151f01300e20784091ed52e0e4e0833517052ff6328810517f73b846f584151d792fde1998b6c97e70a149ce484990920d9a5f8c0f700652fa69b08e6097cf2f3c5f38411082630725f3cd1f082a304a5f1cc9717c310545f84bdb99862f3c20a8bf884e700d42d2827297b3362c20a8d9282f34af4781806f09a2073c78992bf02f12f5e7a184091c092f56594832515e12f465098af106de2cf2473c8e71ab92f361f880f897970a2c15e413385aa04cc16b4bc78e12449429a469b8e7a194434d46c38d862bd2424c25d10920d921bac37515c12e8686f8ba085a7096c1b282d31ead2f0e0f28527034d2ec65d88d3d07f635125d8c41507fa37025d7cbb1175d2f06043826a86b342041ac90450b891ede3db8afa977f0a1c5dcd0c301f12ec665083fb080638225d7cca1244e38525d4c63f239d2e7e06880cf006511ae2358a8e85270a4c16a408981120fb25cec3f51b4d2e462888a8e8a7314e407c4b71a03238f420a8ffe96bf123c24390008e1b1c341c741cb811e072a0cbd117032d0a0614089b6965740146cb82311de52c760e2808d1ec12b6648589f686e70dcc4fb4ab987323d8400d803301ee0c82552c13b006514ee29c84c70a7512be09484ae910f1d048db46eb839e221a335c2f50cd50cc63758aa506622712552caf5066a26a254ac397006528b6006870294332a9450c83d3079e3f5a50ccd8b079a36424f9cd8d09a1276e0fd81f90ae649ea4e7c08902e20fc24d2d05d20820f0c83d498b804246ca140c33516a509de4c5828104ee37fa4c5ce3d04f23c824c4c3ef1cc1258e71d8403212524d6892853c92673d646b683d11ea523b67868f4f04ee3d02137c26f00aa23b46fc49319c2638241e18e0a92170ddc1bc8a188eb33a2c3ac8e82906f3fbc8e4426380aa3c52035cf0d1e9e09e47024065a0a24774759405584da242c03280550d7a24c4032824104da01ac02a85db187220dc48f8201000e00243fc826313122ebc93383a706a2481a02ac06504da24c402a8241054602c441b8ad8926320dc5e04917a18632220cec2f5033920de13688371217046c03246a18e861a82481c9f312e204344d2425f86d21b5412f485b8b32488241bc06504da20dc0578c3924b920de032826d0b3230e412085e310b617644818c89106e4424231490380ca09b461c940a90b701941368c39144216648fc92930ed6177448185af04c51f7e212843b16bd1b6636a86d919dd09fe36a836884e31c944984263963a09fc7ec8d93078a3f8207ec26308c1019603280fd04da43ca0e1c3b7252903f613680fd289209c40e1844c84e3106448580fd04e24a4ca21806504da08fc46693c113b615cc3ef898a838709c43a6890b01fa4a4c032806b04da131c2629369047e216c20c8f05118223349e093471582166c0e18a3490b709c426380650e9a07a4035826d019e156c9e089170b36216c380491780d20e3c1c4903903460e5c24e41c381fa4f6430f848f03850f8637f838e844716e435f8689044509c613680fd289209b403280fd12160f84a21929313b6245c9e08573176209c48978c8887c3242c032806700d209b4032804f01fa01aca21929313b6245c49a8963278224cc2b985770b362e1c59b898b084603440678ba9024600cc02482f307c1262e0328bb11181258e718827f1fe924d65fc827f198524ce2e390d8926317e4346490b80ca09b497448fd8db64352138c98b12620f0c71482711e3123460b7803301e60da209dc00f027521d6870919c8fd72d54573865116a50c5618a82088bc707040e880d28a8b15d4100421b85ea44e2023c0470435019603280fd2526258c2a287eb0bc63ca412645e387322f049468a2101aa258c035826d047a0cdc02a85e3070e090c226885b0e96241a2f1c3990da2178c8e1830f019a1d2c22645e390ea0d44969918880cb03f45e0928d01aa4a4c4b1806b04da1fac2a29327049a178c03291c903a21e74226885b0e961522032c38723860194100800700164e941de40658ae615dc03283bc8bc709b40358bc1225e)) (q (ReplayFast.packedGroup 6 0x350674d829c9a7b0a5c8184d199a323a9c80d82e91f41154611582371ac10326064855085ef156c1ac412596b20bdc0924d3ba5d61142691ca3f1a46253a69acf8509023d9241bd28d106e3352697c0f1093d2c0658090cc9a5b2bac59d836f1419348e15b8b509a3f3ca444f90ed05393476017932b07cd346e01792569a33346474a82f11f75346617282e71d9d1a363468d129a2b14c42ea475f8ebe3692689d377228a03ac1904d0d9a8e35bc6b485d31af10a9614e81c7039a0a92685c1c7037e068241bc115022e20da1f3c29f113e0a7439687271d3603bc1f34d099d361c2a680ccdf023a3d84077832099ff1cf49124cfb8e3a4e1a5d0cdb307a641521bac37517423e521bac3751f2933de305884a99d341f482183d11b8d339e4e6859525692c060cd8195006524e658084431271337e004931a86bf00cc1af8a38982f3d841904a67896a305a4abc6cf2701160e6a089570b060f4476b817f1ce12996008934083ef060c0c281f692af367480183d1203d1f765338a648c8b1f745b74363a6ca255c1b183610c8a50a258fd19b163d28ce36884ea843f087c5194cdd812e031a66cc4711546305a54aca9505b1335e55a8ad30666269a5bccdc91b62105c69c484f85de0422241c84f208e3b4c2418eb8821304246b8902f0796415227ac6d309e927660cf917a9397272c4ec8b791ca50fd620383f51ff9334e534868b1501334672f83fb1c9d333e66782ef05c63a4a667cead05c23e9a445c4a7262d030e7b787028183222c06080c31a6d333602a8a7e817f381c7aa80bf1ad9332e2db832499932be42868417082a4e7a4a8c39725be32121dcc3b9077615ec8a948e1898a0eea46fc95111be2382662c40920ee12147664adf95be244224fc4b7093d32fe02a899487830f046a74cb9a6620a1a65ac6f50a7d32c625181a8995f50c47fc86e31fe1289625a8a24995b3ffc80983fb203109e602a8278994f0f046de419d8986067493e42799d1a39ec13c8dd6988f022c6234125824a241248dc89715cd23ce4798929124a22f448d4bd997b234d24a8cfd712a2362a042c08507e12c760e68b1c994b06fc84f81a299033204651cca3082610547f84ca39c661044717409d813202744824ca18da20e1a64fc1a91a4e1c2264dc9eb012e247264cd2b726ca43aa044d15d26ca022264ace3f1c6e401c20b9002992715dc1004c9185ce0bc47484c8f8e4a16f2645ca2f147a0dc45274c819fb23f5420b8e2698a70e9c1924c3580b6261a60bc33b08e12b7e60b88f6864b0c9456f43f7a5aa02241f6800f07ed16de79485b6985703cc16c4bf18472161a5f4c68d063d16de7f283b917de16dc18f432b8d1a0c6a192c32513520cac56d4ab9815e529251cc0f305b5262e2049006912f2d541bd8a088e632d4c2e48b508e1f1294782440b890240020c5c8970316102c827840f1c9918668cb859d147117160b880888ad315a400d458996c22b4c5be94a1168110ce2198dc48b07160c72681831bb9160e0c2817f1d6d13760ae84dc89e307144c5406f80de3d32266d0bf01024baa130c16f04c1123636984f084e31cb413841798ae646a2079c0f317e101be30c8f4e807f1dfc01f802b00de4af47819243023a131c296860d066247642ba83ef285d01be01f802b091a05e45f4807101a2033c01f802b19024af4781806f248600f462981d3099a129c98287c3173e0c240c991d9050e15d413544cd957205e601f802b02f21236781811c82f30cc41a18be900e20344067803f005632048f18f03279601bc921803d03a647648d8844f0b1215d424d84d11e261cb439892eb186a2e7c5e0817886b30d642e2848d099900fe01f8be90ab64af48ec857507de03e201fc77f260600fc5f484d31e064af49a984cb00e232048f18c2b217e00b48ec870f026e15d42bb8339097e1afc60984770e922e7c0b694290716160a615c03f09a63c0c95e8071005a1c3c85183390f8500fe01f84c71855321e3e482b8989f1e344c34c2b889a2fa2609c7310e461afa55cc07106721c3e78192bd17d200b487991d927963d842bb8ab8855b17c4855403fa57a00fc8ec857507de322201fcbe909a23c0c95e83430bca01c40688c8123c60cc401690f323b24c0c9e585890aea15dc7f282d9007e3b7c3878179050a09ac61591a7055a05fc79841798b9a38c47ef8eef1e363e6c7fb8c131fe900fe95e8be909a200b409b90f31e0603448f1839b007e428c14282550e5a05e49af81a88b9b1734627470f8e1e3a7a3c6c32f26a1188e311878d08061054758421984322cc2642c5ef07d532065f48c7da6aa319a23ece8108fa3a1a01fc03f24b12ae606880cf07321a2455c8b9f18f70bcc16d835b050d31ce84c863f152b03dc0798a9505ad31be20a8f8e98d317bc1f84c6798ce38248c68f6698cf319c20884131c29319e7c584151c210c961978325135d2fa68ec857517d12bee3a486be9393272457d8105143521de55182f48bdf17bc43b4c5b8102476c85f4c59820a053a2f9c5ef0be6050a62bc6b72151314e0408309217d1ac60f291a686630cc44c3945f149905d633181748be317d42f886b0984f1d342264a5b8876109452d45cd8b9a309c5c34c4f984e292a624c74915551c163a48704988f4d2461842ad855a2852032c065207611fc8214c438a52) (ReplayFast.packedGroup 6 0x99c97585bb067913d607d937708da4a34386446d94424a3407d846d047a0a1c01781f509ea01cc66f930724ae07940d391cd188e1df429c853319f6287229cc1e5251a156c0d344f5906e45149bb868d09ea28a455844f5850e311c078883714424a3419e92d309ea14e2346c28726ee311c510833d25a61a34519825d19a111b607d846d00e60cf41bf933b19be08f45cd86ee88db288494680fb048608f419e8d13284a11b2121c243239202ac08b4ab19a260cf254fcd451b063edc1e88faa862f0c5c0828cbe94671d2c06149918e8e2ac249ac055151123769be828b190e1eaa07dc24901f5214e38b8770884b10ec2128a9e906b1d244d18a3312111f9e8bd9197270d16ce2d991088eab03940ce47398c022e2229ac1e1135112e61858a9488f313041dd431780aa27aa14dc4b901e909ce6ef8e8081f714d463383170a6a03ec3848837047a03e40a380b705360df48978e3f04e50a6e861828683fb05fc72840fb862e4a3407d83b5281506761cf80370ea900e61458039132103ee18b8a21251a035411e819d03d2131c2b0855b01a60cf449a84ab015602b423681f3003603ec190419d862e288494680d5033a14d463384ab047a0e3c1429259071607f4261833721e21f9c47e827f10a611e20fec38b067a35c402b81fd106a1ce2105c5a50415067618b819d070e1b4429a91970956134425a8c6700aa33345458af90a1a186c46e419d862e0a6c35d81650a6a465c2ce86cd033a214e00a8bcc85370e0418b8a21251a08f419e853508da0a6a18bc317251a42bc29ad35501a9127e2f792e088db1c94187917b17e50c5e23686bb062e035424f87090a6a16f61be8c948a6b03545df849f8ab614d218bc46d01aa0c5c1c783870da24d548cb431788da1aec35680d5251a07d4142885326aa11340f484c501a60c5c05585bd0f7d11b626981e901a602ac06a84cf251a156c2b08c890f7e4b54423846d093d24d619e8387071e20d43804535926a14d22dec23d08ea336447e85bd0b3a0e2a311c6370c4529863598a1e8e63036c98b45cd8e62173451f454d971a438a2a4c54d1eb50efe2a483be857f0afc5734a1fa5964c5a3bed28f0efa13d250ed1650efa030a4f2cbb1285527862418237189517264f289e1143e172450e47a587561e9234fc5c70d3d0fa65308ba707d1103620690e090ef21dc1824c9385aa0b5c245c00b1925102e245840a99433f545a28e9c98571c04650870881b315cc06c459391f20bac42e459181e630aa1b9cfbd06e6387a2c6c5930b1a41542c890528b1b162c2c6427384e6401a2c6c58d20ad35b66b68ee3006a37aa235c46b1d750afe15f8a089bd73d4c6b692af1eb1379e7c78dd104523c1a6f1c3c51d7d377e74583d11a8d11ae178905684e740146cb8ef304e63c7a1bec46b06f935166a28d85079a35fa6a2c3d3079e3eba3e0c0230f810df61be8a6a985730ac551820899a30dd44b14a298e3a1c9491884a90e05258e4b18eea93ff27fc7278e75082239c24ffc8dd20a6104c84248dd882e1054826440399a20dce201903486db0db41b94351a5be237216ec35105ba51e24fec9fd13fd1cc611285cd0e6127fe4ff8507162d22a645481df12b1174e7b58f931e7e174c74648a983aa270213bc2771151262e514898a880f101c6a24c8f8e06323c0614b9d973a36c24c5c98b1c8537767358ecd02fe40626e7cf2b00f239426d3cedd082a379a3d2cdb10f4a369a6e4c05515192b6604092c928910df61be8ad89b8f0204a24839b01992e5e6eb8e1705d2380a0eac1e303a908265cb82089b8301545414d33832604625e0c67915d52c7e6e08f8c89f334cc1188dec890312047e942f989f22c7a0b3c2f902cd2c6e006907508b92a961938b2e8dcf1cf437347378b1e1cda27cd19b09f22c6a041c26b1782020c55245bd819a16f436944bf823a4c1c25f4d99963a2332139c22904e51cde0118736993308bc6cc488b8d66222a309d0c31931022686180888433184c10c4bc382da2f0a096c74702590c5638e83148fa718fc3e942d385a60d9a581c069160509ce30d82728e6f169439b445f803e117a2ebc4490bad28b63a48a2c9b8b02540634dc19ece3a242e98f3c9b7b2abc0c281831bb10db61bb836d140d36ee66f81690f9d045e08b811500352abe74b8fc50302389225fc0eb097d249e16c82d701ee45721b9cae106e629aa492c05514d51106492843f0882249a492c92508862aba6cec20d1fc9366634b864092970abc4a54141845a05026c6cd991b19333e04b89f48fb3333c3ec484985b2212416b4d9b8e8618926cccd991d1e0bac7ae4d9985da0bbc73f4d93937a0ccc4594d8d9e823d441788e7c9b1703cc16a408d82d202324fec4f90a2627f22b6c67b025615b42594d89a5862e2269ec20f1a79361e10790309b03002c992857d268135f6377833c9ae706640c981ce9ae315843a74bbb80562eea6b4d00d203e0f0c8014d6780163cca6b2c30f06aa03325cbc39705a92e5612b8d4087d32e542e48b9683430fa40d04d638e963c126b0c2b1264d33a61e18d80974333a45d083cd079e374a5e9cbd312bd02ce8aa80b30775353e44f91f11a81347e7598ecb07a23542158cd1f1e5215cc15846359412141c5a640c18c6a44ca05fc0c1017d0a6e9fd84aa85274cd4275829b0525))) (q (q (ReplayFast.packedGroup 6 0x1b3c1ee812b09e613b45a584b7098a015c1d4479b9412015453f810316aa0e0459c815b0f36144c5a7499b8cca465a3cdcae7181e26dc50481d9158a0e5428c8b471692151c05484c7098220ac4cd8b4a8207282428e8b510e7e1b744db8a0903b20dac562860b0bfa2b9c6078103292e0b243768b490fd61c4c2638b4f0c5e45bc5888e631cae20f404d80910366055c259c7891052234c2618ca916962a84259410395ce3f8c4db81d916a22b144698edf044a02dc44788930f121e6c40a92d9253e040c0c781b301362d1c214868b033a052a66cc19719b133b63678cf899b30034123940a99ab40e494645a98b522d32668c52306fe4602434c0a302ba0f7c0c48793101a20c420f871510d132ee23f8d52996b050c1a14caf95c20f8c57b4aaf9b7a2abc717817f1d3932a6a27814a992b305c19e4c91815e30b21e6cd57079a353263bcb4f08962d42424c5991091221e6b391d689f71b1427d88869887129c9978073032e308a14dc63d05350c660f8934c826b04d418c4bf7867a0d0c11e8d0097bb28545ee890497e31c74392872d06e52fae37182ed15ed2f9e047839707320e6c5db8b5917ce0a2c63c8c6b18ee186c1618b3e97cf0e641cd8bb7011e2dc41618bc5195632a42c5861b0f4d2dc61cb839b15852cc65988586963b32bc7e58fc50dbe3f2258dcaf7070a27da550c3cb046e0abc0ce429784ae0a5c39681f320d5289679b8e8105d23db2243d04920ae121c75d45b9a13a16e23d1c0ed1a6503ee07d834283fb07f475d456981e61e8c2b48a388f4703cc18987a3003527c60b9915c93634664216498b93162dc2445c6ad099d21f6923887c84e32c74138831e8c0b123c3024859828a2652424c24124811cc62cb88588e5f1a2457d46bfa33a43846b046a5849245822e8cfbf1f5a388a2bdc599049246ea2a8c247007d150612380fa84fb09f40848f290aa23c22206d0cf241604ca1fec5970d66128c2e8928082d308f41a1400d82d200346408fe70a6214a437986f90606166c5ed8373819a14fc92a81aa869731841f8400d801a0e1400b8afb03910d2664889b11d4505a600683850696451c3a48169003109ae57092b115dd05a61c2834b228e197433181690af61b344248f7f0e921c1c27b8325081a065c19493470e8e150400682870c2e39842118963175e09ac16f853315c22ad456d855707220d2430582ff229909ae1b9861b1f6a38841fe8fb082d30d2c1929147081a0e1487481690da21bcc135452f88ae1cba135c1a90a5e0a1a0b4c34b228e1d241c286630cba161c0e5800d064a0934874826b02d2337c66a8ab284d70d2c8a38749070a0a1c331865d0b0e072c0068325049a10341358f7f02d6426c84c8cd51acd103632e86630e920e147f49091050e1bcc12c8b1a86970d2c1c290e5094e34521a5c19709a600341c287490d121afc331834b0de63dbc206821523621752206d09711990d2e00687490d120d2c1cc8197019a41cc2068a250b6d177e4dd8bf715d5036e7ee8aa0801b0e1400680db0bbe030e3a485d90bb6030a2efc38501b60726872819709a507064f893ea81b71acc96580db1116175206dc531143d005e38e8016801b1664006838521d21792006d16b22c2002c00690d301b500361c2800d03920702006c7310d4a0e140d486f30df2033411c8e5b0019036e1c280db0e92005c1c284f11886065c0ac93f081b70e142788c43032e177c06d85ad08ee2faa2e8c6f90de60bd45f8452f99be09aa06cc0d90b3617420cbcbe70a5e065c0d44c538e022e9c36686cb19dd065e0cb8be70a5e47842b181a298370a6c0194be7a3c2158c3a5852f17ce1c1c3668d0e97cf14bc1c28c6701022f9c6298c890e9632546308d2f183532566298c890e9614bc64a917b196a49541f54c95a1d60332629c52f1912129c24d8c610e963026875870097e72b646334bcda892319a5d8c5e301f52e9e47787008b6f16dc9054b9b8d6e4aaa5c6d039007d29962bb857314ca4c9257fd0f125be4a5a558c7092422465a26fc15d09bd05d6101808f02e92a6e27b82c8952f0f7c5cc4a338d1249a2514c63301c62bfa0a6c129064e05324c8c0a10c160abc2eb4151825605423d8c0a321ee057c3b947ad87623a0a3bec03f01a91ce6263844c8ddf0c6c31f85868d77314c198468d9a2232ec60446358d0e1ec2301d36f190116262c48a170a0e2df22d4c635294100e62d480388b7b33b45ac45bb819a0c3c275453985d248d225fc393164506260ed809703110fde301873886a3357c6f3427d9eda35e41e88f90848712fc26540fb84860cdc07d835104fa502c2628cfd03ca0fdc644427d86a203ec12183370d761ab4a0584c5098e4cec13e849f19110d4607d853906a2468438485bc8a7303ec1a8823d050e4ddc62391a101f10d4612180fb251a451407892bb23421aec356835118d203e229ac745132114ce29a8af089eb04a40ec8743152d090e07d9129048511b60408bae8487090c06a426783d22a6a121d40b01f6090c039846d005e08048e4857525c214e456080f88487099c12180fb067a08f441b93770f59099e121847908f611b407d8225016e08f441b837d04ce01546b64267876e099a23cc52b0e11099e1be8a7f08f22172121c0fb251a2884121846d01f600bc1008575047a288495d937709ea) (ReplayFast.packedGroup 6 0x413c0c181131ca103a61238db11ed602f472840619d7601840fa80e9179e00bc35b84a717e22fda074c2471b623dac75d8bcf0a82394405e802520ae401c0748fb105ce24da074c061004a0a1c03acd1b094a2ee2030c02f1ed601541238db1047a00948038bcf0af248846938577291e150472880bd12320b9c7d890a501de0b4c19b8d131252340432890e512550096012817b00c20a1403a823d01d23aec9108d2714f60e3c1c386d1284a451407587e681d301841428e51004a05ec0c0904f07c2018498e8db11ca201d47b580bd00aa0a14012817b179e415c2a0891905d24e2c7d8407580c24c746d88285179e15e482991fd03f607e49288ebb0aea523c53d8009051209a47d89211068a14e43e687a927aa3bf44f48cb480c301842a88db080c3394400f804f1e5607bc6e7802502f615e482980751dfa08f47b58237017a01848d28d4b06162be48168fb1033a038c0748ebb2092050e01790b480c315e482980751dfa3dac11b823d1ca202f400f804f1b9e0094144814303e20184a088af880c33dac05e801f0bce01820f8cc870ec9050e8298f6b046e013c79581ef23b61c2c0a18ebb005e3a6c06e8f290a8d050e487810511e101d672885791ed6414c11885a5006a3cac05e88dc804b00941238db1047a3bf47b5857920a601d482b8cc71ca22ee408940759ca22f3c012864d0a823dac02a82471b6208f477e82250af2414c05e8113050a020448c89eb114607c403a807b242240dc0a1915912520e0c328892a83e3007c2d2803503da027c3b690bb0ea24f5495280dd05120bec16282dd1f61044e00f80bd00aa3cac6e78c630ede027a012c57920a639440128ebb23fa00bc893826d050a00fc7b5948f1e56373c6d880bd003e027c3b690bb1032318c77e8a651f625094916904f209211fc18c930b006e12b4284902c804b00fc2db8fb101c63944012857920a636c40f8828503f607e42ba8577291e0024005826905d20d1429c87d10f021fec86d8113209211ec26f916283e336c42db8fb101c607c472880250af2414c7958dcf1ed6015411b80bd013e1db485d8c631dfa09441448d4b0a8f2be42a34251a0a63dac79590bb18c63bf43da8055004a09442b790330bcf00dc794902c8b6f39442bc85e725d207ec53d8f2b1b9e3dac02a85b68bcf39442bc826d050a3dac7958dcf007e16de0f7802520a636c411b80bd013e1db485d8c631dfa190c88c904915f21d5481645a9a09e401c82b870908d61b8c50143a3a092121c1d180e517d916164ee89e3121d15e612491e48a8f067481645438462190228acd451f6e0f446a28d828a07008451444ed89da060c0bf8e7289db390c0c0902089bf12b425a9313205913763ee8a56896f2d7c7c343118c66163c18843cd9a3e29c468f83d307990f061e083cf1bc50f061e08d508623196c4398884808f0c4402344b390ba042417888f8893f45149bb80eb19b5126e7b78706880b002c99243a9a17a081218cc3a306310db628184de86bf0e5c46841d183a2127a18ac26d06d9026e395809a85ef1d2c67641d583aa22a2096c1e302590b4e39683148527165c3e94235882a331207bc0f718f5069e1cd8c40829b1b54169406585ee0192081d3370525026e323835e81233f8c76f805514fe2d440488b4715ce026c5a681e9020605345048cd519b2069c5aa852d0b0a19545a4414d9fc6026c76f8ac516a22d340488b471186203c419881707be10a405485430c160e544db817b03b20574283814d0b523dcc3cf84dd16aa2ce4091812b164611643a5839716961a442db84c1114221dc5d8414d8852101204dc05514fe040c04887e919fa0a1c861891b12c502460818fe3136e2d4402a8a7f1dbe2d3c3a3809116aa3364504809b0d9e053459c8ae7057e303c4d88b490a4a1fb44158b5a82af303c573414d80aa3f8c53f809b02064d949478edf01222d5466c8a09136e2d3c0f08b510e8e18bc2898557107a1e240a6825b059e3d5c0f98fef24b905365738b2322d205342928b4881373f8c76f805514fe02445aa8cd914122d345a784fd136e07845a88ac50f2220e440689ef168d02467f1810300aa29fc76f83a9167202440f286b122b607cc04d8cf1106e04547ab825b050d026e5e19257251d024657389b7169e282445c8b530a2a303c36e889703c22d443a38ac50c1618bc2fe916f1622398c72b91b5046a20f404d80910366055c38984b316910ea65a7862f0dba0d148b88ae71fc626dc0f0810316a215e45828a0916922f0c2138b4c820701547f18a7f02060e145aa837f16721b1c5a8873f15ce3b7c66a836b158a182c4db85fd075242bc25b8b470a8e10a424d85171692131c5a987eb0dd2222426092f70cf62d2a24dc6c70dda52844478893169a207c40a922307ba13bc22c849b1d522d2225bcb5100aa29fc081838516aa17f41bf8b390d8e0dac4db8b4f0c5e17ea1d4cb5100aa29fc081838516aa17f41bf8b390d8e1cfc1b589b7158a13dc3768893108220541d49059169d0ea65a88523168e230c5a6410386d626dc5a8805514fe28240ec810316aa0e045738b39181e056c3cd929f0f26443c41d8791169e0ea437f852b0a422d240398b4d0bce2fec5a58653098a2d4a1d4c74b101a28240ad8fe3136e076456283951dbe358c2118b470a8e02a42d492230eba)) (q (ReplayFast.packedGroup 6 0x13e603d8590855b01ec15644ed80f6362a275c07b1ac9020e03d8082834301ec0d044e180f62c0226fc07b14cd00c603d8030893b01ec51c447f80f631a2079c07b01e511ae03d85f288c701ec2f840f580f603d2230c07b0bdd117e03d8c84880b01ec5cf43e180f619aa1d4c07b0dd50aa603d82a8843701ec10d43a580f6241a024c07b00910e8e03d85ce804f01ec01343a180f614fa1cec07b09d50e6e03d849c873301ec230434f80f60d3a1a6c07b06990bd603d82f4859b01ec166423980f608e21cbc07b1119073e03d81ce81bf01ec06f40cd80f60332019c07b00650e5603d8c1a80b301644db4351a2c60cee03d8aa30675057e1b781ca812718246da815f1022218441480930c510d160ef920c8683249c8c242cb859609bc4f540b580f64cec05a849c867301ec2314319904e171c2228852857b002415e42df815e091c8e442dd847a07d40f9816e82ff0e04057817e85a7499c106829725d50b3e29681a8858b156c6b442bd802a2e52128cd87215908c602f8d488383171c0e0422b80160b3c60840fd86ea03741be40e780f6039c15180fc83e3089401f81f1045608c420a8350845707c4115823704523bea115c1f11b5e08ac6ae4231846207c4128822b1a6109466a182319bea07c60f88e1303e20944637914083e309448a0823103e23ba20a4c63d029109466ba8d6f1aee07c620a84f881d3006c12d820080fb08f453281fe80ef3d8c6218d271fa201dc1428e491ffe07c46d480d5017a01f47d582df126d01f68d88d27005e166c31f93c503fa426a03bd1b1044a3c9c0748e49208201f46d4911f017a2f2c15e8ef9051249e481f8c05204e4c9c12880770315094603d802f0b36129c5f88cdf182101f6125807d207e0aec77c40e99e4e3f448d882251c92410430f922904963be46d48035051603a417d82fd21363eaa0fed05f0426044a0f8cf632362092c123861f1fa207c49608faa83e301f48d882471a4e00bc2cd863f278a044c84d41ef985a0aaa0f6c0b3098a11520e5ceab1bb61054752419d8102247c8ed8090830b065c226417f84aa1c2c393809e82df09546a74121a5321592089c25d04b6309207bcb6f0bfa2daa072c39519ed037612a8361038e21f204fc2550c920d9c0b781f30036083c6a0408f94b6294203dc0f707360e5c03d93310d1a2f3a03dc0dd013e16fc1cc80e5268e451c30d8c13187a023c1cc839b18f201ec60c40e581ca02dc06e809f011e08ac6368bf909c2330a072c0dd01ca027c5e7811307860e641cd92e70b7a010465b411387360242072c09f0b7e023c101839b049a178c15540dd813e2f3c1cd855101ba2ef41e8809081bb154404f808f051616945e7858f073a0e5c1cc839b0bc62d645b88bb7058603745d98bdf178a32343de40dd813e16fc5e7808f18be0f4405e8be517cd027e06e809f179e0e5c1cd8cb90d1903765e78be31a4a03940bf409f81ee027c9ab8bcf073a023c39a872307320394089812102fe0a140c28be5187a1054104877f188a34ac5ef8c7901ba0bbc2478079122906165fa8fad195505fe1cd94488227044c5ed4121811e0e641cd82fd176d044e1248340813f4d5c04f8c97179e4d5c04f8be081ef2f8c5e740e98752319204fc0e518662f3c1ce808f07320e6c2cc912924421dfc1428bb716b203a403d809f05fa31ac5e2828b017a24ba04fc08f193a31b404f8bc881d3023c8908bf481cb1dfc2f1409f858a117a03dc08f197a32aa03ac6f30df2072a030c0ab1eae00fa029ccd5215d00962768eab1bd2061476c40218af2414c012806100ea0084029809f04da0e94795803f067236c417d830b00f63bf204fc02501d20184803857920a643cc929846b01c90086010805380a603a475d8061004a401c172846b1f624c04005939480a7027c6d880610af2414c7b58237145d0086030803f01d23aec03a8061004a401c2bc90531b6207f4010897312da0b9423582311f624c0489e84051df900860748025200e07f403a8dcf02423aec6d880211e5607bc03081130d6e0bc407b85a913ba27ec24b80530745048603083428227018489b905681ef11ec1b1848681d301848fe8075004a0a1a03dc3451b4a1eac85c913b0c2640da03ac061004a401c2bc9053013e36c403d9127291e3dac11b8a2f05ce01d47d8407b813e0184012857920a601ec072d00703fa36c47288f6b046e02f42c2407b9d7601ec81b85f701160184012900705e20b94235948f1f62494c35b863f1736060c0b0849901ee04841f8409f80c200fa03dce5100f6027c7b58061007e36c42bc9053046e28fa04fc55100c2394401290070af2414c57c80e51d7647f4893826d291e027c0bd81852342413a04fcdb11ca23dac05e82370aee15cc00f809f0eda42ec07482e71f6229948528efd05f64cca074c9dd121e1e748e440e59b6239447b580bd1ca20094803817f01fe36c4030857920a608dc2c282f105ca11aca478fb124a61adc5cd81611a2a1722030c1131e5603a412380610af208f477e8f6b00aa089401280e48307128c5cd40e581fe401c0fe8e511b62008482985a5006a07b40c1876d21764a9417d90c3206e0e8403d875101c603943ed8fb08307027c03d90c3206d044e07482471b6201842bc9053047a3bf42d280351ed608940129007049e0a2c60e861f26aa) (q (ReplayFast.packedGroup 6 0x8f408d812700d61be431c865d05ea015c15e819480eb01ac2cd81270de6046c1c280d7224e0a1c685807503360d0a03ac57d00ea07ba0cdc4631459049e03581270b364cac2ea4127824e0e148b990910545049e1c28127050d065631f865d1929049e06b838502360aac0f9806b024e30fc07c4127870a03e40d485f726120d2a08dc11b00d6049c1c2802f26120a1c6309358830b003435b806a824f035c0cb852e823700341c2806b09e234542cd86b706864aac92a833d047a06ac190406b824e046c06b806b2892035c8ab8c028237035c0358bcc81331fdc608406b823616740c2811b013201ac8bd9268830b0264006806b01ae065c0c2914708aa259c7a38055123e164447941858132046c035817b8e92314a08dc1850a523bdc730409981ae065c22b806b0492091c08d80d7032e259c04c8f831d0a3d8c5538f81091e10447be853116910266035823d0132035c0cb817b070a4394269417b81020724a2440998d7a01ac19b87490236035c0cb8099070a07d487d90e51346242429c86cb047a07cc64784df08a6259c68c817b16b22f020bdcfe90fae094204cc749032a01ac19b811b01ae065c36e817b048e08f404c8c93033651240fc8457154d07e6768858d163e34342e984111d023db479b8a250a05066e2ce829f054602c455841958da2529a04cc6ad00d60cdc08d80d7032e324c04c80550102249422084570552346204cc06b066e324c2988529048e046c06b819702f602640ca84b512ce295422b82a0813314c408d80d701310656239848b08e1026633c8aeb12a62e5c04c82b2823707e403580d7032e046c1c281f5050e08f438490e5134600bc0cd81951a3636ec5fb8749039228720fcc9d9002d046e06b811b0e9207e487289a31212449466f86d10d9a09a41f88baf2892202414f41f9833e035c0cb84570315072614f8453131d046e0e4819f22f60e0c03580d7244220242bb93c5067a0c840e68bf280d7049c8fe812702360f541fc83ff0e92049c1c1805503f207ec004857504d2242c13c826302020d0c03543ff87f20f541ff86f700aa319a1ffc12707f20154380852903f207ec004857507e22eba1fcc12707f2035c30e43f9824e035c0cb8a89123a289c5458a81086a26521eac9a307aa342c385812701ae18742b743d5824e4944137811b13b607c45134127870a1c241c280d7032e0a1c30b8126856719e4541414f9a6a11f47c240d7830a079406b80ab031614a49a540fb80aa247465f810703b20acc1918055126a143c2a9883d10762a2c3c4910f133a053c027928d02f60dac23d808100aa0df4492842d14fa459436882d10d3a492407d42b38646015465f8935155a0aca1ddce690c3639aa10ec49904390c76020831c8347148c0b681e703450e961dd83d5074a307c2088c1487ab0e9460043bba6aa30341d2c3a51a2e105467243a587760e949aa841519d50eee20b83a599ea4d542098d20863b1134273855f0749026e392809b06390de602d83450eee052a18cca75164229ca16fc40320f5009e01383ba80a730dc0298b8e812704ac04941a183ca40e40d042d3819a1b3c22f423b8e7e4b32118c39b0056034a0bfc77f1762179207bcac900a7014c11d8a0d00e618dc5b58b6d169203dc2e38a1f1b4e3ae207bc2d31376076407b8a8316d62db43a185df1692171c28d84f516ca2c940d8817f14860d0c01f823082ff02bc0bf8d9d081a232c5d842d396da2bac3378b6f0ca22fea11dc05301ee2a0c5b685df015e2dac57591c9007e1dfc5a482df19b2171c3378b6f0ca23fda07bcb6d0bbe2dac4dd805501ee2da40f08319169103de07b805516da2dac57581970cde2dbc32885ff1f2503de02a8b6b00e618dc3008e8c80a72dac5758053150603dc50680730c6e0ddc0e5838f070e1b4411d8b69087e2dac5b487470da226ec169869d27462c92169cb6b0c0e18b211dc74900aa13145ab8b4916ca0b343d640f780a62a0c02a8b6b15d6079411d8b69032e2d245b780f708761cfc1bc8b570c1218a4898886b16ce20540b68523098a0d5c5b283b1205a418c1fc841c8477014c5418aeb16d61d1c02a89bb169211149f4883d0f660b4c52185cb00be0cbc11d42d396d62d2422289bb0e8e153c05782d307aa013c8e443d5a47e4f845b2906116490b4e4dd8327164a41842654053815e2dac57589bb00a62da43a383d508462d249f4883b10e20b4c50691c903ca3bfc027803f00ce01a45c68b3b19b20e6c8a4803316de191427b81230d8e2a748a182ef08010b4e4dd8b6b0e8e4fa441e878927462c941ff8a43066e0b4a1ffc05f065e31621eacb6b015e2bac7008a0d00e618dc5b4874713762d2422293a3164a132c8308a43007e017c6a84053815e2dac5a4843b00a6380426287cb00e618dc059877f146d014e5ab8b4903d202bc5b5855b098a2d9405983b107aa472401f80690736014a1eac609087601cc31b8e831d823b141ff84110c3610743fe83d48b6f13145b245a98f722fec65d8d548b232a344ca8a8b0afe29da184c30900d916160858bfa8adf319c30b8bae80f704140e5404780f6011a14dc07b053515a603d8bf08a8f01ec2b440fb80f603ea2a0c07b1ae5036603d80d886e701ec1b9453f80f615021abc07b06ad0ff603d83fc8a7301ec41a450980f616ea1dfc07b077d) (ReplayFast.packedGroup 6 0xf6402a84c314fe02cca2588de87cb0f6402a862f1512013c09490832896482207dc0af0462060414480f707ca0f6405791c900aa2a4405b89eb020e03ec02a944b07fd0f96040891723b50f6604081510dae0e3e02a8a7686fb1d0c5454353807e019c26d434b8bfa1cfc328835311761894389834a86a7194438b871521161a6a1a5c8630dd10c76328869e838311140e043198b2e177218bc63f039219ca022c4971a0615f41a9930f008a138218ac02f24590b2e3af8884858b16642d785dc83f7301c70741b38c4e444c66e41a180e60ffc0cec34b1391064603984708303060402a8025032214cc5788af30c0210cc5744191804a060402a81910c5e11347c0419187ee01ac3178601115a28544e18191170106069748025152206740d0899514d600fc0278a8b0e8e060403589eb020a4e8c2008a770246235a0c0c1e11516515441d88710e8e29fc0338069009e2a3c5c885fd198227ac0c0832714ee1a240d984270592208c3768a8705de2a0c360852714f21e0a0d9c04f05d6100409188a0830306047f541a1804a2a220cec0251512009454892e9009e14d49b7899503c248242ac8123107a1ffc5458a7f151a013c2e383d90ee20f6c1d7867726be328a09fc1b3027e13620c0c04f2412459c0918105080a40e44f54049a072033c47581a0804b4ba448b8315007e07a4033806903f60df41c7826f13d600940e281c70b8a05c402481cb0302041418c8a6d202906064d0899f133100960fd8315071e09bc4f5837d033a00fc3bf818100c2490c581933d03960b141658025062e0c62162c4f7063a0b120c0c31503f60e3c3bf8015030231fc1f280cf0a3e01cc245418183f60c541c7826f13d60df40f4877f07da033c1d181cb004a2abc0c082e106310fb62a68a8a87cb0fb418a81fb071e09bc63f80cf0a764dbc1f241fb807e019c03484b9019e07ec118855b086907ee29684c703f512e699e80ab097233f49a544b9a67a02ac01f9039062a019c03484b90a464d2a25cc1e90aca42bc38d87f718e912d62969288833b06742a4448b86fa072c2a687c4862b01ac18a803f00d2019c1c3817309161c340e482f70da207a42a2803f00d2019c0b983eb16060d7c0678e60891701ac3a5848b18564f042ba8ab918fd122e18a90c30dfe03e218ac03f00d201ac3a5848b0fd212e49ac83150a5603e218ac315007e01a46fe431580d61dfc00b870315f61b4425a831512c512e601f806900d61d2c24580670efe27c49e0859b08f2005c57d84b500aa0c5461785df11d912d6351936f07fd122e0f4807301be033c387448185da0bac5fd4181819e03440798fa30302386a23ec9bb15d60c9c592447399422d1424044718c6e0ffa0ccc193033200ca236d147067a3202150c2a11851118e19c823984721772229c74902c90c1635c86ab0609110690c923c88531f7c5a8835588522d1a1a6c0cd06aa0d3206bc82d01ad10d60f29148886323ec4e8842b120110b60e38ca4883b378475984151d990ffe1ff8ea084d30d74134440d8b5e1cc2205c2bd26910ffe74c84151bb10fe632a8bfa82a3015454583f9197e187485f8289007e316c02a8a2702a22a2426387cb199a03dc9aa90c300be1e920a8c055144e32fc0f0874707fe108ca2a883d0f12102c0a8861d217e0a2407b8cbf099a316c14a803f00aa333402f91c9246627aa0a8c055144e0fe465f84c3150a0544666440b80aa4f8a201c05515150ffe3be861c87f3015430e921518b6179442690c308060d0c7fa43cf80aa2a3a1adc63305d2264a1a5c34b06b625e2150c2a1079e329a1ead37f149d0f264668324874b2f5452440c5825603121ccc21302690e0e09581df00b610c43d8437388ea3f94878435b820e04344d5434b820e042c4fc423180e60794118432183d21c7c396877f01a60744644430f984e1182186c7250d0e0efa183c7c718490c1606686d308fd0bce0e4816085671b7c37290088543410c81783c91b6500ae01592950a82046213cc6630cba3f7434e426396b2095449240db945e277c1b78a3c8113166c0e4863f01121b4416d8bab00160054648921f015b0a1c1004089811202b431f82db05ae2eac00a830f1922036c99882a1019902b605681bb039218fc1b3828705b6002c10040ad8c7e07240568c73093a0c34368803306b64a3457e803e815b09e405681c9050e098c35b833d068607cc82f4263839209e414380ab0c7e098c06d921f26621424150c6f901f109e60e381c904f2457486780ab038e060c3df4279839a18fc13180890731098e64880af097102260e48183011203e20fdcc6700aa180a0fcc4d11336132a0e4c1c90dfe1bec37a81f900aa03e40fd838101020b1c275860283f718fc17986ff219e0b6c00a854a83f31bfc63341ef88fe03e20e4c63f05b2002c62a83811bf906e65428a89151a24741838a8a8357102c0e5419580122e92035c06b032a319a072c3a501c902ee1d280ba83530e940dc419b874a1d7208dc3a50e31035e1d2884a80eb1bec37a80cc80d701ac08d866500ea01549b780d721fe19340cb8441123e2a2454581c11329046e0ca811b00ea01ac2cd8c9f0df61bd41b94195823601ac37c86f30a62166c1b94127a28e453a08dc11b00ea0204633411b8a521cb438f845f08da01d6006806b024e14c4182807503e6))))) (q (q (q (ReplayFast.packedGroup 6 0x23040dc8a350b36128c2b4906b0b7906e64ea80611cc22acc9729349118201845ac82ef146e4f6421e895a80c307840dc806083c3275432b81e111821f7c20c89a519e6186c97281e5919a4d1a0f0c35313a901860f089d525ca07947f284cf04ce275499e806108662ffc1ba838b078d07968a388c083c323040c589f3228d06e62a889d482fb05f4223844913ad05f6480844511fd00ae6b3802a829b186c20140e79f2600b4972814d01020794a2492e5005a3e4c0a6808103ca024401f824700aa1dfc0278067151641c483f80cf01a239dc073893520de104c82b40e79f2601545348f9300aa2a2c83890890b8e32fc6e488ef0c42039c1b58909079e06e449240e79f263c2c1458f35051a32fc9f4883b10e220e40f08e7700aa34a481280e7024610040cd80ff02fa27ac035914915360f3a0a6c03f048e1dfc972802d04721f0c0a681e5a5d60c220a6c2390d2600fc123877f25ca07c47c98f0b211216940a68f350516079417d8fe5119a081c85d8bef10a2415c988906883cb3e4c9728f0b029a3cd4145803f048e1dfc7fc85bd268e41c483f80cf01a20a1c0f2837f09da174417e8abe83cb053479a8f93007e091c3bf82391ff216f49a3907120fe39dc03c828701a2033c03392e51e160a2c47781f503e20e8c5fd81e50986095c1c583ed0dfa31241df85e9007241a212bc8e906be0ea20a6c77f007e091c11c88ef0f863fe47c98285204a242412b85bd268e41c483f8049019e03441ba88e9029a2a541b24257850a07d4123802d25ca03ec7f282c7074e07f455980870e9a0dd447584ca847300fc0fa82471ff23e4c3bf92e51e1600b48a38fe509a2468c838907f0ab607e466b828b17723cd20fcd26704ae0c1a0ccc199076d009664083d50cd2128c91882f30e3a1c9411c849900d61cb48a3882b0662468c34883990dae07e41df8d63004a0e04199842300d21e0c4ff85c70b1100968d1936f0c02009457c43d587aa14ac8bd43d589a21a448a3407d80fa001c6c0436d9a72101c87c434ba16233721a4c1b7230d077658689fb161e2c4c362874103b90b361a487d88477076c04b823a83cb240c56440f7995a0fd480a83f3200d024e166806b0126145c52740939486293c2888a49149e024c26380f7098229344c38a451222077c39e8a2f0ca213fc02d8a3e81ef131c1984093949e024c2888a4881270d2c07b809309ba145c1f440f786da2934049ca4f059a079427b874d0aca108c262834b0a2e03dc52f898d00a6294c52e8a590bfa024a1b6c34b06da145c521436d8696298c1ea8a570d260eac2f292d68697293c16684c709ee14142e68a47098e05b41b68a3f149610ec5268331069628ba1b6c36b25410b364ef82cd0a3a293a166c36d1492277c2838519148600fc3068a3f148e131c2f284c10e961b3c166833111bd024e054809286db144c4ef40c586da1c4c06244958d661cc40bc85ad0b5601d21e4c3c90661122e1428d1c88ff2bd48598b8a88e30aac0fd4453a2d607c221acf691d023db4772813d1e6d011e0e28046884b10ac212434989020d22219c1e709690d86332845284570054115429b89320a6a0b5d2b702d6191c1b0442f8a8e2a52213d17b0c311096283886887ef0c8c35d43ed8e922e9a01cc05500710a6e0e6829a87cb06f40e6849c87b314445ae4389888248e45184387871201ac1c3423b8bfa08ea1cdc947088a25221bec1df13850cce4ea855b19910c6622a8318863b113431781fa8633259c0fd430d90ea0e9a159c1cd0c950ab6a12818a84d3490444f42318bee3982107c129017502261228bb10d6a0c6419e817901124b4a058c0b12891070603981e5073500ce274847f010a04ec01941539da2139433c40fb8d1241aa05bc055151606e4199865100aa02dc0e08a88816f02dc0a880550dba4dbc0dc873d0ca2083c54284c10cde08c41b58a831516042c2e3831d02a6220443f804f00b62054433891d01f62ec45348a810c1610bc3458d9b132e0f14159423180aa083c54284c1016e06e402a936f15062a2c18e88790faa36da107c1b90ca21cf402a80b726de15b41d88a808373372405bc1b9016e131c10785172221083e0dc80b7098e100c21d85fd12de44420dcc0b7098e015436e80fb1b82060432a810b0756145c2128495103620844068867151629a4669873f0c1617f41d78add0c4902de49a80b703720604a0540b78e8205440408055016e47bc53b83370d1249a4a2440b18462083c0a880b121fe32fc19b838f025224d4191805515161d1c683891e8463083c0dcc055123902c61078935064601541be892501620f3c03589eb123e32fc08292dd123902c634986dd0e9e083c19181b9041e0544040833d15b208340d8869101620a7c06685f504d106e6349893500aa194448e81e30371083e666815101024bac11e815101021b5c975918f0302054404092eb0422083c36b8055046223941de88de846306040a880fb01024bac108820f23b602bc11882ad0e9201ac46f830d11f2349c8d08c2a861b015442c42ad8e92467418681751e4908c60358055055a1a8c1188d5710de3562156c66508a64d644f240fb81f632fc04083d925d6080c66680551516226454640fb997e03ec26380fb02a20204975821123b60f941f682ad17610fb60a8808125d61b5c8c780fb07ca) (ReplayFast.packedGroup 6 0x4de09781fb005a04e48b0813682733f440fd822725ca3be209bc61f149504be1449027044a049c120824b1df236a49ae87ab0f9207ec72480bd0571049e0fd80610c3e2d42092c911186a28fa079c2fb061617847d540e58c3e08dc52540d181aa07ec3bf861f207e00fc11f8ef9019e07d41a98fd12082392420c82bb1e4e08c45f49346819f033c0fd8151048207ec0a880d1019f033c82040d18496263c6d48ef903f60204793829f051607ec02a8e490ae20b02067c1fb029a40fa01ccef90bd601e412781fb0efa02f411480390516409c158890c811b10ac925406986ea05bc092404f87524d1a024c0a1055e44b2012c03f004a14fc0938049089a033c07980250efe1f0c38588ef007e019c03480d1098e1d3426293630ab606040e082c70446095c8a484f9059a07d4213838a809326a402780490301013e04680cf01e600943bf81270f861c2c21184c5025d0126093808d027203cc012877f0f8623bc01f84230a660124035874915f60a9c341868503ea161c0b285f913fa0f745788553107220c41354049807e049c299808d0272033c07980250efe1f0c385806700d20344211804f039201240b8840502462bc49048559268e210457b8ae1156a2b6c36380e50d020bfc5768253098604dc4fb9355032907268418af0809300fc093808d027203cc024840519aa0722024c127011a04e407981c915e200fc024836b024614cc0468423009e48249a38af70bfa13ec57741c987160a1a09cc0cf01e600943bf87c311de00fc03480d1084623a41b4835f04ae072454a820921e2131426183dd0aee1d240e093c1234e4a4429e835903b902360c08127011a00fc3bf8689004a23bc3e180f311d20da40e4840505a20c4c187813917de07d4598408d824e075c1b5803f004a1dfc47787c3058e1d3439d80d1019e0e347ab869d01e6108c1c59039011a10141ee813909964b941d3849d1fe62bc42998559107220ec418887105f232bc57292b116310726079803f019e0344474835f1605049e972825b067a096c0e4812684b706040e4803f048e07d47f280f3007e01a413883b91446319a0ebc0f3050d07260e48181007e091c97281f503ae451c09d41d7819e03cc14e803f00d209c47f283b90efe288c64089ff0122171c8d141c9830203cc01f8069019e1dfc12392e503ea0a740e482711fca0ee45118c8113fe02448d18cd70c363cbc5ba8b6105160ec478041c9807e033c07992e5053a091c8a383f307ea0a2c569413ba6aa3202079c91708990096972813b01e6009401f82470b3605e4640413b804a42a4079c739030200fc357802500ce01a4068909d01e605c4202829b26aa07d424640f381e6322446d40f386060bd48e74025804a1d2407986ff027603e4353846082770094972803f048e03cc0e483a70cc64f041c086ff06d601ac03486650cba075c033813b139e03e209dc0cf01a20e8c01f806700d2108c0278405072a048c3c187bf0276131431b83ff06524d1c1e0847d0e8e143c0878e6308ce056c4da40f3819e034401f8069004a4b9433193c10cba32440eb8067050e0c6c074825b11d2097407988b48637009433193c1050e19749728c910cca033c068806b07464cc431141d78de61bd45df4025807e091c0eb86690cc200fc06780d100ce01a40c08fe9065a4b94012828718622362012c6ff1902451c012831a865b0bcc24e80f301d20a1a0ebc4d30e96134c98f9255007e01a403380cf01a2319c64490c30b8a0fac97280d9053a0fa205ac47b005e01cc08e925700d603ac5e981d7016a0cb4596812b07fa521c04843fd8646336c2de432d83ae11ec039806b17a600bc1fe8cdf24ae18d426285b5112a48045db85bd095d02d623d802f19be02d20ebc47b19be00bc19680b583ae02d2196c47b00e601ac5e989bd0e7a00bc92b810b065a12f45db8b2d21c205a4900412182422f4c035840682431b7408586550a2e3b64090889503aa420c2aa84151bc90486085865517f60484203cbdd28a20242090c47b03ce114409044018da20e0448443fd805e4c1a1fccac312962cfa1facf171bf6105478e43f39bde3bc420a8eec87db32049aa8f0e87d31c9c02b8aa30f06131c1ca43d582160fe21e3c25511f90f064fb8977064e28120bcc161267e05e21d4cbb5088a0ca21ccc86121810dee03f876101490a4e23983fe82f30cac8a3408996a210dc4a74083810605e435985e50efe28840444179892a1acc39885ab19c615f41fe85b10b5a05e41bd922b05260c6c236437b8d66103439885ab19c615f41fe8a6109a21d4c8a38c808107125439885ab0d66338c2be83fd03160dec39885ab0d66338c2be83fd0b62158c69d8399179a1acc39885ab19c615f41fe85b10b5a29840bc84c124560a4c18d8083050d0e6635982490bc90dee22b87310b561acc671857d07fa062a1b2c10507fd0d266df8c8317390c5e24783c086130e04915430783c6111c9f4834908010bf625d888a84ff423c13f407b86f601ea146c6cd0d9633bc47740198e92030c00c4267886e43da11cc0610121085e04881fa8227166c5d483171bfa15a484c9395175a044c4f84207840e33a46c24207878a0f447d941e18caa1b1c1b8910a801f001c007821720d506e630487472245018632b806113aa00b49728e6103162acc9a488870aa2)) (q (ReplayFast.packedGroup 6 0x1fc470e87570a8637cc03ec23d00f9049e2bc811f9a7e38b40a28de1023e046469f8e2d028a3784736818b158238f4176802f245a22fc575411f894a062a08ccd3f0106166ca3381191c5a05146f0802f094e495c66f856918222ed208cce49010639a42c794671a7e008c35b8af51886378408583ad0fe21d5c0fd8e69046e0eec2b3408d812e0232081c8b70fc20f4481440f393a6001206ec05103f503561cd844708922cd2057c06100a1013e470804e812300dc028843b0122009420c80d506a64b940f28f0e812302bc048802523463c3a057c02506a60352048c037087601460288025012202bc99e862f006d0226226898880a3040c0798b2301122d4c33e8b510e8612fc4a78d23136e077c094811915ce11a45a480dd00a210dc5a340dd81e602244db8ae7114e247c048806b01ba047c504405191aa234c4a78b55168e182402884c1169504665a78c771179040e0448b5301e62c8c48f8d2301222b9c0938b5504ca0b7459c40899a46022411e8119167203cc591894f136e04a40818a0915ce2ed405d410380d62d540998b4f098e2d24079808902322ce428b81e70e9a26dc5918ae722e22ed408182c3021619c47cc819f07fd04ce08c8b3900d62d54363894f136e077c5a8844b25ea0f6208ccd230122022410880f3123e095409982450bb61b642498bb502ae0ffc017811901de0982099c13301e62d445da8451282904ce691823d0113247c691809102760b745a88d2301e604e4573813b024e2d5439f8323168e18240448b2316720b0c363927f169604cc0a384c708aa49b47dc414781e6348c09d832316722d44573812716aa1cfc5918b470c121b1c93f8b4b02660b0c5a486551846174209dcd23123e04e45738091168e02240798b23049a07d40f9816f16720b0c09d8455176a359c16a8f968277348c48f813915ce03cc59181f5012207cc0b78b3905861f1c1268b4701121d342628aab176a359c263821d177631547cb8b4925de0a4a09cc091123e348c2ed80f316462b9c09c802f02de2ce494182c302762ed45a3808908a23e5a09dc0f316460b0c5a88b470c12348c1918083024e17445aa86550e7e1b1c5a4927f09862d2a09ccae70122247c6918b51168e18240798b2302720c8c0418127136e2d5439f813b181e042c0978b491672130c363927f169504ee5a88b550e7e2b9c5a3808917f619545a484c316961e842638b4e827303cc09c8bb502ae0ffa09cc091123e2d44035812f16aa2ce439f86c715ce2d445a3860901e62c8c4db8bb507fe49fc0858b4b09862d22079c91f1a4602440798137866e03d2079c0f31a4504be12a93210925037626b83810da206ec0e380dd0b4e31cc381412780d6247c04882dd064628244db811f929e2ce405d8129164503ce48f809101e608f415e87c708a2262207ac1f303ea08340fc40f3812203cc4538451131e499a079c4511e1d02ee082836f017503c625b81ca81cb0c5c15040e39fca11d41d34037804a00140708353006e0094787403786a6009420c92e50efe39840a380372646038c1d5914708fa130c9b440e3804a085a01bc025006d038601280d481a715f42d8938281a30e2c1ba81ca81572ad44d3810513e901e647a8a54808f17f45c54025889a0094068925d0156011c19080790bb617641828c8880f30094023925d19c64b846444047804a03440238079049a3ca419940d181a20c9407085e5004a07a43a6868918e2074406940e181a201e40128333008e332a068c047027501e62ad80d100f1011e068855b008e01e60488c66808f32242b080d1004a011c5d8807909821adc041833305fa46442d982d307c101e601280471762020c63883b90665011e1a186ad098e13142ad874d01a207a40238079067603d40e880f880f303442ad80e10d5a1adc3a68c8908be254403c81a30715038626384c50e9a01cc0c98cdf0f7e03c41a840478ab60d0c35b87090d7a1ab426384c50e9a03440f48025191211ac1dc845f07de332467e9181072e49cc8b88047039638fc59593cc81a307a40128e5c819f156c7a540798e960bdc604407780b60c1a01cc06b00e50016002803900ee16bc6d5403980ee090401c80cf0f8e0af44c4403980ee001401c857b1fa100e601c807783f6187c03b903f019e01e40688e61047a102a068c077000a40fc05980791fa236749a34079800a07ec8f18a4b046e36a203bc0e303f6187c06880771ffe39240708da9017a256a03bc0cf01c607ec0688b5903ea01e47e880771d660bc417290431f56060c0c5407780ee062c82182e709423eaa03cc2ed05d6410c03b8eb2800b07ec068800500f20aaa071c0d108e1038606781fb01c2092c1428ef9208240fc72482bb1e4d01e609382491fa2001401cc0d103f62d64041904305de0bb41718eb31ffe3eac077811f031500de11c81fa800b07ec144812f208200141248247047a40fc030861f1b523be42c587a6800b001401f8da8800b07ec00280e5207d00168138037025e0e7c06880cf03f645848948083000e00747248eb3208602f401c890f114a08a477c807d06023eac07980e30fa2001403c898f1e4d00e6041904322523acc724904105d20bc47d58fff00fa0a1401c8f26825f03440fd8fd1025e392409b8da9046602f409c8fd1121e45ac75982ef0106410a09cc0611225) (q (ReplayFast.packedGroup 6 0x4c05a420780260fe2090c013024101a60098068840b004c1c440b1802602c2015c013005505f6009817c81ab004c06a41f9802651d20f6c01304c507ae009843083d3004c0f641e580262f720eec0131b11075e00985bc83ab004c0ea41d38026371a0e8c0131acd073e0098d928393004c5e941c3802624e20e0c01319350276009809c8377004c56f419f8026446a0ccc0130385065600987f28327004c3dd418380264ce20c0c013289105fe0098a6e82f3004c500417180264b0a0b7c01305550596009903c82bf004c82d415780262d620a6c0131659051e00988b2828b004c44a4141802626f209ec013252904ee00981ea8273004c49e4135802624da099c0131281049e0098910823f004c4a64119802624b2089c013125d044600989608203004c4a740fb8026254a070c01312b50376009893a81b3004c4a140cf80262592052c0131289026e00989048123004c4b4407f80262522038c01312d501be00988f680db004c4ac406780262572031c01308a1012e009895e8083004c49f403d856202ba009c01301c100ee4aa8ad0805b1d1c19182b713be11240168a170b8e3f6c422883d0ffe25dc505805b03720fec1ed402d866e28148f789768053012c037806700c6004c5d1802d00da01c46b392e500fe0c64020824b1e46166c01d803d0ac6131c8a38179013604d401488aa80ff004c038824b00de018c016806d008202946b3804b245e2e8c79192e5022604d403f814f08f901fe0098ba325ca00b4036804b1ace01c4031804100de092c08981351e46087403f84c5228d012e009806700fe012c03180710496156c7c48f6908223e3a025c06f00c6004c5d1802d00da0104038824b15664b940258f451eee024407d80a520da3d7c244807f098e11f2048c06300260c64016801300da01040258063014a3dc45d18f451eee1a5c033803b007a15842b18f75228e026c36f87011715012e037806300262e8c016806d00e22acc972809101f6029412588ef078600ec020803d1e863db4836804b1ea61c145f5404b8332012c76890f1095611f2052c06700c6004c2ad8318812301bc1e1806300262e8c016806d00e2092c01e804100763d0c7b6869715ea0404176875903323d4a037c06300260c640528013174600b455992e500de03ec031806d007600f42628bb50122131c0f3933b039e074c0b687b7069e279a048d2e500262e8c0168ab300de03ec04840a580262e8c0168ab325ca01bc07d806b00fe02465da84c7034101fe0098063063101be00980630632004c0338063174620ac0674067802601c4125802d00da01040308b5100c607ec5d18067105601ba033c01300e2092c016806d008201845a8806303f62e8c55992e501f62ed40374063805a004c036804100e2092c028806100261142027cbdd20b60fe4086815e80973b4421a89311ab60f0c7738e831eee04f479c40459b2e34dc20a8da0806f081c7d78fa9079635fa01ac09714350096012845680530bcc4669098804710742478e2a803b21244664013806e02441a98bd706a6009401f84190efe004c0308bb511ae20aa009d2e5007e019c0128419006e4c8c02791468007408c80284151c81000600081fb00060462003d25501b1000e001800180024c6400940018b32004c9e18d3f000e37cc01a80831cda1a9400e91291bc2000472482fb00460bc471e91ff03f637fc114828b040a1ebc3b48063078a15ec72a4023800e37cc0098599278634fc124800101ba2612003ce49002644a46f080831cda123c3528007000201f41808e1d05f618cc1748110802700a497280831cda00a40118de11c5a392469f80131cca07ec119807f1caa012c98740298052020c73640299be6008c6f08e2d0b32392402282fb0efe34fc0148e550b5e1c8446685dc808b37cc022877f1a7d011672480011c5a008c6f080451c3a004c8788e6480ff123c2ca83c50f820292022c2ef2831004e71680231bc20bbc72485950002183c6828693002500a611683c506f5008e7168e4918161dfc69f80831cda008c23d88bf0912399c0228e5524f237cc0a083731c39008e000818b094a26ea000c07f00021a4c0118c43062a22fc014834280ff0004011869300fe46c42f28a9880ff07ec00086931c9201fc69f811900a2004e16280128233519c028407f8496047c02840239bc2062c724802300fe04640148149090a399208cc02300fe020c7168145000634fa03fc0011c9239b424780291c5a2a640a2824b1a7d00a67248247049208f469f8e6903f61cdc6f9402380021a4c724803f1a7e0514716833f05f6008c736848f0052387403e8df3059639a42bd8e55078a18143f790bb00fe037611481fa80533924736848f00021a4c69f81451c5a0cfc17d802905d217843e887f5139a519c0bf8440804700fc69f81451c5a00043498e490946166c0a48cc7255600dc7328e3d1c3a1214172821e8003000404180230007047c06e400180461dfc01185511cd239247368595004638b401692e51be608bc08f8c990006214442b88551c3a42ec3fa885f0c0a37840778c5d245a11ec08c83ad064e0004105411f80c201040fd809125cd04667368e65117e1962011ce491a7e008c08c8e6d023e39ac0938e6928ce04cc6f083151cca22fc3188ce70dc21b7c71e94251ccd04ce724860506b6) (ReplayFast.packedGroup 6 0xf04287810280fb1c9c3a486d10d6e198c03a801f0cba126c035866501f600a402481ff040200e4367801300160a4c1e0807d1769004e1288477002501f62c181f70355004e009814e8073199401c40758cc601240ff8029003e197435380751fba1adc2b5910901f10126353804900ea002400f828280931d2400f80090d4e1c1c36781ee8083055c0908146803f007c37f866500d601cc0e5806b0cca18da00fc06b0cca01cc020801f01f6042c03184290839007e0378041030603ec00f852103d6012408681a0809319743318fdd0e5a1bfc27b806b130625c44bd897f055e52841ef8975051e0a441278203068245740e286b7063d007e32e866303063f7430384f700d61a4c053807d1302260c4b8897b03c6154c3a380490b863f3c05082af189a032c00f889d0b16142a03ec9c303b601041b783770cba198c0c180a71fba1bfc27b812c808326a4020806b13ed0106035866500e6197433181831fba181c27b80fb020e076403e80dd023202a402085c10266154c41c880d083e0f7401289208083037429083030082067c1ef855b1d8d01f60ec80fb020e197433181831fba13dc03e8521034e028406282af037e2c1c0ae819f012e1e640c441bf8cc619740c18fdd01f6041c29081a7018a1bcc37f84f7055e109404687730eea445488791330312093c0aa815b06ce2b8a062cb0b084a2c6203ecaf30cc619740c180fb00d619947ee86ff0b82041c27b815700fa2c2455e8bd1018a1dcc04640c5a22a203441288312266167c12783af26ca0d8c1a08b172416031458a407d8e8e01f20d3cabb084a2ada0d0c9b900de10944df412d938201bc4d388af116226cc3a3812c83071bcc1d040fb83060e84332865d0cc63f740af81a101f62d5c4dd8b49070616da0d0c6650cba198c5b58b690e8e3f740af806b01f618dc4dd8077169104b609685568323056c976418380d6199436886f500e6082203ec09700f90136268804d02fe499c14b808082ff0cdc519408d83b602320bac00f0305039e0738dd480af015c0b7415983be0de20a9c47b02a503f61b580fc82a310fc1ec413999e600141e8821e824b2e841e682f113d903be2e3805081cb17f44e140c982ba13f456340bb82ae07243288140814b2dac2248138813326b42248194811f237c0d040538efe014a00ac06300c1002e347800b002a07fc10a906a80fb226c0da80c880f701ec0f2405381ca0012021c13500de0c9c052403d80520932008c63b11dd003e0b7800f0d6e1af40a8803f02f2014400884c3007a02cc12a82850452042425982e7089e00da008c051001e05e401f86b70d7a0544029801100d6077432a827d02120ac412a822906e228f2008c05300a2003c0bc803f0d6e1af4039801113be04341e681e911f1004602881f113c209f403e8b930461003e0218011001e197c3338fdd0741003e047801102fe05e4029810b001e0ffc039933b00d642741de400f80a605e40bf808f0086004419783250d12003c13c81dd013229243a684c5077d02660938a4b02a207842258795147a124c4ef408f802246c402180110d4e1abc22e83a10c2205e40bf90ab00a6042c0478098808700fc047872700860a8c0e680bb0792237c02840bb83d2010c04781f10e4e0a8c0e381bf06ae0ebc14f81cd034e292c01f80511432290409383a50b3e1d1c94592d08087023c02188f50e7202ba04cc03f045d010e0318043011e1c6c2dc93c9015d010e04787270e4a004403581750cc619943b390d102fe05e431b82190f1a0ffa008c08f0f8623bc0a8801103e20a7c12a8229050a24246454011811e004439781dd0f861a240078151013205e401f817f07aa014c47a803d00a20a142594011811e1f0c4778779002200bc05d80ef00861c2c38e874d213e090a077c01101760c9403581dd02a20a5489382850ae62c7411090c7094a138205dc151011e23bc3e18011005e02ec0778151050a24241ba822881df1c2c3548573224d02ee2498255076e34240b980ef06d1004604787c311de0544008825523da071c35483690ae615f497e82d880231de40bc808f0f8623bc0a88011059a0a140578c270085004616a82d700224d6a047c15110921f1c09280bb0e5a16ac04785970dde42ac1928190817705fc09281791092054414f82a304aa073446683c9044e28f44ef8127293602ea047c03f024a21240288159005e338403983b708a60fdc04787390ff24b8a0acc17902a205648b08599001608cc12a828505b60b32092c151109204bc0bc817f024a0cbc62783c907ee210c1124125909204940df8dcb054504960a88849025e04941d388cd044b07340ac849c824b21240928dcb053d049601f86b902a221240978179046e089451e8a3b058604946bd423789da0a641ce423382b209a2118c03705d223e2117c8f900a108b61988343007e17342f281251b2108a614290c312c5089e0a8816f04aa07c411291610016056416d422583e205e40a88453050a020c16642239cc2138c0c54099805e40c400a8098843f0db420490f8843b020c1e64065843a03c42418c4b057e0f441e98064843b262c1a482bf1376016c07d4217852a3fa2105c4430221082631b8d2d0395004e009815681b310f421d80d8809f051c0f281c902ae2ff40a0403d8e7200f2009c013009d04960098124816b)))) (q (q (ReplayFast.packedGroup 6 0x26da019c1c10ec500b62218653019d007e06c843b087a194c048401d95ce007c575813515e62ba421b80630039007e019802d0a3e007a019c135006627dc5798097005a00e457b851d0bfa39ca019cae9026a2bcc21b806515d601ac57b80750066131c57880250bfa144483c403395ea01d4024806500662baa03ac06515d6149c00f4049826a2bcc574843713522bc49f5883d105206e41ee806515d6007c0b6804909dd0196016801f00ca2bb4262852302da065c0328aed08f626a45798ae90c1204d40518af50cde2b9c4c8857f00b6175c55a8adb124a31440d88d1b219e43740e885a880cb04d44d481df15d22bcc30480a300ea065c57b873f00ee28bc03282b514d501de579819715ee1cfc09a89a903be2ba42d18ae680cb01d40cb8af700ca2bbc256847b19a22b84363839115e61cfc4d4812b15d2182403b845900fa035c258407d88f626a457481350cf61a0457a8adb066e038c573820d07ae2ad203bcaf3032e2bdc39f852302da26a45748609026a13bc1ee8b991026046c33d868115ea2b6c09b8ae702ae0e0a03acae915e604d4578929b15cd019626a801e809b171c3a1804d10da220c8de404d8ef61e3c1a281b72359012622c8465259e2bb200fc13515e6110c5778ae90c122a5c407880d106621c4430801f15ee1cfc2d085fd0842308453591af15c20dac0f68286803f04d45778af315d22a5c40688390a6e2bc440b877b101e20cc88783df032e27dc0ed80970a0e0574046818d04d624940bc815706d6007a01cc13500662bd400b8ae680672bcc57489a909822bb409a81af15cd00b65748af1026a113457981b907ba398200fc6d1013d006612a8286802f00640358017098e01cc21e863712ee248c4dd401d8756001200bc017003300b40358019098a007450783831415007600c80330846131c016805b00d6059400e81b70c6e007a00ec01d003200cc21184c7098a00b40358aed0c6e04ac0ac401d803200cc21184c5005a016c005810500720c8c193804902b2048c0958b27003a1cba024c06b084605940db801f803e052a01cc02d0066108c02d8c59003f0d2c3c540198032007a019c02d087a07ea016c05500b600b4535800f030202040bf838f080601540098749064e0e1c36881d30d0e2a144178a80805b00b400c805b00d60594009836b070200cc0ab8207028a04141c8815b098a0534095814b0f0a1e1c0cd910f0172061a019c013005a003c00c805b00d600cc09d8af10c5e0094082803906520124039802f03321e8c6c784c3004e1a94030404987fe091c6a840338066131405980148067002c17b80630efe3bdc1a4402d80d601544f5802d03ca004c1c0836b00161b7417b8b1b140e284401c8a05078200cc87e4039826e003a019c7e5250d006600c854f007100662a7802d0a9e0064007844700b601ac0b28105009231643c4883d00650126009836b00160c8c0bd84f70aa620f441d8789221e04fc0a54039803e005c02d802d00d622b402480188067144c2a9401f802e0c7400c802d020a004c1b5805515120e0459e801f028a003c830804c803f2ca4194820e802f27040168013088e019400b8381088e004c1b589bb13660d844df84fd003d005e01c8033088e0194016806b115a004c1b5800b0e9230ac27b8553107e42c403a8361132a005c4df407594862a0c02e8dc48073111c016806b115a0064005805500ea143c2a9883b221e2aa401c4075888e00b400c8cbf1386004c1c0836b0e8e01d44df83610de22cea03ad18b10721f8c3a380130702003c1b5800b021e47544d980bd21ea0b8417480e7005207cc30d8d950d4a374a019c02d00260dac01989c30e8e059a032c02d00d622b400c801306d6143c08685531076443c04b818e8093004c1b583b3020a01dc3a38b6b09860d845b98b7b0256471c33f403380b6270c00c801306d6002c3a4918b10721f8c019870102f61b443678337137e26bc94389b2806700b4009836b001613dc3888033007326cc2008994806713dc8c5883b221e00b4009836b032100b603580491412026c0168a15231620fc8588033142a026c4568267141500b6035809b1412012401c89eb003228540f2802d0e8e003c504809b12ee47bc07a8a04809301ac509403980d6284c035809d00d622b43a4800b04da30ac27b8a090136111c2a9883f21620154063803380b625da00cc06b003227dc3a485c1001609b40358c2b09ee22b4009836b15e201542a9883f026a42c404a9105158d00665358af100262b9c1c0836b00161b7458d8019232e13dc09a873315c2007e04b88c880331b3c57784fd02ba04d43998097158d005e04a80c8802700640098247002600640058709002e030c03591a112121b3436883370a721d2489286dd00722f1c09d80250c5e11ec2618033000a007c68c851517420b7c18883488073004c00c800b0e12005c061806b2342242436686d10e92449419b8479098a156c2ae89570066019200cc0130016006200fc2bf01ed004e0058709002600fc03584c700e61314007800b0ab607ec00f8d8d0d7a242455381531691007e01f80730386081405280991a8d004e007831c8017020c03a801f0e921c1c03a8749003e198c32e849b0d6e00e402481ff040200a407d866500d61c9c36886cf0026002c03e895709be13140478329176a) (ReplayFast.packedGroup 6 0xc5408e8cdf016203ac269803f214e1f1c0f48988809749e4014806f00930124028403980de020c0148c432362093402880830052012c0248001007242a2024c44d009204e201cc02900720cca025cf291991011e01c84c7267604f435e806f0852014403180f2807f057c05a81468073131c99d88e08057014403740058056001200ccccf02250016002862f007e00142e685e5003200e4070804d16a100e6002803f0b9a179402380510072012a023c005007e17342f28019008e019c5a9804d80ba012a023c005008e01b45c18b4f009a2702023c005166e07542e6855911c620f438b887b0d420a0402381ba809711346e14047800a179400c8695075e011a002c005003200e402c81008073006402e805e800b0014015c00f00dd001604980010bca173401c8175171600ac0338b5316fa00141d5804b0a0a2db450b852d007e3732025c0970bfa06ca01cc03f0072006419a834317b100e62e685e5000202346e84005807e024c00c8097000a026401c85cb07b6201440087ff0ef621fc432809b0126025c0008019009605c4063841720cd026e2e5873f0bfa419c312800f02ea0adc38b81bb0d4100e6000801916aa145c5a484c1098e173401c409788760d52049c001003203845c48b5100ba025c0498b6b0756145c002803f0133156c6d64097887a0382049c4c7138603841be801916a201740008b89170e30ec2e6873d21ae13045b940199496049c04b86930b9a024c5278001149201ac7e78a2b012a289c04c836b0032036a04cc093149e00045248127012e1a4c2e68a4b0bca01ac4ef8095144e1d0c00183810de228f2049c099024e292c51f8449012e1a4c2e685e5012617f44634099824e292c51f8449012e1a4c2e685e50bfa113483d409782ea01ba042d3e5132900de46f810905c600da01ac03511bd01ce166801c808f1134030404191f2237c1708036806b213c47c402d8caa0072011c28703ea07cc074401f8082057a000c063000214ac0c540018046007c0008047006a38ac5a8802d038500d60c580071c8e008e0118e61000e062a011c19700e600040118004803f00040238029032e0eac0028073003e026410e8bfa800300a40cb803516d610ec039809b16d610ec000809712fa016c87c403596d6082c0cb8001006a0442023c197008e2dac0398085002e10ec04dc195083902165b58073033a026c0884047832e01cc00582f7098a062c730855d008e088c1a785810109011e4e58235000a103c243402b814a2d045c380670056285c11d8b8b0a42025c00e804716da146408680731bc9011e0158a17014a1b0c00e8067012e076c04e84c116ea27140958105030e1e5c3c491eb16a500ae0b68047076a33f405089c500ce2d4c015805b16f102864e2804709822dd4095806703be2e1c0cb8b8b013a02945a0839108fe0f8c44981a901462d82023cb87032e011c5c5852316da145c053409d814a2d040ad8a170a46027405040a78cde481484340a1832e2e2c5b68517170e011c5a983ab209d02765b08b87014a2d040ad8a17032e2e2c39f852303ce05540d681b500ce182404e82b50e362a3427983dd17322034430827501422b4a052c1770db62e1c0528b8b008e01bc0ba81411b924a9c1e38c51014e13cc57f820d0815029e0338a17012e147ca588b6d240a39da052c52106120254546409f8ac2113203bc4a700ed0026004806e80fb14b40f3923700fa094401782ce80fb1c7c04e400980d6012c5c481c903ba0f3c5b1800909ee148c5bf807d152e2cbc407820d106604bc6dc8b42801301ac4e381c903ba0f3c004871d0e361c7c3a68b8b09262d0c0528b6f00fa2cbc1069271053e0a8c159801d0cde027c68d8584814b0e4439d806b00962d8c5c4860903ce02845bf8a970d92204c08d867b09822dda050c71b0cea1c7c0b691df211a430c08b8d9f0e1501f603589c702520e4c5c4804b0886077c0e481dd079e2d8c30480a30142148c5bf83df1ee605540b18b4306fe09540fa807c814301ac5c489c7009600243a68b8b0afe014204fc01d00d607240ee8b8b067a194c1068b6f0a5a027438f842d05450276296800983ce018c2b240078dfe1be49aa8009013a1494881809f108e001a04fc08b24e618bc13b82870002027c4f5409da6b21bfc143800b07d6495429884a926b200249aa86ff013a27ac5488001013f001420a8ddc813b1bfc13740098dfe002c295852126b249541f880090b3602b204dc4430839025602a806e80ef01bc012803380ee0142012c033012a026c01282ac8137025418e809500aa02c4548809b1c5610741778f0e8137009404ac06b0e9614ac615403388f200cc058806b012a02740e040959c2e381c17882e71bae4ddc7014033812a1c2427b8479002601ac56b8d8d00aa32fc6e4893513d62a4401940958a4a1c2417b809b0162025204dc361013601ac04a8055197e27ac9b7814306c9026e29292df070d025617b831c8043008439b8ef4811f0ebc2b6408d81ca271a03dc1c900f6051a03ec16b025e4874108858680ef0f3c65f80b7124901d642d807510920a1c0c58e61094a346c6234075909216640178083050a0f9c0c58e61094a346c5608c3880df31f4601400785ea001c00991ce80cb129c658405f824e017c0374049887210f4036403982022d545a98b4b19fe)) (q (ReplayFast.packedGroup 6 0x1f4174805701462a7c37e86f70a1100460098098801b00740fa802900160034120806f058a0144008818b0542005413d82ed05e20ffa00ac00b058a01bc0288029054217742d688c525960a1415480a300990046006800b03ea177446292cb00220a1c039802706ba027c2314011801607d4037824125960a14026801100270e041bf804e8023090400592cb03ea177467180270656002c8a383ec801b0074014824d00de0144794803480170014015800b0d7a003400a400f85161054473400d801600a435e8009003a0cdc98a800d012e01f41428124801b00a4004800b003a01bc35e800d00da018c1e6400d80521af4263804880170fb4005800d003a003c014809d008600240318083090202fa007c00d003a0a1c1278013001616fc12081f3001e00440478043268e008422491330c1600ea008c2870d1241ac0458c88801f003400e8287049e004c00585bf0022023c0219347001e030401c401183e6090400982870bb61a24835876b1fca021c0de800909961f3c03d806e801b002c2ed800d050a09040f9809d00fe01f403a8043268e005c224838b00b610cc23e800900c6020c029400d8016176c0088285048207cc00c874d0d121dac1d38d990262003200cc08f00dd00460058285048207cc008808f063900462ed86890ed60e9c6cc81310d72003623080910699002e052800b003a00a400684c5233a007a006c00b003a07cc0fa8029050e029400680a10096024c00c807120ea004406680a50036007e004802c8037004c8ce88f508de11f40049379090203c2006c00b003a00a4052801f001a006a00fc08f24de295200dc01d03e607d401482870026029424f802d061a07f41ba80d111ea01b4499400b850a002c03e8014801700a400e80a5001613148ce84c714aa018401f855b003d002e0058285005200740528031001b0034004801b099643845d4805900dd006e01480a5009201e2005c13b03e607d41428029014a00c400d838b00161cba018c08f1ac2295200dc68904560854109801b02e6097c04d842f00621ca40304021954a271a001c029008a000c30d802080b7025402f808880b3016c02c83d500ed029601e8004807f0a2401f401f8512007a03dc28900f5006610b801881470a2405d40a1826e0062027c289009d027607a801881370a2413f409985ba006204bc1e90031025615e801881274e3400c409185121852047c28903ad0236152801880ff353c00c407d8562006203bc289039101d66a0801880e334f400c406d8512064a033c2890301017e3e3801880bb0a246d140578512015a02dc28902bd01661448146809b227c00c404b84b20062023c20d003100ee88a83988073182c860862b170900de0588001006500b62c988de8047024403f807104ca047a00cc01900962b4a00ccac50032269c3c38113005a008c01c80588033011c27b8ac502262b442218023000200ec0168807103a00dc56483ab291a00642918acd0922116c02c40478046000401d802d15aa131c564800927ed00e60ef805b291500b656280391592008c0008ad5008e00b4026404780722b241d5802300022b5428b811315a2110c01d804b15a603fc02388931006202c20d80190346079c56691a71586140402cc4c51595013601c8ac90046000456a851715a200ec07f873f23820b24566836b034a240a025c03915922b44011800115aa1cfc089864f158a171c224803b00b2145c37387130e2a2a4a01cc03715a6044c4d381df15a2008c0008ad50e7e13045628acb0b8e016c66b90d6806f131c011cacf00460dac0898ad1008e1d1c01c804b070a00da01cc03915aa2b3c0898047004601741bf89f5003a38344d34039959e044c5688747008e008c1b58185006f0e044fa86f11585008e567804d0dba017401c803700be1a2419b8bad0456008c023405f959e01344d3801d02261d0455f91ef158901365678ad50026013202ecad502262b440f18ac30d8e3e940a840599122219c447887b0b8e1124796404d99ae044c5698745134e01ac05592dd1589012e56a803982262b4c568803903c6112c00e8cd7068e1c5c2644047812a29a201ccad1008e20f443d80ef0071011e22581e30eb500e622587410dba3f6c41f886701761b7434c87170076366a01bc16f00dd00be00483fe804f16b41f280d2801f05f419380d4801300e4014806f005e007402384a500960174004800f0002131c260805126ee45140c5804d01da158c0fa80df03f2009c01b83e701fa03d414290a11665003e02384a500b1002602384a500b2012c02e8047022a01ac252801d007200a4037802f098e0024028805f001e16648b582c5118a094405d81cf1965017e01492791e522be408486df0205017602380770039012e023801d009601da02cc44d0315012e025806f005e1a940148048809701bc02384a5031600bc35280290982158c028804b228a037c0fc80b31991012e037804700a213042638001005e1a941918039005200240258147028202ec0a6873d011e0422025c4c7068607d401c848b00f9011e68d804b00b2011c0b48d7c80b3346c01c806f00a200dc007806300e900de00e802924f23ca401b404d80a20074014916b02de02cc01b404b80960134037802f023a03ac99d9307001e1fe4853400f83e200f4007822c809b012c00e806f005e) (q (ReplayFast.packedGroup 3 0x14400e800f050e004411e800d010607cc0fa80290016308c62b81610cda35c423d806501f218e410d80690116015c02285ed0006305c04c80bd0045003e0068011029208f404181f303ea00a4005828505e644d4046801500a2062c0098af9119e003c2864015801a002c89a8c668027002c22680010ac24cfc02e821a80230034041801d00520934008801300a23ca400f4013802200340418029003a00ac499827305d635aa008c01d001a0a14005808303ea0bcc014824d0d7e0104015400d803a00a4006857900c601bc0288125001a01bc0058011050a00a4006857900c601bc00e80510016062c05783cd1742) (ReplayFast.packedGroup 2 0x14001806f006e000c003808300de020400e803300020094269828d0671001e001806f006e000c0378067197e015400e803d008e001c017810513d601ac0194007810a000e0028009001a0044001818b1cc2001c62b400380060004226400380de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32820 : (runProg 6 (evenMask 217) (s32820,get4 s32820 0) p32820).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 53] [30] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6709 := (m.poolC false [53, 57] [30] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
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
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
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
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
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
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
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
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h38 h70 h76 h82 h88 h90 h96 h98 h100 h102 h103 h108 h118 h120
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s32820 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3656,(R Z7691 u98 98),(R u1 Z3 1)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R Z5112 u90 90) u120 120),(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨(R u38 Z1933 38),(R (R Z6063 u70 70) u98 98),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u38 Z2769 38),(R (R Z6944 u70 70) u118 118),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u1 Z213 1),Z3863,Z7839,(R u1 Z213 1)⟩,⟨Z1096,(R (R (R Z5365 u32 32) u96 96) u103 103),Z1096,Z1096⟩,⟨Z2143,(R Z6352 u88 88),Z2143,Z2143⟩,⟨(R u63 Z3037 63),(R (R Z7085 u88 88) u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z462,(R (R Z4748 u76 76) u120 120),Z462,Z462⟩,⟨Z1355,(R (R (R Z5548 u90 90) u100 100) u120 120),Z1355,Z1355⟩,⟨Z2354,Z6580,Z2354,Z2354⟩,⟨(R Z3224 u118 118),(R Z7368 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z689,(R Z4917 u76 76),Z689,Z689⟩,⟨Z1535,(R (R (R Z5747 u32 32) u96 96) u120 120),Z1535,Z1535⟩,⟨(R u113 Z2534 113),Z6809,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3418,(R (R Z7550 u88 88) u118 118),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3712,(R Z7728 u118 118),(R u1 Z37 1)⟩,⟨(R Z967 u81 81),(R Z5175 u120 120),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2002,(R (R Z6096 u70 70) u118 118),Z2002,Z2002⟩,⟨Z2877,(R (R Z6969 u70 70) u118 118),Z2877,Z2877⟩⟩,⟨⟨(R u15 Z308 15),Z3886,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1179 u88 88),(R Z5395 u103 103),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2172,(R Z6410 u98 98),Z2172,Z2172⟩,⟨(R Z3096 u44 44),(R Z7116 u118 118),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4791 u103 103),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1393,(R (R Z5585 u90 90) u120 120),Z1393,Z1393⟩,⟨Z2377,(R Z6695 u118 118),Z2377,Z2377⟩,⟨(R u127 Z3251 127),Z7437,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z718 u70 70),(R (R Z4949 u76 76) u120 120),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5835 u103 103) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2596 49),(R Z6837 u118 118),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3463,Z7581,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3762,(R (R Z7752 u98 98) u118 118),(R u65 Z118 65)⟩,⟨(R u82 Z1000 82),(R (R (R Z5260 u32 32) u96 96) u103 103),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u38 Z2045 38),Z6140,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u113 Z2952 113),(R Z6989 u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z369,(R Z4284 u103 103),Z369,Z369⟩,⟨Z1235,(R Z5440 u120 120),Z1235,Z1235⟩,⟨(R u108 Z2269 108),Z6480,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3124,Z7141,Z3124,Z3124⟩⟩,⟨⟨Z573,(R Z4822 u90 90),Z573,Z573⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R Z5661 u32 32) u96 96),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6727 u70 70),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3267 63),(R Z7501 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5008 u32 32) u76 76) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1819,(R Z5974 u88 88),Z1819,Z1819⟩,⟨Z2655,(R Z6861 u118 118),Z2655,Z2655⟩,⟨Z3536,(R Z7633 u98 98),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z164,Z3826,Z7791,Z164⟩,⟨Z1064,Z5296,Z1064,Z1064⟩,⟨Z2107,Z6284,Z2107,Z2107⟩,⟨Z2997,(R (R Z7014 u70 70) u118 118),Z2997,Z2997⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4540 u32 32) u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1291,(R (R (R Z5521 u32 32) u90 90) u96 96),Z1291,Z1291⟩,⟨Z2319,(R Z6540 u98 98),Z2319,Z2319⟩,⟨Z3195,(R Z7172 u118 118),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z633 15),(R Z4861 u100 100),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1494,(R (R (R Z5730 u32 32) u96 96) u103 103),Z1494,Z1494⟩,⟨(R u108 Z2497 108),Z6778,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3351,(R (R Z7523 u88 88) u98 98),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z765 15),(R Z5063 u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1874 38),(R Z6024 u118 118),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R (R Z2696 u100 100) u120 120),(R Z6894 u70 70),(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,⟨Z3579,(R Z7658 u118 118),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3675,(R Z7696 u98 98),(R u65 Z20 65)⟩,⟨Z940,(R (R (R Z5138 u32 32) u96 96) u100 100),Z940,Z940⟩,⟨(R u38 Z1937 38),(R Z6070 u70 70),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u63 Z2814 63),(R (R (R Z6949 u70 70) u88 88) u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3873,(R Z7852 u118 118),(R u65 Z238 65)⟩,⟨Z1129,(R (R Z5369 u32 32) u96 96),Z1129,Z1129⟩,⟨Z2153,(R (R Z6362 u88 88) u98 98),Z2153,Z2153⟩,⟨(R u127 Z3051 127),(R Z7091 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z473,Z4761,Z473,Z473⟩,⟨Z1366,(R (R Z5562 u90 90) u103 103),Z1366,Z1366⟩,⟨Z2358,(R Z6596 u118 118),Z2358,Z2358⟩,⟨(R Z3228 u118 118),Z7396,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z693,(R (R Z4927 u76 76) u100 100),Z693,Z693⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R (R Z5751 u32 32) u96 96) u120 120),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2541,Z6818,Z2541,Z2541⟩,⟨Z3434,(R Z7561 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3719,(R Z7737 u98 98),(R u1 Z44 1)⟩,⟨Z976,(R Z5205 u120 120),Z976,Z976⟩,⟨(R u38 Z2033 38),Z6110,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2883,(R Z6973 u70 70),Z2883,Z2883⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4007 u32 32) u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1186,Z5403,Z1186,Z1186⟩,⟨Z2181,Z6438,Z2181,Z2181⟩,⟨Z3101,Z7125,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z518 15),Z4797,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1398,(R (R Z5604 u32 32) u96 96),Z1398,Z1398⟩,⟨Z2384,(R Z6709 u118 118),Z2384,Z2384⟩,⟨(R u127 Z3255 127),(R Z7450 u98 98),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z722 u70 70),(R (R (R (R Z4968 u32 32) u76 76) u90 90) u96 96),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5866 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2610 49),(R Z6841 u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3500,(R Z7588 u98 98),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3767,(R (R Z7757 u98 98) u118 118),(R u65 Z129 65)⟩,⟨(R u82 Z1011 82),(R (R Z5264 u32 32) u96 96),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2049,Z6168,Z2049,Z2049⟩,⟨(R u113 Z2958 113),(R (R Z6994 u70 70) u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z377,Z4308,Z377,Z377⟩,⟨Z1257,(R (R Z5457 u32 32) u96 96),Z1257,Z1257⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6492,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u63 Z3140 63),(R Z7150 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z586,(R Z4835 u120 120),Z586,Z586⟩,⟨Z1454,(R (R (R Z5710 u32 32) u96 96) u100 100),Z1454,Z1454⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6736,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3291 127),(R Z7506 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5014 u76 76) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1825,Z5982,Z1825,Z1825⟩,⟨Z2665,Z6870,Z2665,Z2665⟩,⟨Z3547,(R Z7641 u118 118),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z179,Z3830,(R Z7796 u118 118),Z179⟩,⟨(R Z1074 u81 81),(R (R Z5316 u32 32) u96 96),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2115,(R Z6296 u88 88),Z2115,Z2115⟩,⟨Z3008,(R Z7019 u70 70),Z3008,Z3008⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4548 u32 32) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1298,(R (R (R (R Z5534 u32 32) u90 90) u96 96) u103 103),Z1298,Z1298⟩,⟨Z2330,(R Z6548 u98 98),Z2330,Z2330⟩,⟨Z3199,(R (R Z7318 u88 88) u118 118),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z646 79),(R Z4901 u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1499,(R (R Z5734 u32 32) u96 96),Z1499,Z1499⟩,⟨(R u49 Z2515 49),(R Z6793 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3357,(R (R Z7528 u88 88) u98 98),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z793 79),(R Z5074 u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1891,(R Z6038 u70 70),Z1891,Z1891⟩,⟨Z2700,(R (R Z6899 u70 70) u118 118),Z2700,Z2700⟩,⟨Z3595,Z7670,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3683,(R Z7703 u118 118),(R u65 Z25 65)⟩,⟨Z950,(R (R Z5143 u32 32) u96 96),Z950,Z950⟩,⟨(R u38 Z1941 38),(R Z6080 u70 70),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u127 Z2847 127),(R (R Z6955 u70 70) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u38 Z256 38),Z3877,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1154,(R (R Z5374 u100 100) u103 103),Z1154,Z1154⟩,⟨(R Z2158 u44 44),(R Z6372 u88 88),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u127 Z3063 127),Z7095,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z483,(R (R Z4773 u32 32) u96 96),Z483,Z483⟩,⟨Z1375,(R (R Z5569 u90 90) u120 120),Z1375,Z1375⟩,⟨(R u38 Z2362 38),(R Z6622 u118 118),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3234 63),(R Z7408 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z697,(R (R Z4934 u76 76) u120 120),Z697,Z697⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5768 u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2546 49),Z6826,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3445,(R Z7565 u88 88),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3733,(R Z7741 u98 98),(R u1 Z89 1)⟩,⟨Z980,(R (R Z5225 u90 90) u100 100),Z980,Z980⟩,⟨Z2037,Z6120,Z2037,Z2037⟩,⟨(R u49 Z2920 49),(R Z6979 u70 70),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z4079 u32 32) u76 76) u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1194,(R Z5415 u120 120),Z1194,Z1194⟩,⟨(R Z2212 u44 44),Z6452,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3110,(R Z7129 u98 98),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z550 79),Z4807,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1409,(R Z5610 u100 100),Z1409,Z1409⟩,⟨Z2393,(R Z6715 u70 70),Z2393,Z2393⟩,⟨(R u127 Z3259 127),(R Z7472 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4988 u76 76) u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1770,Z5918,Z1770,Z1770⟩,⟨(R u113 Z2624 113),(R (R Z6846 u98 98) u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3506,(R (R Z7595 u98 98) u118 118),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z146,Z3793,(R Z7765 u98 98),Z146⟩,⟨Z1046,(R (R Z5269 u100 100) u103 103),Z1046,Z1046⟩,⟨(R (R (R (R Z2079 u100 100) u102 102) u103 103) u120 120),Z6248,(R (R (R (R Z2079 u100 100) u102 102) u103 103) u120 120),(R (R (R (R Z2079 u100 100) u102 102) u103 103) u120 120)⟩,⟨Z2978,(R (R (R Z6999 u70 70) u98 98) u118 118),Z2978,Z2978⟩⟩,⟨⟨Z397,(R (R Z4472 u32 32) u96 96),Z397,Z397⟩,⟨Z1274,(R (R (R Z5461 u32 32) u96 96) u120 120),Z1274,Z1274⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6512,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R u127 Z3154 127),Z7159,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z590 u44 44),(R (R (R Z4851 u32 32) u96 96) u103 103),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1478,(R (R (R (R Z5714 u32 32) u96 96) u100 100) u120 120),Z1478,Z1478⟩,⟨(R Z2475 u44 44),Z6741,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3317,(R Z7511 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5033 u76 76) u103 103) u120 120),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1834,(R Z5992 u98 98),Z1834,Z1834⟩,⟨Z2670,(R Z6881 u118 118),Z2670,Z2670⟩,⟨Z3560,(R Z7645 u98 98),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3847,(R Z7813 u118 118),(R (R Z192 u76 76) u100 100)⟩,⟨Z1079,(R Z5335 u90 90),Z1079,Z1079⟩,⟨Z2130,(R Z6310 u98 98),Z2130,Z2130⟩,⟨(R Z3015 u90 90),(R Z7031 u70 70),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4734 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1307,(R (R (R Z5538 u32 32) u90 90) u96 96),Z1307,Z1307⟩,⟨Z2344,(R Z6560 u98 98),Z2344,Z2344⟩,⟨Z3203,(R Z7341 u118 118),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z657 79),(R Z4906 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1507,(R (R Z5738 u32 32) u96 96),Z1507,Z1507⟩,⟨(R u49 Z2524 49),(R Z6797 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3378,(R Z7535 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5086,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1922 u102 102),(R (R Z6046 u70 70) u88 88),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2739 113),(R Z6921 u70 70),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3633,(R Z7683 u118 118),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3697,(R Z7716 u118 118),(R u65 Z32 65)⟩,⟨Z961,(R (R Z5147 u32 32) u96 96),Z961,Z961⟩,⟨(R u38 Z1948 38),(R Z6090 u70 70),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2871,(R Z6959 u70 70),Z2871,Z2871⟩⟩,⟨⟨(R u38 Z263 38),Z3881,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1171,(R Z5381 u100 100),Z1171,Z1171⟩,⟨(R u108 Z2165 108),(R (R Z6396 u88 88) u118 118),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z3092 u44 44),(R Z7108 u98 98),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4785 u90 90),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1388,(R (R Z5578 u90 90) u120 120),Z1388,Z1388⟩,⟨(R u38 Z2366 38),(R Z6648 u118 118),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3247 63),Z7425,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z709,(R (R Z4944 u76 76) u103 103),Z709,Z709⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5773 u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6830,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3455,Z7574,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3758,(R Z7747 u98 98),(R u1 Z104 1)⟩,⟨Z990,(R (R Z5232 u90 90) u120 120),Z990,Z990⟩,⟨(R u38 Z2041 38),(R Z6130 u98 98),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u113 Z2940 113),(R Z6983 u70 70),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z356,(R Z4260 u90 90),Z356,Z356⟩,⟨(R Z1203 u32 32),(R Z5424 u90 90),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u108 Z2219 108),Z6460,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u108 Z3114 108),(R Z7134 u98 98),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4816 u90 90) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z5653 u32 32) u96 96) u100 100),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R Z2398 u102 102),(R (R Z6721 u70 70) u98 98),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3263 127),(R Z7492 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R (R Z5004 u32 32) u76 76) u96 96) u103 103),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1812 u100 100) u103 103),Z5960,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2635 113),Z6853,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3521,(R Z7616 u118 118),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z158,Z3800,(R Z7774 u118 118),Z158⟩,⟨Z1053,(R Z5285 u103 103),Z1053,Z1053⟩,⟨Z2083,Z6260,Z2083,Z2083⟩,⟨Z2989,(R (R Z7007 u70 70) u118 118),Z2989,Z2989⟩⟩,⟨⟨(R Z404 u88 88),(R (R (R Z4524 u32 32) u96 96) u103 103),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5503 u120 120),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2302,Z6532,Z2302,Z2302⟩,⟨(R u127 Z3165 127),(R Z7168 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4855 u32 32) u96 96),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1482,(R (R (R Z5726 u32 32) u96 96) u103 103),Z1482,Z1482⟩,⟨(R Z2479 u44 44),(R Z6746 u118 118),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3321,(R Z7519 u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z759 15),(R Z5052 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1843 u44 44),Z6004,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2682,(R Z6889 u70 70),Z2682,Z2682⟩,⟨Z3569,(R (R Z7650 u98 98) u118 118),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3859,(R Z7828 u118 118),(R u1 Z200 1)⟩,⟨Z1086,Z5345,Z1086,Z1086⟩,⟨Z2135,(R Z6342 u118 118),Z2135,Z2135⟩,⟨(R u63 Z3023 63),(R Z7066 u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4741 u76 76) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1314 u18 18),(R (R (R Z5543 u90 90) u100 100) u103 103),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u38 Z2350 38),(R Z6566 u98 98),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3215,(R Z7355 u98 98),Z3215,Z3215⟩⟩,⟨⟨Z669,(R (R Z4911 u76 76) u100 100),Z669,Z669⟩,⟨Z1518,(R (R Z5743 u32 32) u96 96),Z1518,Z1518⟩,⟨(R u113 Z2528 113),(R Z6805 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3395,(R Z7539 u88 88),Z3395,Z3395⟩⟩,⟨⟨(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R Z5105 u90 90) u100 100),(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,⟨(R u38 Z1929 38),(R Z6054 u70 70),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R Z2750 u118 118),(R (R Z6932 u70 70) u88 88),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3642,(R Z7687 u118 118),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3658,(R Z7693 u98 98),(R u1 Z9 1)⟩,⟨Z917,(R Z5114 u90 90),Z917,Z917⟩,⟨(R u38 Z1934 38),(R (R Z6064 u70 70) u98 98),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u38 Z2773 38),(R (R Z6946 u70 70) u88 88),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u65 Z232 65),Z3864,Z7841,(R u65 Z232 65)⟩,⟨(R Z1101 u18 18),(R (R Z5366 u32 32) u96 96),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2144,(R Z6354 u88 88),Z2144,Z2144⟩,⟨(R u127 Z3045 127),(R Z7086 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z465,(R Z4754 u90 90),Z465,Z465⟩,⟨Z1356,(R (R Z5559 u90 90) u103 103),Z1356,Z1356⟩,⟨Z2355,Z6588,Z2355,Z2355⟩,⟨(R Z3225 u118 118),(R Z7375 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z690,(R (R Z4918 u76 76) u120 120),Z690,Z690⟩,⟨Z1536,(R (R Z5748 u32 32) u96 96),Z1536,Z1536⟩,⟨(R u113 Z2535 113),Z6811,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3420,(R Z7551 u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3713,(R Z7730 u118 118),(R u1 Z39 1)⟩,⟨(R Z969 u81 81),(R Z5190 u120 120),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2030,(R Z6098 u70 70),Z2030,Z2030⟩,⟨Z2878,(R Z6970 u70 70),Z2878,Z2878⟩⟩,⟨⟨(R u15 Z309 15),Z3987,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1180 u88 88),(R Z5396 u103 103),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2174 108),(R Z6412 u98 98),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z3097 u44 44),Z7117,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z512,Z4793,Z512,Z512⟩,⟨Z1394,(R (R (R Z5598 u32 32) u96 96) u100 100),Z1394,Z1394⟩,⟨Z2378,(R Z6696 u118 118),Z2378,Z2378⟩,⟨(R u127 Z3252 127),(R Z7442 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z719 u70 70),(R Z4951 u76 76),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5841,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2597 49),Z6838,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3465,Z7584,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3763,(R Z7753 u98 98),(R u65 Z126 65)⟩,⟨Z1004,(R (R Z5261 u32 32) u96 96),Z1004,Z1004⟩,⟨(R u38 Z2046 38),Z6148,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u113 Z2953 113),(R (R Z6990 u70 70) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z372,Z4288,Z372,Z372⟩,⟨Z1236,(R (R Z5443 u32 32) u96 96),Z1236,Z1236⟩,⟨(R u108 Z2271 108),(R Z6486 u118 118),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u63 Z3126 63),Z7142,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z576,(R (R Z4823 u90 90) u120 120),Z576,Z576⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R Z5662 u32 32) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6728 u70 70),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3269 63),(R (R Z7502 u88 88) u98 98),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R (R Z5009 u32 32) u76 76) u96 96) u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1821,(R Z5976 u88 88),Z1821,Z1821⟩,⟨Z2656,Z6866,Z2656,Z2656⟩,⟨Z3542,Z7634,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z165,Z3827,(R Z7792 u118 118),Z165⟩,⟨(R Z1070 u81 81),Z5297,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2108,(R Z6286 u118 118),Z2108,Z2108⟩,⟨Z3002,(R Z7015 u70 70),Z3002,Z3002⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4541 u32 32) u96 96) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1292,(R Z5527 u90 90),Z1292,Z1292⟩,⟨Z2326,(R Z6542 u98 98),Z2326,Z2326⟩,⟨Z3196,(R Z7309 u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4865 u100 100) u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1495,(R (R (R Z5731 u32 32) u96 96) u103 103),Z1495,Z1495⟩,⟨(R u108 Z2498 108),(R Z6783 u98 98),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3352,(R (R Z7524 u88 88) u98 98),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z767 15),Z5069,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1875 38),Z6028,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R Z2697 u100 100),(R Z6895 u70 70),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3589,Z7659,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3677,Z7698,(R u65 Z21 65)⟩,⟨Z941,(R (R (R Z5140 u32 32) u96 96) u103 103),Z941,Z941⟩,⟨(R u38 Z1938 38),(R Z6073 u70 70),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u63 Z2815 63),(R (R Z6950 u70 70) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3874,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1130,(R (R (R Z5370 u32 32) u96 96) u120 120),Z1130,Z1130⟩,⟨Z2154,(R (R Z6364 u88 88) u98 98),Z2154,Z2154⟩,⟨(R u127 Z3056 127),(R Z7092 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z475,Z4768,Z475,Z475⟩,⟨Z1369,(R (R (R Z5563 u90 90) u103 103) u120 120),Z1369,Z1369⟩,⟨(R u38 Z2359 38),Z6600,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R Z3229 u118 118),(R Z7397 u118 118),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z694,(R (R Z4929 u76 76) u103 103),Z694,Z694⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5752 u32 32) u96 96),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2542 49),(R Z6819 u98 98),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3436,(R (R Z7562 u88 88) u118 118),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3721,(R Z7738 u98 98),(R u65 Z63 65)⟩,⟨Z977,(R (R Z5211 u32 32) u96 96),Z977,Z977⟩,⟨(R u38 Z2034 38),Z6112,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2884,(R Z6974 u70 70),Z2884,Z2884⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4008 u32 32) u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1188,Z5407,Z1188,Z1188⟩,⟨(R Z2187 u98 98),(R Z6442 u118 118),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u108 Z3105 108),(R Z7126 u118 118),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z519 15),Z4798,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1402,(R (R (R Z5605 u32 32) u96 96) u120 120),Z1402,Z1402⟩,⟨Z2386,(R Z6710 u118 118),Z2386,Z2386⟩,⟨(R u127 Z3256 127),(R (R Z7451 u98 98) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z723 u70 70),(R (R (R Z4969 u76 76) u90 90) u100 100),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u38 Z1723 38),(R Z5870 u120 120),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2621 113),(R Z6842 u98 98),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3501,(R Z7590 u98 98),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3769,(R Z7758 u98 98),(R u65 Z130 65)⟩,⟨(R u82 Z1012 82),(R (R (R Z5265 u32 32) u96 96) u120 120),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2050,Z6236,Z2050,Z2050⟩,⟨Z2961,(R (R Z6995 u70 70) u98 98),Z2961,Z2961⟩⟩,⟨⟨Z378,(R (R Z4328 u32 32) u96 96),Z378,Z378⟩,⟨Z1259,(R (R Z5458 u32 32) u96 96),Z1259,Z1259⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z6496 u98 98),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R u127 Z3151 127),Z7155,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4838 u32 32) u96 96),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1470,(R (R (R Z5711 u32 32) u96 96) u100 100),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6737,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3293 127),(R Z7508 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5018 u76 76) u100 100) u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1828,Z5984,Z1828,Z1828⟩,⟨Z2666,Z6873,Z2666,Z2666⟩,⟨Z3553,Z7642,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3831,Z7799,(R Z188 u76 76)⟩,⟨(R Z1075 u81 81),(R (R (R Z5329 u32 32) u90 90) u96 96),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2121,Z6298,Z2121,Z2121⟩,⟨Z3012,(R (R Z7020 u70 70) u118 118),Z3012,Z3012⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4552 u32 32) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1300,(R (R (R Z5535 u32 32) u90 90) u96 96),Z1300,Z1300⟩,⟨Z2338,(R Z6555 u98 98),Z2338,Z2338⟩,⟨Z3200,(R Z7330 u118 118),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z647 79),(R Z4902 u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1500,(R (R (R Z5735 u32 32) u96 96) u120 120),Z1500,Z1500⟩,⟨(R u49 Z2516 49),(R Z6794 u88 88),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3359,(R (R (R Z7529 u88 88) u98 98) u118 118),Z3359,Z3359⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z5077 u32 32) u96 96),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R (R Z1918 u102 102) u103 103),(R Z6040 u70 70),(R (R Z1918 u102 102) u103 103),(R (R Z1918 u102 102) u103 103)⟩,⟨(R u49 Z2707 49),(R Z6900 u70 70),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3613,(R Z7671 u118 118),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3684,Z7705,(R u65 Z27 65)⟩,⟨Z951,(R (R Z5144 u32 32) u96 96),Z951,Z951⟩,⟨(R u38 Z1942 38),(R Z6086 u70 70),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z2850 127),(R (R Z6956 u70 70) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z259,Z3878,Z259,Z259⟩,⟨Z1155,(R Z5378 u100 100),Z1155,Z1155⟩,⟨(R Z2159 u44 44),(R Z6376 u88 88),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3071,Z7096,Z3071,Z3071⟩⟩,⟨⟨Z484,(R Z4774 u100 100),Z484,Z484⟩,⟨Z1381,(R Z5571 u90 90),Z1381,Z1381⟩,⟨(R u38 Z2363 38),(R Z6624 u118 118),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3237 63),(R (R Z7409 u88 88) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z703,(R (R Z4938 u76 76) u90 90),Z703,Z703⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5769 u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2547 49),(R Z6827 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3451,(R (R Z7566 u88 88) u118 118),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3735,(R Z7744 u98 98),(R u1 Z90 1)⟩,⟨Z987,(R Z5228 u90 90),Z987,Z987⟩,⟨Z2038,Z6122,Z2038,Z2038⟩,⟨(R u49 Z2921 49),(R (R Z6980 u70 70) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4080 u32 32) u76 76) u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1195,Z5417,Z1195,Z1195⟩,⟨(R Z2214 u44 44),(R Z6454 u98 98),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3111 108),(R Z7130 u98 98),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z551 79),Z4808,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1410,(R (R Z5614 u100 100) u120 120),Z1410,Z1410⟩,⟨(R Z2395 u102 102),(R (R Z6717 u70 70) u88 88),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3260 127),(R Z7486 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4991 u32 32) u76 76) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1772,(R Z5954 u70 70),Z1772,Z1772⟩,⟨(R u113 Z2632 113),(R Z6847 u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3510,Z7602,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z149,Z3794,(R (R Z7766 u98 98) u118 118),Z149⟩,⟨Z1048,(R Z5270 u100 100),Z1048,Z1048⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),Z6252,(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,⟨Z2981,(R (R Z7000 u70 70) u98 98),Z2981,Z2981⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R (R (R Z4513 u32 32) u96 96) u100 100),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1280,(R (R Z5462 u32 32) u96 96),Z1280,Z1280⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z6525 u118 118),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R u127 Z3162 127),Z7160,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4852 u32 32) u96 96),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1479,(R (R (R Z5715 u32 32) u96 96) u100 100),Z1479,Z1479⟩,⟨(R Z2476 u44 44),Z6742,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3318,(R (R Z7512 u88 88) u98 98),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z755 79),(R Z5037 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1837,Z5994,Z1837,Z1837⟩,⟨Z2671,Z6882,Z2671,Z2671⟩,⟨Z3563,(R Z7646 u98 98),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3848,(R Z7815 u118 118),(R (R Z193 u76 76) u100 100)⟩,⟨Z1080,(R (R Z5337 u90 90) u120 120),Z1080,Z1080⟩,⟨Z2131,(R Z6312 u98 98),Z2131,Z2131⟩,⟨(R Z3016 u90 90),(R (R Z7032 u70 70) u118 118),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4735 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1309 u18 18),(R (R (R (R Z5539 u32 32) u90 90) u96 96) u120 120),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2345,(R (R Z6562 u98 98) u118 118),Z2345,Z2345⟩,⟨Z3209,(R Z7343 u98 98),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4907 u76 76) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1508,(R (R (R Z5740 u32 32) u96 96) u120 120),Z1508,Z1508⟩,⟨(R u113 Z2525 113),(R Z6799 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3392,(R Z7536 u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u82 Z902 82),(R Z5088 u90 90),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R u38 Z1925 38),(R (R Z6048 u70 70) u88 88),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2743 113),(R Z6925 u70 70),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3637,Z7684,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3707,Z7717,(R (R u65 Z34 65) u81 81)⟩,⟨(R Z964 u81 81),(R Z5150 u100 100),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u38 Z1950 38),(R Z6092 u70 70),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨Z2872,(R Z6960 u70 70),Z2872,Z2872⟩⟩,⟨⟨(R u38 Z265 38),Z3883,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1174,(R Z5391 u103 103),Z1174,Z1174⟩,⟨(R u108 Z2166 108),(R Z6400 u88 88),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3093,Z7109,Z3093,Z3093⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4786,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1389,(R Z5580 u90 90),Z1389,Z1389⟩,⟨Z2367,(R Z6668 u118 118),Z2367,Z2367⟩,⟨(R u127 Z3248 127),Z7431,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z710,(R Z4945 u76 76),Z710,Z710⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5783 u100 100) u120 120),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6832,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3456,Z7575,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3759,(R Z7748 u98 98),(R u65 Z115 65)⟩,⟨(R Z996 u18 18),(R (R Z5236 u32 32) u96 96),(R Z996 u18 18),(R Z996 u18 18)⟩,⟨(R u38 Z2042 38),(R Z6132 u98 98),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u113 Z2943 113),(R Z6984 u70 70),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z359,(R (R Z4269 u32 32) u96 96),Z359,Z359⟩,⟨(R Z1204 u32 32),(R Z5426 u90 90),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u108 Z2223 108),Z6462,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3116 108),(R (R Z7135 u98 98) u118 118),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4818 u90 90) u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z5656 u32 32) u96 96),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R Z2399 u102 102),(R Z6722 u70 70),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3264,(R Z7494 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5005 u32 32) u76 76) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5968,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2636 113),(R Z6854 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3524,Z7617,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z159,Z3810,Z7779,Z159⟩,⟨Z1057,(R (R Z5289 u103 103) u120 120),Z1057,Z1057⟩,⟨Z2084,Z6264,Z2084,Z2084⟩,⟨Z2990,(R Z7009 u70 70),Z2990,Z2990⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R (R Z4528 u32 32) u96 96),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R (R Z5510 u32 32) u90 90) u96 96),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2314,(R Z6534 u98 98),Z2314,Z2314⟩,⟨(R u127 Z3166 127),Z7169,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4856 u32 32) u96 96) u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1490,(R (R (R Z5727 u32 32) u96 96) u103 103),Z1490,Z1490⟩,⟨(R u108 Z2491 108),Z6747,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3324,(R (R Z7520 u88 88) u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5054 u76 76) u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1844 u44 44),Z6008,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2688,(R Z6890 u70 70),Z2688,Z2688⟩,⟨Z3572,(R Z7651 u98 98),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3860,(R Z7830 u118 118),(R u1 Z201 1)⟩,⟨Z1090,Z5346,Z1090,Z1090⟩,⟨Z2136,(R Z6344 u118 118),Z2136,Z2136⟩,⟨(R u63 Z3024 63),(R Z7068 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4743 u76 76) u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1341,(R (R Z5544 u90 90) u100 100),Z1341,Z1341⟩,⟨Z2351,(R Z6568 u98 98),Z2351,Z2351⟩,⟨Z3216,(R Z7359 u98 98),Z3216,Z3216⟩⟩,⟨⟨Z671,(R (R Z4913 u76 76) u103 103),Z671,Z671⟩,⟨Z1519,(R (R (R Z5744 u32 32) u96 96) u120 120),Z1519,Z1519⟩,⟨(R u113 Z2530 113),Z6806,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3399,(R (R Z7544 u88 88) u118 118),Z3399,Z3399⟩⟩,⟨⟨(R (R u82 (R Z912 u81 81) 82) u90 90),(R Z5108 u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90)⟩,⟨(R u38 Z1930 38),(R Z6056 u70 70),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u38 Z2763 38),(R Z6934 u70 70),(R u38 Z2763 38),(R u38 Z2763 38)⟩,⟨Z3649,(R Z7688 u98 98),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3660,(R Z7694 u98 98),(R u1 Z18 1)⟩,⟨Z938,(R (R Z5116 u32 32) u96 96),Z938,Z938⟩,⟨(R u38 Z1935 38),(R Z6066 u70 70),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2775,(R (R Z6947 u70 70) u88 88),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z233 65),Z3866,(R Z7849 u118 118),(R u65 Z233 65)⟩,⟨(R u82 Z1107 82),(R (R Z5367 u32 32) u96 96),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z2145,(R Z6356 u88 88),Z2145,Z2145⟩,⟨(R u127 Z3049 127),(R Z7088 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z471,(R (R Z4757 u32 32) u96 96),Z471,Z471⟩,⟨Z1363,(R (R Z5560 u90 90) u103 103),Z1363,Z1363⟩,⟨(R u38 Z2356 38),(R Z6593 u118 118),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3226,(R Z7381 u118 118),Z3226,Z3226⟩⟩,⟨⟨Z691,(R (R Z4923 u76 76) u90 90),Z691,Z691⟩,⟨Z1546,(R (R Z5749 u32 32) u96 96),Z1546,Z1546⟩,⟨(R u113 Z2537 113),Z6815,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3432,(R Z7553 u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,(R Z7732 u118 118),(R u1 Z40 1)⟩,⟨Z970,(R Z5194 u90 90),Z970,Z970⟩,⟨(R u38 Z2031 38),(R Z6100 u70 70),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z2880,(R Z6971 u70 70),Z2880,Z2880⟩⟩,⟨⟨(R u15 Z315 15),(R Z3993 u90 90),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1183,Z5397,Z1183,Z1183⟩,⟨(R u108 Z2175 108),Z6414,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3099,(R Z7118 u98 98),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z513 15),Z4795,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1396,(R (R Z5601 u32 32) u96 96),Z1396,Z1396⟩,⟨Z2380,(R Z6702 u118 118),Z2380,Z2380⟩,⟨(R u127 Z3253 127),(R Z7444 u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z720,(R (R Z4952 u76 76) u90 90),Z720,Z720⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5845,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2598 49),(R Z6839 u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3467,(R Z7586 u118 118),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3764,(R Z7755 u98 98),(R u65 Z127 65)⟩,⟨Z1005,(R (R Z5262 u32 32) u96 96),Z1005,Z1005⟩,⟨Z2047,(R Z6162 u118 118),Z2047,Z2047⟩,⟨(R u113 Z2955 113),(R (R Z6992 u70 70) u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z375,Z4292,Z375,Z375⟩,⟨Z1238,(R (R (R Z5454 u32 32) u96 96) u100 100),Z1238,Z1238⟩,⟨(R u108 Z2274 108),(R Z6488 u118 118),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3127 63),(R Z7143 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z579,(R (R Z4827 u32 32) u96 96),Z579,Z579⟩,⟨Z1447,(R Z5665 u100 100),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6729 u70 70) u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3270 63),(R Z7503 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5010 u32 32) u76 76) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1822,Z5978,Z1822,Z1822⟩,⟨Z2661,(R Z6867 u118 118),Z2661,Z2661⟩,⟨Z3545,Z7639,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z167,Z3828,(R Z7794 u118 118),Z167⟩,⟨(R Z1071 u81 81),(R Z5311 u120 120),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2110,(R Z6288 u118 118),Z2110,Z2110⟩,⟨Z3003,(R Z7016 u70 70),Z3003,Z3003⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4543 u32 32) u96 96) u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1294,(R (R Z5529 u90 90) u120 120),Z1294,Z1294⟩,⟨Z2327,(R Z6543 u98 98),Z2327,Z2327⟩,⟨Z3197,(R (R Z7310 u88 88) u98 98),Z3197,Z3197⟩⟩,⟨⟨Z643,(R Z4866 u100 100),Z643,Z643⟩,⟨Z1496,(R (R Z5732 u32 32) u96 96),Z1496,Z1496⟩,⟨Z2504,Z6784,Z2504,Z2504⟩,⟨Z3353,(R (R Z7525 u88 88) u98 98),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z786 79),(R Z5070 u120 120),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1879 38),(R Z6030 u70 70),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R (R Z2698 u100 100) u120 120),(R Z6897 u70 70),(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩,⟨Z3591,Z7660,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3680,Z7701,(R u65 Z23 65)⟩,⟨Z948,(R (R Z5141 u32 32) u96 96),Z948,Z948⟩,⟨(R u38 Z1939 38),(R Z6075 u70 70),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u63 Z2820 63),(R (R Z6951 u70 70) u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z244 u70 70),Z3875,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1135,(R (R Z5371 u32 32) u96 96),Z1135,Z1135⟩,⟨Z2155,(R Z6366 u88 88),Z2155,Z2155⟩,⟨(R u127 Z3057 127),(R (R Z7093 u88 88) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z478,Z4769,Z478,Z478⟩,⟨Z1370,(R Z5567 u90 90),Z1370,Z1370⟩,⟨Z2360,Z6608,Z2360,Z2360⟩,⟨(R u63 Z3232 63),(R Z7399 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z695,(R Z4930 u76 76),Z695,Z695⟩,⟨(R Z1551 u90 90),(R (R Z5764 u100 100) u103 103),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2543 49),Z6820,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3437,(R Z7563 u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3722,(R (R Z7739 u98 98) u118 118),(R u82 (R u65 Z64 65) 82)⟩,⟨Z978,(R Z5222 u90 90),Z978,Z978⟩,⟨Z2035,(R Z6114 u88 88),Z2035,Z2035⟩,⟨Z2885,(R Z6975 u70 70),Z2885,Z2885⟩⟩,⟨⟨(R u79 Z331 79),(R Z4060 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1189,Z5410,Z1189,Z1189⟩,⟨Z2189,(R Z6444 u118 118),Z2189,Z2189⟩,⟨(R u108 Z3107 108),Z7127,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4799 u90 90),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1404,(R (R Z5606 u32 32) u96 96),Z1404,Z1404⟩,⟨Z2387,(R Z6712 u118 118),Z2387,Z2387⟩,⟨(R u127 Z3257 127),Z7458,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4976 u76 76) u90 90) u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1736,Z5890,Z1736,Z1736⟩,⟨(R u113 Z2622 113),(R Z6844 u98 98),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3503,(R Z7593 u98 98),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z139,Z3773,(R Z7763 u98 98),Z139⟩,⟨(R Z1021 u88 88),(R (R Z5266 u32 32) u96 96),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R (R (R (R Z2077 u100 100) u102 102) u103 103) u120 120),(R Z6240 u88 88),(R (R (R (R Z2077 u100 100) u102 102) u103 103) u120 120),(R (R (R (R Z2077 u100 100) u102 102) u103 103) u120 120)⟩,⟨Z2965,(R (R Z6997 u70 70) u98 98),Z2965,Z2965⟩⟩,⟨⟨Z379,(R (R (R Z4380 u32 32) u90 90) u96 96),Z379,Z379⟩,⟨Z1260,(R (R Z5459 u32 32) u96 96),Z1260,Z1260⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6500,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨(R u127 Z3152 127),(R Z7156 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4846 u120 120),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1471,(R (R (R Z5712 u32 32) u96 96) u100 100),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6738 u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3296 127),(R Z7509 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5029 u76 76) u103 103),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1830,Z5988,Z1830,Z1830⟩,⟨Z2667,Z6878,Z2667,Z2667⟩,⟨Z3555,(R Z7643 u98 98),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3832,(R Z7801 u118 118),(R (R Z189 u76 76) u100 100)⟩,⟨Z1076,(R (R Z5332 u90 90) u103 103),Z1076,Z1076⟩,⟨Z2122,Z6302,Z2122,Z2122⟩,⟨(R Z3013 u90 90),(R Z7021 u70 70),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4640 u103 103) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1301,(R (R (R Z5536 u32 32) u90 90) u96 96),Z1301,Z1301⟩,⟨Z2342,(R Z6556 u98 98),Z2342,Z2342⟩,⟨Z3201,(R Z7333 u98 98),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z648 79),(R Z4904 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1505,(R (R Z5736 u32 32) u96 96),Z1505,Z1505⟩,⟨(R u49 Z2517 49),(R Z6795 u88 88),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3372,(R (R Z7530 u88 88) u98 98),Z3372,Z3372⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5081,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z6042 u70 70),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u49 Z2719 49),(R (R Z6918 u70 70) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3620,Z7672,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3686,(R Z7710 u118 118),(R u65 Z28 65)⟩,⟨Z952,(R (R (R Z5145 u32 32) u96 96) u120 120),Z952,Z952⟩,⟨(R u38 Z1943 38),(R Z6087 u70 70),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R (R Z2855 u103 103) u120 120),(R (R (R Z6957 u70 70) u88 88) u118 118),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z261,Z3879,Z261,Z261⟩,⟨Z1167,(R (R Z5379 u100 100) u120 120),Z1167,Z1167⟩,⟨(R Z2162 u44 44),(R Z6380 u88 88),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3082,Z7100,Z3082,Z3082⟩⟩,⟨⟨Z492,(R Z4781 u120 120),Z492,Z492⟩,⟨Z1382,(R Z5573 u90 90),Z1382,Z1382⟩,⟨Z2364,Z6628,Z2364,Z2364⟩,⟨(R u63 Z3238 63),(R Z7410 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z704,(R (R (R Z4941 u32 32) u76 76) u96 96),Z704,Z704⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5771 u100 100) u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2549 49),Z6828,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3452,Z7567,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3739,(R Z7745 u98 98),(R u1 Z91 1)⟩,⟨Z988,(R Z5230 u90 90),Z988,Z988⟩,⟨Z2039,Z6124,Z2039,Z2039⟩,⟨(R u49 Z2927 49),(R Z6981 u70 70),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z349 u103 103),Z4128,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1198,(R (R (R Z5420 u32 32) u90 90) u96 96),Z1198,Z1198⟩,⟨(R u108 Z2217 108),(R Z6456 u98 98),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3112,(R Z7131 u98 98),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z555 79),(R Z4813 u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1414,(R Z5647 u120 120),Z1414,Z1414⟩,⟨(R Z2396 u102 102),(R Z6719 u70 70),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3261 127),(R Z7488 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4997 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1788,(R Z5956 u70 70),Z1788,Z1788⟩,⟨(R u113 Z2633 113),Z6849,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3517,(R Z7610 u118 118),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z150,Z3797,(R Z7767 u98 98),Z150⟩,⟨Z1051,(R (R Z5274 u100 100) u120 120),Z1051,Z1051⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),(R Z6254 u98 98),(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨Z2984,(R Z7002 u70 70),Z2984,Z2984⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R (R Z4515 u32 32) u96 96) u100 100),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z5463 u32 32) u96 96),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2295,(R Z6527 u118 118),Z2295,Z2295⟩,⟨(R u127 Z3163 127),Z7162,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z618,(R (R Z4853 u32 32) u96 96),Z618,Z618⟩,⟨Z1480,(R (R (R Z5716 u32 32) u96 96) u100 100),Z1480,Z1480⟩,⟨(R Z2477 u44 44),Z6744,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3319,(R Z7515 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z757 79),(R Z5038 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1839 u44 44),Z5996,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2672,(R Z6883 u118 118),Z2672,Z2672⟩,⟨Z3564,(R Z7648 u98 98),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z194,Z3854,(R Z7817 u118 118),Z194⟩,⟨Z1084,(R Z5339 u90 90),Z1084,Z1084⟩,⟨Z2133,Z6316,Z2133,Z2133⟩,⟨(R Z3017 u90 90),(R (R Z7034 u70 70) u118 118),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4737 u76 76) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1310 u18 18),(R (R (R Z5540 u32 32) u90 90) u96 96),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2347,(R (R Z6563 u98 98) u118 118),Z2347,Z2347⟩,⟨Z3210,(R Z7351 u118 118),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z659 79),(R Z4909 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1510,(R (R Z5741 u32 32) u96 96),Z1510,Z1510⟩,⟨(R u113 Z2526 113),(R Z6803 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3393,(R (R Z7537 u88 88) u118 118),Z3393,Z3393⟩⟩,⟨⟨(R u82 Z903 82),(R (R Z5091 u32 32) u96 96),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R u38 Z1927 38),(R Z6050 u70 70),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2744 113),(R Z6929 u70 70),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3639,(R Z7685 u118 118),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3708,Z7722,Z35⟩,⟨(R Z965 u81 81),(R (R Z5154 u100 100) u120 120),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z1998,(R (R Z6094 u70 70) u118 118),Z1998,Z1998⟩,⟨Z2874,(R Z6964 u70 70),Z2874,Z2874⟩⟩,⟨⟨(R u38 Z267 38),Z3884,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1176 u88 88),(R Z5393 u103 103),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2168,Z6402,Z2168,Z2168⟩,⟨(R Z3094 u44 44),Z7114,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4788 u32 32) u96 96),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1390,(R (R Z5581 u90 90) u120 120),Z1390,Z1390⟩,⟨(R u38 Z2368 38),Z6672,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3249 127),(R Z7432 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z713,(R Z4946 u76 76),Z713,Z713⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5786 u100 100) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2594,Z6835,Z2594,Z2594⟩,⟨Z3458,(R Z7576 u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3760,(R Z7750 u98 98),(R u65 Z116 65)⟩,⟨(R u82 Z998 82),(R (R Z5247 u32 32) u96 96),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u38 Z2043 38),Z6134,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u113 Z2946 113),(R Z6985 u70 70),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z365,(R (R Z4271 u32 32) u96 96),Z365,Z365⟩,⟨Z1205,(R Z5427 u90 90),Z1205,Z1205⟩,⟨(R u108 Z2224 108),Z6470,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3117 108),(R Z7136 u98 98),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z567,(R Z4819 u90 90),Z567,Z567⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z5659 u32 32) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R Z2400 u102 102),(R Z6723 u70 70),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3265 63),(R Z7497 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5006 u32 32) u76 76) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5970,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2645,Z6855,Z2645,Z2645⟩,⟨Z3525,(R Z7630 u118 118),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z160,Z3811,(R Z7780 u118 118),Z160⟩,⟨Z1058,Z5292,Z1058,Z1058⟩,⟨Z2095,Z6272,Z2095,Z2095⟩,⟨Z2992,(R Z7012 u70 70),Z2992,Z2992⟩⟩,⟨⟨Z406,(R (R Z4532 u32 32) u96 96),Z406,Z406⟩,⟨(R Z1287 u81 81),(R Z5514 u90 90),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2317,(R Z6536 u98 98),Z2317,Z2317⟩,⟨Z3177,(R Z7170 u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4857 u32 32) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1491,(R (R (R Z5728 u32 32) u96 96) u103 103),Z1491,Z1491⟩,⟨(R u108 Z2493 108),(R Z6769 u98 98),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3325,(R Z7521 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z762 15),(R Z5059 u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1871,Z6016,Z1871,Z1871⟩,⟨(R (R Z2694 u100 100) u120 120),(R (R Z6891 u70 70) u98 98),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3575,Z7653,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3861,Z7831,(R u1 Z206 1)⟩,⟨Z1091,(R (R Z5352 u32 32) u96 96),Z1091,Z1091⟩,⟨Z2141,Z6348,Z2141,Z2141⟩,⟨(R u63 Z3025 63),(R Z7083 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z455,(R Z4744 u76 76),Z455,Z455⟩,⟨Z1343,(R (R Z5545 u90 90) u100 100),Z1343,Z1343⟩,⟨Z2352,Z6572,Z2352,Z2352⟩,⟨Z3219,(R (R Z7360 u98 98) u118 118),Z3219,Z3219⟩⟩,⟨⟨Z676,(R Z4914 u76 76),Z676,Z676⟩,⟨Z1520,(R (R Z5745 u32 32) u96 96),Z1520,Z1520⟩,⟨(R u113 Z2531 113),Z6807,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3412,(R Z7548 u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u82 (R Z913 u81 81) 82),(R Z5110 u90 90),(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨(R u38 Z1931 38),(R Z6060 u70 70),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u38 Z2767 38),(R Z6935 u70 70),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3652,(R Z7689 u98 98),Z3652,Z3652⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3672,(R (R Z7695 u98 98) u118 118),(R u65 Z19 65)⟩,⟨Z939,(R (R Z5127 u32 32) u96 96),Z939,Z939⟩,⟨(R u38 Z1936 38),(R Z6068 u70 70),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2806,(R (R Z6948 u70 70) u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z237 65),Z3868,(R Z7851 u118 118),(R u65 Z237 65)⟩,⟨(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R Z5368 u32 32) u96 96),(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨Z2146,(R Z6360 u88 88),Z2146,Z2146⟩,⟨(R u127 Z3050 127),(R Z7089 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z472,(R Z4758 u100 100),Z472,Z472⟩,⟨Z1364,(R (R Z5561 u90 90) u103 103),Z1364,Z1364⟩,⟨(R u38 Z2357 38),(R Z6594 u118 118),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R Z3227 u118 118),(R Z7395 u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z692,(R (R (R Z4926 u32 32) u76 76) u96 96),Z692,Z692⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R (R Z5750 u32 32) u96 96) u120 120),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6816 u118 118),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3433,(R Z7556 u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3718,(R Z7734 u98 98),(R u1 Z42 1)⟩,⟨Z975,(R (R Z5197 u32 32) u96 96),Z975,Z975⟩,⟨(R u38 Z2032 38),Z6108,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2882,(R (R Z6972 u70 70) u98 98),Z2882,Z2882⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4005 u32 32) u96 96),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1185,Z5401,Z1185,Z1185⟩,⟨(R u108 Z2178 108),Z6416,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u108 Z3100 108),Z7121,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4796 u120 120),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1397,(R (R Z5602 u32 32) u96 96),Z1397,Z1397⟩,⟨Z2381,(R Z6704 u118 118),Z2381,Z2381⟩,⟨(R u127 Z3254 127),(R Z7446 u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z721 u70 70),(R (R (R Z4955 u32 32) u76 76) u96 96),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5850 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2609 49),(R Z6840 u98 98),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3498,Z7587,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3765,(R Z7756 u98 98),(R u65 Z128 65)⟩,⟨(R u82 Z1010 82),(R (R Z5263 u32 32) u96 96),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2048,(R Z6164 u118 118),Z2048,Z2048⟩,⟨(R u113 Z2956 113),(R (R Z6993 u70 70) u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z376,Z4296,Z376,Z376⟩,⟨Z1254,(R (R (R Z5456 u32 32) u96 96) u103 103),Z1254,Z1254⟩,⟨(R u108 Z2280 108),Z6490,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u63 Z3128 63),Z7145,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z582,Z4834,Z582,Z582⟩,⟨Z1452,(R (R (R (R Z5709 u32 32) u96 96) u100 100) u103 103),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6734 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3272 63),(R Z7505 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5011 u32 32) u76 76) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1824,Z5980,Z1824,Z1824⟩,⟨Z2664,Z6868,Z2664,Z2664⟩,⟨Z3546,Z7640,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z173,Z3829,Z7795,Z173⟩,⟨(R Z1072 u81 81),Z5312,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2112,Z6292,Z2112,Z2112⟩,⟨Z3005,(R Z7018 u70 70),Z3005,Z3005⟩⟩,⟨⟨(R u1 Z423 1),(R (R (R Z4544 u32 32) u96 96) u120 120),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1295,(R (R (R (R Z5532 u32 32) u90 90) u96 96) u100 100),Z1295,Z1295⟩,⟨Z2329,(R Z6544 u98 98),Z2329,Z2329⟩,⟨Z3198,(R Z7311 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z645 79),(R Z4879 u103 103),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1497,(R (R Z5733 u32 32) u96 96),Z1497,Z1497⟩,⟨(R u49 Z2509 49),Z6790,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3355,(R (R Z7527 u88 88) u98 98),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z788 79),Z5071,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z1880 38),(R Z6032 u70 70),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R (R Z2699 u100 100) u120 120),(R Z6898 u70 70),(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩,⟨Z3593,(R Z7665 u118 118),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3682,Z7702,(R u65 Z24 65)⟩,⟨Z949,(R (R Z5142 u32 32) u96 96),Z949,Z949⟩,⟨(R u38 Z1940 38),(R Z6076 u70 70),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u63 Z2826 63),(R (R Z6952 u70 70) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u38 Z251 38),Z3876,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1153,(R (R Z5372 u32 32) u96 96),Z1153,Z1153⟩,⟨Z2156,(R Z6368 u88 88),Z2156,Z2156⟩,⟨(R u127 Z3062 127),(R Z7094 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z481,(R Z4770 u90 90),Z481,Z481⟩,⟨Z1371,(R Z5568 u90 90),Z1371,Z1371⟩,⟨Z2361,Z6616,Z2361,Z2361⟩,⟨(R u63 Z3233 63),(R Z7400 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z696,(R Z4931 u76 76),Z696,Z696⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R (R Z5765 u100 100) u103 103) u120 120),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u49 Z2544 49),Z6822,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3439,(R (R Z7564 u88 88) u118 118),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3724,(R Z7740 u98 98),(R u82 (R u65 Z69 65) 82)⟩,⟨Z979,(R (R (R Z5224 u32 32) u90 90) u96 96),Z979,Z979⟩,⟨Z2036,(R Z6116 u88 88),Z2036,Z2036⟩,⟨Z2912,(R Z6978 u70 70),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4077 u32 32) u76 76) u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1192,(R Z5412 u120 120),Z1192,Z1192⟩,⟨(R Z2211 u44 44),Z6448,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u108 Z3109 108),(R Z7128 u98 98),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4802 u32 32) u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1408,(R (R Z5607 u32 32) u96 96),Z1408,Z1408⟩,⟨Z2390,(R Z6713 u70 70),Z2390,Z2390⟩,⟨(R u127 Z3258 127),(R Z7459 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z4980 u32 32) u76 76) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1765,(R Z5898 u88 88),Z1765,Z1765⟩,⟨(R u113 Z2623 113),(R Z6845 u98 98),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3505,(R Z7594 u98 98),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z141,Z3774,(R (R Z7764 u98 98) u118 118),Z141⟩,⟨Z1023,(R (R Z5267 u32 32) u96 96),Z1023,Z1023⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),Z6244,(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,⟨Z2977,(R (R Z6998 u70 70) u98 98),Z2977,Z2977⟩⟩,⟨⟨Z386,(R (R Z4428 u32 32) u96 96),Z386,Z386⟩,⟨Z1273,(R (R Z5460 u32 32) u96 96),Z1273,Z1273⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6504,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R u127 Z3153 127),Z7157,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z589 u44 44),(R (R (R Z4849 u32 32) u96 96) u100 100),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1473,(R (R (R Z5713 u32 32) u96 96) u100 100),Z1473,Z1473⟩,⟨Z2454,Z6739,Z2454,Z2454⟩,⟨(R (R Z3316 u96 96) u120 120),(R (R Z7510 u88 88) u118 118),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5032 u76 76) u103 103),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1831,(R Z5990 u98 98),Z1831,Z1831⟩,⟨Z2668,Z6880,Z2668,Z2668⟩,⟨Z3559,(R Z7644 u98 98),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3842,Z7812,(R (R Z191 u76 76) u100 100)⟩,⟨Z1078,(R Z5333 u90 90),Z1078,Z1078⟩,⟨Z2125,Z6308,Z2125,Z2125⟩,⟨(R Z3014 u90 90),(R Z7026 u70 70),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4733 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1304,(R (R (R Z5537 u32 32) u90 90) u96 96),Z1304,Z1304⟩,⟨Z2343,(R Z6558 u98 98),Z2343,Z2343⟩,⟨Z3202,Z7340,Z3202,Z3202⟩⟩,⟨⟨(R u79 Z656 79),(R Z4905 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1506,(R (R Z5737 u32 32) u96 96),Z1506,Z1506⟩,⟨(R u49 Z2519 49),(R (R Z6796 u88 88) u98 98),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3375,(R Z7532 u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5082,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z6044 u70 70),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u113 Z2738 113),(R Z6920 u70 70),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3632,Z7674,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3688,Z7715,(R u65 Z30 65)⟩,⟨Z960,(R (R Z5146 u32 32) u96 96),Z960,Z960⟩,⟨(R u38 Z1944 38),(R Z6088 u70 70),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2870,(R (R Z6958 u70 70) u88 88),Z2870,Z2870⟩⟩,⟨⟨(R u38 Z262 38),Z3880,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1168,(R Z5380 u100 100),Z1168,Z1168⟩,⟨(R u108 Z2163 108),(R (R Z6394 u88 88) u118 118),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3086,Z7107,Z3086,Z3086⟩⟩,⟨⟨Z503,Z4784,Z503,Z503⟩,⟨Z1387,(R Z5577 u90 90),Z1387,Z1387⟩,⟨(R u38 Z2365 38),(R Z6647 u118 118),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3241 63),(R Z7424 u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z707,(R (R Z4942 u76 76) u100 100),Z707,Z707⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5772 u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2569 113),(R Z6829 u98 98),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3454,Z7571,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3756,(R (R Z7746 u98 98) u118 118),(R u1 Z92 1)⟩,⟨Z989,(R Z5231 u90 90),Z989,Z989⟩,⟨Z2040,Z6128,Z2040,Z2040⟩,⟨(R u49 Z2932 49),(R (R Z6982 u70 70) u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z353,(R (R Z4148 u32 32) u96 96),Z353,Z353⟩,⟨Z1201,(R (R Z5423 u90 90) u103 103),Z1201,Z1201⟩,⟨(R u108 Z2218 108),Z6458,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3113 108),(R Z7133 u98 98),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4815 u32 32) u90 90) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1429,(R Z5650 u120 120),Z1429,Z1429⟩,⟨Z2397,(R Z6720 u70 70),Z2397,Z2397⟩,⟨(R u127 Z3262 127),(R (R Z7491 u88 88) u98 98),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R (R Z5002 u32 32) u76 76) u96 96) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1789,Z5958,Z1789,Z1789⟩,⟨(R u113 Z2634 113),Z6852,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3519,Z7615,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z152,Z3799,(R (R Z7768 u98 98) u118 118),Z152⟩,⟨Z1052,(R Z5276 u100 100),Z1052,Z1052⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),(R Z6256 u98 98),(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨Z2986,(R Z7006 u70 70),Z2986,Z2986⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R (R (R Z4516 u32 32) u96 96) u100 100),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5500 u120 120),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2300,(R Z6528 u118 118),Z2300,Z2300⟩,⟨(R u127 Z3164 127),Z7167,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4854 u32 32) u96 96),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1481,(R (R (R Z5725 u32 32) u96 96) u103 103),Z1481,Z1481⟩,⟨Z2478,Z6745,Z2478,Z2478⟩,⟨Z3320,(R Z7518 u88 88),Z3320,Z3320⟩⟩,⟨⟨Z758,(R (R Z5051 u76 76) u120 120),Z758,Z758⟩,⟨(R Z1840 u44 44),Z6000,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2673,(R (R Z6887 u70 70) u88 88),Z2673,Z2673⟩,⟨Z3566,(R Z7649 u98 98),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3858,(R Z7821 u118 118),(R u1 Z195 1)⟩,⟨Z1085,(R (R Z5341 u32 32) u96 96),Z1085,Z1085⟩,⟨Z2134,Z6338,Z2134,Z2134⟩,⟨Z3018,(R (R Z7036 u70 70) u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4740 u32 32) u76 76) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1312 u18 18),(R (R (R Z5541 u32 32) u90 90) u96 96),(R Z1312 u18 18),(R Z1312 u18 18)⟩,⟨Z2348,(R (R Z6564 u98 98) u118 118),Z2348,Z2348⟩,⟨Z3213,(R Z7353 u98 98),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4910 u32 32) u76 76) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1517,(R (R Z5742 u32 32) u96 96),Z1517,Z1517⟩,⟨(R u113 Z2527 113),(R (R Z6804 u88 88) u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3394,(R Z7538 u88 88),Z3394,Z3394⟩⟩,⟨⟨(R u82 Z906 82),(R (R (R Z5104 u32 32) u90 90) u96 96),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u38 Z1928 38),(R Z6052 u70 70),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2745 113),(R (R Z6930 u70 70) u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3641,Z7686,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3710,Z7727,(R u1 Z36 1)⟩,⟨(R Z966 u81 81),(R Z5155 u100 100),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2001,(R (R Z6095 u70 70) u118 118),Z2001,Z2001⟩,⟨Z2875,(R Z6968 u70 70),Z2875,Z2875⟩⟩,⟨⟨Z268,Z3885,Z268,Z268⟩,⟨(R Z1177 u88 88),(R (R Z5394 u103 103) u120 120),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2169,Z6408,Z2169,Z2169⟩,⟨(R Z3095 u44 44),Z7115,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4789 u100 100),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1392,(R Z5583 u90 90),Z1392,Z1392⟩,⟨Z2375,(R Z6694 u118 118),Z2375,Z2375⟩,⟨(R u127 Z3250 127),(R Z7434 u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z716,(R Z4947 u76 76),Z716,Z716⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5787 u100 100) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2595 49),Z6836,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3460,Z7577,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3761,(R Z7751 u98 98),(R u65 Z117 65)⟩,⟨(R u82 Z999 82),(R (R (R Z5258 u32 32) u96 96) u100 100),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u38 Z2044 38),Z6136,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u113 Z2947 113),(R Z6988 u70 70),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z366,(R (R Z4272 u32 32) u96 96),Z366,Z366⟩,⟨(R Z1207 u32 32),(R (R Z5432 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2241,Z6472,Z2241,Z2241⟩,⟨Z3119,Z7138,Z3119,Z3119⟩⟩,⟨⟨Z568,(R Z4821 u90 90),Z568,Z568⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R (R Z5660 u32 32) u96 96) u120 120),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2401,(R Z6724 u70 70),Z2401,Z2401⟩,⟨(R u63 Z3266 63),(R (R Z7499 u88 88) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5007 u32 32) u76 76) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1817 u103 103),Z5972,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2647,Z6856,Z2647,Z2647⟩,⟨Z3528,(R Z7632 u118 118),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z161,Z3823,Z7781,Z161⟩,⟨Z1063,(R Z5295 u120 120),Z1063,Z1063⟩,⟨Z2096,Z6280,Z2096,Z2096⟩,⟨Z2994,(R Z7013 u70 70),Z2994,Z2994⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4536 u32 32) u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1289,(R (R Z5518 u90 90) u120 120),Z1289,Z1289⟩,⟨Z2318,(R Z6538 u98 98),Z2318,Z2318⟩,⟨Z3194,Z7171,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4858 u32 32) u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1492,(R (R (R (R Z5729 u32 32) u96 96) u103 103) u120 120),Z1492,Z1492⟩,⟨Z2494,(R Z6777 u118 118),Z2494,Z2494⟩,⟨Z3328,(R (R Z7522 u88 88) u98 98),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5062 u32 32) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1873 38),(R Z6022 u118 118),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2695 u120 120),(R Z6893 u70 70),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3578,Z7657,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3862,(R Z7832 u118 118),(R u1 Z212 1)⟩,⟨Z1092,(R (R (R Z5363 u32 32) u96 96) u100 100),Z1092,Z1092⟩,⟨Z2142,(R Z6350 u88 88),Z2142,Z2142⟩,⟨(R u63 Z3031 63),(R Z7084 u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z459,(R Z4747 u76 76),Z459,Z459⟩,⟨Z1345,(R (R Z5547 u90 90) u100 100),Z1345,Z1345⟩,⟨(R u38 Z2353 38),Z6576,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3222,Z7367,Z3222,Z3222⟩⟩,⟨⟨Z688,(R Z4916 u76 76),Z688,Z688⟩,⟨Z1534,(R (R Z5746 u32 32) u96 96),Z1534,Z1534⟩,⟨(R u113 Z2532 113),(R Z6808 u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3417,(R Z7549 u88 88),Z3417,Z3417⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R Z5111 u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u38 Z1932 38),(R (R Z6062 u70 70) u98 98),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2768,(R Z6939 u70 70),Z2768,Z2768⟩,⟨Z3654,(R Z7690 u98 98),Z3654,Z3654⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32820 ok32820)
