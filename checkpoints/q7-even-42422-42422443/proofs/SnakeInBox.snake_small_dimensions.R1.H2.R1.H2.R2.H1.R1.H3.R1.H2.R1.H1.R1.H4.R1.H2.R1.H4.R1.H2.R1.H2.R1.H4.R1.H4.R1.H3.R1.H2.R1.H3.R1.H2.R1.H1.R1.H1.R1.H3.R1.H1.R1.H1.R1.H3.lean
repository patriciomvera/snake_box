import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s28094 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 89619862126608) (lf 90117) (lf 90117)) (node (lf 1368103) (lf 837764095133827116) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 1004413780731969604) (lf 57729259987013) (lf 57729259987013)) (node (lf 112434676543674628493180980) (lf 107756703416356) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 109960827576452) (lf 10939531340) (lf 109960827576452) (lf 109960827576452)) (node (lf 25841409253391) (lf 1135006070466150452) (lf 25841409253391) (lf 25841409253391)) (node (lf 8929206034056095482002) (lf 9127100424) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139105067245805) (lf 129753513033766) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10805715085) (lf 819749693805658136) (lf 10805715085) (lf 10805715085)) (node (lf 64325524299797) (lf 131948912312404) (lf 64325524299797) (lf 64325524299797)) (node (lf 1990891) (lf 81373255860236) (lf 1990891) (lf 1990891)) (node (lf 3522835) (lf 120959835652156) (lf 3522835) (lf 3522835))) (node (node (lf 12550627475) (lf 7379472334386467536924) (lf 12550627475) (lf 12550627475)) (node (lf 4094124085) (lf 122608700391460) (lf 4094124085) (lf 4094124085)) (node (lf 139104127639725) (lf 7453232284685629177876) (lf 139104127639725) (lf 139104127639725)) (lf 3457359))) (node (node (node (lf 1597579) (lf 981874339434151964) (lf 1597579) (lf 1597579)) (node (lf 7046897703) (lf 1135001672419475500) (lf 7046897703) (lf 7046897703)) (node (lf 99740291233317385788735498) (lf 14966997074) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986667575) (lf 13556596772) (lf 7986667575) (lf 7986667575))) (node (node (lf 13624500363) (lf 6641530507245635469328) (lf 13624500363) (lf 13624500363)) (node (lf 16174669969) (lf 7896107285733515526202) (lf 16174669969) (lf 16174669969)) (node (lf 9076798001593970114710) (lf 7305676339897124077576) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974959) (lf 882798992432857130) (lf 974959) (lf 974959))) (node (node (lf 14161207443) (lf 1135002771930857496) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957911) (lf 1004393985495842824) (lf 101717107957911) (lf 101717107957911)) (node (lf 7852564517) (lf 747674507984289804) (lf 7852564517) (lf 7852564517)) (node (lf 3326245) (lf 945863680867319876) (lf 3326245) (lf 3326245))) (node (node (lf 121506840682637) (lf 7379535384781250838556) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564859) (lf 122606687060006) (lf 1564859) (lf 1564859)) (node (lf 7449960495) (lf 1098959680723976212) (lf 7449960495) (lf 7449960495)) (lf 3318163))) (node (node (node (lf 10000375941) (lf 963877534184423468) (lf 10000375941) (lf 10000375941)) (node (lf 96218878664843) (lf 95663954690094) (lf 96218878664843) (lf 96218878664843)) (node (lf 12322920488879339913230) (lf 134153237332072) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13872528070710259417144) (lf 1099008059235991588) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 95118293049477) (lf 8043591143241168617488) (lf 95118293049477) (lf 95118293049477)) (node (lf 92487031319405306755432466) (lf 1135017065582264392) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 139103053766813) (lf 74773770502152) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445859000902036996286) (lf 129754318340146) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 810733704834072708) (lf 900822184887795736) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3825655833) (lf 1062972116733624328) (lf 3825655833) (lf 3825655833)) (node (lf 7584161895) (lf 101164465455116) (lf 7584161895) (lf 7584161895)) (node (lf 3424567) (lf 115462277578826) (lf 3424567) (lf 3424567))) (node (node (lf 1319055) (lf 927827290783072284) (lf 1319055) (lf 1319055)) (node (lf 1728707) (lf 122610311839786) (lf 1728707) (lf 1728707)) (node (lf 1657386792662171752) (lf 1062970468271489044) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3244397))) (node (node (node (lf 11208417415) (lf 837769597188259894) (lf 11208417415) (lf 11208417415)) (node (lf 33538124898317) (lf 900818887963639860) (lf 33538124898317) (lf 33538124898317)) (node (lf 1728595) (lf 6567707497755597504520) (lf 1728595) (lf 1728595)) (node (lf 16980599019) (lf 11140562982) (lf 16980599019) (lf 16980599019))) (node (node (lf 11745222795) (lf 79171280338960) (lf 11745222795) (lf 11745222795)) (node (lf 31339638579221) (lf 117654187327564) (lf 31339638579221) (lf 31339638579221)) (node (lf 876645) (lf 115457848393736) (lf 876645) (lf 876645)) (node (lf 3187075) (lf 8707773031077955321912) (lf 3187075) (lf 3187075))) (node (node (lf 31337759285257) (lf 138546787221528) (lf 31337759285257) (lf 31337759285257)) (node (lf 16644513974) (lf 909832138022010900) (lf 16644513974) (lf 16644513974)) (node (lf 16846250187) (lf 990902978091761676) (lf 16846250187) (lf 16846250187)) (node (lf 3195205) (lf 16376365172) (lf 3195205) (lf 3195205))) (node (node (lf 270361) (lf 7379508371979579588652) (lf 270361) (lf 270361)) (node (lf 98531217785703672605851654) (lf 882810542673657912) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7718199347) (lf 882798990016725028) (lf 7718199347) (lf 7718199347)) (lf 3424633)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98966985670680) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 900814488574951468) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490512069) (lf 107764958167108) (lf 13490512069) (lf 13490512069)) (node (lf 139104933028069) (lf 129749620326436) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 2885804043) (lf 117658683703382) (lf 2885804043) (lf 2885804043)) (node (lf 1360147563759845390) (lf 7379535399074901999670) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 64327135043605) (lf 1098953083654012936) (lf 64327135043605) (lf 64327135043605)) (node (lf 141304224719069) (lf 1062940778773151782) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1187977) (lf 927836086473162776) (lf 1187977) (lf 1187977)) (node (lf 134702322573461) (lf 1080981565830070358) (lf 134702322573461) (lf 134702322573461)) (node (lf 1990819) (lf 765688905285795852) (lf 1990819) (lf 1990819)) (node (lf 3375385) (lf 15838576700) (lf 3375385) (lf 3375385))) (node (node (lf 14698373275) (lf 8855211860285916020764) (lf 14698373275) (lf 14698373275)) (node (lf 33539064504365) (lf 122609103093796) (lf 33539064504365) (lf 33539064504365)) (node (lf 139104127590573) (lf 747678908983590932) (lf 139104127590573) (lf 139104127590573)) (lf 3277139))) (node (node (node (lf 1409359877) (lf 1134996726765027356) (lf 1409359877) (lf 1409359877)) (node (lf 7046733833) (lf 1080958476085788716) (lf 7046733833) (lf 7046733833)) (node (lf 981897982089117834) (lf 1062972121699680338) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16712130743) (lf 14093533220) (lf 16712130743) (lf 16712130743))) (node (node (lf 42333143965709) (lf 9150287701274697891856) (lf 42333143965709) (lf 42333143965709)) (node (lf 131953073684624) (lf 1135009369000869946) (lf 131953073684624) (lf 131953073684624)) (node (lf 104576584825607806998102042) (lf 801715504489578504) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2105583) (lf 129753781469226) (lf 2105583) (lf 2105583))) (node (node (lf 7748434236364146507923) (lf 98961147199512) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669463) (lf 1004403881100640264) (lf 135802102669463) (lf 135802102669463)) (node (lf 16443547845) (lf 747674510937079820) (lf 16443547845) (lf 16443547845)) (node (lf 3260715) (lf 134153572876356) (lf 3260715) (lf 3260715))) (node (node (lf 990879889489084556) (lf 8855274910680699322396) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 175925887434784) (lf 12819152934) (lf 175925887434784) (lf 175925887434784)) (node (lf 16175194343) (lf 882786897804951572) (lf 16175194343) (lf 16175194343)) (lf 3473761))) (node (node (node (lf 1105927) (lf 810743601377476654) (lf 1105927) (lf 1105927)) (node (lf 129204227498123) (lf 1116988373153349678) (lf 129204227498123) (lf 129204227498123)) (node (lf 16040714439) (lf 6124949611188743929864) (lf 16040714439) (lf 16040714439)) (node (lf 140754200477940) (lf 990885387650285606) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 774704907479523466) (lf 9297969740255699828752) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 102816485367955) (lf 1117002666804412488) (lf 102816485367955) (lf 102816485367955)) (node (lf 16913244316) (lf 7748515291257270468616) (lf 16913244316) (lf 16913244316)) (node (lf 1056893) (lf 101162049568824) (lf 1056893) (lf 1056893))) (node (node (lf 810733704834072708) (lf 1116994970222805016) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3825639449) (lf 860288693293219852) (lf 3825639449) (lf 3825639449)) (node (lf 8121032777) (lf 882782497342455820) (lf 8121032777) (lf 8121032777)) (node (lf 3244349) (lf 120959835897930) (lf 3244349) (lf 3244349))) (node (node (lf 1269903) (lf 1134992876326518812) (lf 1269903) (lf 1269903)) (node (lf 97926681115941660810297348) (lf 1099000916034355242) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16175194349) (lf 801731996492808228) (lf 16175194349) (lf 16175194349)) (lf 3375473))) (node (node (node (lf 1122313) (lf 102265520750650) (lf 1122313) (lf 1122313)) (node (lf 59927477723173) (lf 963869282075770932) (lf 59927477723173) (lf 59927477723173)) (node (lf 63227623530515) (lf 7748299118475156291592) (lf 63227623530515) (lf 63227623530515)) (node (lf 16846315707) (lf 107763280150566) (lf 16846315707) (lf 16846315707))) (node (node (lf 13892968591) (lf 783712100156669976) (lf 13892968591) (lf 13892968591)) (node (lf 64325524299827) (lf 138546787385420) (lf 64325524299827) (lf 64325524299827)) (node (lf 942147) (lf 9127657480) (lf 942147) (lf 942147)) (node (lf 3293443) (lf 129754720993336) (lf 3293443) (lf 3293443))) (node (node (lf 10330428896601853558792) (lf 131948912214040) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 32439015923739) (lf 1062954525352886292) (lf 32439015923739) (lf 32439015923739)) (node (lf 1941613) (lf 129751768203276) (lf 1941613) (lf 1941613)) (node (lf 3342661) (lf 134155183489128) (lf 3342661) (lf 3342661))) (node (node (lf 794657) (lf 8043591158634331406380) (lf 794657) (lf 794657)) (node (lf 127008023060679) (lf 945860937456959544) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443662547) (lf 828760191729549348) (lf 16443662547) (lf 16443662547)) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 10939531288) (lf 1335429) (lf 1335429)) (node (lf 1035927981531652258) (lf 9298059827641410191404) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1663051) (lf 14966898758) (lf 1663051) (lf 1663051)) (node (lf 1135043461982863588) (lf 945863679390810148) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 9597722763) (lf 138549404860512) (lf 9597722763) (lf 9597722763)) (node (lf 11745419407) (lf 900819986669961270) (lf 11745419407) (lf 11745419407)) (node (lf 12618104422856248672278) (lf 7231871349203642138632) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153060609606975724) (lf 101166478721066) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 5570207763) (lf 94564442800152) (lf 5570207763) (lf 5570207763)) (node (lf 134152566751380) (lf 1135039055815114848) (lf 134152566751380) (lf 134152566751380)) (node (lf 7315726437) (lf 909804095509135372) (lf 7315726437) (lf 7315726437)) (node (lf 3490077) (lf 129749620686908) (lf 3490077) (lf 3490077))) (node (node (lf 33537050976269) (lf 6862999529118679597084) (lf 33537050976269) (lf 33537050976269)) (node (lf 4094074909) (lf 1826852) (lf 4094074909) (lf 4094074909)) (node (lf 1135039063399415980) (lf 7231925398996240449556) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3359063))) (node (node (node (lf 2483134469) (lf 837764099630121004) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 1116987273641721900) (lf 1400875) (lf 1400875)) (node (lf 59928551710789) (lf 1564776) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577781943) (lf 852004) (lf 16577781943) (lf 16577781943))) (node (node (lf 81000834017446539126980612) (lf 774698305845559312) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 1080966172667281466) (lf 1466419) (lf 1466419)) (node (lf 138003542139083) (lf 101164197019656) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056431) (lf 101167015591986) (lf 2056431) (lf 2056431))) (node (node (lf 46731190542357) (lf 1116991671687872536) (lf 46731190542357) (lf 46731190542357)) (node (lf 135801968320663) (lf 891817738707189768) (lf 135801968320663) (lf 135801968320663)) (node (lf 7047274535) (lf 765688906493804556) (lf 7047274535) (lf 7047274535)) (node (lf 3359023) (lf 1062957271447568452) (lf 3359023) (lf 3359023))) (node (node (lf 270359) (lf 7600959364060951412764) (lf 270359) (lf 270359)) (node (lf 175930450837536) (lf 1004400584847409194) (lf 175930450837536) (lf 175930450837536)) (node (lf 16040943791) (lf 8707773011286746021908) (lf 16040943791) (lf 16040943791)) (lf 3162467))) (node (node (node (lf 4764852231) (lf 981880387217866798) (lf 4764852231) (lf 4764852231)) (node (lf 8633913991695816810658) (lf 7379535397975390371892) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 13893181585) (lf 7305541231908302716936) (lf 13893181585) (lf 13893181585)) (node (lf 140754200477880) (lf 990889785696862246) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1140973575) (lf 900799095412162576) (lf 1140973575) (lf 1140973575)) (node (lf 6863008549520194945170) (lf 1135017065582428232) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 778319) (lf 8707745983091911983112) (lf 778319) (lf 778319)) (node (lf 8657969249) (lf 107764488110136) (lf 8657969249) (lf 8657969249))) (node (node (lf 5838675991) (lf 109957605818392) (lf 5838675991) (lf 5838675991)) (node (lf 991289) (lf 105013292859412) (lf 991289) (lf 991289)) (node (lf 7315742763) (lf 76972793757708) (lf 7315742763) (lf 7315742763)) (node (lf 3375425) (lf 14093713490) (lf 3375425) (lf 3375425))) (node (node (lf 1826959) (lf 9298239962830412316700) (lf 1826959) (lf 1826959)) (node (lf 1026930679425286276) (lf 1004410480989077554) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 17248952557) (lf 909818389160312868) (lf 17248952557) (lf 17248952557)) (lf 3539313))) (node (node (node (lf 4899086345) (lf 1080966176089964602) (lf 4899086345) (lf 4899086345)) (node (lf 11068532857727317475340) (lf 1135006070465986612) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 102158438002440724053245970) (lf 747672307484622856) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9298289549712696230074) (lf 7748542329347709157414) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1224996691971784716) (lf 85767007469592) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 33538930286629) (lf 113256140800078) (lf 33538930286629) (lf 33538930286629)) (node (lf 1925349) (lf 1062970467466182664) (lf 1925349) (lf 1925349)) (node (lf 3244301) (lf 1062950674377801784) (lf 3244301) (lf 3244301))) (node (node (lf 3959660571) (lf 131948912312344) (lf 3959660571) (lf 3959660571)) (node (lf 138001260109995) (lf 122606686879780) (lf 138001260109995) (lf 138001260109995)) (node (lf 68726792233005) (lf 801722100888141844) (lf 68726792233005) (lf 68726792233005)) (lf 3342663)) (node (node (lf 319523) (lf 9297969755648862617644) (lf 319523) (lf 319523)) (node (lf 118211393151111) (lf 105015709335608) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846315731) (lf 1098976173398310948) (lf 16846315731) (lf 16846315731)) (lf 3539325)))) (node (node (node (node (lf 1335431) (lf 783715955829489692) (lf 1335431) (lf 1335431)) (node (lf 3825524773) (lf 981879282807177260) (lf 3825524773) (lf 3825524773)) (node (lf 58829979623499) (lf 13557555274) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023543) (lf 1062957271447273508) (lf 2023543) (lf 2023543))) (node (node (lf 11476787339) (lf 79169937670160) (lf 11476787339) (lf 11476787339)) (node (lf 131403384938639) (lf 100062001266742) (lf 131403384938639) (lf 131403384938639)) (node (lf 1108007568553951430) (lf 8707610875103090622472) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153060609204256988) (lf 93465468174378) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 10403094675) (lf 810743593928343576) (lf 10403094675) (lf 10403094675)) (node (lf 11437512781245968695318) (lf 12818645087) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 7852630117) (lf 1062926485121433612) (lf 7852630117) (lf 7852630117)) (node (lf 3178789) (lf 111063828348996) (lf 3178789) (lf 3178789))) (node (node (lf 121506572230805) (lf 810733701276532764) (lf 121506572230805) (lf 121506572230805)) (node (lf 8389107741) (lf 129757338239012) (lf 8389107741) (lf 8389107741)) (node (lf 7584211051) (lf 828743699323617300) (lf 7584211051) (lf 7584211051)) (lf 3391835))) (node (node (node (lf 4630814725) (lf 94563100811308) (lf 4630814725) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 810743596881182766) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1495254455082893324) (lf 16376389748) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 66528306077753) (lf 129757136912420) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 86321394720907) (lf 783705506442493968) (lf 86321394720907) (lf 86321394720907)) (node (lf 63225610002451) (lf 109956800544840) (lf 63225610002451) (lf 63225610002451)) (node (lf 8191345281055680184474) (lf 882780298319200264) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2023647) (lf 107764085456946) (lf 2023647) (lf 2023647))) (node (node (lf 83418980840616371454885892) (lf 100061195714584) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9076653869361651826838) (lf 14966390792) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16577781959) (lf 765688909446594572) (lf 16577781959) (lf 16577781959)) (node (lf 3227955) (lf 129755660517446) (lf 3227955) (lf 3227955))) (node (node (lf 188431) (lf 85768350040092) (lf 188431) (lf 188431)) (node (lf 680003) (lf 891817740988891178) (lf 680003) (lf 680003)) (node (lf 8855513644349823500462) (lf 14765162516) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3309923))) (node (node (node (lf 11208302727) (lf 1135002774548742190) (lf 11208302727) (lf 11208302727)) (node (lf 1417261) (lf 8855274923874838855732) (lf 1417261) (lf 1417261)) (node (lf 13826064528) (lf 630578721601978376) (lf 13826064528) (lf 13826064528)) (node (lf 8389615675) (lf 101166210285606) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731956875) (lf 79171280273424) (lf 9731956875) (lf 9731956875)) (node (lf 8929061901273685835922) (lf 6443139148) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 193522637217886) (lf 9002902895471056437256) (lf 193522637217886) (lf 193522637217886)) (node (lf 17249050865) (lf 108863999754296) (lf 17249050865) (lf 17249050865))) (node (node (lf 12282159239) (lf 5637767192) (lf 12282159239) (lf 12282159239)) (node (lf 12416630964) (lf 860285395295158292) (lf 12416630964) (lf 12416630964)) (node (lf 15906726091) (lf 990899679556829196) (lf 15906726091) (lf 15906726091)) (node (lf 3506497) (lf 1098999269451268178) (lf 3506497) (lf 3506497))) (node (node (lf 2214830097) (lf 7379481350381815316524) (lf 2214830097) (lf 2214830097)) (node (lf 47834058006599) (lf 1062972119552196658) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852679251) (lf 1062940778772611108) (lf 7852679251) (lf 7852679251)) (lf 3277173))) (node (node (node (lf 900799099506311300) (lf 963880284506996808) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 15906218155) (lf 98962489638964) (lf 15906218155) (lf 15906218155)) (node (lf 1089990970954113218) (lf 74770817515528) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 114852675792889672658419772) (lf 945847188192903206) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1187983) (lf 1116978477548142616) (lf 1187983) (lf 1187983)) (node (lf 64325255864357) (lf 1135020364117311566) (lf 64325255864357) (lf 64325255864357)) (node (lf 1925351) (lf 666609713080860684) (lf 1925351) (lf 1925351)) (node (lf 3440913) (lf 120959432949820) (lf 3440913) (lf 3440913))) (node (node (lf 10537361555) (lf 1135039055815114776) (lf 10537361555) (lf 10537361555)) (node (lf 1126004372998078634) (lf 105015708942372) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 110016824868412175078228012) (lf 9932406804) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3342667)) (node (node (lf 1400995) (lf 9150404810258172526636) (lf 1400995) (lf 1400995)) (node (lf 8486430125394151096454) (lf 1826876) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2007157) (lf 120958627545124) (lf 2007157) (lf 2007157)) (lf 3506559))))) (node (node (node (node (node (lf 155653) (lf 1134996725959720976) (lf 155653) (lf 155653)) (node (lf 3691372583) (lf 8855274919476792344620) (lf 3691372583) (lf 3691372583)) (node (lf 40136939708425) (lf 1004418178778546244) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104933028083) (lf 491556) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1138699) (lf 138549404860492) (lf 1138699) (lf 1138699)) (node (lf 61026049810471) (lf 9150666023434607001652) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327135158341) (lf 120955406155784) (lf 64327135158341) (lf 64327135158341)) (node (lf 139105067245789) (lf 134151559610406) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1187981) (lf 837764092583575576) (lf 1187981) (lf 1187981)) (node (lf 64324987297813) (lf 138546787385428) (lf 64324987297813) (lf 64324987297813)) (node (lf 1925315) (lf 666609717644263436) (lf 1925315) (lf 1925315)) (node (lf 3277077) (lf 1062960569982206012) (lf 3277077) (lf 3277077))) (node (node (lf 14698111123) (lf 774704902915325980) (lf 14698111123) (lf 14698111123)) (node (lf 4094124077) (lf 108864469516324) (lf 4094124077) (lf 4094124077)) (node (lf 139104396091621) (lf 7748380189865518874644) (lf 139104396091621) (lf 139104396091621)) (lf 3490127))) (node (node (node (lf 1335443) (lf 89620667432988) (lf 1335443) (lf 1335443)) (node (lf 7046750217) (lf 927836087681400876) (lf 7046750217) (lf 7046750217)) (node (lf 129207314800843) (lf 120960373481554) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712130803) (lf 120959835652132) (lf 16712130803) (lf 16712130803))) (node (node (lf 7453250302387237781643) (lf 6862891436130552741904) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16174653585) (lf 900822186498523194) (lf 16174653585) (lf 16174653585)) (node (lf 1794139) (lf 93467615510536) (lf 1794139) (lf 1794139)) (node (lf 14093889000144529899614) (lf 891806191687614506) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 12013756563) (lf 819754091852234776) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669491) (lf 860280996443275272) (lf 135802102669491) (lf 135802102669491)) (node (lf 6778560549) (lf 7453232280287582666764) (lf 6778560549) (lf 6778560549)) (node (lf 3424553) (lf 14765555780) (lf 3424553) (lf 3424553))) (node (node (lf 121506572181645) (lf 837755297698627612) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564855) (lf 1004410480183771174) (lf 1564855) (lf 1564855)) (node (lf 7449927727) (lf 7453367392674450538516) (lf 7449927727) (lf 7449927727)) (lf 3375457))) (node (node (node (lf 13221601413) (lf 981891932693938220) (lf 13221601413) (lf 13221601413)) (node (lf 129204361732267) (lf 927837187193028654) (lf 129204361732267) (lf 129204361732267)) (node (lf 13893198023) (lf 1099008066416705644) (lf 13893198023) (lf 13893198023)) (node (lf 13872528070710125199416) (lf 765703200144965670) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 6346382602072256233604) (lf 810727104206766096) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 102816619602099) (lf 963880277192114248) (lf 102816619602099) (lf 102816619602099)) (node (lf 16913244378) (lf 1062924286098374664) (lf 16913244378) (lf 16913244378)) (node (lf 8658067577) (lf 134152364916786) (lf 8658067577) (lf 8658067577))) (node (node (lf 85771907383428) (lf 102259682131992) (lf 85771907383428) (lf 85771907383428)) (node (lf 8120639543) (lf 1099000913752653832) (lf 8120639543) (lf 8120639543)) (node (lf 66528037642313) (lf 990893082486964236) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359035) (lf 14765604938) (lf 3359035) (lf 3359035))) (node (node (lf 1564833) (lf 981870486714220572) (lf 1564833) (lf 1564833)) (node (lf 1613893) (lf 105014769811498) (lf 1613893) (lf 1613893)) (node (lf 1657395039200723052) (lf 1098999265290518548) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3309933))) (node (node (node (lf 13355901063) (lf 981884785264377910) (lf 13355901063) (lf 13355901063)) (node (lf 59927477723179) (lf 9150485879449511854132) (lf 59927477723179) (lf 59927477723179)) (node (lf 50033618231379) (lf 666607515668217864) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980599003) (lf 120957419618342) (lf 16980599003) (lf 16980599003))) (node (node (lf 13892706443) (lf 981863890047156240) (lf 13892706443) (lf 13892706443)) (node (lf 64325255864371) (lf 119853210615884) (lf 64325255864371) (lf 64325255864371)) (node (lf 942181) (lf 990907375869902856) (lf 942181) (lf 942181)) (node (lf 3219847) (lf 115461069619256) (lf 3219847) (lf 3219847))) (node (node (lf 84626873552489231146975240) (lf 113255335444504) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 16644513972) (lf 1004418175557320724) (lf 16644513972) (lf 16644513972)) (node (lf 16846250155) (lf 115458116829196) (lf 16846250155) (lf 16846250155)) (node (lf 3227973) (lf 15838576744) (lf 3227973) (lf 3227973))) (node (node (lf 6509830169) (lf 810742496027377708) (lf 6509830169) (lf 6509830169)) (node (lf 118211393167559) (lf 1004410481391730744) (lf 118211393167559) (lf 118211393167559)) (node (lf 111830139851395719213236274) (lf 11408850980) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3449251)))) (node (node (node (node (lf 1106053) (lf 100066497314840) (lf 1106053) (lf 1106053)) (node (lf 127005338427527) (lf 7600959372857044434988) (lf 127005338427527) (lf 127005338427527)) (node (lf 13490512009) (lf 1062957277017636932) (lf 13490512009) (lf 13490512009)) (node (lf 139104933028021) (lf 134148203708452) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5033287691) (lf 119857706958938) (lf 5033287691) (lf 5033287691)) (node (lf 11745452199) (lf 837769591349788726) (lf 11745452199) (lf 11745452199)) (node (lf 1531287650685190164) (lf 6272640657369000624136) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 141304224653533) (lf 1098969576328986662) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1319057) (lf 94563637493784) (lf 1319057) (lf 1319057)) (node (lf 134702591025301) (lf 1080983764853325914) (lf 134702591025301) (lf 134702591025301)) (node (lf 1597603) (lf 828739301008506892) (lf 1597603) (lf 1597603)) (node (lf 3424537) (lf 16375513148) (lf 3424537) (lf 3424537))) (node (node (lf 8043618171440365453450) (lf 9150359765465805717532) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860085) (lf 115461539381284) (lf 68723570860085) (lf 68723570860085)) (node (lf 1135039063399416036) (lf 8707610881700160389140) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3293523))) (node (node (node (lf 2483101701) (lf 783720904101576748) (lf 2483101701) (lf 2483101701)) (node (lf 7046897673) (lf 963864884700430380) (lf 7046897673) (lf 7046897673)) (node (lf 1053955576127045770) (lf 1098993770618060882) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577880279) (lf 120960372588580) (lf 16577880279) (lf 16577880279))) (node (node (lf 42334217707533) (lf 9297861653864642740240) (lf 42334217707533) (lf 42334217707533)) (node (lf 131953073684624) (lf 102261024522298) (lf 131953073684624) (lf 131953073684624)) (node (lf 121510733439179) (lf 97865662087176) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105567) (lf 1062970469747884074) (lf 2105567) (lf 2105567))) (node (node (lf 1220629) (lf 98961684070424) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 105012487749640) (lf 100617327796375) (lf 100617327796375)) (node (lf 134156258156740) (lf 8707610877302113878028) (lf 134156258156740) (lf 134156258156740)) (node (lf 3309867) (lf 120959433244740) (lf 3309867) (lf 3309867))) (node (node (lf 990878240020267148) (lf 9150422815860589019164) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 175930450870328) (lf 14966636582) (lf 175930450870328) (lf 175930450870328)) (node (lf 16175194319) (lf 8707745989688981749780) (lf 16175194319) (lf 16175194319)) (lf 3490145))) (node (node (node (lf 2617319431) (lf 819750800632234030) (lf 2617319431) (lf 2617319431)) (node (lf 129205167055019) (lf 1135002771931267118) (lf 129205167055019) (lf 129205167055019)) (node (lf 13893165199) (lf 6272523563778688778248) (lf 13893165199) (lf 13893165199)) (node (lf 1153058410315284664) (lf 765703203097755686) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 774704907278172292) (lf 9150404794865009737744) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 133603213615283) (lf 1135017065582329928) (lf 133603213615283) (lf 133603213615283)) (node (lf 794719) (lf 107761266884616) (lf 794719) (lf 794719)) (node (lf 8658034801) (lf 1062950674377441336) (lf 8658034801) (lf 8658034801))) (node (node (lf 98966516703364) (lf 1135009369000722456) (lf 98966516703364) (lf 98966516703364)) (node (lf 8120639541) (lf 12818939916) (lf 8120639541) (lf 8120639541)) (node (lf 108807751488355205487820872) (lf 909804095509331980) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3277117) (lf 1062970471895367754) (lf 3277117) (lf 3277117))) (node (node (lf 1564827) (lf 1080949679992864796) (lf 1564827) (lf 1564827)) (node (lf 97926681115943859833552900) (lf 860288695843356722) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16175194349) (lf 828753594659684388) (lf 16175194349) (lf 16175194349)) (lf 3457393))) (node (node (node (lf 1140924421) (lf 102265520816186) (lf 1140924421) (lf 1140924421)) (node (lf 59926403915789) (lf 98962489573428) (lf 59926403915789) (lf 59926403915789)) (node (lf 63228026216531) (lf 81372987424776) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846250203) (lf 882796793409601574) (lf 16846250203) (lf 16846250203))) (node (node (lf 7600842263877932630150) (lf 810733698323546136) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 29140480991253) (lf 1117024657037197388) (lf 29140480991253) (lf 29140480991253)) (node (lf 942115) (lf 129751499767816) (lf 942115) (lf 942115)) (node (lf 3318163) (lf 134152767569976) (lf 3318163) (lf 3318163))) (node (node (lf 10330428900450345598984) (lf 136347495596056) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11585104750433446281242) (lf 1062972117538930708) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 68727060930637) (lf 120955675148300) (lf 68727060930637) (lf 68727060930637)) (lf 3162439)) (node (node (lf 10805813393) (lf 810742497369554988) (lf 10805813393) (lf 10805813393)) (node (lf 118210990497927) (lf 1004418177973239864) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443662515) (lf 97860561813540) (lf 16443662515) (lf 16443662515)) (lf 3391869)))) (node (node (node (node (lf 1597573) (lf 136350381572120) (lf 1597573) (lf 1597573)) (node (lf 1035923583015338118) (lf 927836086473424940) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 50033081294923) (lf 108864469794886) (lf 50033081294923) (lf 50033081294923)) (node (lf 9298276040563618513076) (lf 13153894436) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10403029131) (lf 702640708586242064) (lf 10403029131) (lf 10403029131)) (node (lf 16040452263) (lf 100061195894838) (lf 16040452263) (lf 16040452263)) (node (lf 12618104422856248573974) (lf 91268592222216) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1153060609606975708) (lf 8707691958588081111082) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 5570453523) (lf 1080958476085461016) (lf 5570453523) (lf 5570453523)) (node (lf 134152768102548) (lf 1135043453861691488) (lf 134152768102548) (lf 134152768102548)) (node (lf 7852597349) (lf 9395535884) (lf 7852597349) (lf 7852597349)) (node (lf 3473695) (lf 108864805060676) (lf 3473695) (lf 3473695))) (node (node (lf 10478020867438799962132) (lf 7379508363183486566428) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 8389107765) (lf 14765514788) (lf 8389107765) (lf 8389107765)) (node (lf 1135037413930598572) (lf 7453286327881157722132) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3408215))) (node (node (node (lf 4630618117) (lf 837764093187670060) (lf 4630618117) (lf 4630618117)) (node (lf 32438747504683) (lf 1135001672419639340) (lf 32438747504683) (lf 32438747504683)) (node (lf 42336231399437) (lf 1826920) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577650871) (lf 15838576676) (lf 16577650871) (lf 16577650871))) (node (node (lf 81000834017453136398098442) (lf 774698307187736592) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 32439284441139) (lf 1135009369001033786) (lf 32439284441139) (lf 32439284441139)) (node (lf 121510733373595) (lf 990893082218528776) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056415) (lf 9002839868166017318962) (lf 2056415) (lf 2056415))) (node (node (lf 46732801155093) (lf 1135006070465789976) (lf 46732801155093) (lf 46732801155093)) (node (lf 7010591510958326464662) (lf 909832137216704520) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6912794663) (lf 7231889365801174908940) (lf 6912794663) (lf 6912794663)) (node (lf 3506479) (lf 1098986069003403332) (lf 3506479) (lf 3506479))) (node (node (lf 270351) (lf 900805693018800156) (lf 270351) (lf 270351)) (node (lf 565315) (lf 122606955495466) (lf 565315) (lf 565315)) (node (lf 16040911055) (lf 115458653700116) (lf 16040911055) (lf 16040911055)) (lf 3195235))) (node (node (node (lf 4765048839) (lf 95668451147822) (lf 4765048839) (lf 4765048839)) (node (lf 8633859947400709554314) (lf 837768491838160948) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16174932113) (lf 7453115184498247565320) (lf 16174932113) (lf 16174932113)) (node (lf 140754200461496) (lf 8707664934791293583398) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 3154255887) (lf 900799095949033488) (lf 3154255887) (lf 3154255887)) (node (lf 8929061901273753084066) (lf 9298239987019668127816) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1827035) (lf 9002893888271801679880) (lf 1827035) (lf 1827035)) (node (lf 1056881) (lf 990899682509619256) (lf 1056881) (lf 1056881))) (node (node (lf 5838921751) (lf 1080973869248479256) (lf 5838921751) (lf 5838921751)) (node (lf 8120639513) (lf 1004393986301149204) (lf 8120639513) (lf 8120639513)) (node (lf 7181262891) (lf 1062926485121630220) (lf 7181262891) (lf 7181262891)) (node (lf 3408193) (lf 129756465823826) (lf 3408193) (lf 3408193))) (node (node (lf 8191210140627507527822) (lf 9298275991627431346204) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1026930679425286276) (lf 12819251250) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1974509) (lf 11140382756) (lf 1974509) (lf 1974509)) (lf 3424627))) (node (node (node (lf 4899151881) (lf 1116994973108994106) (lf 4899151881) (lf 4899151881)) (node (lf 11068532865973856059404) (lf 8043708256622689763380) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 102158438020455122562727954) (lf 765686706262540296) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2072701) (lf 111061815083046) (lf 2072701) (lf 2072701))) (node (node (lf 1224996691971784712) (lf 85767544340504) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 33538930286613) (lf 1117005965339295822) (lf 33538930286613) (lf 33538930286613)) (node (lf 1990885) (lf 1098999264485212168) (lf 1990885) (lf 1990885)) (node (lf 3293453) (lf 891820483057057852) (lf 3293453) (lf 3293453))) (node (node (lf 6107144219) (lf 136347495694360) (lf 6107144219) (lf 6107144219)) (node (lf 138001260109979) (lf 105014769303588) (lf 138001260109979) (lf 138001260109979)) (node (lf 110016824881924623630630956) (lf 81367887282196) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3162443)) (node (node (lf 352291) (lf 6863008545114027376684) (lf 352291) (lf 352291)) (node (lf 127008023044231) (lf 1098983324787834936) (lf 127008023044231) (lf 127008023044231)) (node (lf 16846315699) (lf 101159096746020) (lf 16846315699) (lf 16846315699)) (lf 3359103)))) (node (node (node (node (lf 1597575) (lf 810737553593761820) (lf 1597575) (lf 1597575)) (node (lf 2617548809) (lf 94564443062316) (lf 2617548809) (lf 2617548809)) (node (lf 50032947060747) (lf 14966931530) (lf 50032947060747) (lf 50032947060747)) (node (lf 8121147479) (lf 1098986069003108388) (lf 8121147479) (lf 8121147479))) (node (node (lf 13624270987) (lf 79170474541072) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 1080963973644025910) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 999917328870719638) (lf 9002758780282980319240) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1056887) (lf 1062942977796046890) (lf 1056887) (lf 1056887))) (node (node (lf 12013707411) (lf 95662612267032) (lf 12013707411) (lf 12013707411)) (node (lf 11437512781245968597014) (lf 1004384089891045384) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 7315693637) (lf 6272640659568023879692) (lf 7315693637) (lf 7315693637)) (node (lf 3227941) (lf 990902981849858116) (lf 3227941) (lf 3227941))) (node (node (lf 121506572230797) (lf 8855247889082935050268) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570810925) (lf 134153237332004) (lf 68723570810925) (lf 68723570810925)) (node (lf 7584211047) (lf 101165002326036) (lf 7584211047) (lf 7584211047)) (lf 3440987))) (node (node (node (lf 9463472261) (lf 927836092177694764) (lf 9463472261) (lf 9463472261)) (node (lf 90068884532266470469812234) (lf 9150395804158429397038) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1495254455082844172) (lf 134155184103540) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 113643749955258445950943288) (lf 134155183489060) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 95118293049483) (lf 6862999522521609830416) (lf 95118293049483) (lf 95118293049483)) (node (lf 63225878437907) (lf 109957605851208) (lf 63225878437907) (lf 63225878437907)) (node (lf 9224371956933029675162) (lf 891787497708158984) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023615) (lf 108863597101106) (lf 2023615) (lf 2023615))) (node (node (lf 83418980840616371656237060) (lf 100062001020952) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9076653868811560468630) (lf 120959097962504) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16577781927) (lf 828739301277106188) (lf 16577781927) (lf 16577781927)) (node (lf 3277107) (lf 134153707094086) (lf 3277107) (lf 3277107))) (node (node (lf 10551960966120767406094) (lf 1080949679992700956) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 1614019) (lf 945860936517435434) (lf 1614019) (lf 1614019)) (node (lf 1974385) (lf 9932963860) (lf 1974385) (lf 1974385)) (lf 3342691))) (node (node (node (lf 13355786375) (lf 837768497676632116) (lf 13355786375) (lf 13355786375)) (node (lf 33538124898341) (lf 9150422829054728552500) (lf 33538124898341) (lf 33538124898341)) (node (lf 131955221397648) (lf 8707493781512778776584) (lf 131955221397648) (lf 131955221397648)) (node (lf 8255332411) (lf 990893084231794726) (lf 8255332411) (lf 8255332411))) (node (node (lf 9731956871) (lf 1080943082922934288) (lf 9731956871) (lf 9731956871)) (node (lf 1482805) (lf 131948912214092) (lf 1482805) (lf 1482805)) (node (lf 1585337444088922144) (lf 111059801817096) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 17249018097) (lf 8707755016679445807160) (lf 17249018097) (lf 17249018097))) (node (node (lf 14429642887) (lf 6443073560) (lf 14429642887) (lf 14429642887)) (node (lf 136351858475188) (lf 882810540257738772) (lf 136351858475188) (lf 136351858475188)) (node (lf 15906726059) (lf 882782499758440460) (lf 15906726059) (lf 15906726059)) (node (lf 3522881) (lf 1098993765584797778) (lf 3522881) (lf 3522881))) (node (node (lf 270365) (lf 783720899605282860) (lf 270365) (lf 270365)) (node (lf 47834057990151) (lf 1099000916571226162) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852679219) (lf 1098969576328445988) (lf 7852679219) (lf 7852679219)) (lf 3309941))) (node (node (node (lf 900799099506311300) (lf 109964249792584) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 15906218125) (lf 1135006070466052148) (lf 15906218125) (lf 15906218125)) (node (lf 981902380672499858) (lf 882780298319003656) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 14020102025499227619388) (lf 9002956955159259398182) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 9731940489) (lf 1134992876326060056) (lf 9731940489) (lf 9731940489)) (node (lf 64325255864341) (lf 117654187327572) (lf 64325255864341) (lf 64325255864341)) (node (lf 1990887) (lf 6124985642184786214924) (lf 1990887) (lf 1990887)) (node (lf 3457297) (lf 107759119401020) (lf 3457297) (lf 3457297))) (node (node (lf 10537361547) (lf 1135043453861691416) (lf 10537361547) (lf 10537361547)) (node (lf 1126004372998078618) (lf 12818284580) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 110016824881924623227781164) (lf 81370840072212) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3391821)) (node (node (lf 1466531) (lf 7379535393577343860780) (lf 1466531) (lf 1466531)) (node (lf 8486466154191170060422) (lf 12818645052) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68727597867061) (lf 101162049536036) (lf 68727597867061) (lf 68727597867061)) (lf 89619861536784))))) (node (node (node (node (node (lf 286725) (lf 94568939094040) (lf 286725) (lf 286725)) (node (lf 30239724199943) (lf 9150422824656682041388) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729259986953) (lf 14966882372) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905641320629) (lf 14764441636) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 2885787659) (lf 113260637192270) (lf 2885787659) (lf 2885787659)) (node (lf 1360147563759878182) (lf 9298239976024551850036) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 46734814781461) (lf 74773770305544) (lf 46734814781461) (lf 46734814781461)) (node (lf 139105067180253) (lf 120957419978790) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10805715081) (lf 900814488306286616) (lf 10805715081) (lf 10805715081)) (node (lf 101716973740181) (lf 1117024657037197396) (lf 101716973740181) (lf 101716973740181)) (node (lf 1925283) (lf 8707529812508821061644) (lf 1925283) (lf 1925283)) (node (lf 3293461) (lf 1802300) (lf 3293461) (lf 3293461))) (node (node (lf 12550627467) (lf 774704903452196892) (lf 12550627467) (lf 12550627467)) (node (lf 4094124061) (lf 122608834625572) (lf 4094124061) (lf 4094124061)) (node (lf 132507057823917) (lf 91269397528596) (lf 132507057823917) (lf 132507057823917)) (lf 3539279))) (node (node (node (lf 7158066364012550996100) (lf 1080953531236483100) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825508361) (lf 9150512896649229615148) (lf 3825508361) (lf 3825508361)) (node (lf 120410416439435) (lf 122610312167506) (lf 120410416439435) (lf 120410416439435)) (node (lf 16712130791) (lf 111057654333476) (lf 16712130791) (lf 16712130791))) (node (node (lf 1155085) (lf 702640712344371216) (lf 1155085) (lf 1155085)) (node (lf 11678351504) (lf 9298059835337991585850) (lf 11678351504) (lf 11678351504)) (node (lf 12765696389844703002650) (lf 765686710423339016) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2105595) (lf 14765342762) (lf 2105595) (lf 2105595))) (node (node (lf 14161240211) (lf 837768490630152216) (lf 14161240211) (lf 14161240211)) (node (lf 101717107859607) (lf 860285394489851912) (lf 101717107859607) (lf 101717107859607)) (node (lf 16443613413) (lf 91268860657676) (lf 16443613413) (lf 16443613413)) (node (lf 3162411) (lf 13154189380) (lf 3162411) (lf 3162411))) (node (node (lf 720662262378037388) (lf 837755298235498524) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1564847) (lf 1004413778718703654) (lf 1564847) (lf 1564847)) (node (lf 7449731119) (lf 107762072190996) (lf 7449731119) (lf 7449731119)) (lf 3408225))) (node (node (node (lf 13221666949) (lf 94568939520044) (lf 13221666949) (lf 13221666949)) (node (lf 102815948431499) (lf 95663954755630) (lf 102815948431499) (lf 102815948431499)) (node (lf 16040714443) (lf 5460866824533992112136) (lf 16040714443) (lf 16040714443)) (node (lf 136905775554745) (lf 7231889380094826070054) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 702640716170477700) (lf 8855247882485865283600) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 100617462112403) (lf 109957605916744) (lf 100617462112403) (lf 100617462112403)) (node (lf 14832844956) (lf 1098953083654209544) (lf 14832844956) (lf 14832844956)) (node (lf 8658067569) (lf 1098976173398753330) (lf 8658067569) (lf 8658067569))) (node (node (lf 98966516703378) (lf 102260219002904) (lf 98966516703378) (lf 98966516703378)) (node (lf 66524279136281) (lf 105012755988492) (lf 66524279136281) (lf 66524279136281)) (node (lf 8121098345) (lf 828739304229896204) (lf 8121098345) (lf 8121098345)) (node (lf 3522875) (lf 13556842570) (lf 3522875) (lf 3522875))) (node (node (lf 1826977) (lf 85768350105628) (lf 1826977) (lf 1826977)) (node (lf 46734412161093) (lf 1062972119015325738) (lf 46734412161093) (lf 46734412161093)) (node (lf 1657395039200723048) (lf 1098959680724336660) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3342701))) (node (node (node (lf 13356032135) (lf 100066497658934) (lf 13356032135) (lf 13356032135)) (node (lf 59926403964941) (lf 9298059832039456702516) (lf 59926403964941) (lf 59926403964941)) (node (lf 63228026200147) (lf 7231790284410349322248) (lf 63228026200147) (lf 63228026200147)) (node (lf 16980598971) (lf 91266444918822) (lf 16980598971) (lf 16980598971))) (node (node (lf 11745222791) (lf 9150566924451595370512) (lf 11745222791) (lf 11745222791)) (node (lf 33538661834789) (lf 131948912312396) (lf 33538661834789) (lf 33538661834789)) (node (lf 942183) (lf 9002956938666584981512) (lf 942183) (lf 942183)) (node (lf 3252619) (lf 14765457464) (lf 3252619) (lf 3252619))) (node (node (lf 10330320810210796666888) (lf 113256140750872) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1531963) (lf 14966489108) (lf 1531963) (lf 1531963)) (node (lf 15772246187) (lf 14765096972) (lf 15772246187) (lf 15772246187)) (node (lf 3260741) (lf 16375513192) (lf 3260741) (lf 3260741))) (node (node (lf 270353) (lf 7600869300864496861228) (lf 270353) (lf 270353)) (node (lf 127007486189767) (lf 1004411580903374904) (lf 127007486189767) (lf 127007486189767)) (node (lf 16577896691) (lf 120957687906340) (lf 16577896691) (lf 16577896691)) (lf 3506553)))) (node (node (node (node (lf 1138821) (lf 102265520603160) (lf 1138821) (lf 1138821)) (node (lf 127005875298439) (lf 900814489917128748) (lf 127005875298439) (lf 127005875298439)) (node (lf 13490495625) (lf 1098986074036666436) (lf 13490495625) (lf 13490495625)) (node (lf 136905641205941) (lf 891820483057057828) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 2885902347) (lf 1135026963804553306) (lf 2885902347) (lf 2885902347)) (node (lf 11745452175) (lf 837769592691966006) (lf 11745452175) (lf 11745452175)) (node (lf 1761367) (lf 6789149491433807593480) (lf 1761367) (lf 1761367)) (node (lf 139104664527069) (lf 828755793951522858) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1204243) (lf 963864884028997656) (lf 1204243) (lf 1204243)) (node (lf 101167217918100) (lf 1135026961187078234) (lf 101167217918100) (lf 101167217918100)) (node (lf 8929278100447367282850) (lf 76969840771084) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490073) (lf 14764802108) (lf 3490073) (lf 3490073))) (node (node (lf 1286173) (lf 9297933718055750565916) (lf 1286173) (lf 1286173)) (node (lf 68723570860061) (lf 122609640030244) (lf 68723570860061) (lf 68723570860061)) (node (lf 9298240007368016167084) (lf 9002758786880050085908) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3342675))) (node (node (node (lf 4630585349) (lf 810742501865848876) (lf 4630585349) (lf 4630585349)) (node (lf 1333096278577676296) (lf 981879283209945132) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 1053962173196812426) (lf 1099000918718709842) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577880247) (lf 1098993765584617508) (lf 16577880247) (lf 16577880247))) (node (node (lf 42334217805837) (lf 6641602564839673528336) (lf 42334217805837) (lf 42334217805837)) (node (lf 16107552912) (lf 1135009369000935482) (lf 16107552912) (lf 16107552912)) (node (lf 138003542139091) (lf 9002812823478508863496) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105535) (lf 1062942977796407338) (lf 2105535) (lf 2105535))) (node (node (lf 15944596496389) (lf 98962489376792) (lf 15944596496389) (lf 15944596496389)) (node (lf 135801968418983) (lf 882810539452432392) (lf 135801968418983) (lf 135801968418983)) (node (lf 1892455) (lf 9002758782482003574796) (lf 1892455) (lf 1892455)) (node (lf 3326251) (lf 1062970471492714564) (lf 3326251) (lf 3326251))) (node (node (lf 990879889489035404) (lf 9297996768450533867548) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1441222253529727008) (lf 1062972118746890278) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 16175194287) (lf 111060607123476) (lf 16175194287) (lf 16175194287)) (lf 3514795))) (node (node (node (lf 4764803079) (lf 837765199141748782) (lf 4764803079) (lf 4764803079)) (node (lf 129204361715851) (lf 6863008549512073887796) (lf 129204361715851) (lf 129204361715851)) (node (lf 8781650092016033906830) (lf 630578718649188360) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1153058410315284664) (lf 8707628905994274553894) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 774704907479523460) (lf 7379535378184181071888) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 102816619585683) (lf 1080973869248675912) (lf 102816619585683) (lf 102816619585683)) (node (lf 778331) (lf 990899679288393736) (lf 778331) (lf 778331)) (node (lf 8658034785) (lf 1098979471933276216) (lf 8658034785) (lf 8658034785))) (node (node (lf 1237015) (lf 109956263641112) (lf 1237015) (lf 1237015)) (node (lf 3825639449) (lf 14966423564) (lf 3825639449) (lf 3825639449)) (node (lf 1925227) (lf 9395732492) (lf 1925227) (lf 1925227)) (node (lf 3326269) (lf 1062960569982451786) (lf 3326269) (lf 3326269))) (node (node (lf 1826971) (lf 1116978477548699676) (lf 1826971) (lf 1826971)) (node (lf 125357748953282) (lf 122607492366386) (lf 125357748953282) (lf 125357748953282)) (node (lf 1974511) (lf 91263491948580) (lf 1974511) (lf 1974511)) (lf 3482023))) (node (node (node (lf 1677860873) (lf 963872585778118714) (lf 1677860873) (lf 1677860873)) (node (lf 59927477723149) (lf 1080962874132234292) (lf 59927477723149) (lf 59927477723149)) (node (lf 50033618214931) (lf 666607518621007880) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846250171) (lf 8707745999584586399782) (lf 16846250171) (lf 16846250171))) (node (node (lf 1187857) (lf 837755296490422296) (lf 1187857) (lf 1187857)) (node (lf 64324987412517) (lf 1135039055815114828) (lf 64324987412517) (lf 64324987412517)) (node (lf 106994141370981130044981282) (lf 134149546344456) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326211) (lf 120958627938360) (lf 3326211) (lf 3326211))) (node (node (lf 10330428900450345582600) (lf 138546787287064) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11585104750433446215706) (lf 1098983322371915796) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 68727060930605) (lf 1062970467734618124) (lf 68727060930605) (lf 68727060930605)) (lf 3211591)) (node (node (lf 10805805200) (lf 8855247897879028072492) (lf 10805805200) (lf 10805805200)) (node (lf 127007083520135) (lf 12819300408) (lf 127007083520135) (lf 127007083520135)) (node (lf 16577880275) (lf 11945787428) (lf 16577880275) (lf 16577880275)) (lf 3416479)))) (node (node (node (node (lf 1138823) (lf 136352529055768) (lf 1138823) (lf 1138823)) (node (lf 1035927981061849222) (lf 94563637755948) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 58829174317131) (lf 1062958376529264710) (lf 58829174317131) (lf 58829174317131)) (node (lf 1117027414004498612) (lf 120959432949796) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 11476770955) (lf 774698303697911824) (lf 11476770955) (lf 11476770955)) (node (lf 16040452239) (lf 100062001201206) (lf 16040452239) (lf 16040452239)) (node (lf 135804116164807) (lf 990883186613731336) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153060609606910172) (lf 11408998442) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 82814444134824463330082835) (lf 1116987273641295896) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1499191) (lf 9298276037806919712880) (lf 1499191) (lf 1499191)) (node (lf 7047258181) (lf 120955674591244) (lf 7047258181) (lf 7047258181)) (node (lf 3490079) (lf 8707755023276515573828) (lf 3490079) (lf 3490079))) (node (node (lf 10478020867438799962124) (lf 810733699934355484) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4094009373) (lf 12818645028) (lf 4094009373) (lf 4094009373)) (node (lf 1135039063399366828) (lf 97866467393556) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3424599))) (node (node (node (lf 2483200005) (lf 94563100622883) (lf 2483200005) (lf 2483200005)) (node (lf 90067113590792198824411146) (lf 9298276000423524368428) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 59928551710733) (lf 15839256684) (lf 59928551710733) (lf 59928551710733)) (node (lf 9150697582724241866934) (lf 16375513124) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 81000834017453136196747268) (lf 9150359758868735950864) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 63225610018867) (lf 9298239979323086733370) (lf 63225610018867) (lf 63225610018867)) (node (lf 138003407855819) (lf 828737105206640648) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056383) (lf 11945869362) (lf 2056383) (lf 2056383))) (node (node (lf 46732801187861) (lf 900819985864507416) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925158) (lf 945860934235734024) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16040911047) (lf 93467883945996) (lf 16040911047) (lf 16040911047)) (node (lf 3522863) (lf 9003074065242245660740) (lf 3522863) (lf 3522863))) (node (node (lf 221207) (lf 900805693824106524) (lf 221207) (lf 221207)) (node (lf 581699) (lf 882810541734133802) (lf 581699) (lf 581699)) (node (lf 16040911023) (lf 990907376675209236) (lf 16040911023) (lf 16040911023)) (lf 3228003))) (node (node (node (lf 9597689991) (lf 1080959579020197934) (lf 9597689991) (lf 9597689991)) (node (lf 8633913990596238000266) (lf 837768492375031860) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16174882961) (lf 76974940848136) (lf 16174882961) (lf 16174882961)) (node (lf 2056315) (lf 828753594928267302) (lf 2056315) (lf 2056315))) (node (node (lf 5301739535) (lf 900799096754339856) (lf 5301739535) (lf 5301739535)) (node (lf 8929043885775664726162) (lf 113256140750924) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1827031) (lf 108860778528776) (lf 1827031) (lf 1827031)) (node (lf 1056865) (lf 882806689014251576) (lf 1056865) (lf 1056865))) (node (node (lf 12282159251) (lf 1117002666804314136) (lf 12282159251) (lf 12282159251)) (node (lf 8120639513) (lf 860280997248581652) (lf 8120639513) (lf 8120639513)) (node (lf 16040960235) (lf 7305793435686459179020) (lf 16040960235) (lf 16040960235)) (node (lf 3440961) (lf 134154512400466) (lf 3440961) (lf 3440961))) (node (node (lf 1318945) (lf 6641611587432091074604) (lf 1318945) (lf 1318945)) (node (lf 125357547602052) (lf 14966734898) (lf 125357547602052) (lf 125357547602052)) (node (lf 2105585) (lf 120957419438116) (lf 2105585) (lf 2105585)) (lf 3178869))) (node (node (node (lf 110510650499207) (lf 1135009371618508858) (lf 110510650499207) (lf 110510650499207)) (node (lf 11068532865973856010252) (lf 9150512901047276126260) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 133605361377491) (lf 801715503818375176) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727329366077) (lf 8707773021182350671910) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1224996691971768328) (lf 85768349646872) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 64325524332597) (lf 1135020364117213262) (lf 64325524332597) (lf 64325524332597)) (node (lf 1876163) (lf 1062924286098735112) (lf 1876163) (lf 1876163)) (node (lf 3326221) (lf 909834881834975292) (lf 3326221) (lf 3326221))) (node (node (lf 3959644179) (lf 138546787385368) (lf 3959644179) (lf 3959644179)) (node (lf 138001260044443) (lf 122606955348004) (lf 138001260044443) (lf 138001260044443)) (node (lf 110016382146554406048989228) (lf 882786895388770324) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3260747)) (node (node (lf 417827) (lf 7379517379178834346028) (lf 417827) (lf 417827)) (node (lf 8486466157489772093634) (lf 1099000916973879352) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16309182643) (lf 882806686598234148) (lf 16309182643) (lf 16309182643)) (lf 3383707)))) (node (node (node (node (lf 1204363) (lf 819744752848519196) (lf 1204363) (lf 1204363)) (node (lf 7046750245) (lf 1080958476085723180) (lf 7046750245) (lf 7046750245)) (node (lf 99740291179273090748661770) (lf 111063493050442) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121147447) (lf 13288128548) (lf 8121147447) (lf 8121147447))) (node (node (lf 11476885643) (lf 79171279847440) (lf 11476885643) (lf 11476885643)) (node (lf 11745468561) (lf 1116992771199860790) (lf 11745468561) (lf 11745468561)) (node (lf 1108007568553951382) (lf 765686707470549000) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1056879) (lf 7305793452179133595690) (lf 1056879) (lf 1056879))) (node (node (lf 14161191059) (lf 95663149137944) (lf 14161191059) (lf 14161191059)) (node (lf 11437512780695877238806) (lf 105012487553032) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 7315693605) (lf 6567788564747913576460) (lf 7315693605) (lf 7315693605)) (node (lf 3260709) (lf 115461874925636) (lf 3260709) (lf 3260709))) (node (node (lf 88521223348365) (lf 9150395794262824747036) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723570745373) (lf 134155384815652) (lf 68723570745373) (lf 68723570745373)) (node (lf 7584211023) (lf 9932603412) (lf 7584211023) (lf 7584211023)) (lf 3490139))) (node (node (node (lf 10000343173) (lf 927848737165393964) (lf 10000343173) (lf 10000343173)) (node (lf 90068884532267569981440010) (lf 900815588623450158) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695823) (lf 134155385667700) (lf 1695823) (lf 1695823)) (node (lf 13872528070710259515448) (lf 129749620686884) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 86321394720901) (lf 810727102864588816) (lf 86321394720901) (lf 86321394720901)) (node (lf 92484965266054652776169490) (lf 1080973869248512072) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 9224371956933029609626) (lf 9127297032) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1958111) (lf 14765408306) (lf 1958111) (lf 1958111))) (node (node (lf 99516339626131) (lf 1116992771199516696) (lf 99516339626131) (lf 99516339626131)) (node (lf 1515577) (lf 105012488110088) (lf 1515577) (lf 1515577)) (node (lf 15503777959) (lf 7231952416195958210572) (lf 15503777959) (lf 15503777959)) (node (lf 3309875) (lf 1062958370959196230) (lf 3309875) (lf 3309875))) (node (node (lf 1319067) (lf 1116978477548535836) (lf 1319067) (lf 1319067)) (node (lf 1630403) (lf 12819185706) (lf 1630403) (lf 1630403)) (node (lf 70926084186217) (lf 129752305074196) (lf 70926084186217) (lf 70926084186217)) (lf 3211625))) (node (node (node (lf 11208351879) (lf 900827139937992756) (lf 11208351879) (lf 11208351879)) (node (lf 24741897609229) (lf 9297996781644673400884) (lf 24741897609229) (lf 24741897609229)) (node (lf 16107815056) (lf 666607514057605128) (lf 16107815056) (lf 16107815056)) (node (lf 8255135803) (lf 828753597881057318) (lf 8255135803) (lf 8255135803))) (node (node (lf 11745239183) (lf 1116971880478769168) (lf 11745239183) (lf 11745239183)) (node (lf 33538930286643) (lf 136347495596108) (lf 33538930286643) (lf 33538930286643)) (node (lf 1585337444088922144) (lf 909801898499457032) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 141304157634800) (lf 111063023042616) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 14429905047) (lf 131948912148504) (lf 14429905047) (lf 14429905047)) (node (lf 136351858475188) (lf 1004410478975811604) (lf 136351858475188) (lf 136351858475188)) (node (lf 16040943819) (lf 891789699013197836) (lf 16040943819) (lf 16040943819)) (node (lf 3547567) (lf 1802344) (lf 3547567) (lf 3547567))) (node (node (lf 6509830173) (lf 6715425585324827770924) (lf 6509830173) (lf 6509830173)) (node (lf 56630687883271) (lf 105015708975160) (lf 56630687883271) (lf 56630687883271)) (node (lf 7986896947) (lf 828755793682972708) (lf 7986896947) (lf 7986896947)) (lf 3342709))) (node (node (node (lf 109960357789828) (lf 1080973874818842696) (lf 109960357789828) (lf 109960357789828)) (node (lf 129753983303820) (lf 1080962874132398132) (lf 129753983303820) (lf 129753983303820)) (node (lf 1089988771729391762) (lf 891787497707962376) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 14020102025499227553852) (lf 14765309990) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 9731940489) (lf 783720896249823256) (lf 9731940489) (lf 9731940489)) (node (lf 33538661720085) (lf 1135024762163740756) (lf 33538661720085) (lf 33538661720085)) (node (lf 1892547) (lf 7231790286609372577804) (lf 1892547) (lf 1892547)) (node (lf 3490065) (lf 1062957271447273532) (lf 3490065) (lf 3490065))) (node (node (lf 12550643867) (lf 6641602571436743295004) (lf 12550643867) (lf 12550643867)) (node (lf 1126004372998013082) (lf 14965768228) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 139104396091627) (lf 1098959680723779604) (lf 139104396091627) (lf 139104396091627)) (lf 3359055)) (node (node (lf 3557138469) (lf 837764093791649836) (lf 3557138469) (lf 3557138469)) (node (lf 8486466157489704943750) (lf 129757338239036) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528305913909) (lf 1062950674377408548) (lf 66528305913909) (lf 66528305913909)) (lf 783715955024183312))))) (node (node (node (node (node (lf 155659) (lf 95668450738200) (lf 155659) (lf 155659)) (node (lf 100617059360903) (lf 9297996777246626889772) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259970569) (lf 120959433957444) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104664576181) (lf 6979813412) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5033271307) (lf 981902377450422358) (lf 5033271307) (lf 5033271307)) (node (lf 1360147563759878158) (lf 9298276004821570879540) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 64327135158293) (lf 1062924286098178056) (lf 64327135158293) (lf 64327135158293)) (node (lf 141304224719085) (lf 1098999266498478118) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10805715081) (lf 94563100622872) (lf 10805715081) (lf 10805715081)) (node (lf 134702591025331) (lf 981902372954128470) (lf 134702591025331) (lf 134702591025331)) (node (lf 1990851) (lf 747674506507878412) (lf 1990851) (lf 1990851)) (node (lf 3326229) (lf 852028) (lf 3326229) (lf 3326229))) (node (node (lf 14698111115) (lf 774704904257503260) (lf 14698111115) (lf 14698111115)) (node (lf 8389107771) (lf 111063492804644) (lf 8389107771) (lf 8389107771)) (node (lf 139104396091565) (lf 990883187419037716) (lf 139104396091565) (lf 139104396091565)) (lf 3162451))) (node (node (node (lf 872488965) (lf 1116982328255512604) (lf 872488965) (lf 872488965)) (node (lf 7046897701) (lf 94564443127852) (lf 7046897701) (lf 7046897701)) (node (lf 1053962173398212802) (lf 115461539561554) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16712130775) (lf 1062960569982205988) (lf 16712130775) (lf 16712130775))) (node (node (lf 24740957921293) (lf 702640713149677584) (lf 24740957921293) (lf 24740957921293)) (node (lf 16107552940) (lf 102261024456762) (lf 16107552940) (lf 16107552940)) (node (lf 12765696389844702937114) (lf 8707628889501600137224) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2105591) (lf 11409358890) (lf 2105591) (lf 2105591))) (node (node (lf 14161436819) (lf 900818886352863256) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669479) (lf 860288693024784392) (lf 135802102669479) (lf 135802102669479)) (node (lf 15906676933) (lf 990883186882166796) (lf 15906676933) (lf 15906676933)) (node (lf 3244331) (lf 129755526299716) (lf 3244331) (lf 3244331))) (node (node (lf 990879889489084564) (lf 837755299040804892) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8657543201) (lf 1004418176765280294) (lf 8657543201) (lf 8657543201)) (node (lf 16175194347) (lf 990899680093700116) (lf 16175194347) (lf 16175194347)) (lf 3440993))) (node (node (node (lf 882786900221427845) (lf 1135001675037114412) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 129205167038635) (lf 1080959575597514798) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893197967) (lf 630578717038575624) (lf 13893197967) (lf 13893197967)) (node (lf 141303956283577) (lf 7453250308979743342630) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 774698310208405636) (lf 9150395787665754980368) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 133602945179827) (lf 1080973869248577608) (lf 133602945179827) (lf 133602945179827)) (node (lf 138553297944732) (lf 7453367386077380771848) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658067553) (lf 12348522552) (lf 8658067553) (lf 8658067553))) (node (node (lf 98966046916740) (lf 102261024309272) (lf 98966046916740) (lf 98966046916740)) (node (lf 466997) (lf 122604942032908) (lf 466997) (lf 466997)) (node (lf 7584161865) (lf 8707691942095406694412) (lf 7584161865) (lf 7584161865)) (node (lf 3178813) (lf 129755928952906) (lf 3178813) (lf 3178813))) (node (node (lf 1269911) (lf 1080949679992766492) (lf 1269911) (lf 1269911)) (node (lf 97926681079912863791333380) (lf 1098983323848310826) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1657395039200706664) (lf 765703198936973348) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3285391))) (node (node (node (lf 7305658333200028598407) (lf 1135007172595253302) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 33538124849165) (lf 98961684267060) (lf 33538124849165) (lf 33538124849165)) (node (lf 50033483997203) (lf 7453151213295266594824) (lf 50033483997203) (lf 50033483997203)) (node (lf 16846315739) (lf 7748515307749944885286) (lf 16846315739) (lf 16846315739))) (node (node (lf 13892706439) (lf 774704900767711256) (lf 13892706439) (lf 13892706439)) (node (lf 33538661834773) (lf 136347495694412) (lf 33538661834773) (lf 33538661834773)) (node (lf 942187) (lf 14765064200) (lf 942187) (lf 942187)) (node (lf 3285391) (lf 12348883000) (lf 3285391) (lf 3285391))) (node (node (lf 10330428900450345598996) (lf 6443139096) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 33539064487979) (lf 105013293416468) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224444023324234301610) (lf 9396092940) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3293509) (lf 129757136912488) (lf 3293509) (lf 3293509))) (node (node (lf 6509830161) (lf 810742496564248620) (lf 6509830161) (lf 6509830161)) (node (lf 113812943986823) (lf 1004413779926663224) (lf 113812943986823) (lf 113812943986823)) (node (lf 16846332147) (lf 93465468026916) (lf 16846332147) (lf 16846332147)) (lf 3539321)))) (node (node (node (node (lf 1204357) (lf 109964249595928) (lf 1204357) (lf 1204357)) (node (lf 819750800901554310) (lf 8855337969871575646252) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 110514207752328) (lf 1099000917779185732) (lf 110514207752328) (lf 110514207752328)) (node (lf 139104664461493) (lf 909834881834975268) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5033517067) (lf 131952334995552) (lf 5033517067) (lf 5033517067)) (node (lf 16040452267) (lf 900819986133090358) (lf 16040452267) (lf 16040452267)) (node (lf 47834326425623) (lf 747672308961034248) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445872513900345131228) (lf 7453313361573549899818) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3422724115) (lf 981879282806915096) (lf 3422724115) (lf 3422724115)) (node (lf 134152768102578) (lf 1117024657037197408) (lf 134152768102578) (lf 134152768102578)) (node (lf 1876069) (lf 882782497342259212) (lf 1876069) (lf 1876069)) (node (lf 3391773) (lf 129757136912444) (lf 3391773) (lf 3391773))) (node (node (lf 33537319477269) (lf 783712103512260636) (lf 33537319477269) (lf 33537319477269)) (node (lf 4094074925) (lf 1564708) (lf 4094074925) (lf 4094074925)) (node (lf 1080994218402152620) (lf 801722101559345172) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3391829))) (node (node (node (lf 1409392645) (lf 819749701120606252) (lf 1409392645) (lf 1409392645)) (node (lf 1333122668064718856) (lf 1080958476085887020) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 8634058124478159274122) (lf 1827036) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577781975) (lf 1802276) (lf 16577781975) (lf 16577781975))) (node (node (lf 80999653353768227677749252) (lf 7379472327789397770256) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16107536528) (lf 963872581281824826) (lf 16107536528) (lf 16107536528)) (node (lf 121510733439131) (lf 828737102253850632) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056439) (lf 828760191998033970) (lf 2056439) (lf 2056439))) (node (node (lf 29139004497941) (lf 1080962874132037656) (lf 29139004497941) (lf 29139004497941)) (node (lf 135801968418967) (lf 1004410478170505224) (lf 135801968418967) (lf 135801968418967)) (node (lf 7047274567) (lf 6789167508031340363788) (lf 7047274567) (lf 7047274567)) (node (lf 3391789) (lf 1098999268511744068) (lf 3391789) (lf 3391789))) (node (node (lf 270363) (lf 900805692481929244) (lf 270363) (lf 270363)) (node (lf 175930450870304) (lf 1099000915765919782) (lf 175930450870304) (lf 175930450870304)) (node (lf 16040943823) (lf 990902978628632596) (lf 16040943823) (lf 16040943823)) (lf 3539297))) (node (node (node (lf 2617368583) (lf 95668450983982) (lf 2617368583) (lf 2617368583)) (node (lf 6862972516324592599178) (lf 819754093865517108) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16174932169) (lf 7231754255613330292744) (lf 16174932169) (lf 16174932169)) (node (lf 136905708437688) (lf 7453286337776762372134) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1140973579) (lf 9297996761853464100880) (lf 1140973579) (lf 1140973579)) (node (lf 133603213598867) (lf 1117002666804510792) (lf 133603213598867) (lf 133603213598867)) (node (lf 778327) (lf 882780300735184904) (lf 778327) (lf 778327)) (node (lf 1056889) (lf 7453367412465659838520) (lf 1056889) (lf 1056889))) (node (node (lf 3691192343) (lf 109956800512024) (lf 3691192343) (lf 3691192343)) (node (lf 466969) (lf 105012756545548) (lf 466969) (lf 466969)) (node (lf 7315742795) (lf 120955674787852) (lf 7315742795) (lf 7315742795)) (node (lf 3350935) (lf 14765670482) (lf 3350935) (lf 3350935))) (node (node (lf 1237135) (lf 1134992876326617116) (lf 1237135) (lf 1237135)) (node (lf 109964384813188) (lf 882810542271004722) (lf 109964384813188) (lf 109964384813188)) (node (lf 17248952557) (lf 882796790993436708) (lf 17248952557) (lf 17248952557)) (lf 3506545))) (node (node (node (lf 40133852274697) (lf 102265520914490) (lf 40133852274697) (lf 40133852274697)) (node (lf 11068532865973856059428) (lf 1116991671688069172) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 63228026183699) (lf 9002677715489687502856) (lf 63228026183699) (lf 63228026183699)) (node (lf 16846119099) (lf 9002893904764476096550) (lf 16846119099) (lf 16846119099))) (node (node (lf 1224988445433233416) (lf 900805692213133336) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 64324987412501) (lf 1135043453861691468) (lf 64324987412501) (lf 64324987412501)) (node (lf 1892581) (lf 120955406712840) (lf 1892581) (lf 1892581)) (node (lf 3178765) (lf 1062970470687408184) (lf 3178765) (lf 3178765))) (node (node (lf 1269787) (lf 119853210615832) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 1099000914557960212) (lf 102816351084699) (lf 102816351084699)) (node (lf 62129722466349) (lf 1062926485121990668) (lf 62129722466349) (lf 62129722466349)) (lf 3293511)) (node (node (lf 303139) (lf 9150395803058917769260) (lf 303139) (lf 303139)) (node (lf 127008023109831) (lf 14966784056) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577880243) (lf 97863514603556) (lf 16577880243) (lf 16577880243)) (lf 3506557)))) (node (node (node (node (lf 1204359) (lf 774708756574732316) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 963864884029259820) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 43435877294091) (lf 1062972120894373958) (lf 43435877294091) (lf 43435877294091)) (node (lf 1135041812513980596) (lf 107759119400996) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 13624254603) (lf 819734300642705424) (lf 13624254603) (lf 13624254603)) (node (lf 131403384971431) (lf 1116992771199696950) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804116066455) (lf 747672311913824264) (lf 135804116066455) (lf 135804116066455)) (node (lf 1139548161054703836) (lf 120957688053802) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10134659219) (lf 1135001672419213336) (lf 10134659219) (lf 10134659219)) (node (lf 30239992635415) (lf 107764958093380) (lf 30239992635415) (lf 30239992635415)) (node (lf 7047258149) (lf 76972793561100) (lf 7047258149) (lf 7047258149)) (node (lf 3522847) (lf 9002902928456405270596) (lf 3522847) (lf 3522847))) (node (node (lf 86322065875085) (lf 810733700471226396) (lf 86322065875085) (lf 86322065875085)) (node (lf 8389107757) (lf 129755190755364) (lf 8389107757) (lf 8389107757)) (node (lf 1957999) (lf 9002812830075578630164) (lf 1957999) (lf 1957999)) (lf 3359067))) (node (node (node (lf 4630683653) (lf 94568939356204) (lf 4630683653) (lf 4630683653)) (node (lf 90068884532267570048622626) (lf 6862999539014284247086) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 59928551661581) (lf 15839518828) (lf 59928551661581) (lf 59928551661581)) (node (lf 2039929) (lf 14764802084) (lf 2039929) (lf 2039929))) (node (node (lf 81000834017453136398098436) (lf 6641611572038928285712) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 63225878454323) (lf 9298276008120105762874) (lf 63225878454323) (lf 63225878454323)) (node (lf 9224371956933029675210) (lf 8707691939896383438856) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2023663) (lf 1098976173398392882) (lf 2023663) (lf 2023663))) (node (node (lf 83418980840614172431630340) (lf 100060658843672) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076653869361651925142) (lf 12818907144) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16040911015) (lf 990885385905455116) (lf 16040911015) (lf 16040911015)) (node (lf 3162419) (lf 13288407110) (lf 3162419) (lf 3162419))) (node (node (lf 221199) (lf 9298059818845317169180) (lf 221199) (lf 221199)) (node (lf 614467) (lf 1004410480452206634) (lf 614467) (lf 614467)) (node (lf 16040714415) (lf 945837292588253204) (lf 16040714415) (lf 16040714415)) (lf 3260771))) (node (node (node (lf 10134560903) (lf 1116988376039227438) (lf 10134560903) (lf 10134560903)) (node (lf 8633913991695749628042) (lf 837768493180338228) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16107815112) (lf 990868892962357256) (lf 16107815112) (lf 16107815112)) (node (lf 8389615707) (lf 7231952430489609371686) (lf 8389615707) (lf 8389615707))) (node (node (lf 5301985295) (lf 9298059812248247402512) (lf 5301985295) (lf 5301985295)) (node (lf 8929061900174174208146) (lf 117653516222540) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1827023) (lf 8707754990291166740488) (lf 1827023) (lf 1827023)) (node (lf 17249050873) (lf 8707746009480191049784) (lf 17249050873) (lf 17249050873))) (node (node (lf 14429642899) (lf 1135017065582231576) (lf 14429642899) (lf 14429642899)) (node (lf 136901614297269) (lf 1004396185324437524) (lf 136901614297269) (lf 136901614297269)) (node (lf 16846266603) (lf 107761535320076) (lf 16846266603) (lf 16846266603)) (node (lf 3473729) (lf 120960372768850) (lf 3473729) (lf 3473729))) (node (node (lf 2214830105) (lf 6862972516317008347180) (lf 2214830105) (lf 2214830105)) (node (lf 1630279) (lf 105015306682418) (lf 1630279) (lf 1630279)) (node (lf 1990771) (lf 91266444738596) (lf 1990771) (lf 1990771)) (lf 3228021))) (node (node (node (lf 79174032212100) (lf 109964249694280) (lf 79174032212100) (lf 79174032212100)) (node (lf 11611234445) (lf 963869282075836468) (lf 11611234445) (lf 11611234445)) (node (lf 120410953375891) (lf 828737101985251336) (lf 120410953375891) (lf 120410953375891)) (node (lf 14020102025499227619436) (lf 115459861659686) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 9731956877) (lf 1080949679992307736) (lf 9731956877) (lf 9731956877)) (node (lf 31339638464533) (lf 1080977167783559246) (lf 31339638464533) (lf 31339638464533)) (node (lf 1876131) (lf 1098953083654569992) (lf 1876131) (lf 1876131)) (node (lf 3375377) (lf 13153894460) (lf 3375377) (lf 3375377))) (node (node (lf 6107389979) (lf 1117024657037197336) (lf 6107389979) (lf 6107389979)) (node (lf 855786745484361882) (lf 105015306240036) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 110016824881924623630434348) (lf 945837291111481364) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3293515)) (node (node (lf 1368227) (lf 819749696624312364) (lf 1368227) (lf 1368227)) (node (lf 7896134315035445444742) (lf 1564732) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9224480056519836713138) (lf 12348489764) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3408255)))) (node (node (node (node (lf 1335435) (lf 837759151358033948) (lf 1335435) (lf 1335435)) (node (lf 3825524745) (lf 1116987273641558060) (lf 3825524745) (lf 3825524745)) (node (lf 99740291233316286277107722) (lf 1099000918181838922) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7986798647) (lf 108858631045156) (lf 7986798647) (lf 7986798647))) (node (node (lf 13624369291) (lf 1116971880478343184) (lf 13624369291) (lf 13624369291)) (node (lf 16174669997) (lf 900822185693216826) (lf 16174669997) (lf 16174669997)) (node (lf 1108007568553853078) (lf 7231889363602151653384) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1007727) (lf 107763548586026) (lf 1007727) (lf 1007727))) (node (node (lf 12013723795) (lf 95663954444312) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 122604673597448) (lf 101717107957927) (lf 101717107957927)) (node (lf 7852564549) (lf 6789149493632830849036) (lf 7852564549) (lf 7852564549)) (node (lf 3309861) (lf 990907379896434756) (lf 3309861) (lf 3309861))) (node (node (lf 121506840682645) (lf 9297969746852769595420) (lf 121506840682645) (lf 121506840682645)) (node (lf 95509714816837451367415836) (lf 1004403883113906214) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7584210991) (lf 81370840268820) (lf 7584210991) (lf 7584210991)) (lf 3539291))) (node (node (node (lf 13221568645) (lf 963864889196724268) (lf 13221568645) (lf 13221568645)) (node (lf 102816082665643) (lf 900815589428756526) (lf 102816082665643) (lf 102816082665643)) (node (lf 12322920488879339945998) (lf 129755190755432) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13872496543863466164280) (lf 134148204068900) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 95118293082253) (lf 810727103401459728) (lf 95118293082253) (lf 95118293082253)) (node (lf 92487031301390908245950482) (lf 1117002666804346952) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9224371956382669815962) (lf 120955406352392) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1958079) (lf 11946229810) (lf 1958079) (lf 1958079))) (node (node (lf 99516339626117) (lf 1135007169977434136) (lf 99516339626117) (lf 99516339626117)) (node (lf 466999) (lf 1062954524547579912) (lf 466999) (lf 466999)) (node (lf 1108016365720617126) (lf 7453313345080875483148) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3359031) (lf 1098987168515031110) (lf 3359031) (lf 3359031))) (node (node (lf 1319063) (lf 1134992876326453276) (lf 1319063) (lf 1319063)) (node (lf 1663171) (lf 120959098241066) (lf 1663171) (lf 1663171)) (node (lf 13577380161132323242088) (lf 134150351650836) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3178861))) (node (node (node (lf 13355835527) (lf 1080962877555081268) (lf 13355835527) (lf 13355835527)) (node (lf 59926403964965) (lf 900818887158333492) (lf 59926403964965) (lf 59926403964965)) (node (lf 16107765904) (lf 6124985639985762959368) (lf 16107765904) (lf 16107765904)) (node (lf 16980599027) (lf 8707691956389057855526) (lf 16980599027) (lf 16980599027))) (node (node (lf 13892722831) (lf 927820694518611984) (lf 13892722831) (lf 13892722831)) (node (lf 31339638579237) (lf 138546787287116) (lf 31339638579237) (lf 31339638579237)) (node (lf 1585337444088922144) (lf 8707773004689676255240) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3162371) (lf 990902981044551736) (lf 3162371) (lf 3162371))) (node (node (lf 963870385950048390) (lf 136347495530520) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136351858475188) (lf 1004411578487455764) (lf 136351858475188) (lf 136351858475188)) (node (lf 16040943787) (lf 111060070252556) (lf 16040943787) (lf 16040943787)) (node (lf 3178821) (lf 15839494252) (lf 3178821) (lf 3178821))) (node (node (lf 2214797329) (lf 6862999537914772619308) (lf 2214797329) (lf 2214797329)) (node (lf 98531217821735768226848834) (lf 122607895019576) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8255332403) (lf 93462515236900) (lf 8255332403) (lf 8255332403)) (lf 3252619))) (node (node (node (lf 109960827576454) (lf 1117002671837872200) (lf 109960827576454) (lf 109960827576454)) (node (lf 1433647) (lf 1116991671688233012) (lf 1433647) (lf 1433647)) (node (lf 1089990970752647314) (lf 909801896485879816) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 14020102025498824900668) (lf 11140923430) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 10805715085) (lf 810742494416699416) (lf 10805715085) (lf 10805715085)) (node (lf 64325524299813) (lf 119853210615892) (lf 64325524299813) (lf 64325524299813)) (node (lf 1892515) (lf 7453151215494289850380) (lf 1892515) (lf 1892515)) (node (lf 3522833) (lf 108858631045180) (lf 3522833) (lf 3522833))) (node (node (lf 14698127515) (lf 6862963500321660567580) (lf 14698127515) (lf 14698127515)) (node (lf 9224227823600260169882) (lf 107764957872164) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 132507057873069) (lf 7231871355800711905300) (lf 132507057873069) (lf 132507057873069)) (lf 3408207)) (node (node (lf 88255274414894044026257412) (lf 837764094328520748) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1646665) (lf 909834889686761540) (lf 1646665) (lf 1646665)) (node (lf 112434528969722038816768052) (lf 1098979471933243428) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 837759150552727568))))))
set_option maxRecDepth 524288 in
private def p28094 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13dc27a84f309de085423f8fb88dcb143c0838eeb020a149c7688fc91f861d9c375871f0ec61b943788df71fda00545f68edd1fbe1d7c37087251bee07bc041801509ee13bc12e8553043a08e43738e5897db07bc041801d001a0284748825d016a3eec0ff818d1f46366a3c4c569020a041c29583cf881a0f3a373c27f042504167ec81071dd63f5427b84f51bee3fcc7db8ed1020a366c01a85271dd207bc28784f109de3f341098e9104fe154412f81ff0e321c7437086e70e4a08e40478edd0f1210b2082cdf71faa13dc2778bed17de087472c8213052204127fcc1ef006209ac0ff4ff58a9e15d27f9c4f709ea0c0c1768d9b1d6200f408d80249f6f3fd40838eeb09ea13c47fc87190dc21e1c7f9803b007a35046cd843309123b747728fb708593fce7fc871f0dd61d9c7fa8df700720ecc7ea81071dd6143c27b84f509de00947f98d9b09120f241ff84011db201e41fc80fd08863fee6a084331db93fce086871f0dd61d9c38c86e10f0e0ecc0838eeb0a1e046c08e8eb11dc6176c2418471079212347f94ff99bee00e40f78fd50a1e07fc7e682591d2209746a08fe780763f9a7facdf700720ecc0f78fd5020e3bac7fa803b007a35046cd85070ece1bac38f8fbb04ba3f7a7facdf700723f540838eeb0a1e13dc27a80251fea1d9c375871f1fbe00e47638ff783de0bfc12d81fe9feb0ecc28383cb1b36120c08e8ee29fe713d427783ff08020fec76c4ff1821201da7f7c0fd00ed3fb62938df700723b427eccfd91cb13fae0618197033a074a7eacfd51bed3fa61368ec69fcf03f40634fe5878e15e47f1c7630f831f7c3e04fd9843a37da7eac059043a39627cec2ff0ed719d4300410789ea13c429285291dd237dc76883b31f3a3f547ec8719020e1b842a785510ed63b74748842b1fc608747e68cb100b239627eccf9d1bee14a4768803903de143c27b84ef17da2fbc7ec81ff043a08a472c8cb100b2084c14881051b360bf47634fcf9f9e1c92082c4f709ea00f40128fad020a01da7eccdf70a4a3f647744fd59bee14a476883b30a4a3ba428784f509de0ffc20084071db232c402d83f9087a110c76e84311faa3f7e7e68e909fb309a47634fcd89ee13bc10e8fcc9fab153c047825f1fa93e766fb85291da200e41d985251dd2143c7ef8f9d078e3f261ff8fd89f3b37dc2928ee91f92020c00a81ef09ee13bc3af86e10e4a087472c8213051609fc7ce8e909fbf10c421b8edd012e3502083c71f0dd61d9c38c86e10ed637dc2948ed100720ecc773850f09ea13c47ef8d9b020e0f1c21884371dba3b946a081a30082031407e8cb108563f8e21e84431db214bc02683e0820f14a47688ee709ee13d42778bed17de0ffc20084071db232c402d83f9007a112c0128fad020e01e27efc71f0dd61d9c38c86e10ee637dc2948ed100720ecc773850f09ea13bc7ef8edd08620f1c1ff8401080e3b64658805b07f210f420e80871a823f8601d8fc49fbf14a476884f509e23f847ef842c9fc337dc2948ed100720ecc773850f09ea13bc1e483ff0802101c76c8cb10886016c1fc4fdf890a3f7a3c4c789090e3f7e77284ab1dc51e263c48fb71dc93f7617f8ec69fb718cc0ae83369fb33b9c00a800d080e32c47ebc10900f53f5620e87730dc21efc7e9c5470ae93f4677184ab08fd3f3e3f4875e9f9b396414582129f970b5c7584fc984be09ac74880951a810f3e010800d079d3f1e00a800d1f8b03f403c4fc38766141c6cd801d001a0f1c0198ee51a823f060d181428a0f147c01b848907950f5628384f307a93efe2f9866f05ad3ef6243811102713eee290830303fd3ee6319815d09393ede25184ab1dc60ee42ec811108e53ed609c871d0e071f1c381414b80860f420a2c1510c3605ac320870d0f5a1f92040c14b001e051203fc081001601fa2bdc3bf1f6915de2bd84e10aed3ed62b280a108553ece33683789f6314342dc85e70d813ebe04a828b04a53eb608c811703a53dce26b85b708991a660cb819d0176074c08b8f728d2f1a5c35286989ee707dc0628025032e06747b94fab80c600927c0c1fb06123e023b7c7a10edd1f263fa87c89f531fa43b94fa78dc21daa7ccc11b028d0016002800305d23e627d2c7e90e493e8e16d81489f4300740a44f9f8a4e0f527cec55104711ef629783e08dc71b8c3de4f9b803a050a7ccc3670bb60b0239dc6e70e751db6371876c9f2f0eec1e74f9587760f4a7c9c3bb07a93e461dd852907a91dde08d81488e731bac3bb47278e721f7c3934f8f83c6132c03684dd1f1b03d47c5c7a90df71f3437d459582ae056c01245918b2a13c42c84f8982b205540124f878cc605fc25d4f8580ca08527c1c099051a095a7c0c11b0bd60b527bfc1bf038e06a27beced308663b7a770c17b02fe10b2767cf7d1dc210dc7674f7d886a10cc76b4ef5886e3bd27bdc6ad0d563dde0cc819f03a53ace0e081c9035137fe78784371a9d37c6200840719a90b7e6f88eb31eee382c16f8eb69be337fc17a82dd05e237c27bcc6ad0d4a05f41bd4f7785c60be46f54eb39eee37fe6ff82e905fe37a26ffcdff05ca3aca7bbcdf31d5e0bb47664f7580ba3dce03081d29ee3010c1ea4f6f80820522622cf6f188a009c0158cf8988b3dbc62e803118893dbe014802f006a311a7b6cf5f086e35927b5c1e90759) (ReplayFast.packedGroup 6 0xcd219cc3a306710cee1d1833a88f30f0423c437f87420dfa1bcc3a106f10dde1d08376842b07dc10a421183ee084210bc1f7042d09560fc82549f0707e47c142d183f60b4216ac1fb05a912061e0848088f70f0423d420f83ee083a1fdc3bd07f5128626a84a0893f135424f449d89aa1272199c3a306650cde1d1833685b307ec16c42d383f60b4a16bc1fb05ad095e0fc825687fb0ef41fe43f9877a0fe21fac3bd07e90fde1de83f688570efc215442d877e10b223fc3c108fd126626a84988937135424d44bf89a612fa25dc4d3097512e626984b8897b134c25e4ee1877e3b82823c3bd20b940d61e09034a04f07e4813450b8a16411a7dcc4d51f71194e0fd86529fb70e8c7ed506f808a3e42836c7a70e171f8c385506b9f0a103a109c53d042512be25781d2a0d300dc1e45067827233cc1e447238fc61c8a3a0c7e30e8141960be81a49cf717fc1e487670fb5360e0878e7a985b360c6164f8f81563e3a831c05d20ae3f42830c53b0c95160e2be85830a19417e02c8065081d0a66360829903a54176032853d07f9416e0fd86650cbe0b6282bc0e501c200921e4c3b30791006e27e801b1fa1136e26586d509b536ce6d98487090636926d9cdb309123c723e4c34f0f91399e33184c10d2511f61e0847c9b07415c6c184891ccd415e24384831afd3c861ca90589e3f121c78f47938912121c79044638d9a133c82b84630f2e1e643fa87ed0f461e4c26d81b1092141660f49048a0af05dc32e8463094941563328378a0a7092c1bc44df8996137a1e9c03f07a541462d485a70a19413e3d387e18fc61f82826c4cb03ba136a821c0bf03553d6602c803d00ed3cbe6e18f2f090a3d6273dc3b3006e04dc67983c888fb17d423e4a05869e410a4c5ca0513560e0c4c54e6f82f602ec0d24d8d8db2161c3484c2d9b1a39ec2428e6e96df2dbc6168485181d11f6093847ca097103c22183fc902b0d3c40a504989961b5426d8789075d28161ca83851409411e27e801b04290dee1d0837aa08b016403b472d8e9e1cb2821c33f1279410608e847e8027004c00d8076a07f40cc81b503d807a050c81dc01700ed40e60c2837ca06f016410a503589a6135423c50338a7614dc36042bf83ea0afa818c485199540be1e0811d08f93dde332837a8dcb1b643724935878211f23e4c33f12691ae635d86b91eed1cc63e48730a05b034c144437d87420df2815c3a10cca0df2814c17d0351409e2b280a104a940962da85b10a19408e0f9808504754086207844907f935866b08f25080a3c4a6b0c40708063cda6accd611ab210c46b6501f8d5e1a943284f2d88663cb280dc033203540760f9808f0475406e28d83ca8ecf1e843b347058f421c12679c7690e0f1d3c3834ce399c633cc2418ccc8ce313c427986709f0b14f47c250198d6a1ac435782090676073c14d50178d6a1ac4105829aa02b167c0698286a0271b241d6501189961b4426e4699817e02ec34c805d0049403e28c86750af1403628e855103e602147fc823920173e9438c5009819a1b5c36050078536026c074842aa00b023c11c47378fd21cda801d0030ada15bc5745003943615ac5194f35a006148428e8f34a007386428c8e1aa003049c2404fff805a0f1a7fec3bd00be03a41fe421383ee019414982129ff70c7c7c24ff3812e10a27f6c17f02f610a27f4c7511fbf1fd43984fdd8fda1c3a7eac7c90ef90336330865f0a190326064800d01993f460fb82129f9b025c2154f8583ee3e127e5c1b701e13f2633184c10d293f1e0b984a69f87167c2e24fb78b3e080c1444fa3812e10b25f6c4c10d2d1eae26581e90e4a13743c4c7590ee71eb43d5472583d20ec2375c65d02ee0daa373c3a10cda1b962d386c08dc3134c1d0866f0d810f4602283d08ca717d409382d4835b179428686250c2906ae0d581bd0359193e1778489021e04e2082c1051dcd143e17f826903fd041e6fb8fdd1dd504160828107196113ae7f48d4089d3199436044e58ca61a9c327441f8f821c6a20ec18d02810f3e3c887f50e11041e1148df6820b041408383cf1da1041e77281071dd610742ec8ee3020a007427a84f3083e3b7404b86e7095635042408033091a041c77585d91dc612ac27484e50a1e13d42788427087a110c76c840107920f7c7d3875e883f041c775841d0bb63ac42ec8ee309d6139c0828083003a143c27b84f30dca350404a8e91083e10c47748fed1bee1bac7638ff70e321b84392823b06ca0b6400e84f509e62fbc23e815d0c663f1c205849e8dd7096c763441f820a041c775841d0bb23b8c27484e70106007428784f509e63f247e1875f0dc21dcc20f84a308fd1b961e1810708661b94295441d820a1e2477485271da210743758e91012a02847fd46eb8f123ba46fb81ef1fda0414041801d001a041c775850f09ee13cc763825b1fee1c6438f86e10dd61c943b38bed1a82025c07d827b1dba03342a98ee50476068c1b2836706263f2a5f6c41d0f123ba42938ed107663fb4082801d020e3bac28784331dba3b942e981090dce0f241ff840108b6110c76c46e789ea13cc2418fd0883b1e2477485271da20ecc6fb81ef020a020c00e8015020e3bac28784f509de2fbc7e48fc30ebe1b843b987b10dca350404b80951dba3a442a984ed083e107429884a3087a39642978ed907fa)) (q (ReplayFast.packedGroup 6 0x43ee35a8694a1f31b2487bd0a9076143d60218f9ea1af0e8486b50f3807a3fdc01250f19e1636742448ef6a12b3fdc03b500d81ae08c486a4fb7997e398c10d8e04950f00fc7cb4a7f8e161d541d842859fbe0a1253ac4f10a0218524cec2451339296e26f8f8b219128ee3a784a693df42043924931875e06543888758918f42c41e44287918e24c453f82a1054607a4143499d859a0092143c9ef118e24c453f8fb7133a42541cb8a870706296c0be902b04621b542298a751476169406b8287201a1cca84ad05914fd3ede1ca90488e63167c7db87310b8540fe0bc817b004929be0a7816a94c717a481747018df61c023bfc7990efd1bfe2a380710dfd231e4638a7f03ce24c484a89ef14de02ac36a84df1ffe1ea403886fb14c603c4227903ea1df05f481550959262231c53f81e7053e28ec36a80d309be1eac3d187a91fbe1bec0798071043e298c816844f2129434e29486149507167c06987a30f523f7c37d87bb202a434c078493194fe2a0c36889310f5543b635386af0d2943ae2bc90e98dea1f12873c66104ae09f2872cfc320b9438e3328694a1c31b241c390a0a1bf04740a350dd8c561b0286dc41321b3169421f50d78cd20dec2f7c5ef0d8143562d28286a1a709942e150d1806602d2867c56304ad4336336837ca19705c41c28194a11f0e6484745a3871a168a864c0d301e1431e1038339218b1adc14d4fc38f521eec37d87a31fbe034c2cf8fc3205a088c07950c387323f721b6c1710cb20db2860c6c9217f0ebc33e90bd8f721d4a85dc1e501564282831d0630b8542e60f3806f216f137c836816aa16b010c7cb509f8da6427a859c1b7214142c639087689f1b01bc7c650af9f16137a856c65d0826129a855c2430acd42a6386816aa14f3e2419c50a581ae11027eec1db2091187e33784be8b4719640b886c703ba132c3d187a50e863f743dc836d06d6064c0ca867d0cf6281404285510bb6043c05485750f7e3e9439b871504720afc30f85a30f6541f62ce907ca147010406250a1875e4204078509fa10a42763e885c2a13705dc32e836ca13334d41358ea8a12f05dc25350958b4a29d2498c34f1261424e02c8fd0a123149c1e6508f8d920eba846c17f0979422e2ce843ea11314f41fd508781aa167407982290b89171e0c4866f097917062e3869d0b8142160ed90838da60eba840c6fd0eb141fe36a83aea0fb035421f507b8df603ca83cc7bb0b891f463ad87d084eb02b42b782748e1b1c343ac50779fee01ea83ac59d0b89418e26f87cf8ee61f3a829c10900fd412e2d282888dff03cc37f85c4a07f035453a501b8eb240363b984dea00f1d9c38750058e5a1c4a7ffc1e701563e367c684de9fef015402b81d29fd71ba43874fe5837203ca7e5cfcb03291ed60dd87b48dff1bfc3e84fc7802a01da73dc51f1cf53eee1f1849e8f7b195c3de4faf81aa03ca7cec6c709bd3cb609385f505ad052600580170291281633d85190cf91a66020869885330e9414c481580823faa3fcc3bf20951fde1d98fe488c7186c23147f583ee40fa3f9c3bf200d1fb60fb90628fd714847ce47e9874a414a3f1c4351e591f7e21b901a8dcb198437247d986a220523e9c35114091f36135900c8f970ecc7ff47c78aa640123dec4cd1f8d1eb61da87bc8f4300d47dd479d8a423fda327c0370c9d1d760fc8fae857b07d415e423783e608da11dc1f3047508f60f9823c847307cc11c4421876e10821efc3b507bd08d60f9823483ff07bc0ff42c183ea0b021e3c3b3078d0f2e1d983ca88e30ee423843e1876a0f82253c4cd094d10fe268843e8ddb1d7437641158eba04523adc75d0eb51d163ae87448e6b1d7439a46ff8eba1bfa0ddc7ad03751c463d687108f071eb43c1474f8f5a1e7237ec7ad0df91c363d6870c80131d3c004474d8e9e1d32390c74f0e411bd63a786f48dd31e8437446f38f421bca3c5c7a10f151eee3e687ca8f031f343c045e38fc6178a3cac7e30f291ee63f687ea8f331fb43cc478f8fda1e3a3bdc7ed0ef51cbe3f6872e8f671fd43d947978fea1e5a3c8c7f50f211df63fa877c8e871fd43a1473f8fea1cfa3dbc7c70fb11d2e3e3874a8e931f7c3a446f18fbe1bc238ac7e90e291b7e3f486de8f0f1fa43c346a38fee1a8a3dac7f90d451ece3f986a28bc71f4c2f144ed8f6e13b23d8c7b509d91c5e3d984ec8e2b1ec427647138f7613b2387c7b909d906ee38a81ba8e031c4c0dd46ed8e2e06ea08ac7010229002637680088dd31ba400446df8dbe002226ec1dd099613743d287ed0e1e05c40c987eb0cb219ec3d187f50e860bbc1b5450f83de14642875073808a3e4a254c4cd0951129626684a48923133c2484493899e124a220c4d1088111ce1dc847289b3132c26c4f9f87763e7a838c1e909b541561d0905487a70eec1e9503783ee40da7b8c3bb1ee13dde1d08f76a0830f048204ffb8a7a3fea82ec1e720211c9636a8724a03b154c80e501781ca405a7f6c3bf1fd93fce1df8ff2a00317d48004fa3877e3e8a283c3b30a0d3fe628e8ff89f7f07ec7df4fcd877e3f321eac04307a90f461dd83d082970eec0a54fb387423eca7c3c4c11f0d0a6e1d2829a889b135c226424f83f2093a129c1f904a509460fc8250896f134c25b43cd87760f32217c3bf085d10a61df8428884f0efc21343358746) (ReplayFast.packedGroup 6 0x145c28a8b7e856b30242918b9483eb46145d481f5056a2e3c54591492306304c6048b3d0806013401c83a3074a083c10887df002a13e42968bd7164a2cb62e982a6964b0e841d28257178609640ff8bfb0e320d9c7d28fa7203a0f8460e843d08552a2e5458b8e964713e42c54a8b975245241148b368f630c4c3b7830e8ee3149430885010b151dbe1d083a30e2f046c16c461387461f4c1b08b7885c712246c142b98a02184a15acb8f05b60ad41728bf6856f002c00b8146856b2cfc5eb822922922c920fac2b503ea0b6c59f82b7172a0bb45eb42b785b62cfc2fc83a3056e2ddc171914b16f10ade16d8b3f07460e941768b9283eb07d46048b7f229208a459641f5856a460c7e985db0ee207d45c182292306305415b87170f6215448c68bb883eb1dc40fa8b9704522a2a0fac771080214bc2ed81f507660e841d183a51646452458e804d005a083c108801509f2095c5b9855105721c3c5c3876f166610aa591c5db07420e8c1d28229041e08448a48717002a13e42a8825716451dc68c18c13172a30fc8a48b3d08061dc45a784371ff242c43e54fd39fa61f7c5eb4fd39fa61f7e1d083a3074a464c10742b587420e8c1d282b50fbe3f4c8c89193802e0b6427d8210a3230e8c1d2820e9fa70e8c1d28b771727083c02c822916492cfe1d083a3074a0b4c16884fb002e085a59dc3a1074630348af8bce8fbf0e841d18c09172a310461f8bd7076600e48b585eb05a60b641848c2705b60c1c007810d003a2d9c5f88bfb090a09a40ff871f0e0a1d9c09c81370fbe06340b08b4f018a1db607e8b3c856b460c1d083a3074a07d43b68c0918262e5461f83b322922cf42018771169e10dc3e5875f0ed21c847fc82b5041e084400a84f90a5a095c38a855117851dc68c18c130806013401c83a3074a1dc460e821107420e9427c852d05722f0c59ac09504ad1dc68c18c130806013401c918d1786097c8c18c1307460e941088b350ee21c840ff82e517f52cd627c852d1f9a2cce21e83e096630214058476d972646443b6914916591db63b68a8ba2922cfa3b6c2b70f6246343b6855123251db615b87b10e2e17843b647b1a2922cca3b6c3a3074a083c1089149002a13e459a842d09562cea38bc2b7076646540fa87170eda460c1d183a5041e08448a48049002a13e45988b330856100421e87ac856f00e41d9919503ea1044218854f15160adc15a870f0f621d9c3e08fd3078d46568c183a3074a14b4297821700b22cc2545c6b507421afc1d183a504b2465427c8567042e005412742b7886200e48c181ff0e3e1d9c1e3840122922cc215ac3a107460adc15a8a8aa32b0e841d2825904be09448c9d149164546465c9914916392e4e0fa918307420e8c1d28229041e08445bf8b83172e012400a84f909f614b41d9802d080e095c5b9855105722e1c215843d0f5a3e9c3b6875f0e2e1f2c2f08b9317150ae62a883b303ea0e841d18431011e0f1c3af87150dbe0aec15c8a8aa31f040c1564b9387460e9421b8b93168a12ac04b847f085a005c27c8216a31b0e841d2918b8aca028412b518597520e8c1d2918509de08428c4c705027146168c28ba8a30f1b543d548978686225a8c2c3a3074a3e4c005820ea3070e8c1d2853d00ca085a8c0c4f9002a085a8bfc5591f4545f600a80c4a2f7096415242ab874a174c13d8103055545e613d80caa2ef1c7c37980b4a2eb12ac7d15173870a0e6455651718a520f4e20683d29f8b016c7e2516f801a095a8b6c5291ee145ae1d083a322d3049c2fa82d8a2cf15642c551658de202c28b1c001000608ec39382c0a2c303ec152514f87420e948a749f9868227e28afc5eb05a545761c28a5ca2b7021405a51598ce6185a8abc3670aa2408a378c6f10e3545560d18f6ea2a717a43468616a2a326441c3899ea29f0254127514ba2960d6a8a6c5e92081452e35683a30d760d64325514987460e948a3c059041d45162cf85c2a2870e4c80951418cb21eca89fc393070e294239fc73f0ea1428636981e5214117be2f985eea27b196433e513b815207640ca51398a52052a86cc0d721b144de21b8da4a26b07ac0d44fab83a644a47d55133831219bc25d40d981b2036c0125131a1020ec2897c1710cb20daa310c6310675054e3108153063512460a8861b09211c4e3908712a25b3e2401282c5066d44ae2ce85c2a00744ac8018a2e9e370d1478d461d868a053c30e831aa257400c588857115c941d62a290749e9705742504f1b829e448a6acc17903491f8e6ac87e31e3610dc7a55129824a04840e94f479e8e35a42198f2680fb103401f807ca24f245c2b58912a24b15bc4bc4f6d9eda3c8a543c40d150d448e36690b783c642da1d6c1e107261b241a483aca17f1b2432b90bea2430e840be81d2a23f05f41be511d80de29ba18cc1530631446e16d910105bd44660228146a22f156c129507f83d241fa84bc65d212d44560be8f76a22717ac30a4fcb83b21bf43888fcaa2230764872c6d121c93e2e7c580f0a21f08fc1be47018e0203c2857c1e7215e03ca886c03b0185442e2928612a21301bc0b54f9d83ba3e72883c6570cf94416357862d0c6640bc25d47818f021ea2881c15103750ace15986eaa203046c16850ff82ba127a18cc62106311e16376878482eb05d41b550fd8dea1da2374c6e90e55))) (q (q (ReplayFast.packedGroup 6 0x101479c476f863e08523b6c6650d211d262b58ac68e0710dc1e346e98d5e1a9c361c60f0d21184e3198f4a8a0f13c4277844307f2139e00a842a89c700e40ff431783fe0e7c3a4871a855700c40158c4e846b09140c28376828b044c17282c1028a07fa102c03506ce043c11d87291f4a1cec38c82c109c607fa0f8c309222506ee00e80ca831f007406341458e6e1c6209dc1db126104e608180c880072e3c00181f5043a2fea046c68d0a4a185a001c0031695001e218854f0af1000e5c78003000e02340018bcf05ca07d41d083a3074a2f2c0dd8bb4811b2d6c01a8bcf05ca0c44046813b1816147413481450e323e9439b8139021e07d41b385510c260af209dc10f006a07d40f883a107460e945c98bb504b60d9c13d86c3106627cc4eb8bff040a023c374901c811b2d6c339808d18161a34603408d806a0b9458b851d04d2051438c871d0e363e9439b874b0f82023409ccbcb1769023608781f506ce154411b823b05820e7c15e857305060a0404685dd0bbe1b4c0c783170f69001e09d8bd30072148c16d81450e321cdc7d28507000e096412d914f16a9001e0038bcb16a9001e1b38139046e08d42738007058104e61b382ab16d2154409c823b000e0af2361c27b0a4a15642c945078072148c16d81450e321cdc7d281f5021e141c12d8367057a0b042738613840608da283cbcb03ea08745e1414583ea0e940ff821d04b20514152413b8742141c09d8b5905ca29541b386128277148c01c83a105fa29541c1838503fe279c4cb871f017e1c143b388bf14f204ec1e481e50daa3e32283cbd305ca141c309848509121db4291803907421c0c61a82690a9e10c40ff871b0f821b0c2bc838713bd1db65c98bc717762efc29291528e072ef48c68c188d8709dc5de46138a4600e45aa918d229e2e4c59a8b6104b22da42a684f10a0210c40ff871b0f82403c2bc915916d9141e17281f507420e8c1d281ba89471d6c3f341bb86ce28dc1018a4c8273080c0fa41378d9e0ec2044c399140d013e0f88089009e0022045c4f10a021842025c0d303ca4382001c3a1074645ac025808b16fe2d145c586c305b6000c5cd83090bd606ec5a882d90eda1214007801d002e0aac5a88b7916f62f2c5b98037172e154413184a308622e1c09b87030eca0f241ff8103027201ec58e413987fe100c5c1844308b104de09c8137031a058406280fd1639128e01b83cb0ed21d8c38387c102720e642bc4003809645ac0458b450d860b6c5bf80030ede2d441d083a305b2003c086801d002e2e2c24185d90946184c2ff44a3806e120c2ec83b30faa1f6c3db87870e0a1d9c2388139079212340c683ff0196128c283827b172d128e0fa81f10a9a13e427683fb0a662e0a001d16b1716120c2ec82db0766140459a8b7300062e5c3eb87eb0c021f543c3847309463e8c5c385530f151f5e0018b9722d62a2c5a885011716120c2ec82db07661f5c30087eb8ce630523ebc7d500822cd45b986b503961e2c2a98b87012e45fc25d81a322f11e2e0fa81f116321c5222dc27b0b1d000e2808b3516e645ac5c584830bb20b6c1d981f503e215443c5800316f619d41318601166e1f543eb87670e2a1f041e583c90a6615cc21883ff170616ec5c381030886116a3c5c501166a2dcc2a8916b1716120c2ec82db16f619d41318601166e1f5c3c587c108e61fac80745078bb2141a361d16b07420e8c168910105a6003c086801d0bd61b0a59bc3b303ea07c43878b198a622e52283c4850f161d9c23985070fd7128c2188fa3170d1b0e5cd8b8b16fe2d4424280370bae2dec18087eb0d8630545cb47eb8d6a1ab433986910c0209ec3ed80cb0e0a06347de46c3891200dc1d083010cea1dac52e87db070a4622045c04b16fe14545ca404b856207d402585230a422cda025c08b0fd62fcc361803922d607d40f883a516ce2c646138bdd060608640258b4897bb07d462081bb169f08645f84b49a2f61e8259dc5510ae92c9600a80c68fcb003c00e80c48edb043459246c397e605145a741bb87420e8c2f5830705a505160fa821b0ed9022e5f98c08809717642438111077207d40f887190e3e1c743c387050f6e11c42398fbd026e17fc300861b02a2195c0b981d70d8619040a287e500961d3c0dd86df0116129a59bcb3b181a0c1c59b476b890e17643b547eb97e607d41d083a322020c143f58b3784322f823f5c3a30742440418282db03ea0e9401c87eb0fba1c840ff821917ee09648b08b488fd70e8c1d09101060a07d43f5821916911fae1d183a122020c143b7811b1f0245ac1588c1317d22cdc31b83a30fd61f4c5ee47eb8bae0b6c30086730fd630fc60ac4f30a02305259bc1f504322cda59ac3a1074a2cd25f4c1f504322fa2609c041182601042418fc11845305613d859298273f0461d4be987460e84880830505b61dbc2eb82b1166e2fa42ff4bf783ea086410d8b2697d30e8c1d09101060a45ac1588b3709062fa25f9c21d03e92f5e01d8fc480f3016c03c4bcb84ee453a5dcc00f003a2ea608180c497270e841d2855b16692dde1d282ac883f107c2ba4b3f86ce458a309c6370c252cf62f48934966f0e8c5f98f8117952cce2808256964b04441d083a322d60b642f58c2a9517043c0888b7722d62e2a3efcfcf078d0ad61289181049d07d68c281f5056a) (ReplayFast.packedGroup 6 0x1f2c26a84d307b617a4240800f10810f6e3e58c0507b6145401b8bab184204445c886f5169a275c5fc46ab867e293a276c1ef0f42402c3e343db87b62d9c2768485184113b63558c0487b71e6c28b81ef0d562f341da853109aa134c26b83db1746303c181848718060f04800847b206a2f44086801d002e13ec2eb8501085e30041148b2f206e0c547e882bf0e7613b41458553176d0f6e3cd80350a2e07bc355812b179a0ed429884d509a6135c244840116de2ebc1e0900108f640d45ed810d003a005c27d85d70a020bac2178c1f07b60afc18a821487b71cf439d876709da0f1c18883da8f371aac3cd8b8109122e723cdc79b16ce2e323cdc6ab090a2e02355ca7309e640d4294879b0a4e1aaa539c3d30f972f7459c479b987a121c61246f580b21bbe01d8fee8a6314bc2988bcc8d67068c040450f860a3e62235c11b083b01040a34419812a094a0e8c08d03a22d3220ac31f05a5074626b85d303a10f6e26984d70832105453942d189a6135c04b842e83a3040c22e41c583462fda05ac401180902365c8808d1866071405a83db16d607441688b691851074626a84d70a6214bc0e842d188d62f1c168851703de134c26b841d0a9a109a235c085178e0b4401884d309ae1bbc38c85ff0452087416d8b41175a00f47ac80ed015e06347d08428883b0ee47d28715204617842ec836517b214cc62143db816a02345e381c505a230cc20e846b0a1e135c26a8bf316c608745a9904716be154404280310a2e07bc1148b1b02120f6c22c8437081a2d72287cbc708db029413e446b979602321edc3b909aa134c26b8a191426285c23683db08d63faa20ec0b50aa202345e381c505a200c4619851709a6135c2148427001a0074278850f0d663fe4114821d05b6107483987cb0aea16ec2a3845d078e03b43b486f516611ace2a884d70e3e1c6c37987c116621e6c2ba450f886e41cc114821d0f9510763e186f3083a456a05ac08d178e07141688b57178a02d45e384d3098a2f0205ac18d00622f1c35981cd06fa2ecc05a871f1ff2143c1728bc90a662ec205ac6f3178e134c26b8429084e020c27880b520e610dc5db484180b23fc2168c26b04ba2f120e2cb55011b30bc269808d038a30dc60d843505a2021c2a78c330a22210433985790f861bcc05a818d098921065de8c2e907b042401e903b028d1f2e5978b7f17450ece20387ca85a300c4013803317022a1c58f41d1982e411c5d641c5811a07145fe826717310716136826b16f902360468b9104ce2fe2046cc2f038a02346198bd3179e2da41d9827903a105062ad8254811b2da42698b6d006230cc28b8bcf011a307c6078087086621043b486f5016203b410e8229175e3d645a1408d806230cc28b808d179e21043b487210bfe0bfc5a2408d979e30cc35981cd16b2046c046814104f20df41d9851700620b4438f876710810b462ff82d1044e087416d8bf5162e2eba1e5c10908b10b462ff8227043a0b6c17f82d117be0c7c5d043b389aa135c5c08b9d171a2e245ba83b30a2a00cc2ec8483079607cc2a9875f0e2a14c42978b71208e2e120a0c08d16b22f3c0a081d197022e745c68b89090610cc50a408d8bd60c240464141806230cc28b811b16b22f3c0e8883d060a2ca410e822917462ebc5d38ba5164210cc2418087007a0f2c0a08769031a1bd405a4b298bd60232421c78920e121066028c1b1872308424183ca907b30cc113821d173d0746018851703de046c5ac81fb179e02940e884d5039a134c26b9047165a028c113822917fe2f8c5f58be717ca2ca41d984330802021c01e8059078e00943af8843107a2fc44204bff860a1acc0e6831f06fa4402596c28b16592fee87e83c688df1b7c2378714838b30bc0e281cd014a06945fbc4d309892fce26a84d70a6214bc5a9904716bd1e163c2843e97e311b41ed86de97d303548574be1843a2e425eec22917212f3626a84d71756411c6084b6182360b5a5a2c2ed17991e6e07685bb08b91d1636890628ddb1f3c2e1461d8516085a2ffc517006207fa299c5eb02360c2416b44e38a46138a1f0d16d038a0734269906f16c1014e029853307c10db636684df209e1902027c5db0e0e147c1d982ef0c9e043c30085ff03ae05cc5a282c1057e12941c6814f0f361e7c3a087450dda1874027836c8d571acc35584d30d22130a5e9c68d17792f3e2939072879710cc1e54bcb89aa134c26b8429084e00742808480978f134c26b80a10aca10ba5e1c5eb05ad2efe00a80c2977b134c2614b5989aa134c5ac4bbb81ae43525dac1dd17372e5c26f4b8b97160ec25cbc7cf0b892e4e36983aa971741e43ab4b87a17a19ea5c1c00b09de3e525bfc059007a3fc25b9c31f06b12db634684c296d313542698b5a96cf17a481a4b61834a13125adc11d08f52d661e0900096ab134c26b8b518ab2109a5a5c05b07ed19fe363867e926302a40ec86c5073242cc4984b498cde06241be4b458bbe19641604b3780ca422259ad04f0c792c7636d865089d31b642744b1984ba329a4ebc26713ad2c5e18f82d09517198c25b4a4d8ab6163a51bc28b222d27ce2e9858e93af0bf40c88fb503fd20ce2ac842a8fd713e47e847e78aca10b23edc087086a02c23ebc4c302fe13223dac17f097d1dae339818d098d1c16180876b03221f6c3828fbc8f17)) (q (ReplayFast.packedGroup 6 0x274e1ed8a9c9357274c1c383991355274e4e98385156d17ee36685faa0f3157422284268c7f128c31f506d9e5a184a831c56b2279413e29a85b8a093181c188503581aa034c521502180760312451c3870732228a757c5550b1536666cc8eaf05d637ca80dc5552027162428649858daa2612465c12708fd225e4658353112d232e44f834111953ec62af8fb0a01f0fc4033500b8022007c0625001801645f27f8c13d03491e1626887849fa73b6477384011da13f3e1618234975b05f45d6837a9f8b181c163830e97eb1afc35e811f17e93f067788d45086e3b526d2c039006a36927d0c4ff0a0a16e27c6c38713453e1e1c389a09b5710cc6d54f6b97c638c27a6cf071dee101c65e4f4b8abe095a79ec01d05ad30ee29a83f481b7036c0ac8066933713bc4cd4c2598763092351c61b0d4526b61c08391072626b26b0cd61202529668108535081d266e27885b88a07140c4cd838514b1140e1c88381135113f627e85029e7315742154093812602440e94f158abe094a781c09d03a53c0647a813512591e063c084de9dfb0b0c7bb81c7066d389e0058015019530de0ae8c370675387e2038c549c1f01047cd80ca9c1b157c1284df180ae057a6c1c56d0ade29c26b0c7830eb1352e1ec84df0f0242922fbc11b22a911d623a85f69a7f2d242624b8989f614042dc46a389a22e2432e86a282cf04c40f0839920261d543ac870b0e22059a69ec349050d0f3e1e7849092ff25fc4be838513bd25fe1c8838112fd346619b833502b23f425cecb9d06f506160c282528a07140c2dc4d118aaa1632680c17d19bb0b0c1bd441983ee07ec19a41b58abe10620b3c1b502cd1e6635886a90d211a8e3cc86a299b31afc35e8199027e03640e94c438aaa163a2d7c5b30b5d059609884db20da05925d2cf03174a3bf2620c4131e8930fe7748ed1086e350261ec041028530ee1e083bd093127e61a989f8986f07ec1e085f50a1930d6163833698570c0471a4c2985de37b2613ce1f0806385a05bc0b711fe242c09a88e6984b165424f469b8bd21852321cdbd226e340231fc6430d3618fa611c17f08fd307e05683e0983b03ac0e9498583d20e444c2478588261e12606c49f181a126260dc09904a51dfe5c4877f171930661cc8986982f13048464c1585863f6a609c15d067502de60980b712f9304e097813113cd302e3688c0a981f0b0c1884c0d82ae11fa605c14f216d30261618f77180f071c19d44b7897a12dc0c1893498070e3c3c44c018e1a2c7a26cc6d109b12f1e6b08bc697ff101c2028e0c97fb3eb40af4bf78daa42da5fac12303a527761a4834113b92fce7678d471a7a10c469f4bf199ea337421a8c5897df06240c0847e97d7057419c4be799ea3cc42018f3c97cb3d346b784331e612f8e6dd82eb1d7d2f7e0ed839920252f767b18d67086e3c925edc7990ea51b0e894847e836304bc0b1416d8d621aa4361416982da06c40b441b5836a064a1c5c6c707152f66030821497a73cb419d4bd19c3234642198e2695bf2b6c2b68ade979b15b42b78ac0979706241bf40b3816638e25e4c0651fa12ef60308bbc966b1e2458045fb8bf62cd426f4bc799d237c46654bc599b233dc2008cd29783016402b833a83c71b340f184de977f002c5df4bbd864a08525dbc435087d2ece224806507f10d0e1a18900805300a463d4bb193e215ac4f1449387b2124a5d7c11b05a92dc620284071e291e26838878916e1261680d8b70816f04cc4c240b39c2a10c47114001816e00040594bad860a069214bc2970b71281e1c98381140d2eae6a584311a912e9e5d38e0f086a343a5d3c437086234425d2c4331aa52e8e04a80c6974307ac0d24b9f888a3f3215fc10f057d2e7604e82528edf13cc277831f0ede005c16c469983ee1a620d7c6c9035d05162f08144840b0b9c10247f78a361fda382c5190e0913760ef911c87170e2c26e47f5a2921fd23f9c3a50fe50b4628a82d089d30e8427440078a36001a5ccc26322ad2e3606b90da971305dc8564b8583ca43225c0c1e720912db62918b6c8473099411c4b7d872a4212155c03905550e361c6912e96eb076c84747e98cda1fa23e3c1f30f8d1e860f787a08ebb09dc3ae4b718daa3daa5b7c4d31f0d2db601c83c696d72dac43a838510512dae1c38399103d0ece28a83b2847302142a8823896c700f40a34b5f8c6643fa5aec5eb060e18525abc23f16912d5600e800f020206840624b5382fe12ea5a7c06307ed2d1629a83f89687017c0e94b41968236541728d7896830bf41738dec966307ac06d81d2965f0d5c1084b2d83ea08745a74b298bde0b5a590c4d701be074a58fc1e102cd2c6e0fb83bd0a7a0332449c1db03ca07844494b1783d207844b94a739df210c47804a4f87020e144cc4a3b8aca0284260842c8b5f16bc28649d78ada1b142e1484181aa167422047ef813e12cc21647cb812a09523cdc6a90d621a3a39ec6d70c9106be32b9107217e1fbc0d78a3a8e2b07740c9453183ba06521f0c1db21950f6e1a1834112e50afe2ed82be85a3100483441d183a20f8461741d1979a0ed429884d309ae02d4602851507b602345b281d116d21cf45a68b91186e30845ea81ef0072178416887150ebe0f1c2188ff318350b462a6854f05a2306a39ec3db16ca2eac7c0831f1722089c5f743db9756) (ReplayFast.packedGroup 6 0x162463485b70d6e07dc63785b90b5e018461a46bd81620e9c19e85890ad2165c1e68f31178e458488b8e1a8d470cf48c343a781620e9c08184510d7a1cc414e86a28e6305b435886a90d22423c30386b708322a7427e815918de31a235ec0b102da1ac435486910c16040c35b836104fa157c14e8297192e30248b78f928d4731a42dcc537042113f635f86bd0d521adc20c83390b5e14dc7d8827c874f1a8c1d3833d21910e9e35190c90d4602c414e84fd04f21ac4354860b0d2615542b481030d7e1af42cb835708a2042c07c8fa1171216e4819917d18822eb42608bf5215a0c4466c814d230e1e140d981e1074e24ec4b88731123d1e1670d8a4715622bdc5858ae501ae05dc3c24c418d621aa43498597211a13148c38b491c492c5e2a990050f8d1a8e058829d09fa1a8c63481f70a6e406c7e282108d47114405885890aaa0a7464b8f93001631bc8be800d06c209e4706833d0ad2165c2dc88330a6a2d7c64a8e8f0982461c3518e1b162e07842a2896512b631044b746a3961e2ac457b8b0b16122b9436786a29d1f42348c38e259c3643fa64ace2f192a08a47ae4e1ba30a4402706c2c320a90a5e29b829699eb153c2a88e8e9927386c62540b1854e16dc0588456895f461c50640b18162455c63441859bfa351c12e8e92816312bc0c280b122ae31166748c93043a3202058c3ff095e41e422881030ce603b435886a902da1a448ab830b1c9631148aa90b119ea02c47c98435001a3ce4739821b1c410616147818499eb392c70d85511c1a38948758e4b0aa2383467a87f71c2d383610d82291cd6383469441858d621aa40c2517984ca09b46ef50eb886e385c1118dce9c37392c70d82651c49383621b87f6830b157c70690eb030941e625791571931312e83c8c4aa1c31f3465150b19a4a086c6895099a132378c1328d12a0f309941358c729e7f3aa46b4825d1c6533d62888e4b0452088c0588d06993332647448e3d043633d264ccf3f190e087464c4f3f8452372a798c44908ad34fe2a290e098b339fc10d8e3098a346148414c2d80e605aa257c4af054e16dc22b4b0598a2100462c44f5880e100c79f44ed8a92151c58244af8d621aa42288c4309e613d4307899b0a4e03740859157051e1a4c257830f1a7e103c35b833917d64622257cc430c1e455c35b873d0a4e13d42578305081e1adc1b0917900c6057452c44af867a1ac43548c430c1e1a4c228899b051e455c08585270d6e1cf406e827f09e6040c1b090b11cce12bc83c84ed22fa30b4798918da30e289a858cc430c1e0c4419e86b10d521a4c35b873d0aaa15a435f86bd0b2e42341b083211812074c3f784ed22fa3cc4858518980c629628c2c7d10b8513b66408c5519460974276516384ce096c68d50b79a9a380c12e8e94a16342c48b14d3f97ea43bc69f4c95992a320c10e8ceea1631d1485b4e5d9cba311c1308c72a09f149c6214f319c96386c1308e249cbb312412e8c8a9893312410e8c589c4b345c1118d069c37392c10d822904ba34a2616cc2d0436386a463c4e30a4600e44634dfb840e0d82638cc7106c113b66408ca319da336c2768c6a9baf38941118dd09b9737641118e3c999f138c8588b6c992f103c228904e98ef0c4c638c31f062131a66678c69190a31c41108c7698d331a41138219192d31a66348cb4999f333c672c22b043e08946eb4ccf999e372c1118dfa999f08a410d8e5c9923333c10e8c9099a7146c28a8e3c9993145c28e85231e6131be29b8fd098d3087464644af8d7e1af4894847f095e24d2632ccc918ca31a42418c6e99933324244848519c933266698487199138b62428e2c8377003c0dd50b7a16e261a8c0ce171b9e088c63d4c8b994a0874645517f8bb218028bed17d198231e410e8c8ea2fb45f470382231b9945f610d82291cc9386e61682231c7e1e4c6bd4e119c2235d42438e1a9eef06247bb517b8a8a18fa8bcc30f06760d828b5c6b10d521a440b6860720a127e61c289f8a2c7461c5174b9b8da22e6a8b0d18715994566305873ca2af0a4c1534aeb8a92151c5754e4b9c96088c1148dc69c97379c10d8e4a9897312c12f8c469d5b09747564b1998b62c64643509984be42628aac51d0a2238c28a9cd7902c237da8a5c25b1e1139ee01b84891cf543ae1838690919717d44654f35806a3192058c55104ca021487580b09e23146c79a4e0999863c441148e08a26f1ac4354869102da44da8a4c6b10d521a5289bc6070b5d13f622884fc93f744dc1ca838513f544de4c08383134127e60b8813a868727e41a18914a25f15bc2e147818f022e3274dcd5104d6381a6a9cd531d360974704511d870a0e544fe44af8d7e1af47dc815d095d18fe367863f0761280e894847a9313280c4c483831351032e008801f01952e5e8088543172d445e0f481e112a1444e0f489d383c220421edc3db13a60d4c49d4db59b6a120c6d351018da60ec287fc9cb070a2ac22e1c6d30b85438626c90db8f9e170286ac11b028535762018d5ca19742dc4d38383130d16fe36985bea1931aa435b90bd8c16192a501c395070a280a85bc395070a28020c2d055030a3dda859c395070a240a856c6bf0d7a2fd47d68310a11f0ef41dd840ea11b07a40f081db11e9422611f911e97eb2fd416c4ab785b20c4254ec6b10d521a440b686072049)))) (q (q (q (ReplayFast.packedGroup 6 0x26a671689a907322ad2716c3851c590ae627882b8a3bf384c71484851af147760ab91d49c3317a423f4cd38d6e1aa43284cc99992334c70c85111c2d476e30186090a1947662b1837aa3af14e431383fca3ab189c24e51d382ba0ff28e8c0bb1f35473e346919a915f22bc0388073112922be457806d1209304e3198c128cdb091c336837ea35f46bc82344b18ac212c421651cd8bda11fa8e5c09b088e10a28e4c4b11e753ade29486169b1f0bb417f83031b1d365e6cb82eb05fa3ada6cbcda105ca365a840d08101dd42161c29084a38f0d0470d506da0da3f6a8e2c4f10a02185a537c34114dd45464d6915097332e641728fa50e323fe286ec4d521b9470e2f782d8a22f13cc2c547eb85223f4224bc49707f906ce14587eb0eb903be07781b301e9190636587550eae1f843dd91170c811e3e0e3837a8917137c245878f0f49470636481730275428606a90a0a37f18b419c833b058e0d8a8dec21f04461902831c6c520c546ee27784fb0c2d436e86d905c9fab3f545c651b980e233a2361c0e90bda1b0a781c24f01323c0a8dbc3510e493abe1a68355050d34f6182836286970d2c69e895e86970d2c1a9892894ff05a40f08a7e9337266c75751b58ab210b25fecbfd03a546ce28284f70b251bc60fc827c815f00c40ff86f1015d46c67688ee3090a366a4bbc34f12ed06be20981aea06f40dc14d509d83f242728d7cfb91f0946b65af8b9f179146ae3148336a35340fc0d24f539f5a2d8a793cdbd1e4e12147a9489d83c2079444e45798aa215e2239c111090e176423951a78a4e459a8d2c043018911ae88a817d205211ac0d351a38c4e12628d0c3a50b6a1b028cbc1eb017e06a20c3c187232d3a8601d8ea0a33f04bc53c519d84ee2d228cdc5250b1512f68ca850d084612f28ccc1890cde0dea31dc6271f75128e251863aa31313dc2848610957314a41e643bf877e14948c4474995961d2455c51978306009287fd0ff0a19187e0c4861ea32b199c335850c9f3700347cd519385162e7a8c8c29d173d46262ac850ca30b172c360517989f2163a862c6db0c4e19227bac01702853a8604b80248e67035c3994b1783e62c5a74ec6030c1216ba64fc3a30c521b02642c6d321891f9e05087e687f301941fc418f801e063a63ec011003e031a10bcf75042d309e74e8ea1080a327a5ffcc7d17fe309a1fcc53d07f131f66428c7b080231f2715c62f093d17b62f885ed0d8125362418e2a91a3253403688d08bcf179c2f286c0a2df3e8c336856506f9458e1cb83aea2af04f409f9056a097035c82547ab8da61eaa8aac6250c461432884c3b103721d54385910889bb07941a08a7f09b918f61a7863ca027160480945838db6160c31186030c951e560f28794a26307940368795a26203ca31ec06d17ed12460a8861b0d9e0ec43aa870b0f2a1f8458f8491090e18f2884c1df22111c363869100a26f198c32f86af0e7a182460683e901991a3e36b868ea23b102c03c51178d42171287fc01f085943ae301873c98630e8c1b087d3165a2de25c7c1f5171e087461850c98c4e127a862c59f01a61bfa61dc3f5187642b629c86c0a09f44fc82750a58a4e3e5284ec1f705354266862833aa0f307941d7504f87022a92399c5a521b21ccc1445039a26203c280dc5e908f127fe80d89e7070227fa80dc38f0706295235ec6bd1e6540162ce8c509fb316741d54fb18bd60b627d5c4ef09f216327d0c1c9034d3e5e4ef838713e13d6e0e081c9017e2e847f8813f01b13cfe0228f96875b0e4c3648b8707593cee2b084269e63155c2c64b978d962e5a5e9c15d16be3ee45cf8bd291cb0d8c7ed48c18cc61a943578f3111ca3cec19e83470c96182c4604f3b8cc6461c4714f3186a2198c4718ead8d9e1eaa399c7830e6507460e88c3287571b4c84e83aa949b09e45264bb58da22ed2749cf65080a3cea747c7d717421322730c4450af538b61c389d09c4b122446347058a8e1702017c02f0e0937861229038852f157c14b4dc58b92413a669c52319a530d63168c34982f16948524beb8cc6305a5e4c63317d52e7e29e8bc888df15745cf43b9877211ba6bbc3bd1f5529668478a589adf16dc2d582a6952f0cfc1a88a96968b3f64773444988922d126a9c68d062534e669c82270442374a69cce31043239fa4b5c34f06a225aa64bc351192d34ce1358ddc9a633c8c6b284331e85342611082271ba9336672d8eed043a37e264bc34f12bd310654e8d5297672ecc13582651bc12ece699825f1a1d08be11787230ea92a765d98a9c986f15742134983a23a260a5face3d1d5a35ba5d9c26d04c609a46844a9d953a343412f8d30953b09ac8bc4973986e3ee249dc3e316bd21f67838e61043a380a3ecc03f1f3d1e160b587318e1a0ea200dc10900351bb6133825b22c6087469c46bd9eb612146e245378a6e38b46be4537890612246bb401b8b9a006a27ed0991e7d13661a88972874f324c64c416d83b6386a058c6d10dda1362010c385154d006e05881030d621aa41d386bd02da1a44305801b079a31a429b8bb3178e00843ec887f10fa151477340218d621aa4348860702da0a7463785b900c213f200dc3a70d621aa405886bd0d22182c08186b706c209f40fc855f053a115c89b80210036302412b46bd874e02c435e84570b6e1cc400d8c688e63) (ReplayFast.packedGroup 6 0x214c73a8553011e40741028fa51b161c6483984e31cd9214e009850909ee141427f90fe90a3178459f814490830e6440e481981e621041018818908307ec0fc837702fa0de432a877d241220bc431881d03b6470423690c0903307dc731920903f607e41bb817d098d1df60fd81f703f20de41bb86af180d11b62b4846c89a32174414443f8b1609f207ad00b04f903ce079825901ea13441508c7d10a217740fb80f509a20a8440081e51032221406a80f3108200640fc8011192601a403d840d1f5e2ecc37b888108621df421f90ba90a317740fb80f509a20a8440081e50ba603cc12c88411032221400c801f0a0a07e40088c9900d201ec2068faf0df610ac4408c7d0eae2e9c5fa8227075113462ee888f09a2042408189d301ea20642ee88850b3a03cc42081f703f2324c62844d181e6096415740f3908203d440c85dd110a1344422829d100203540f2829f111e1b4c84187590ea21d5c37e87830f7603ca420c5dd01ea2064429886f0706211414e8813853e1172405cd39168917760f486d509be1ebc3ad85dd0e491ece19e87888bbf07dc0fc88511cba098472545dd83f607dc2e2c33d069e0d4419f880b0582204a2a0c33d03f60c3c30587d281e703cc0fd81f703f21674420912b2116421c2e283b50a2215041118e4b1b922c5c2ee85df0f65397e06a87949cb3208c1c2886e9c87397c778821d1bf916fe2df87d11725365e72c821d1dcd33962a381e1069e2e2a624cc49102e0e144184c4987062e1e1ca881e90ff0354249485983ca440242ac3510a8a2e2a429c1fb03f20ddc1bc81c90d62427221fc69d087d21460fb884fa1623124623484d839e0a6a425c1e5200921261c3907890570d3c898481981d216dc84e47fd83ee1ff4690821d1aa11ff60fb81f904ba1bc6721821d1d3103d637880f50fe313dc28289f28de303d415286f103f203d4415810318811bc607a882b07060e5c426921910b103d607a88528cf3161c13e82a3201503d607a88190cf207e436a86f110b248642c3884d0ffa09f2378c6d501ea20640ed81fb03f20e643f8884d24120de442886552382430405285690de11fc607a881903b61fc43fec0a513f103d68bd884d0cf20a8c3fe81e510a61fc405281e50daa137c3d486fb03ee461c67280f48fe319e437885690b0e21641c38659218119e64298679230e07ec3f8480782560bbc6cb47f1867a486c1a488068cf3212442c867907320e1c40c917b109919e642a884910b217e4369887f103245ec426884f0cb219e43f8875b172607ec0fb833d100e46241a082c1109521fe42488590bf22e1c428921f10fd2e1e42a884910b217e43699209109a19645c3521f8fe21d6c5ba517b83f607e442e4849855a2154424885783ee04248be48498bf207ec0fc9055109a0e04424860b10ae201c0f0835322f5213e2b5884ea43b1b142b68678a4370c3c4244d9783f6365c70552098312482290cc1fb03f241523c8c1051f2646c2249c6cf0f29110684784e50c520d621ecc3d90efa1e4422086a10925485e14582a6a42b068c04b90a2a4271adc3548648a423189429f4fa183823e82907d18714c148361c989bea41700ec13e520983f607e4337837ea40f480415244b9897e12e433184c89df73bec1c9839113913bee53d8399132d2e2e3698b8a963f2c7c65c84051df52c7e201840119811c360f0870d163d481628f83c8a2a337dc774825f1d2142f636890aea11f1b6c3244fd58b3e3f542e14c4b8dae42f258ccc4b1631401e35886929d47101c7514f7d8c520ce26c6c6651b193d1e7be8d429e1f1abc3494a7394e63c3a7a0c1e12201374e1c190589b7f1454168852f200d2e1e5c38b749b5b0b0c1864d4b8b4a352a6afc3992381044e2f0811299ab115c22f80df089931663648794988b1b4c2e246778d9219da4d6c1db02e6064a43fc6570d9219ea1d6c657075907360e686c090f309ac70148778ba60aba160c6290669044e089836705821c9c80e485d82fa0dda407c6af1b191e3e004877908411c4e0f7851d0a9e1c4c0ff461385fe0bf46df450ba2a226b21ddcf4707763c6421a8d56877b3d042428dac877710c41dd434d8866359a009c01302120d32009c01306990eee21b8d5e869b0eec1de8bc70699123e161833506661abc3c7434d869a142c1e0cc4518b208a41118dd2869b21741a68ce9044e32021a6c3bd19aa423c1e0861310f23384247834d19620d5c407887f03c21b3c87b485da11e0ef41e0861310f20d3442e887b06ae203c43f81e1092221da43dc85d1bee08a4773485d844a08ac718434da11e217443d908f069a203a43dd18710f53d566658cdb086233aa794c1e1069e44026d9cdb31e5236fc2428f54a4071abc3484f8b83ce3e2c26f52018ba609f28ffcd8f1b2d168e2d181a4a3fb0c9c10a51fb83ce1d122d1c17d05b10e2e7ce838b0b4547e60e381bf034d47de7a78f2309063d827b9c0e91ee547d61a79186a3e70b0c8d551f185fe37b28f7c179027a069a8aec5f108f12f462b58744974f2e9c5e85151873245424d6d151135a45728f6c5250b1d47ae331847ea3d31b0425a91cca3cf1a2c34286c0a27b0e1c89e45558aaa155c3604c1d812630728f2c3e912e718cc4b94d959b7e35e41768d94a3c70be41788f0aa3c30c2c1b14e2d8dae194255ac60d0a55)) (q (ReplayFast.packedGroup 6 0xa8c05f827d22260a0c438838110be08148c3888e8507008c05f81f904fa03cc2cf85691c360d3c1a3820510110a062609196840b008c00281fb03ee0cf4187868d0a823dfc199413b83f607dc2e2820501e6032c13f81f902761c943ac86fd170a0294903413b840a03cc00280cb04fe07e409d886504060a942c3827d014a2e14119c1e50dee1bec7ef8757205a1a741d8413b819604ec1c18205000a1b6401188450b0e3f241198177111508ce0fd81f718260a04079827f054a079407980d3000a07e42c3827d014a1c040fd81f7182622240a88810840b08148c38800840b0d3c3fd413b83f607e40029055027621cc3ff80cb01e609fc152800503f607e482a82050df61d5c119872510dd08ce0fd81f7067a0cfc1608860827707ec0fc800520aa04ec406420583f20014079858704fa02945c2413b86a607ec0fc800520aa1ffc09d886103f607e4002905503ee304c43681df092221aa09dc637068a0c540fd81f9000a41543ff80f3003207dc008807700da080c1b08c8c819703cc13f82ac804707ec0fc800520aa008c72c80cb067e461a07ac7590dfa2e12065c1fb03f2001482a80231cb207ec0fb80cb103a461c19e83510582209a065c1f9000a008c0fd9055070a2184421846c818741fc7f482888047030c0fc80f320b2208c01188010546223c2cf86d30196029413e8569213d032e0fd81f9000a41544fc886e804741640618823110207ec0fc800520aa21bc01180f303ee03b4054900b1a4209f41418587111e0d9484240c3818607ec0fc800520aa3122061c0c3108a205c0ee81fb03f2001482a883102e2008c06580f5027505be0ee9010827703cc83f87511fbe412c41d845302dd03d683f82050eb1032e079827f0549030e01180f50186032c3fe40c381ea03cc119801f002204ec08180c2827707ec0fc800520aa207c68680ad10d103d60fd81f9000a41540798233170d008e09d81f9000a19e407a8023070a04ec00f81f9002220941428569175209f2142c0f30b3e02c4411413b887e07ec0fc800520aa03cc13f8845054a0a9c62486d502761d447ef836881eb10fc0fd81f9000a4154418886f03f607e40029055103e0a14079827f055a07e4002858701e911b60fd81f70e4a46dc19e82c110e50a160fd81f9000a415407982a310e2167c0ee9011176a461c3d18221050910fe0fd81f9000a415412c8c49004707e46ef81f70de10016002802304b207e48d98c41020631f2011c023072e0012011c00503f607e40118383072a134443a43658eae1eec3ac86fd01e607e42e1846d17090a0626784cd110d012e081827c800b0014079827f0096211c41888450d920e1c0f4907f0eaa1d643a8870b1fbe05bc152828120960d92140cfdf01e60a041b4cbbb06cb114c41d428183f607dc0798203105e211426582832282186419d8335029a0cf4102880506d205ac10d8dea80970014025828111220e1c437428183f20a0415192010daa07a407980a506ca0e1c52d87fe86cb03cc52d8802850303cc13f82ad16d613dc28281f9017e10fa025c0230d9204ec3a987b9009504ee1d7907f13a5012e364813b000a03cc0fc82810cfa15a413e80a520b221bc41180bf00962002140c659028b4164437413b800a06345b5813b02e23f74437413b828a04ec3ac8b74827700140c68b6b028a1c4414081fb03f22dd43a987b9027621bc2988715014a04ac13e85690cfe17e4188885b1b1e201c6f5428183f620c442286c916ea19640b887590ea21d4c38887430f721c541c6867b02560bbc2fc83111059081607981fb03ee080c140882f182620fc40284cf220505be079827f054d04ee5ba87530f721b240b881f9227a11b409d4145800a06345b58023a0b22242002c1fb03f248241bc83770efa19540b7800510ce223419f8023094e1e7c3ad87251121008e00281f9108e008c13e81fb03f20ddc0be801f00222ea2011c0050efa219c0fd81f906ee05f441480f30406211c0fb827b004605146904023800a211c3be886703f607e41bb817d105209ec079820303ee008c68d8145908e13dc282858b11060a8c054880280470d9480e8fa50e3200140fd81f906ee05f44148391108e1df4433827b01e6080c90484c710c500160fd81f906ee05f43be80f3103221041018b3f102e0cfc002802304f607ec0fc837702fa0e4c40d9209098e07ec0fb81f91ca239246ea8e5b10a615440478675040a3a1c1858d868047004c1c980f32412205c101850909ee141427f827b21fe48241b2850903f6008c0fb81f91cea37447238e4f0a3a1544428847f1ce1001600981fb03f20ddc0be88190efa210459f833f01e6482440b820302de0de432a83650a1213dc28284ff04fa43fc1c9881b03f607dc0fc81451a0e347468d8d23162e347c2a9808f0e523e94102873b0e3233ec1858d2d000a1e720a2c39301e620840fd81f703f217fc60380311926391c7278085204613842d08145015e12a481687350f3d324e01881f703f240740438c931c8a138c2199176980f07dc0fc8dc7203a37422ffcc931f4a1c6439586f303ee301c27185ff1cd5301e0fb81f91b8e37446038dce992700447cf4c0788662ece019915a967f0e6440c4b1783ee07e468d901d1a45218e0fb8dd51a4e17fc7424853a4120d940fd84f703ee07e46ec8e531c9a) (ReplayFast.packedGroup 6 0x14fa5b4c44f208d2d9e1d2869d1ff911d633e847496cb135c49a4b599b5636c25a6ccfd1a0a10c467f4b4b8ae244925a3c4891e452d0e318862d09a12cfe3838012967315840e24b318a561342596cf9109c92ca6322864703892c966408e31080e384a58fc55b09a12c5e00e815e910735444418d48910315542c6801b11012c1e2218fec88032f9c5b88cd10802335a569cc2715a63a8c6504ad38802100c6524a5b8db6200c0464885963e22147794a379ace387c6ab45938aaa1dac2c94a0f91da1abc6254a03813e20ca4fcc57b0775274e29d91fc910322042c6499d997a05846ce44b98972131210bc20103ea02d427f821691db182c44ec6d70d21224635786a50c95223e1cb8395136d22360d0819b0169222e27486e1098522266388362910f010c5d148859dfe101c65d4883880e3132167c2cf09a122062ff82be90eb113422e48738086031a17dc2fb1c1521c604b80c681ff2c7427285250bfd03de07f80f7016921b60e481cf025112ee0c384ba90d7028c0124869823e057a433c36f04f921961818f0a90c714e416a442f8ac210ba430c37504ad20b6043882c90bf09a442dc2671ad1215e6f28d1504ca38e2429c09f0859176e2ed8e2690a32d24465484980da077c1a790a910b11e16065829a879f0a2c3c2407580c2017405a405780ae01d402a83ce908f147c834464f8912193c6799204908b00740a348439b6a370a0d8c1db069206c237fc0d50b3a1bfa41fc83f141e28242b58a1090830c0c712483f979a2af42b88ad2907710ac2148561097520de205849e8fdb454c640404f809e1fb2418c04f2129201602788048d3b013c34e4809809e2022413c04f183915560278554902b013c8f447f5809e47323b5c04f23cd1da60278bfc8ecb013c7814737809e470a383c04f23411b9e0278f528dcb013c50146c1809e2ca2049c04f012517b602785ec8bcf013c2f3464d809e30ea10bc04f042d18e602790768bdf013c64f45db809e2cc2274c04f09d114e602785ee8a13013c6bb4505809e448226bc04f22511356027853889a7013c86b4461809e3fda14cc04f05310f3e02788148797013c37242ef809e40ca171c04f0fe90b460278508857f013c28241d3809e1b9a0e8c04f1f59071602786c0816b013c0e9408d8bfe1932027c04f07fe0f2c1e184d709aa209c5a58c11016a30ca027c8271062102c6088c33009e308404681c517c207420e2c2bf187102366178b65011a07145a642bf8796120c28a82d10ed21d9438387b70ed5013e41888271866102c60883cb00d20bbc26a84d308c22d9c5b48b5918722d945ea803709120b4417185db0ebe1da43b28e7b0e6e1c1c3db8639009e0afc3278f1b029e075c58383cf02d51dae1e58489006e0bbc61784d31f7a1dac8bf42e387962d9c5ac8c3905c62f52399c2030e650f2e602882709ae10341e5483189ae11640848826905f099c057482d9ff200c48b248279672209c5c84829851609f2413c22918650b8e28f82e28bef228c46b42ef85de0b6c6178b91104e02345b28bd50bee2d32413c2fd17f11ace00e825485df0b6c5fc82e705ca30bc5b2808d0d662d1a171c2ef05c520961b3885090473e1c4db45a580163dd2061c0d70b4a030a410c50109e6163a40fc5270b1d20760058b24903709dc5d1481988fe17a432f86928d8716dc26b83a50d85205e113822517e1125e596849690231b1c85c480d87320e1c47648098ba24612403c00d1f8d201601d90949007183430284d090032e7c5af47ff82360c240a347fd96920b62315c62b02ae126a362c6c50ad645123fdc56b1c351fc62cf8b8a8fdb018c5a1479f831219bc66e479d831219bc899847d06f51e16050856504a5006668082c309fe00623bec59d0ade314239dc3531d591cd607380248e53030405d84e08c5712645af862b05a91c5633186908e031b142b591068def41b41fc8bc88de31adc354864a8ddb04cc1a4815118020ea234ec5352159004e00991da8d33004c809467f80263a8225ec013097919f60099194830f004c0c3467b802646a233cc013207d19660098f5a8c33004c89b45838026160a2ffc01322a9177e00991568bbb004c85345c580263a722d7c01322d51686009899c8b2b004c2d740d9802603622a9c0132259150600990248a73004c879453180261fb2286c01320a1142600986988a0b004c80441ad802606b2066c013019913fe0098f8889c3004c2ca402580260092268c0130a19133e0a88bf6899b151432044cb9c96322c63944a983c21e12253cc1306c1125e0fa8b9504422de2248c627163911b668f821d1a8907360e581cc887f07941d843698d9221221b2c6c922790d162cf8c4485130794642428586ae47ca141c539092d08160f4889c82cb025c8d2414584f228da09dc62321d5032e009827f01e6415a027c4cd009d01ee0eb8164804705e47f840198d5e0cea002c0cb000a114c09d801903ee0044227807b22f900162ee80050046141400f842b17d62204442888b028a1dfc07940cb8276215c065414583f607e40029055028a04ee09d8103040a04ec14181090bbe20da141c0130a1213fc27b8505000a008c09d81eb040a1fc414184c121fe00447c98ba7021207dc0fc86ed18d21a8c4224283835606a477087e320de1a5a102c13b004607ec0fc800520aa))) (q (q (ReplayFast.packedGroup 6 0x24444838909121e1b540f4878081af0f641a781e100e6461c4ed8a231456035c0b549038baa042c2e6810308aa114c06182a1054606145958cc11206245448287e09207189c6798c8f12052416039890499e7222c8144cc187b2323e039834f12090f661ec891096572cac25747e1a30e24422c1c583141d080e150833d04060d840848c8f0fc124168c389048fc3461c3f04903922e0e1c4814c19983228ca647cb5f16f72e7c1e04905922224145194a2d86460c42500c13d027e00923f0c2a30542061451889db122228ac50086cf03c2186c1d887550ea21f847ef91bd2096114c5114a11a166239a500ca31122228ac36781e102a243da101c33d01860a8415181850db611543518453020617340858a1b141a276c4888a230406078403980d7120a05ac5198a2b0c4e0714274866314021dfc516498180b24842482c3990d920e1c4c38a7f120a2802486c9170732239a482c12b20c905ae0a8816a87b307a436a890d11fa0f64482470994220e644c043d99a9624220b5c16b07b21c224c6c39307222632101c3a303ea080c4fb40c38212030a10fcb7b044a087c6e64b7b98f2086464740c38186282a595c34f1209282e67989f593ea381c1128cc093eb089c1158c7893c327846f98dcd0442381a4f0cd27044e086473240c382121154061833d054606146a289e10a9234d466049e18f1228c2061c2a10546061436d845308aa042406183570c5219248be820113c22ae47a640c381863d345c1917c93b307d4595821b16f5030e4ec89f5141a030c50549e193b227844828a0b068e07848258fe9075135566fb8ee71aa308a4658491586a20d3c48a45838b06189462545a78b4e16a4378c8030de1353e100821105df07d41774d4da30e27aa6a2c78914190ad650d89db13ee288c15a8a2c8e270edc3894d35a30e01cc4884d33a0b2286a400c80118251bb60f086ec9a5b39f47ae821d1c5d25561a7835112a9349e72a821d1d9132fe7028cbf04523c32691cd1504c2379268fc26704b634da68ec1c7014613fa4cfc38f072e267a68dc383072a268a682c31119ff11f46d94c9f8c8a327a679ccaf1be608a4764499187060e544c84cdd9a7637cc12e8e8c90c70df40c0886306f132ce74b8d4f04ba3812653d0b7194e34d412d8d12994f09841338de28b47168c1884ca199663bb41148df8993f15544014c9d83a2050a649c2032095322e2f38610830b174c0c24bf5868e0d441434bab8c5e14fa5b5c62f16d52e7672b8df5043a3b525c3c221044e373a236c46d1a152d3e0a884a88187080c0614b19874202d258bc00500261a421e8cc8707a2329a54eca9d18e6098c63c4a9d84be09a464e485f89fe0d8242dcdd718fd1936689885f1a99104e27784fb0c210f4612d8cc2874f452c75443758ac60712128cf0910b638ca0c2c10309fa040c5a781850c520e8c36d82590542042407c85cd021617bc2b1825104a613a43348375002a02d41d38ca11fa20c94277861720c10e9e31483570ca106160818184856b104c3994265993e2eaa0c2c2b5074e04241ac8b1904ca06121d3c2b50212042c1508b4f0db60d6464942b588aa114c1e882b50542042458c83a70422083c5c184f9002a09942158c3b174e08a454e8bf484cb08ac1128bf51a2e09946f342b582120a8422a82b51706328215ac25908aa2d3c36d83d108a615ec150810902160ad4326830b0c163a3c0d587e3111e3232326c6db0c9218941088ca087a313f45a7845508a60a8408480f902161b6c12c864d19162e1c55c83a10c92431435783d106220dbc05a8869162e002c12984f11f290f465c383d1060a13c45ce4c8b99160fe4650464d8ca2139480f86bb0c4e2ae43268c8a99af3fb45d04c9f886a3bd2600c4c50e2a13225a7c10b0baa173408482a1020611542298c9f09fa335c12c8c01067a15ec1b182c3169e0d8c79f8ab906212d3e1dd8cdd1876322c1fc83f5169e188266ecc1307f22d7a600c3a304a21d942b18c0099af15ec2758c97102e32ee718822b190132966758f63045238ca64fcc9f06c232925c1c2111706083a652c1030fa606160c28ca504ca34ca652cd0b04be34ba275c4eb1dd1327e1b08c9e994345f464c826904da42c46234c9f854204242ea810b1927096415acc69092e321415a837517e12e1e128824f09e22e1a646d0591575321663484971909322e5ff840104d62c12642c2ef042131f640688fa80cf019c33c4c718db21a42626c5e70a720c422f9c5f3061d3126313815e988b2be486c8a4a9883461c56c4c3ba30e2aea61ccb43066d30ce02290a4985f159c2684c29813a0952613c09708992e1e0068f9483a70e840e281d3170d30763578c1c88073b5c65b84031db530862ff8648983b159c5a14bcb8cde2f2a608c53f09a1301e29282b90b1930162f3910a962f005458b4c01865207125fec04f07f92fe62f6893497ef013c1fd4bf180ea083a5f3c0f70126062a5f0c83b0fc512de25b8478976b2d0c0e2437f8d4a0dfa582cbb5160a101c6ae4b67874a07143198b6697ab18a41ab8c4a979b1b5c2f745fb83ce17ea5ddc2ef04292ed66aa8d5b080a313a5d1c3270389194e0f68361064a02d2315c6530c552e5642184891e5d2e460948024970f19a42684b85a1ba18bc2684b799b2a47fc6148e3496e3140412a4b6b87d2) (ReplayFast.packedGroup 6 0x1a4784835916c63b040748f73088a1c1c14d9167063e13cc5bc8e249e1b042422e4f098212174c156827900fe102c1ab8ec101d23dcc2228b23206d3bc60848dc7007a0c2c7ac80cb24260a6a760c1091817174c22e4ac18a82302a55fc501157d26be5608399135d26fe5548385137d26de1c98391136d29968c38ac490f331342d1464da27e413c532425184a221e43264dbd935215144d542eb9c6636f41758ec08ccf0d8401d86f504ee217c3334e838a4a150430885811db529a65348ef09d0300ec37a8784939345cc4e44e11954e0e1c57445378a6e3842692c87d1a4a08747b28f511ec6359c0178dba9a4b3a0c73b8e811b0a00bc6924f038dea0ab41578dc7100e001401d827709fe032c8df85410535090e15682af06c200147ac8d3d1aca090c5a14c118a820a6c1218b4318213bfe2c486990a8214fa6b2cdc7100e001401e8f59060a13fc333c0cb2131187e6e388070992130c227861f0af6359230fc7b50c3e199c16c4831807a067c0cc88309def189c00d86d70c320712399ca99148a1ccc578487984da21e2699c9fd14420e1c6994c0b98160afa77ac135026623c2779cef3132a0e645384e259c4a133a779c39124193bc645e89290c7a29aa75cc87d1de23a7e75c8f1d1e32044c74f4ef1999e477a67eccfd03fd3b7e16390489db71a1c3408bb49daf02b41394bb1838e2ec276ac5590fdd29de01d8807018d133e53b8a79099e24aa764ce5b04ad138e17e84e29d531aec3568648983b1adc60e4b278a022c9a6a2c03720cd047e08f8d449d47373c2c84b6b96d61fd433e81c49d4300ec0cb819d10613a762d4853e828f07440a34da38d761ab43284b598c5219225a6cb4d16b210d421b8da28b1b14942aa86810b19302e104921096330d1c58c4adb8aba109a549ca9315b625646058ad89d330d3c47f4b19869e24a2575c123023e2c641694abd95d62af274bc55d08590ae68e7868d05713a3636b864a9d0f0d3c4954e7d929e297c09789b29673424c27784fb05de1a0c30b455d8aba2ce273dd18714f111ee255847a9ceb07ac8324e718912299a6b4c3471ad11c1e8e2919a85331c1c5de82989cdb2f341ac4e658d0637e2731c5ef177523f609d854111f9397673d8e349cb7158c2af8b289cb317bc1ac4e57874618a42aa4b2389de2c8a72ac5910dae373c324408d8b12023267ec03919f9394e55a8c209ca31a7c8604a918dae02324c8cac7129e28f44c88a908d271b5c3494bb587462ed2727c67910d524fe1a7833f127d39361618f769c9746643f34e498dae3082335cf39085610a43358b289acb10ac21485010ff906466b281911b71391e2c08b431c8b006c3b54e25926a36ca599c36f16660b6270fc34f120d382e314841892ef0d444bb4cfd806200d467e4e0582fa2c9a6fcc6af0d4a19226f9c7e72332462a6f3ca1f120e1cec50d4ddf88fa0c324c0c00500ee26042684dd7800a0efc7b9845c9bab3bdc6678e0291fb1b5c47e49c9934a0e1c4e441c38386069264fc647193d2afe279858c957b2afc2a28abc9ba31abc358853e9b9f149434385550b1d2bbe277917895db2bbc1cc89bc937726ec1cc8aec9b9b140488b4dc7801e40ea6e1ce2f199e3c8a1a6cf45069a3c926dac6c91cbd2b5e56c8ad7099e2562534ca6902a224a26cac3bb1b1d34f6403803d00ee177469e8bc0976306fc0d24057802a015a32fc65f23d526460f08d948cf7001433d497f9b062ec2334c66912fd26361c7898c8cd30e3c4c8464f806e193a165c66905950a0e03182829b63001426842ef84020bba3c7c3b70f1d36ae08483c09b2b167c8e346cb8d9641d25e9d1e516bd16863198bd28aa707ec2d044198832154a2d7c0050b5d363e8c38a1a9b1706840cd8804859f06041674b85800a2e1249bc34f126d361e1a38d77869e24b26b4c34f124d357619b841909fd30e661c81f70665356e00a8fd089b30d3c26c44bfa05e12fa2eec4190bb9355e1a08a989a9710c476f42cf800a0b3c1be4d45824602d2693c34f101a349a165c2cb06f11f6e3ed90e91fe924de19f893692730d3c19f89389a6b001406c4d27869e2846508894a949f349c527839114ad349e52789a699e70b241bb4cdf9682367470182eb1d6933067838e03045232f2647cb03070e2aaa63ecd13086a388262dc6970e2a1312167c247059e0dea629c4e1093930be7ae8e2f172b08a46734aa5870a2a925c2c50d185d20b621a882c96572cac629843118b52cae21b843319bd2c9e04e825690873cbc5ca8f1f108528ae4c9839914c928461c28c7c93b73a3c821497d8c4e38b21c6c2b10719243e4888353146124362298f7e920b2e140e2416b82d627c2481ca071f2d240636c869491fb17fc610868103891e063f1809f813e10a237bc0751fa111562f4831088a702e405e8024856b12b426142a3829e43e2150c34f067e2402101c1db076102261c28088830b2e7c634416b873225f206bc66518e1030e2ea85cd021211542298203018606141518005054205ac37b8b2b01ae1e041a78073164e32d42a483d90c4e0ad433181c48f03244450884e90c4e24548c346f7983247d4486416b8baa173408485d308aa114c10181850546001415089031f922cac06b816b069e01cc65a8549056a0f668c38a30856b160c31384e90dee461c15a416b91fa)) (q (ReplayFast.packedGroup 6 0x2ce60e4829a84c309846ee4b35823e0b6257ec2af15fa0a92598cb49223e131257ec0f90535127e5ec849e95af040c27e4ac1844a33a2540c56f15b129a629288210c2928b622883fc93af092c1524981851e3c52491c347069e0cfc491488b9bc6098c701487d9f0a2f64864479d8eae1eec3ce480f8aca0a6a24ccfb91f0a126424d853b17b11fa61d282a48f030e6c3c089d68f3b15b42e047818d3e4872333d1ad041e2e7c108815b1c55188e091837c8c3f478c70182f51c69175e08f82d6899f0d1c74c44bd96923e8a220c5d304a110ae07d8a76882727141c28aaa877b44041d886cf161d0bae52b838715010a9e1c0839315510a9615280c3054d00665c78109100e01fc2068019055e0a9422785cd0ba617547f382eb08260d8c1838361067a0ef4215842909e215842ae87e919160c9c34a84c110fa461c86544138212006415785d300fe1034175836306c2201c7f385d5089e0a9419e83bd100e15ec2158d65145a1572175c10900fe0064157840d089e174c4038fe705d619ac19e83bd84a23652175c10900fe006415784410ba637e4476908f0c46103400285d51ca617342f790c5100e3f9c22782a51b8e24d417583110fd240f4778902710621f8c1288d3285d7371c03f833d00d20c1467f87370c3e2b5c3ce824b0f020df2121c5d31646375c156402f9d06181c3b84019805e042403f840b06c22d7c1b1840d067a01a412191e1060e0ef456b82eb089e17342e985d5053e0064209803b111601dc8768bc088270eec2bd827c803301a4084807f08162d7c56b840d100e00142098c8b212613c4267842b077600ec00c8ba885d712f476f860f05d512f608482ad00fe102c22e8f73088a371c3b88f09051608fc26743bd821201fc205802f06c22d7c6e38243167a47841b182db04b2103440391df1b4a12f43398edf0c1e0bac2dd844f0ba6332479381ff0e361f042b9854d0a9e10ac1de8f1885d7042403f840b000a0ab422e8f031d0603a4175827c897b042403f840d005e102c1b08b5f048647846e38b3d23be0d8c16d825907fe201c20985d7089e17342e985d5053e3c9c645909309e212f421583bb111639722ebc10900fe4784205836116be371c59e840d23be0d8c18382db04b20ffc4038005055a11743b88667087a3dcc2228cc91e123c9c67e828b0e323e9c25e86430bae121421b8d628baf3c4c0298e68897b333c78e4243805e04241b08363100e001419e84bd0bae00f47ac8d3d207a090c00c880f099d175e084807f081a00bc1b1840b06c212f4002833d181e31dc1888323058e133c2eb85cd0ba60f2c29f8b308baf0014156845d1dfe03a42958c10899f21f48c38c8e897b00bc084807f08160d845af8363081a371c6828f591a7a40f4316883108f724d48fb424386c60d84084807f081a0ab41218d6504f214aa175c28b182100be084807f005e189c2058b5f06b200144038c25007a127c0e3849905d6042403f802f0c4e102c5af835922b200144038c25007600f424f81bf038e12646e386470c1a18140d28c0d099211ec2e6829f228e2daa23dc6050c1a042403f840b1b8e0014156845d1e362c8c25e42eba18a37e4156910f22d20c42017c10900fe102c40380051c4a00bc09d82eb06b218a439e860908f60ab42e684e907963b24905898088f718a456042eb8c1637e4476402f88f638942eb802f0212371c5b1807f081a201c19e806915ae29a4175844f0cd602cc2678a7295270e4c58144cf9cf60bf46dc42eb80d20cf456b91c50212371c5b1807f0816201c156845d099e3dcc222842d16523efc1758b4115fa15ac59a4a69821201fc205840d100e2d3c445844f0cd60eea445c8070076362c062447b821201fc6e385d716c638940178b3d081a477c793864704b20ffc403888b1b7229a422785cd053e19ac2f3861709de424c23d8f5d23be2a4c6e14a69821201fc6e38b63238a191c1ac86290816201c00282ad08ba3dcc222842d16521b847df8bc10cfe3c140d5850a911738942eb802f0212371c59e807f16c610348ef864706b218a420588070992362c5a7844f0b9a0a7c445866b16722f0c1dd8a691ed6087478e8d85090a39da5a7c2ad08ba3dcc22284b1165111ee17e8f04805f0d6431481091b8e2d8c909844108f601a419e8109099e0ab46e38b6306b22de418f847d0212371c78482771a4a21f47198e291af238d40178d1288f70424156825900fe102c20683ff1b8e36cc67f8bc100ee00ec22e8f7308f62de45a745d79c4a096408485d7207a3a8441882db021201fc20683ff169f3db46e14afd92da2d3c57e45d7821201fc2068e25156a0d5c16d825908160ffc6e38807000a0cf403485d7060e2cf478d82ad228e113c2e692110cd62ca4401867d1cb6130c7398ad70166231c78e4e739e4e3ae472ed1df1eba2a4e10e8e69086239ca2ebc35705b63894084807f081a0cf41888d050bae0c4423e810900fe37e4909840d156a0d5c6e38807000a113c2ea908f0c3e394c62687370c4a1e7412384291709175e23e92130c6e01fc1ff8dc700d20ab47848277051608fc16c85d71526190c6928e5d1e3b39a4709821d1e493c6e302854116523c242b1828b2422200a784ce8104f9389608480050ba60ab47128ec18b02162447e4e258212174c156827900fe102c2068dc7067a) (ReplayFast.packedGroup 6 0xe8c0428eef003209e40b68629055a11d4228810b081e1cf459187d717f9129e6098cad1f7111d62d085f11f710fa68c38f0284270034422416d86c6021623a845f04f6006419e856904f23bbc1098475053a129c0b6818d021603e407682db000a096443c84c30fae115c09f83e906ae484c6fc8ea913221424221808487d30fa41e0416d898e2d244e48f4d02da28f2253ceef000a16242c0868b095a30841b044759dde006413c85df08ea2c8c20782ad074a00144e38bbd1f0a129c63b44758bbe3bbc00c800504f216242c086850d16103c23a89c68bbf25cc1098eef0032001413c827b08a221e45158b23060a11440f5829d067a103c5cf85df07463aa41b045df8332013c1fe8c130bbe10448c3873294570a742b4833d098238a24b9ceef09920cf4777821314560ab41d2868b0d0a16042c48019000a103c47e84750d3a1a6400283611dbe25cc6f14a2b84f215a422884c516923ae243cc27b03d6008c0028e8f17421a2c00d84ad039621e2256c3a30b12391a109ceef000a09e4109835710d62c8409e813f14560ab41d28bd3095a2c8c9098bbd0f0928ae1098357000a006414e8a2b164608441e045098f6a028c284844c97a70e947604b2184263bbc00284c9145716242c08e488bbf066409f85df095a028c27048f992f60e6447c421380320f0410983e91ddd21ae18888511b6512b60cf84ac894f13243eb819f094d0fa610081f506c20c9c19283e8895b0664253c5df01690fa622f845702162c8472287d687cf11741f3844b088621aa109c4ad07d23bbc00c800504f209ec2078b23042634140cf8199027e177c1b083a3009e02d43fc8d1c84272c8c6e6840f000a0fac10984a7008e0c446d9867b0cf2232c23b81eb1455129e18284a684273fec24c9183173e0a445de83111ef6084c82044ad87d23bbc00c85890b021a143458005081e11d45e98d05033e06641b083a3176a013c52c43e9803209e41f483111b663bc442843e99dde0fa426442139f0a0c9c24c821309590fa61828eef003216242c083e90d161a140028de386c2169452c8bb488eb3e141098bb487d300142c08eef0d1616244828019081e0fa434c847509892f4e5e983609457130c22e8a2b1ce5271e6f182ac8bbf19642ef82ac936724ac39d8a7886e702d41b985d69097271c452884b1381221627f833a8a43198c8ae44dd8d92137227ac885010b2c145ff84f515a6021429080ae82db2b1c4d9859f02d9338e7828dbd1eb92536671894d04523c524a6ce3b129a385278acf691e56120c7ab45f7901a01cc03685f69e273efc5a94f0b8b3a2bd2556c39307022ab2784c29b05593c0e175839307022aca3e8c7d122013bfe4a7806d11a52496492838712653be67c283c08be32d2446585f09de331dc1e04eef803230ba2f8c37906ee17c45f74ed38b3e386a764c5450b813b167958d6b08663d2259cc30516e50b2e00282cb06ee150459c4e29a30e38a275cd18708262c047ec8af0884b109422e4eb5829e2122750c2ad19fe1172714cad91602291457f8fd515e137b60368a7e9bc7349422e4ddb87fe117a656c8cb16923cb2442c885195a2ffa644cc891c7e088c6ed4cad85ca0bfc7628229195936de05480ee8fa31f442e041139c52378c71081131bd936a65c48c4c85d336a46db82e923e136de76182e51c6936a67858eb505da380a482c6af0d6e1aec48248538ab2214a575caeb05a933fe6928f851ee526165628985136521464289168978b33fc5bc44559196115423f40a181420dc412b482786a223e2010c02113711e4e10081f50342066c03a85758342066c413443f887e15d235ec225045638da359c6bd0f2636dc2418da889eb2f1427a8f17080a3cca2a7c56306e21acc39b441f8a9e107a6cac0150281306660c8397072a273a5ecc2a50b9a0a6a269c42316850fde2698d9507ed223e8b4866f119518062b8860089cf03343484099809e02d404c802487ef134c5ec43f587ea0fdc27c84e68e13223c3844e99888e02d274ac89118e128ce8c38a32953b466426143d1953a0f42515c15b145517ce2f987169d07154420f4c27886e3332048c091184d28ae073900e936f26dc5154375a29e0dd43e54e77a30e22ca21fcfe3078d03d607a843e9ce7009407184250145225645a83531129026e04d80b49a873b4c6a184371ddd39a688f8b491e7537fe6ff8ef89cbb1b345f44e53872e394a0e9c53f03a5394e1c188ce9a973bbc6a58ed29c571abc29f4e25800a074c357911e9c3b00542584ddd853e2e7a6ebc0c101761772062c09301890b061608922883f147420f81fe913f0d3c1a8889e9b0b36140624d95848e134238bc30f0e2e0c4a6c5c13d05a1361604b82490acd127e5af849e942300141d081d30d5e2e1429c8378901b20345084b63802e2d8a6b2c56b0801358e3468590895b12b40e2461f85de1bda083c61f020d355610382a4849b093414d47cf9436284c0f187cf0d9534f66fb8ccf1da134ce5e084fc9a4b16dc6084cfd88623d0a65dc0c301912b066aa888b9976089c56043a791160e9c134825f1d29222e4458e328f173d8c3c58cea991732042028e1c982303a414d4bd9a19a13425e0c28b05492da65b4840e96d701b446c4635838a1a7431a4a2d945a103a5b1c015031601d25a7c6930b212d064ae856d12c1))))) (q (q (q (q (ReplayFast.packedGroup 6 0x90c2e98005055a0d8c0178360848705b407f85d304850f9e6c0821b18cd090e3228647000a0ab458f83a522b22f120b6c0ff0ba61cd207fc5d304860f9c07f82790ee205b44e342438ba611d41f380ff0c161814204824288eb09ec07f847504b20f9c25f860b0a4a459c16d83ff17a512fe305919b0c0a14942ab91671646001426484bf176218ec22e447581fe0f9c305919b04f20c2483785570a4a459c591860505b609ec12c83ff000a3a847ed85cb205e11d22e5cfdb097d15fe35e8cef044e320a1f3c4e50ba60f9a15cc29b10da1e1207fc7b501fe0ae42e885870b962e3c60242b981fe1ed415c8bf51dc903fe00287070afe03fa383c7b50a4a001438385810d0e17fc58f47078e0e1ed2599c5c508b9125e24b85e6963f001438382ad0b021a0459f47b58ba61ed23ebc5810b122a423dac4e519c511d66988474897f130c26487d70f6a12fc6ef4b1783563acc09e8e4e811b1604345808c8bb7176c40e482584b6209233fd11b05e907de800867e82db07dc0b64af3813a2cca140c17f0501281e1ab8e0a905b09ac41645b3871e281a1f7c5b307dd02862b280a0849b1b248b140e181c209324edc0bf1ce907e60fc8b1e9103030c44049838da23f0a4b1c0bf13b512fe33e84be820304045f3421783ee085a412c2e510490ed61da8dbe91cb1b5c58b4583800a160a2a7c9810a9d233e4b18af10e762bca34cc6991a4632ca311c67903510b4e16a862305a5214e68d898284c3337413382608d67063c06490ef05b1153e2a781c486bb23941ae45378d6614dc1148c649083232c23c847f18260a4426b47b185aa0b4c091902a8137214c04d91b487cf0f9c15746999a3e32ca338c8ff0e7627aa1f3c73507cd019e7598f7f00ce06a2241c4fb0c5a3462212c48322fd0f9e46783e71082338c09f800504f243bc18782ad0d321c5c8b484fb16de3a845a891b50b6e34121f3cdcd1082338c467813d027e09e413d83e7055a19c421291668ce33dfc75980050146009433890c70e2d19c618782c31d4110962788f7f1b9a1ec418786dd164604fc7708d0d0e2e19c48828339040e109420c467196a219c42db8c11065a0712686c2c3223e2d2473486b1236a34166828c1087cf09ec13c8dcd19c61ec442088cf179e04f409f819910620f9a168c20103ea0b42682c01504290bee8c38b0e85f329c41c38a5285eb0c0417c82f505f635ca17ac2f505e635f2671c73519c609e44e38f591581338e083828717ea26cc6cd8ac11dd610342448ed0920b1a9c4824185830a103a34cc2c5058e1a62615cbf5230d233e39a88cf10830c4c12c8c2b17ea0ffc6cd8df71dd621042068ed098571cd45604b43a30e2662467c081119e2d0a34cc5890d32150410482790f09233e39a830f0586233c2648ce296872f3c81e906b04f2271a17cc2f705e20be46d043e7800a0f9c20742cf85aa0b3c16943019dd63b1c1808d9a919f1cd42c48581000a2d0c13c8fc50d320ab42a08209109a0ce2432c8650c2630ac6bc48ab8b460d62451c8a3119e0e144554979a122021247bc979073223da67bcffd208e0a6a55bc00f008a2ada39ac45f010a1cd48d3840908ba3dcc15640a382f6028a47ec3a30646155239ac735055921966ce88651c051cd61d2858104f20014042852711fa2f3c39a487590ea117a2dccf851ee616e2676cdb91ec2121c7a74973800a10244b9845c995b3a4c6764875881221d2564cdd109a12b1e563854515911b9e37381a49937034c249467f800a1f9433f47778eee142a63bc13f09c2177a1d9d0fd0765297e8788b7914bd044e0898e0298bf00b401b8c5c97fb333c6864bd39a62370a5e2cb23193e1dc25d5c0bb018200920b6c6810d0e181c0b64b21840207d46c5477780823dbc3bb811906ed2946528838513252a960e481c1034928f6225840e846b2d2411a842c86e70c841918373039a02d24d0c9a11479208e4118399154928f617f8a2b99ee086c74549a185fe2646114821d1935252e1c083931295261610e8c5e8b732e7c10785b900ba11324b9c0e30899168e01185a28e6b0d8c1b08c77138d038e071873490f30e044d046a98d52401a422c11f0e6d1fbe8c38a7d1da628e22cbc6a71e1d11d66ea8113199e3a7a042c597010a11d432380190e0e00142c0868d0d02004c1778c948b2f11d4042860b0c8a191c8cd8509971e155223ac47506c5140e346877089eb0bbc1e04475810a1dc429280050b0211d400d8edb06c10fbe1f78baa88eb001413c86810c0e1a1c4e3816d85de1a620a4c7ef1d3102c62cf83aa810b02140588358827737bc6e4822318e902c6284813b00323d340b683a3010a3bbc13c827b04b20ab423a80ed01f2042c058818d06c618a46fc873d223e1f5c5918dcd17ee175c27a40b18746001413c8569099213142c485810d0a1a2c5a48b43038a293c2818597016104ee0b680851dde0ab40a481eb04f60cf407c920f108a39d40d28d591d1e2de416b81c7063e04ec8df48458746177c19082e8829309e4042816d1dde006419e84750746001422b84c9241e16242c086850d1626145a181c5178a16cc0a487339fa20f022f8c3a305220c942efc19f033202d20b6c16d0a130a740428eef04f20e8c19e845d138e03a42db831f064e0c943b584c90fae217405a819f16f239ec1f490f082db) (ReplayFast.packedGroup 6 0x1ad65638ba68d5308141d844e784ee3c220e5c6a72405070e0e581c2892f03047c940038b9a000a23cc0c30342066c37b880518d10b3e03f8c6880070014001852b09de13c400982c197ea0412001c6d900060b0424b861485831b6406180050d2e139c06b8c7109f21abc35a82c10342066c4028ac085830a7c061827d04ae005400e86c1100e31a4107833704262ec2001ce950db20a7c7e480c30c061aa43418bcd1a9e31a4001827d1476368c0e282c10c4a0b3a160c1c50c4e11e441882c117e646c46204003814a068c0d0819b0006201235fc1ab04fa084c12b46a98db243b432846719b821dc46d345799b2610c46c8455f820606aa289c03b01fa18e2283c28b18d1019e002806689ef045c07b424f84aa093c27c855f074a0afa279c6b70d7e1aa46e79148893f2ecc874857881330264608434d994e064206fccd91a12144a04cc1091582042433885d30a4e149427984f109de164400d810301f2042c3f482a501be114420780990e7a0d841a68a2d208e33dc0278c0918510d361b0801b0ed6057424e80b517de280c6148ca71a621f3a04cc0df0ba616443f4867109ee026477b81418c660d8204cc5d30b22042c07c87e901be11440848527081e0a0c05a82a50ce2006c0a0852509ee13c42778a2d19ee002c00b8c2906de165c04c84c481bf174c2c88671069a45641ab87e90216006c29284f109de115c6d58bbd1f0a037c2cb434d8ba616443f481030ce2006c19e81090282149c1b08dab242e0c9c706876b069a2cdc6608bc713f50d36277849f0a0e2d2c61d82fb0699285e1b1887796b20d62338c6710ba627fc1b183590c5239520a0c5d30b2205e40a081ab02f2050443b85d30a4a13dc2788a1702fa30a40848ee10b2e1aa439e8ac1054a0d8c1b08afd027e081c58b4a1782f2050489a887693ff042456046718a4a3aa46184179820621da0a0c877020621dc07c85d30b2221dc0bc8ba113fe084c29284f3171e1a140f580b502821dac39e898116622d84338414189e62e3c0e88213056e1a1434586b71892285c50c8140942f0cbc5d741418d6e149410f81410ce30ba4653867093ff174c43b8179174204f427b813f01b214945c781090b22006c5d0813d0d0a1a2c0f58e45142e27fc5d68ac093ff087c1878329178a0d8457e8d951891087e197884482f3174c2c884c110ee07ac293852509ee13cc0e481cb033205ec0be81790212011c012847f1b66087c7228d5306220c8c2d1421f93fe175c7a68a5f16f2417c10f8e7a991718f422f4aeb827e011a1b9c37315d51b1e3638f8e832306ac0c888e698cb102c22f4c498bde31224c3c0c300fd239e4c388e690231b1c632881099071ea40dc907a930f47d44c34c67a24631960dc90ae98c70d3c1d84c2d82a230b23fdc59d0ff5077e0ef806f0d9e0d4c8848794976f386c3ac86fd0f062edc0784a358d9a1b1c51a4c4f8ab247b2133c735174e099410d826704d234aa3e7c0c3143e28743e789068477154411d42c185822fd25fdc03317f6434260ec1e903c2256a60dc95b069229aa22cc07f1581115e22b80c308b103ae02a80ea982318f42e9845e825307240944c058ba621dc017897897cf0c9c1084b4b96963d325e9c5d301092f1603a89d2974b3e145f881c721911ab619386ac97470bec43c4b919de20d825b8c73504522e9a3f7c0c30fde07a40f0892c9697214c4c4898b0a863b1250bc1eb035204f409f8a1683230644782436d8d420db25a0c527010921e67b188791acd2c8e1908b23016919c633882869657030c5a580c316812c9e315886889a7134c60e4a9d8f3221b250cd1151539285e69a85de942b36a42d14463942e27f450f8a191436118c50a480384fe03cc90880e110051d9660d91d90ec92b1e13282f117e5185e2728e2d0c2d21e643c8e3094a31a741fd4879905a3d12430ca51072221e20c4cb5b205e0624593473596561cd2288c51d0a210236346808c8d570d1c35541cd8cca227204ec09d039a158c43043c5878a3332242cd891cf2121473544ed89da2b1a2bfc57f19412cfe1498ba2964702741b78b710bad2c7e2948b5c931b241425046ad852e071230dc6ad21f505ae4c6861b02d52b4e4ea8ace89670864735409f8966027a3e6c7cd15a5277e4f58395133109961328ba4938f35ac7b384371e55163635786a50b19144e4e38cd88a23144471e85191c7d144628b85130a223902202ccad080a277c718440599160bb465584051d752b268c38a7c93d32b9c3658ad493cb3a947828ebd1ebe38bc7a785511049277e1768ebe85f7461c17d499f8a86190217dc9d5133e0bea4eac5490a8a2b32136c26d1a2d1a462b88ed682931ad434840df81be0524226466d800a0dec3368ac8938f38dc10c8e84933f151c5674129839e04a407140998742062404c8bca91470e8c56d8429084e0c9c070484d89f208243108255109921b63488e2b09cd2036218885a8f6b40d44154771886236ba39accd1198e10d4627462b96be18aa30dc395133d17ee30d85fa8e0f0e5c86046bd93ca278c4ea89e90efe277a33cc38f18a1191e50d8a131162397450f463d805e21da302cbcb06461b8218ec14f0639174610684188b9719e45c844bf838a14fc33e44758f1229aa121c1510c7905b66318d9f045235ca07fc80d00da228a017c0ff02da)) (q (ReplayFast.packedGroup 6 0x18ac23e43838b6617844f8838314b9178633983971205161e07482ac8aeb086411384848a7341644704531a376418227acb871739138e4e98afc89ab2bf400d8362893f006c62643738a720dca0c3c18708fd12762ac881e843f02d41be821f0389120e1a7835112910386268854101c10b1e163848288531abc35382ef17cd008621483850042250a216c29d005d008621481d700421b5482687af0eb6318a214c9b9085226fc24f89bd085a125c351849f093a26f224fc8f10e7626e2117c07303c21b4c2a3822f18c5127621489bf085a182c42980050fad125e305846f8dae316a216c42d13460e044ca442d870a0e44529442987323e32213d01f19a6398a20cc81d0aea03221dac489108d0c062928f311a222ca460341ad881242d2083c6291d19021e74b801d0fe9000e0df808d038609647748ed10a36000c61f8d41010e3b92001c08d020e06fc18081ad1dce070c7688ee9171e030405d800308623b9476e84c10d12066c0d081a3203628ec8e5846f085210b422185e722de175c6cd8ee30f223a442a68ed91d6217840f983b4800702fc0e181bf1da20234774810704b219cc13b80031bee3a4401c85511bb61fda0d6c105000a25f40d6897d03863b44774851b020a096461f8d41010e43b47bf869b093906b606080bb14ea18540d685e918a50fde8408858860302340e58e8d0d2e06fc08381c31dd23b447758f1107ee30fc0d183011b360a1c24489b287ef3bac0e18ed104b2021c6a081a3060239c46cd40878ce606340438edd1476127c7484087810e001c87490d087db084c73741bf837e041c491432b8886103a122c661215506fe0838bf5020e023400286d70c52192c3048603037e19943308683019a0cac104824504262d846ae80c10d7d0cae3148dd71efe3df2122c1c32086000c15641bf8dae18a432586030c1202341d18107000a071428685410b2a06fc14b90ef048a46ac5e1801718dd0a0605f8574848b0cac13e80c1017635720dfc6290746375c7be81c7037e073c3738c68842f33f47af4107820e0c3410b8107048a02340e184c11196283c16d8259031a0a0464b896b1e4e0fb421b8d391116089c37a8d6687db070c1138f24850346c46cd8ec71da23b8c6d284e302223ed2122c2451bed092600287291761091610b84c1020e023450781c312d6232c8ef4217820e06ac05d80c1011a1a5c30786070c3643b45078005042e0f2c2688ee50fa617446eb4217820e06ac05d80c1011a43b450782170fa6375c20c80590afd085e083830d2086117422f81ab011a1a5c3038fa12292070c1228d4b0886085c6e3840e848b041c821845f07fe0b6c0e182591a79085e06080050176009413b84e7055a43bc10382d8820f0234002813d020e186c10b80bb164206740cb84d518d1085e04681070d2e0c248768f7f066e283c3e98ee4820f04f409f808d034606640cf828109f2041c061829f07da09f463482490a62085a083c1c3011a283c0d1810705020b6c13e856504890a060d1808d141e070c14080c307da31a46ee8bc7081e255461f8c3a85030a0408483ed971e20c2140c1c3011a283c0d1810705b60a0422e840f0886091216fd18712b50a060d184c1011a283c16d81c308a2109c122c3ff04b20eec64b8d3c820f115c22f8109020e255464b8bc708860eea083c2fb1dcd0236046820d20a502362c3820d08be161c0e180850b02001413c90ef011a006c08391cf0d1612b41878b8f0a721c5a083c20d000a07ac05f829d048a023409f84570b0e070c042801b0cb216048cb86231dc211340328c68811b083405f829d0b0e070c04285810b12001404691971dc2041c2ff8e2c820f2fd47a38abd1dd902362c381c3010a16042b48005239e023408342458b0e070c04285810ad2001482191cf011a354c083cbf5020d08362c381c3010a16042b48005005e083482191cf011a0a7417a831307ed08360178109005e02fc0f58587038602142c08589053a083434686870d023dfc814853318723212106c58703860214106868b0afd083600285890b02161c0e18085005e0a0405f81eb048a04f409f86590036114413c8b51061e43bc0518025041a2ed45c78844841b001406685f307da083406d4245805e114400285890b02161c0e1808515220a742b4827921de091434283f7000a0b7c33f8b6117122ed2122c587038602142bf41c3848a2f3c0e14107820e1fba0e1c245212200bc05f81eb0b0216242c38569000a410c0e191cf0d160a742288c2110ca0fdc2568a1487ef2fd43f74245848a0fdc294849687ef091437b81ab04fa14a47c9800d000a2a9455c8a3b0ee200fc0058409038606ac344827d102628ec0028a0307ee1b0412b84f90e650fde0d586830d1200140be84f507ed280e286854108ba276c7a548138bd6179c88a828f1e951dc62948409089a3dcc2ca8f4b0bd6445237bd06f048b1e6434b86f704fa28ec3b890731e7e011427784f1150e10244098149048a280c12b86c1853a1b02501c01504821cca122c1cb0e7a0014122885f09fe25ce3e98104902701147c180f91b1a445408d897282931a5c2ef8f7b02911dc654381cb0ee21cf41b18ac085830d8c160477186262a1c0e5873d17211bde5f6849709e23e8c85a86970342066c05f8409150e1b045c784ef0dee0f02360cf731025) (ReplayFast.packedGroup 6 0x93241bc6291dfa374c4a2483183d207844b3481594ca44043ab87bb0eb21dcc35d907115021c1235dc0c314521b4c48586bb0eb21dcc8388a268ed7355c4b345b7838a198c3b5407580ea1cca0abc6270b6e3eec1f18f7302ae1c648d147c78de20c3229fd0ed0a7e0c0a375c25d0f8d13d6375836b02e2270a259cb9d09ea12ca236c46d102a20c421b8e3d04423762418cd170442341a236ce43086e11b240ac219044e34a421b8e88902733ec67c821d1a0507f65c781fc86072e3c18144ab971e12aa08ccb8f023120265c78b34843f2e3c10f4147971e051a402cb8f1939127e5c7849e85032e3c1404479971e11e220ccb8f0831144e5c78512884f2e3c2134087971e021a3fbcb8f14a11fd65c78b2286e72e3c1b947ef971e2e92356cb8f0d591fae5c78b3e8a9f2e3c2a7409b971e026a3f4cb8f18ed177e5c785de8fbf2e3c446461f971e187a31acb8f0c691f6e5c78bf88baf2e3c2eb47d7971e2d8a3d0cb8f1d2d047e5c7811e8b1b2e3c2c64791971e396a3c6cb8f16c91e1e5c78e548abb2e3c2ae4771971e39123b5cb8f15b519ae5c7866a8ed32e3c7314765971e3a8a3aecb8f193d1cee5c78c4c8e6f2e3c5fb4101971e0402329cb8f0ca51cce5c78bba8e632e3c5944075971e01d22c9cb8f0b25176e5c785da8e532e3c44040f7971e03da027cb8f009d1a765c7869c8e4b2e3c4044719971e205238bcb8f0fe91c4e5c7876a8def2e3c3b446f1971e1cda372cb8f0dc9024e5c780928bdb2e3c2f64639971e18e226bcb8f09ad11865c7846087972e3c1e542bf971e0afa0e8cb8f03a107165c781c4816b2e3c05a424391a62b144a7824315851b9e2068ac08dbf2e3c0cb8a01033a013a327c209054917660f08a6e8ba307942ce80d5176e21622d8c5b10de116fe29d85d08b17030c017404d971e01322a1c80720410a365c781c9051a1d921b6cb970a860db22aac5850b1505b627b808102d914b6303860f09a113de0c684f712b23bd449444f7825e04c4533400f801e0b346ae43f588860fd2180cb8f010a0c0218bc2fd006a0c5a278c51b08621f7c3e3444584be2cea0b6c10902d90bce222845685bb0bc416e82f31ae112f6499839911d503165c78043018912368c7827c890f12f413e42038da6080a239c8d100e201cc44c42639c96409a11dc4431f99023e1318367011e08ea238cb471ec1106e6628cb90c9e32a220bc55913e50c6e1ff807e83fb0c945f8416197e61cd40b08b4c834b05fc0d2416393fe269c20b81fd0032251c0eb833d01862ac488087530e5e058c13a8aa682c7251c52b8357151a053c0eb833d01862ac488087550e821c2c43789d9083604ac0b180730452086c551815306362abc3508ef70b7e15b4559441b955604c40b641fd85b6251c4d3812f082e07f40408d72882f096486543dd86ae3df21eac6d918b50c0e26880cd0aaa1a52024cf45086a01246b3411184ee0322029d0011fdd01267a2843100923c92026c119187901267ae8043171e012427b8dba809338c4088916d1eca010c0f78f45076e00d43d087191f4e01247a88f93216a2a1c1ea84f107fe10246748f37009a0c0c36f808f082e3a9c029875d1cfd0c0e674810d021e24d423f821b1d7e2d7c73f875d0ff901267188f4508e6121c20d8048822309a478340498bb20444181803503de0edc3d087130e3214b43c386df08e2012424683dd1e6e10241fd46c18982232a35fd1dd1f720b52300c689099114662e6845e89ef068c0a18119823213dc3f24473860614642ec848708e61e343c387210faa18043d040e19656030c893401f803e038235dc1e118c51a8e35d8bc48d230e74348469b80ba1faa0dfc33d037d06060c08cf28cff048c57945858b0a2d0232cc0c30cb119b60f389828c47361406443bd8e4a0ef21d1c3a3108110fe28d843e87430e8443142f9800a188a11acfb304690a9e15382f887130e2484d465b9906448a32cc2790c570264526461b821231a22f9c02122f9179e58c8c9717aa24da0d8c1e107221cc40d845e18d9e1b5456744b38966385a280d01f19a6159a255d175095614048e5847f16aa135a13dc44308ad05e613d81788acb10d43ed45638076447203cc03b00f1156e01d887087df0fbc22b41f592962492030c20103ea400402e8061111912fe0ac833286f7068c34b42458b620912125d03d00af00f4084807f00ee0dec3f4805704950dee1bd807f005e09f40ce8197074b2e3c402437b807a09dc2f081091efe3d641bd87ff06650dee7c0827722e21784084807f1eb2201c205855b074a0ab412b85cd0baa0e840be837b0bce407c4b9866c874b09dc8b885e102123d642ad829f047e04244038257051e0e942f08f7f1eb214cc199807f08163acc0028f0d089a1f9c25f8a63106e18ec4b98904897f2d4c35786a5203e25cc25f455b84ee3dfc13c8565048e1f8c2998333126e3b92125c03d021201dc02d88071eb201fc2f08f7f1d6645c403485f3054a186c2ad824b0a660ccc2b1461b9d6617cc157844f1efe09540be87ff066646648a685d317c224dc2758d8e8be72f6415745639d6626048138255089a1f8c2b182af126e13ac48088b1142636d451045e18bc204245bb88308bc3030c03f880710620e941d087e9005e000c13e825709e214046d1861082eb196c15d81748b67))) (q (q (ReplayFast.packedGroup 6 0x102429f419f8212103c08580f908a2013c8e980b481d70b5c08580f9023d01d61778fd080ab015430780df0581015606f85eb033e1b6402a807516ba185407590ef058628ec00187d309d6379c5f98a87158103ae06f85eb033e1b6402a807503f6143434181c516ba07c436080eb00062a9406f82a5053628ec0fc8f9104a20eec6f341f984a22b0448a918d007e46c2075c32d0a76085400b86f080eb438c29981aa80ab067c36c80551202438c03a915f20b60c1c6e38ac080eb01540cf86d921c614cc8fc85eb03f643b418180df0c2a0c1c19c80030c9d01562f581fb033e143436c80df0d0606845ae8615038a01d419782c5065a1f7c0498c6900aa00ec01240758342066c36c807518d200ec259881b0d66087c14f80bb089e03aa0cfc0df0bd6067c30a40f5918603d451c419f860e000c15740a38d0e1a04292808d038a1c940cf408d811a174c15781790d1a07ac0d59029011a19640fc914d1efe174c29280df189e163c05182b7039e126a15bd06f189e1a346538d3108c50a3657e853d054907e62e985e5000a14943468beb16de0efc2ac862f14c6116c0d541cf87e20fac22b40a39d66028c0d58005140229d206fc60901be1a0400281cf0afa17fc39241cf81be0014340868d0c06182430586d7039e1cc40e285ef12fa18942ff81f9077e15341698beb20360a3487a8bcf03550a367828f231c5e3d747a78ebd1d4a145441241cf81be18240cfc08d18850666002850c81e709fc079854081bf037c8778665033209dc04a8fe713021cc456041998dae3f2406f91151196182c30186bf0cca001430481991f023e6415b9073179a00f42e28a5908ad066606f860302fa199400286091742066439885c50a1a11720ccc0df21de001430480031c5a275c2ff40df857e2b040cf82bf0dae182c1f681991762000c7e48dc71c322f0c06f8a87236213ac8c6419f857e27fa0ccc199109a0fb436b8fc9000a18243058213049e13f40cf860b04261b5c83787a10fc6234a0cfc3ed0c1200140cc884d0c16084c12784fd057e1b5c7e486030d0641cc3d081c50b8a15042ad86b50d79066642685330dae3f2400286090c161abc35b86270bfe43b43148199033e0adc37b81cf051a472c2b3484d857e000a1f6c2bf0006040c20a82ae857f191436b80050c06182430583ed109a10544828541057e0dd4485c35904122bf2482c3ed054921361f682a50c8a001430186090c161b5c2a081c5057e1a0c0d58533042621341ac43ed8c8a001430186090c161b5c1f6890b0a82071415f83590d060824482490b87da182c485821304fa1e4412b490b87da070c32280050c06182430581ab154a2ec434187310b8a143422e81eb02120d6422b85a114b2417c2eb833a87db105405f800507da2ccc39843ed8c16182420a80050d0603341f686b104ee02ec06080bf000a405c1ac80250412406408d8fa109cd24160d58f7f0a660cea1f6c6830c160a941f682ad082a06ac10990e687db182c0f580bf07da439a469cde70c16156a2b1c79111c9156e4f1890714360d248c3453d8fd60d82238c4711b7114864488768882b030c30480050c0614342ad8645057e158c469860b0e6210542908814882b030c002850d0db6174c15f856309d20dd40a584150a4314f41e044159992198c732853f181a105429089e491a7182436d85d3000a180c14f82770a1a156c322873109d2399430583590b421484469814b1992241429f841513c924162ad801912070a7c5bd48d38c120014301850d0ab6182c32284e9053e0d642d08019089e205482383c08ab7407c2ad45638dea158c908461d8082031a2adc5d30db6182406180050c0614340e285ef0c4a17fc2ad88d30ace09dc04a8bbf221a1872469c0c3019207dc14f821118d1156e36d80050a1a071431285ef0ba6234c5c280030186156c56048d38c4a030c13b8095103a3f9c30ec61d18d12346326885d136d03f607e8562919f17540e2488184ee04e2437c0990b1d20262e9862a8b9f173c34585908b931724621470381860d8c1b083110dba23f228dc0330a361c0a198c31106260d5c404432986620ca463445758d6e1abc353840f23ae2d9c1b08ac0850306840cd84610501085e10b8f2281bf248c8d58bf480af2204437833d054a223402b87d308da375c318833d08f2037a02bc33d10ca371c58e84e5092218a402b8939167a15d48ef488d867a325c49b86291639220643282ac90df103403f88658212222a431c97f13da29b42b88a8490a70d3c4ab48479bea10dc6fe47c78b9a1f1a420caad14aa0e1c53d463983ca40e2259c03b033618e2236c46d096520567b8840e8d971b2c3b9c91d069e461c52246cb853a093235dc967233e2712126c6bb049a205441886cb0ee62c0c1cb856d08a2401457847738d961aec1268815106211443b94837a3ea25b23b9d059072e3c2c061839712da0d3c4208e1a8d971b2c35d824d102a21142b7883708a21dca41bc33d068e24e41a78967106e24aa3b9c8310da6440470d87590b3a1dcc26f8af0908b2b648fa89588d971aec12688151062030c4b583bd0eae1eec22888cf0b3a1b2c8978adc908315bc56f481581861e7223bc02508ee12ea126c0c3049a1e764b491f51601093641886bb102a0cf41a3893912d60d3c4958967129e151c41b896d0f3a) (ReplayFast.packedGroup 6 0xad415f80bd05920cd425f83330c6218b43748bb11402007c15240bd833602f405c84ff01ed0b260df82c8859b1a0c34481c4859334cc48a42bf837e1f4c002833d056a0b1415f825112290afe0cd80bd0172114c27f85da856b00140f591ef0d2e43b477e82b506720cdc29981ab1aaa114a15ac00502b22432140c00b002a35542ee4087896a021a121c8f123ea26e211dc56d0e0d084611f82ae83a71b3c53f413584f22022088c131026a249a073cc6b20623382048c1310266264a03bc02f04f901861778bbc80bb133c6a6405b925223fc2b7892e804b1b6c02e807710ee01dc012805b22da0064207405b882a01748dd913900ee191420a81110b9a0a7c02e80250db6030c00284570122018402d8fe1178e0c0c0608bab06b245f444282cd0c99016e04887310c8a0014005801701ce11343d08fbf00b5018689c827721263f441088bc700c20c7c4688cbe80ef044458e805d0c52189414f82110c4e009406181d3089e01dc20683c080ef103c01d80771b8e37c4491900105023b920e9cb1d0c4a044414f86290422030c167411183a6030c40e802504763f8422b8091018e010c5e382431fc22b0419e85d303660442121c81d1fc20f0211dc6db00ba009411d8ac1038221da11dc0c314ed074e01280c32426146421581c1881e06b6294881480bb06b4061805d103a009436d80050b4e0a940e08427000a169c63488031fcd0706061881d0db6148453b8c6880bb06b402e8043165901760d681c118d200942e98ab5102a01720e0c5d3156a070414f82770b9a06b458e8625203e124401d85d30db6030c0028a5b0a02188c7f9847916a6371c3ed41c1835a030c227805d059d06b60e0804d035a2c8400c804d034632520e0c1ad053e00641ab80250db6030c00285cd038218343228f71081e2f1c1e0820f0016005400b8061184a1f6c12191df172a3d720e0c1ad053e00640e084ef165e0f020e0c1ad0622173436d873b04ee174c14f801906ae009406180051ee2070480087e5041e0b643fe9211153a074c50884c70c4e1fe42388bc7048507067b88357035a09dc18888510b9a0a7c19e80250db6030c00281c121de38940be82c9169248445d5916f0b720184421823b106e2c0a11dd1870d9223843da896683833dc40d6831104ee17342e9829f00320d5c01286db000a1bc400b820f153a103c5e3886b15962a7c1c3917c835b06b4061818f103a006401286db081e010c44385cd054a1e143b48f911bf106b636d85d30186207400c802508ae146404882a5018e3dcc0748043178e2ad400281ad0c9230844e9880e835b0cf4183826302230e9c257405d8baa0a7c02e864b112218a46a7405da16a105414f80250baa173406184570122044402e830d1642428a02ec0c30b9a1754012829f082a115c0888309035a18a402e41ad84ee17542e98211041e16e427c8017090e1f1a02ec0c30b9a1754012829f082a115c08883090c1a02440028dad058a06b422681c9038201742898bab141617dc264802110460f144e441ad838a0afc25885bf007615fa088c531238a1a6c1088fd1089a18a468c801700c240047d187191e2503f6061840b01fa240c06440fd81fa102c48140fd8baa03f4061881d0812113c205823b012e3fb416984f905060ff424a883b083215d43ef40fd8baa1734061818f081204442058025035a0ad41b08fb90c660b441ba80c30c7a0d840ae83c105221f7c07e42d18bda1b8423f42b596d20f02129c80d230106b65cf840b078104462058ac081fb0e9c10b8de680f31bc4188405b910a0d62012c02501fa030c481818e804b044403c844f00b60c8c8eb908f082a46ec1fe85d3035a00145d58b1d0db60b4c01285cd038a0d647dc82b51c32171c1c18a73074e156a088c00500b601e45d58323004a06b436d844905a207141698649082a46ec1fd80c317ae10542e983c109320ad470c85c7070629cc2ad847307a101e606180c90222377403c83c08223030c064805b0646009422791d7211e2c7420a91bb07fa37742538358804b030c0888005012a009436d80c1065e113c8eb908f163a10548e291bb0f96094c1fe85ad05160d640e2837118250cbe0028095004a030436d844905a207141ba8649163a199433791bb0e2e0d647dc83fa8647016c36d832305a22c741ab8f8517ae0f02191c05b0816113c8eb8b1d06ae3be202dc05b00ca0f02181c9b722f90b5e2e681c485a7157411d42d18d5e189c3fb42c19af2122471a42bf838a19f43d042b798fa38ca015c02b1e69093e08d82d121a9087e30486030a822f320fdc6cd00da0d5463341f18dae037c73340eb825e0e446ce40db860e0d8c18380db0bd6182432281f101d6030c042804a81b70c1c2f586090c8a07c41ac831f053a037c04086d701d600640fd879104ee1344023821f178619942a9869d01b5087e00e82cd04ad07c636b81fb03e20c7c15280f301ba17bc14d86651e7a093a0f8c2d50f6200742a740eb860e2c7c36b80eb06b10646128819081d72ae41838529003217ac0fd80eb037a07242eb837306de150415281f103f33dc413e41f18d1a30ba075cb1f063e0c8419183070a5217ac0fd80f703e207142a082a503f209e41be80ea83f307ec2f585290b2a037c183914904fa158c29a85b30af612e20f8c5290bd607ec35886830d02)) (q (ReplayFast.packedGroup 6 0x4462181c91323ea28ba0a3ca2b1911045e1a8854510aa0ec435084a2818f2dd45ed87bc80f701ec0dc90bc81730f2c33284e90b52239204ad21709f900fe01f8bf4809f040c0ce8197049a013c04a80b906c5025604a861c81732c841e0404f861206740cb824d004a013c22e80950082103c83780c72426161c16982d8809f02540028197033a010436f804f0a1e10740a390df022e112c8ee83fd235e18841ac4095812a06740498197049a02e407e881509de2ef41e040b9817202ec1574095817602e404a819d032e09340d18c0506050c26012845e86070e9c4578ce684d7315c6138cf084bf2f4c13e425d90ae097412f826b1a6d0bbe1c8838f11cd06c635181b0812f025c74d4089872a02220fec1c703f908be1a7822e8553003415442818da60a02175c0a300a902f606180bc805700e4015400f803a003a122c58104890b7e002886c85b3139c15742d1821228b214ccc37114506c614c861e815b0d240d84091812222d405688a8859f39446284255851e095433081c482fb0b3c4b0895b02fa430c121417d859e25841688397120e05f41c38943047e246c60e895b059225748c390110cda219444c417d82fa256c432918682fb0b3c4b0895b05b20e4c1c389291286461c0be8377058624da16cc8991702256a169c0c1164206740a3415f82be090a168d05912b505b60b6824282bf02040af40d7a22a030c02a80d6859f179c16f42c992b60b244af8c971d590b2636d82df067a24dc31486508557011440242a9803a02543c240fb81f6150a04dc09b0fce09f212ecd6d04ba3aaa042c58b010909b619280b484c308fc13e425b96a6169425d402d805a0aac63d80271a1d08e60848dc683ef17a425b41b3a30e2b420bcc5ad0b5216ac6ad8f3882bf13dc6ce4135801a0054109867a824300dc09a84ea806f098401b410d943a030c45841058ba611b2054cd9d1b320bdc1708dea812f09a41364091815202ac473407d8186004201fcf7d124500f60408d9b012239f201bcd3b1a5e096c68540338bde0a82018c87b19622d1402c807d00663ba401b8ed110f632c40188b451bee00e402c8109055209fc1458e9122a200f401d8fe110e20ffc2788edc807b00cc43d8cb100622d14084803705520a2c748827f1dd23b9c7688df70a4600e46a0803f04721cac7d287670f7e0f1c2a3844480672d1443d8cb1020a00dc76880311bee148c01c8109082e00cc0bc82a91dba3a446a0827f08661bac3958767078e0ffc22c40378ba6030c43d8cb1168a01642ea8427007a00ec01b845880a328242a48a1e806f030c2278036807b2d1443d8cb100b200c42ea84271dd2030c2dd8ed11bee00e488e8fd71fa6113c01b81b310e2454467a8edd086210fa01bc87b006213ac01f8646806321ec65880310dea2d12018c87b196204240188279007e3b1c43d8cb1007a0c6c01b403f90f632c40828050807b37dc6cb887b208a32c201bcdf704b221ec658803f007a34f417e8d9a80633b9c43d8cb102123a446fb8517012e00c42e980368063350443d8cb1020a3ba4018805187a630fa018c5511bee00c412c887b19622cec3df8d971f4a016411c807d04fe3b445cf8050812f16ec01b40519fa610fa01bc00510f632c408283d318ca117c22e8ee71da23f4c01b85151dd2014461f843100763b747728447012e07dc90a819b03421f7c0c68d9b1d8e118427084ff02be21a4090810d1d6246c41738d4480a321ec658845f006e3ba47738c651db214bc08283d31da2145422e843d1fa609646fb8d3d16da1d7c3b087631f4e1b8c3e087ad07be014416485bd230e1e5446c42c991b62b942a585fb0aed0afe07e840e806f00bc7738df70212354201ac03918bd00a601b803500510ad60408d9c85031b3c3648b14849b03ec1d2420d80923d9a092c1251845060e1928afc823f0c4c188811f06420b6208cc1190285051612f8e8280c305140c18061103e155c2c88dc5030b39b41b1414583063014030862b0812371404c801115fa12745e78f93049a002c0a289d30ec9060e3ec8ac080c300bc0848c2f002301842648011030618f421681090b121a2c34281851f26002c03a8c68837f1a7420740118306018431e8085179e161432c84c9098a3e4c345868d1692004450b84ad093e2ada0c1c0610c7a196404c8d630b9e20842c784c50ab22d240df8a17041a0c4447e82d922d2060c25c420d837e18f404c85c90b9e164c03086590b4a138a0dfc9ff0c79018631e8109158218f42288061010a08345e78555037e140c38141bf841a15542ab8dcd053a266c0428bcf03d602fc832833d0ad21cc40df8357154a175c5bc8ac9230e0bac0588a38837f02fc0f588aa80c307ac32c80991ac6173c2c88aef1042163c2e486850a120a3457e81790d36285c31480610d72168a0a2c31119da049c46585f508fa171c5af82d882231f5c10a4107925e15ac49940338cb2201c0a2402d806600b401c8c468123024408888ee81ef28941a98908803f0cf400f80df017a160c0838922817b06fc43282ae803f0cf400f8205037e325c48a889f09b202ac26d87a90df621ec077408da1da02342cb401f97ea1f4c0df833d003e028c05e80f70ee20cb418740f7800a07ac8f785970502114c0d5813f05f102f606181bf003e006c32c8afc803f00143e9833d037e) (ReplayFast.packedGroup 6 0x42342fc80310fc2463406d813109164664865407d820e41bc08482e911ce367403e8131067a4632174c10300ba00441284107a11a0174228817d20b2030c48889710efa2592070c0e10212132461740e1820641bc747810320de06aa02ecab913fe0bb46fc9213021203840c2835901460cf41e0831f00ba464408382e9241d041e08480c3080a1e2c083807319d2151c564405d8206030c90b82e9194e0172070c9ff02120bb405180c305b60d5c08182fb07822e0c145827f053a3294070817085f737e4051889c85db27fc08482b195720d8c79f8b90851b040c139c0c304a209cc06180ed04fa0a7417d8df310f10a265b8828380922f92070c83f00e60382135c07f138e08ac135427384e60c0a13dc0c306061c343f041ff8a3a07fa13ac0c306060e544e84273895e44044cf83d881c303840be426f9c4638e421a8d14845f0ffc767827b080501fe65081091a86302c6a18f470ab201fc017844f10dd08461a38e8683e300ac0ff41d1809e3dba083c10702f906f64238d0a83273c040988133133105de0818bf282e3320467590e118a9056e491803082273d7c089851d13c9055e38f81fe82a309443e7414f805235d208eccc7083e3342088d0ed0795040623d91f7023a11c2056c257091901e603c835a80c31e7447080ad0202018453c8967003e00c41ab8eb5153101860308aab02222bfc0bb865d015a04040e883ff01be06343ce86d311c207941c090830ea21d0c1b582b112ce007c157806d0386000c00c841b1bd9044608081f1015904060308b03191e23843ce8aab06d21d4c3dc8110815b1e740308aab11c2271484287590e2205c4209913b10890186470879d0326018405689c5029e2c0c33288ed005e289c0808844829f2714470879d12622112056c06112ce23843ce814f160605441cb8a271e5221142b586d30eaa1d443ab87411fbe1eec05686c52256170c42e877315e21a8415882c31a4a2a64100831c82a3259c030814f160623840f2879d21061d4c3ab87b90f76054442287010d8a15ac57f877316ae19bc68085910ed63b2a0a8c8e1029e2c0c051801900da330c2b58844829f007c332821111d902b6118823f202a1dca030c2ad12ce018405681510f3a212447040ad92ce064c57d893b015901863ce86d311c2259c53c83490d521d4c397819300c22bec0a78231047e289c1c780ad02ae1b5c4229003015609ca0a7c19300c22bec4b380ad0c76055c1f181c702b62c9c1bf40ad8f3a1b4c4708af101aa20aa030c9671532053c3ce86d311c229e41a486a90eae1eec3a987b90e5e1d543a0831900c2271403680ac80c30ac453c9115160601841178aff16ae06f45e5422f8e0221120dec231144e1e042b682ed04dd064e562879d0da623840f282890dfe1dcc57881bd040208bc4b34111a0c62112063c6570d9207840b98399018e357c85f81110325084601880a38ba6028c64540dd809e0202051c011018625e406e80a3018619641088afd054a242c29d87711f550376061865904222bf45de80a301861964008821115fa0a9406e810b016a164422b8ed50e260c9c67f40a38186004414183610032028c13a828d067a42346608989219627ec1b6898a851b19640618e0d0b210a0e061821105062d3c06182110506196457e827506ae028c06182a504fe1b2c57786a50d5e001410a87290b4a149c188888f10850a0e2c6873084eb030c32c821115fa0d64193878706c505ae334866502d5028e0f580c30cb200441088afd054a037413f80190b22208457780a3177a02d40bd817f236a040c22b85b9064e1c4c0d58c330d9641044a64211802235bc22b41d188be072636b85d30392037c32441c981be072a0dec2111a49048e0e481bd03a2048c18841bb869e05f20c3c5470fe105b677f807300e2226a0b1c45f0a32233a022c045028500be008802e825b030405d8a06822304b4502856482032df43ab87bb0ea61cbc3ac86fd072a15bc13a8db70452170200ac00b002a081c2ee40b7802218f204cd03d1581021605a84d7030d01f64ce8ec680c32a4c53c4011802201f4084857e80230214008865900c20c3c0808099016e2f540dd830f00c2040404280110cb2026405b8bd5022211447cd8833179e383c19e869901860c0c3e783d90a8a3b12088c08500221964030830f0202026405b8bd50036030c345828c816f0cf41b1908d0d260204598866902da367405b91870752058c3ac8711183e27145a1813311e90266042830f000a030c577809901990046061830f15de0404042865906b20d8400d80110cca198c085811115f9004604280c300c2004434941bb818606ea080c10900c20c3c04282a504fe1b2c06188210cb204045e7828303e24104008894c8507013c15281eb01860d8c1b0801b027e2bf410385f105f104060428061061e196406181010377222426a4101821201841878085054a09fc36580dd0186208432c90ef03d61b5c19881f106b20e8c72b881f0a6d021618780c30b21018606180850cb20c0406d868106f21a340518109018611440308aef0eca313c20782830376389c08083fd092a2a2a0ddc3010d1a19640dd830b069906ee06183010d021a34279873114d104060dd810086031494061800506020c3c7d58abf0eba1842187c0c3010b018404243018186018418043098236)))) (q (q (q (ReplayFast.packedGroup 6 0xb40e5833d0e7a017616d80c301da2e8a022c9ff0146040c008829d04fa1a5c000800b021211bc26283611c9a2e4418285a51f36095c27c8fd118260b42016c103002227fc0518001005a125c00089ff211a028c19e82db02122e441828272805b00444ff80a30d2e0004228846f0af6027c1b0827d0022006c06180f9021609b457e40278016040c1dd401180220a7401391870002009c0168351069e23e482c402d804e0004022834f005a248486188e8805b01141a7802d067a000484680270022002c2cf817d17a21d145cd9059127e15a42a38d270c520b1c60a800f1f9e0a14429879f0902071c081845109922f82022d187004d00b60139187004e00040619059069e23da013c011053a00b401389751e521d5c3dd87511fbe1d643c18011000242341a780450ad2002c0848a4b030e0d14568845115f23114574904b0822040c1118734805b009c000908d002200b4022834f11ea0e6416740459c361f442ce859f0a8e0a745218451147d00b60138001211a00442b5817d069e00b42288abb030e0a74520402d804e00042b5817d1e521d447ef834f005a4234008810904862b541cc859d17160a745208c9320962a54111805c805b00040138011005a136484680c322021d5c3dd80451716386c2a3856b15a611444f44045a11a1364880859f008a0a74524404589b21332016c4d9139e2c4c2668202804f000484680c30002272c5888971069e2f7c3a987b90ea21d0c3ac87110eaa1c2c008825901da031c5858027159a01140398c2d1612176454d879f06ae3f6c1c68ab0804f030c008825901da25c400089cb16222f7c3ac87530f721c440638b0b0ea23f7c2288af715ca009c5588b5716924034523402797be1d4c3dc87590e220e641f08365086a0a7401340118002030c008802d06062c444e58971073a075c36483af0eb21d4c388872f00fa114457b900315ca06bc3488c1f161608c45a48ab080fb030c016830300222c4400089cb073a25c40eb86c9075e1d54385834f02122b3403980450bb22a6c02ec357195d01160618971159a01cc1a780011396075c0848b0f13aa18fc0e98cb50bf204ac5c8402d802200040228c19211a030c80186d3075e31443ab869f0f761c1401640458022000406184512006423460c804518320174033d003059d017657c877d15d101164888a23069e3f62008c01100460112008c001002201748fa88fa80bb000484680450daa137c3d7875b16f9011602291f5122d011600090c311cd00b6506823b15a1004606183030022008e1cb9058802309d482c400193fe0004011810902060a9413f86cb03d635645d0817f08aa00442af80a300163a3c6d991df1e4e039c06f8229012e379a011cdab00020a9413f86cb027e001409e80d90256028c43281eb00162f0456b80230bbe053413d4023861604fc02781a905f247dc0bf820704162d6c43e836080230044084804f01460004182800b0512098c56b82a504fe219416d8dab1eda05c42f8906b0089004608180a3000207ac16d800b02120a24832902710ca002c0848ba119ae2b5c58382a508a212bc5ff827f08021f34582400183d6002c08480bf00022ec45d0817f0022008c051809b0511008e000807c802300440be80bf00022e840bf810903d6008c0058963108a007c61d845500e6039a008c0bf00022e840bf81ab03d639bc4ed81090016008c14e80c3002211444b1807d108a097c22a90cf0a6e23b434483610d5a0f02000c109017e0a7400580ed00ba27fc12c818d05b6028c182825f199200b40418e09015e000403386f302ae381a057cd4911062ff2033c0010de61c7c0ff8e0100ce31e2041cdf304c9019e1d9800080bb27fc182830b0016042405e82791992001405f8aeb01f207ac14e8259031a0b6c07680e110020d846fc87ef175a019c8c587e90106041c144884f015e0172083cb25105e28da070c30b0016042413c80f903d60a7407085df03fa0f02070c0bf03d6465c8148189231647dc3f1884480cf0be40e78066817b002c05f825f13fd02761fa87e280fb000c4b1405d97f64602022c7e100e612ba013c0c3230e25c45238af7162207846b090d88017002c02e84510022042407680450c6e32945608dab02060d841b1831f05b63304013807d1ace3afc43c8b990af63a9a03ec251018603b42a282290606315413e882d0af6336a013c2510a22030c0768e311902344c2a280270606159413e857b1c41011602e80110212329402e80110206094403e805d001600442288865008a363c0618dab242e0a9413f83031bf2484c085810300620424076856b14661b5c0c2868f03620b6c04f817110f208a463e404582120f0403e886501f2042c14e805d001600c40fe80b50852192439e81030022042413e804506b20c7c660809d1ef20fa204ec1091982142c6179199098901161ab8b2f024619fc27c83111c0a011203ec10b01f2040c02e800b0022114443280310212030c1b083631b560c941938b91016a09441ec829d04fa0a5c04e86dd03860aaa005c0e100fa070c14e81091f22002c61786830c0201d41e0407d80fa042c07c810320de03845d880b500ba11447f680bd01be004406180ed04a200c41ec830301b6337c2a2887880fb042402e801120de040c070807d0786030c0c88251098a0c0c369888b11ce) (ReplayFast.packedGroup 6 0x40c0138109008a130c81482a7197d011619e802d0bf2006c14e80010186461c0228047159225c41d68b0a808f461c2b58047123e24b41c980b0808f3d040f087531c361ee434f8676808b006c14e802701862c345888a4b12ea167c7a08ce50eb22b443c18451171a2be2008c02d0036040c01380110002002c0848045038e011c2858867009646442078bc7136d012e634836306b2191419d4047821245f400581091e9a006c14e8103002200048c8840f0096282c1ac831f01063232022c01b053a042c07c80270002002c08480b5008a46440fe840f178e26dc5054045821603e405a80110036012c08180270002002c0848c6922fa0d64190850b23321f9c1448ef2805b36ac08580f900360a7402381fd00024644084800b178e103c0168b3900220d8c90980450206009c061804b00ba26dc0418c3a80bb14148c58cd4808f00040188045867a13945fa402d801600b42388103004e3a3a016c10b0206009c00080c30f3a1b2c108859f106201140168b8a808b21048328efa805b006c0008211008a276c01640458002084401680c30f3a1b2c2cf80010422009c005810907562e4c3ac8783008a1144207884507ae15ac60b8af4808b011400d829d021603e401380010016042406184ed09ca0d642d0878d0dca13ec0bf8737178e1d22022c0450216040c2af81a5004e130a022c00b1b66000410880271df600b60008081008e3672013c001008a0d8c00d829d008a009c32286d7003600440058109000a00b42ae801300ba1a54332918b0095017634182cd037e0bca016c02701be0004040804501b60cf402e8067005a367426291990041019e8c3806680bb009c06f80010dae004400586950cca040c3f1802102bd011e3c48066808b00040228bf50036000c0008046808b00040228e2c808f461c03940458c52056a013c011004e007c2378085004f461c000802700e60004013801106c607345278067056900b6008800b02062d32013c01b0022000406181eb017e0a740018799026a061433086650159006e000802d008a009c00d83631bce011c5358ae7071e3b342fe8844808f01148c3401b808a461c022802702fa030c5728f410ea21d0c0008a6b14360e3c00d86d7005a004402e876d020603e455380470d1e198c571838904620972023c4c1108a2b8c09986ed05662b8454a815d008d0176022802702fa030c5728f410eb21c440008a6b14360e3c00d86d7005a0044121812f135a1c545714045805a006c0088001003e021402e816b1139009e00d80110002002c8c3807d0206025404d8193012e01f400091870136064c04a82a50022006c016810b01f2040c36b876d008a0d643148027016a05ec12a84fc804f00048c3802700fa026c0c981031761026e0058011004e040c3214095801600040089187004e01f408189eb122204cc321407da30e00040618831144e29e43ce80950d95009e0138011005a006c000808101f205241bd81eb0016030c3cd8d430fc611ac03e40278002006c008802d04261e6400d8011000200c401384b1030901f6813818306b100b603e9187005902562b7859f0cf100b600d802d01be0004040809480fb006c01680df0002020403e809580ce02546ce407d803600b406f807d05de416203ec09b003600b406f80010022002c084807d069e23aa03ec0df000a0cf404086d720b20e54334816b00fa1a5459889dd0bde087c73081b502c1026e00d802d01be00040be824301360d2460d8f2113c5026e00d802d01be00048c3809502bd025e1b18d43006e28ec0bb402d810a00b204ac2ef13bd02160008bf4805b00b4018407d91fe3c8447540738102366c033c1930d75011e0a48d9c8037219400d80c3008e30748c38ae9230e019c5724047808e006c1c78d8e808f01cc00d8001008d01ce0008d4c808f11d41cb8a7080370044000800b0212030c023801b10c601cc6a6810302ee351c01b822f0af6114490740738002006c039834f126501ce0398001072e0172039c001099d006e023801100360d1c039857107363b2a039c3470036030c0398c03162101ce00d838f068e011c008856f1d95017682c8d868037000426780c30606006c02380110016042465b81031f8208a40de40478186011c181833d0022002c084810300e601f422b828300ba110c6b28a3280fb0ffc02ec07302060044005805d050501ce023810301860c0c008800b0212151c5b8805d808e040c008800b1eda00041ac80c3054a0cf40058109095e1144207857b013e067c29a890a808f00041ac802d008e040c008800b021218a402e832509fa098c133405d8022030c04a833a808f042c07c801100020d643fa8ad6805b00041b1401b8ad628ca008c0a313fd0006084800101462b02000c02d13fe000402580110c16036c19e800b0212040c14e8df300ba103c8c983c0800300b44ff801101b60cf4305800105b6423400d84510519006e08189ff002200b4305836113fe01cc084800b008e115c01680050022036c303860b003603e408582a500fa05443c6840f13f246bc15c407d982605747dc8207010901ce016810906162b02022c00b020605dc8138036805b27fc0398045020600b400889ff0146072c000810901861144237836100fa1f3c27e9217181217ca03ec00b02120a22022c04513fe01ce05181030022)) (q (ReplayFast.packedGroup 6 0x5b2095c0051401031600080c48253000429c412380020b6208fc00513190476000820481ff000407f4113800221d2088c0011095038e00280e2821b000473b410b8002227a084c00510bd041e00086528207000445740fd8002059207cc0050c3103de00285fe81eb000480040f1800a3092077c0050b29033600280cc81db001427f40e9800207b2070c001117d036e00088ba81b3000446440d78002230a069c0011159032600088b2818f000446640c3800222da05fc00111ad02f600088a48173000446c40b180022372057c0011189028600088bc81330004450409780021172047c001116101e600088e280eb1c248ce882280e30004157405384fa02846f94013800a198430480130c322c6c1f740478ba6000c0028ac100d2014c3078071054a01d422786af0cc61a0c066917108163cec74e87e3008e082454b40759016174c2d786d9038a2b0401680c305c60cb404c830c80e3261c5604053958200b42e983d480771b6422785b6805301b404b40038ba61b640148003007645b4600403b80e200ec00180c300a501c615f8003018640040018029098a01c403c80c30db2174c13b802508ae3f8414f80050cc61c540b180750c1e31a4269836080e31b6401280c31fc2023c03c829f00e2198c85a816300ea31a41af86330fee2f1a038c02517ea01e40618025053e02940388287230e1b3c07a407180f2030c012808f053e000c0529187015e263c45389cd00e2326a057d18703b60e441d487590e223f2c0ca817311c5023e00180c320023f8403c829f007a0094107836118d101e665d80038052066c0d0824d0db200a42e98fc90336068c0d0818d0ce6030c00285bb00f2096405d80c103860a7c13b80031992009442f87df015e1a0c175861f0b9a472c05e82cd016245f464c84cb025215dc22b87bf0f861f141ff8fa50ece1c843a680b91ed602fc42d808f027502fe17e821d16da35fa05ec0290342066c36c8079053e02bc341861f01860bac06080bb0346000c002802510be1f7c2e981c3199209dc12c8fc9031a19cc2dd91cb22fa326426585510ae61f14390874d0172094c17e82e50af102e60f8839f06ce04ea058c141203502be0148079018202ec0d18003000a009442f87df0ba6070c14f86d90f3202c422b844b111202ba058c5d300521e6436c80c3089e03f43c980ae80f30a942d68ac10052030c0c781a30342174c06b86d9004a02c4439916d0552024c19280788163009415285ad158200a42e981a30342035c15f845701d21f7c1b183611dbe0ca4166811e815f14ac16f4029805202bc0168ac0815f030c80086ef0ba602bc07e8697035a0afc057c5d301864004064829f00521a5c89c8fe118d2377410780a9978e00f204dc02506c100a62e986970136030c01487e51202198c36c8819060e032413b825902223e8c16d85d30225026e0128362805300941b180190ba61a5c061811105b6452404d81c319920a7c12c804f1f4247e4175818d004a0cf448086631f4643b4052867306c2081419d82011bba113422b83ff005202cc3388a73062e461c054903501e218e411986cf149102a606188c111be1dfc45c402981860b24014918711b100a62e985bb00da03bc37c870b0e4605a41168029199e047204dc5d30d2e240433281110f96030c1758025000a0a941b18361203214b204bc65b03c500f600080a9007a0cf404b889311aa25444da806d01361bec3ab83a907620e442f0835714c102b62e980b910c1025e0548abb0152000446a895100da081401e833d015a0d8c53081c915a2316404b9142815b02a400088d512a201b4102803d067a0d5c56781370926025e3ac80d30dfa28fc07780ab015900f6054803d0c6e1b3c4aa800111aa08144a886a900da025c41540ad853e283204dc9b51b6e2aea01ec0a90002235405481e5007a2b3c4a881c9069e01b45688c590d92026a01ec0a9159e02b4054803d12a226d4530834f18962b140b381b2807b0b6c1a3803c815b18a44aa8030815302a44aa9186815318a48c3833d1639027e415809b8762025e0dc90a8812b45841a78952810b000422f4083800211ca03ec28b055900b6016803080bb2b9c02e88d8805b00b402bc5cd0baa01165fa8923203e17ba016c02d00fa015c0418a310d9e030c0348987121e113c0224083805a01f402b80c3010622540184083930e113c016807d00ae01a4018801f01ee28d45f4406783ce27bc7d7402d8062007c03e806700ae030c034802d091e2234061820500d2136436a84df0f5e3ffc3ad8e53075d01f602b8025163a18a422082a10061019e02b8bc10ba61bd402c84fd00c72454018405780ae030c2e98b7f053e1bd4403830d2126451c13e84f90586095a02cc0590db6109a02bc29f0ba6015c018405da06a124a025c27d0549011e2e985bb09d62fcc509810d10fe287a022c8b31cbe288a01fc34f104d00b644b8a9706860f6c36a8ffe804f0d040a9401d81520b746cd82fd05ce37a200dc01d001a1e1412082ae80230004156400b8582384a000c10b01f20044000817f016a006c4ff829d03fa36aa000c0450036000414e800b0cce2f240ad400b803604240058027081e4644022861a804f01140058109008e2f1c00d9191005a009c00091bb07f6018c01f8030808f01140008d690061011600080110216) (ReplayFast.packedGroup 6 0x414c1e084290096016414f86db006616ac01285d300a6071202cc04b00b20d5c019833d089e026c257810d001a1f84519806f09ba27da02cc09b0066113c0258059067a040c086800d0fc235345198c59072606e42544059806616ac02586db004a174c14f835900a617ba02ac3a90eb21bf48c384a91fca02e2025c0330096113c82982b0809700cc227844320a602a41b04033804a15ec2e9827d009600cc00c809b067a0b6c2bd80250ba61f84086806d054a09fc0b8403388ae1b9c22b809b006600b402a88e7014e01cc02a8033013602dc02c8062816f00940824033806215ec01285d304fa026c48a809b0af600cc05f80250ba609f470f4033813631a40bc86db0af600942e991c904fa00ca047c03d0f91019e50d808f00ce284a025c09b009601542678030809715ec062804b0b5a1fcc2b080b70d4e39641b1404b8af600942e9804a818b01540bc857b054a00641b183590db618a414c86050b6e0e0c66040558af6015205fc0250ba609aa019c0310066245204dc0250ba613f42bd844f04b20f3c82983c0812309641a8809080ab009490040519a9e3874107404595ce124c05c403990720112012c02500aa00640124035806a0a6a012cac10072009404d82bf0ba60d8401e8bc7164a0144221807d04523d52028c3f9078100e6012809b057e2b042e985bb010632f46658ce919d6320401c826900a209dc1b18ca305b6051204dc3c101362b04027802522da222204dcac101362b041e0832501d2031205eccbd04523c1a056d18702910296499806d01b10276623843518fd01ce0be844f005a090c034808f1436284c7d786fb0f52078c7ce8a1f0026288202ac02d01f5011650d8a21011e20d41c589fc807708a4735402199b6315421a8cea8027000c272400d8006024c0e5873c800700340018096801b024c02286d70d2a024c00180e3008a180c30486d70cca004c0068021029601c405f86090296024c41480e307810086066866507ca01540e08071105202fa006c00d1f21004e80f8609019a198c05e800301c601cc30580df0dae03a400883590d86029407340038c12004c1e68f91089e003400185d301c6011406f86d70d2a1994331842f19ce0084106822904dd00860108cbe8027180c30481990006174c071804501be1b5c34a90ed0cca004c07c803b16d21f8c0108fb68027037c02285d321da000c30580ad008a174c36b86950cca000c07180df1e9a2f1c0108013013902b60568dff1919038e00c860b01260114301860921da185a022c6030c1201140cc80ef012d011630586830dae1cc40228030817b182c06f808080e7182430580df0dae03ac07880bd01c603ac36b80bd0c161cc42f780df0d561e2403940e381c603dc17740bd8c06182407981990f3a1dcc06f8107017a423403081290da23f0c0b740bd820e180c30481990f3a03bc06f80bd138204440f286d3075e42843ac878320fa10d442241078c0618240cc879d01de03c406f8107017a270442285d1069223ca083c39101e303ac30186090c16037c36b899701e20e541c289e714aa041c07bc5ef038a0e8412380f6820f29e407080f303321dcc888879c81e3182c0708b8114f103ae30580eb14f2182c07580df132e199452a838517020382075c66501be038c06f80eb0e861d448468347075103ae30580df01d6182c06f86630cca195407187b30102367408380f109e9041e4a2812f134903c6170803081d7271404080eb12cd038e1c083911349032628f84248183030457540bf8d02439a037c06f102102de2ea82d6816340d462c40a783ba076406440a584120042048c0910486287c05380b08127174c05b8084800b16d4002408d8c4e03c203cc95700da02fa02fc293002101568a48134802f006400b916d0c0e183c18580030146021404b832b081e28f407783e5019a36c42b38055108a017c0fb8e2f19ce464c0a0405f8c16181c34482cd0c6a0c9c1e040558146182c3038003042e1a241668635064e048a00bc00300e2024c02a83070c0e183c18580a30492030405d827700f22dbc0a98017011a017c1f883f30fbe3fcc0668db12292159a046cb6f023e128433086b7011a159c3ef80e31fe501e604982770176030412c8003003201540c680a322da332430586070c1e0c2c16d8673014a0cf409281071f4245240d381d500220d84091827f0412081c0668db1026615341228411197e01e41cf87470e963e9438e823703e2379203cc3bd230e1d643a7909700f22c2c4b7806d07ed041e02a860701260c1c34181250d1206840d88c1302bd00d63f58732805700d4015814e8127015409c813b17720c1c30586070c1e000c00881611826057407482910412024c0838db10316056c122416180aa057e305836082b7108c04b413b80aa0c1c0ad405580aa056c09d8bb90bd60b5409c8277169238647dc415b8cca0de488a888080ab000c02a801081cf039c8ef81418452086c242405586b201545dc8bc302ba0d748ea865f0281015605180df00aa0d7203ec0491ec5001600285b08003000403e41578002092a02ec00100b9006e000801a82a700142e5415180024692030c00100c10536002825a81230004048414980022daa0a0c005043d04ee00082ea80ab000402a4137800a2eaa03bc00100ed04d6002853e8267001423b41318002))) (q (q (ReplayFast.packedGroup 6 0x8202dc04700b6028c038c02300db00541e0405b8022001c02d801518d2141c41480771865016e00880070626005428380771571016603783b0804332f46938030800f02240238007004201a2012c0150179008600480a3002200541ac831f22fa0bf44d08021023614cc0e882608043005402c4007808e01a400a8305000e00441838361004a14dc0104025824e11545ab916880430cf402d4007802a01a40518cc905b60c140f8871b0f821c7c3b38307063e326401d8021004a00dc28d8007118e122440983e70a6e12ac64a406b868e00c2034c015158100ee034821b007501a600a8c9080b30164114898480cf04648e8812a80c7012c1ee40619052278202dc0710f56018200ad053081a005402d8f24802b018c16d905301260ffc00a808900ce016e113805a80cf2f7466740638012018c178805a80c720f40048d9d05ee016a00ac01500b7006401840158432089c37a8e7e800b0cf4008806906a20d3c19f86b7000a005449e40278682009c39f885880b335ec6c4821b18d9006e00d801080ab00444148046804b00948be40538a0e0042024c049001d00de1ff803c8067016403186411355007e6928038803b0074019810b12aa151c82991b8803b0d1c0048089122a1f4c00e813d027e007c0cb80bb033a04dc07680850169007e1a38009003a04fc0448915005e25ac3e98053067a007c7bf8eb3186a40bc008882904fa0ccc19c828f0ffe1abc080814d0fce019a00fc3470012007404489150fa6004409f813d0196177c076824100ed007602a83470012022448a802f12d6007c029833d0626325c00e916d08fa3c9c1a7803680ab022448a8011067a00bc414880a80a70cf404489150fa63f6c1628bc901262d7c8d683eb026e20a2028c23f19fd012e0aa8159026e2ec2024cfb1003900a64448312804720a4008401d861a0074004400f85ea0c4c004c02901c20024014877300a2079c87280228013008c028905d0f5e1d6c42c8b810092002401480930096003c77d404b80522102024c0291cf600345fa4009805200244f3402980460024028802901a641743d7875b099e2162014c051185600a403f80510126003402480c301b2461c82c8387001e036a024c051004607a480887af0eb601fc0248f2912310126028802303d240443d7875b10b22e04014800d0126003c1a781f4801f0cf4844823f12461abc0078015026e09f2014c051004607a480887af0eb600a404c8b8110b22fd40068f29097900a60148287001a01440ee802320221ebc3ad818d00922e045ba84bd014a01ea024cb7501b100a602891870c6e2fd2011c05323ea0142004c00900aa01440248023050e003402586c700a5008e004805500a218dc02981e71d5e00a2004c023001215bc050402380460034143800900a207ec12c805a8047360c004c05100d641743d487bb0012008c538800d1d920a1a035c051004601aa004c05100460024035c0d9001a34fc14340098da2079c82e91fb21b602ac7ff87a70f461e943d78a830d421a7c2ce859b0b323e2c3a187970e5e1dec0db81b9019e0344035843908760edc20385150122023c25284210f1e1de439c806d0e1e0aec0ba80090bc5023e1db808f08421e3c7d487390ebe1c3c23483c8812307bc0f98270811f0ee43af83c908ce11947f540098a2a101c1db808f00da08a413881f306ce002404884210eea3ea43db875f01920ed408a4091894a0ee43ea80c8811f1de43ee842101921292036c72d047a08a41384023804601466bb805080bf10dc667405181ae0144369892d00da017a044c259008d0216072801080ff09fc008407d95a2214c8c3405f83c2027a009c01300bd0006009800080e7004c04a401b8026006a038c0130f390186009806080df004c140405b8026016a034c0130245019e009811280c7004c6de405d802626ea02cc0131351015e00986dc80ab004c0574053802624ba028c01314f9012e0098a848093004c536401180260042023c01300e101160e18150807b004c04240398026025a01bc01312ee15ac1a8897a8067004c4bb402d85ca3b0a012cc990cea00866448991028d004e2e98021004a004c01983ba8043174c0198013150e008403e8229004a174c15b401382fa004c19e80ad023a05f4009833d005a0d8c8c3805514d60e4c0068ae8805b05f4009833d006e0d5c8c3802d15ce02e422781df007900de009811d02fa0cf41b0800d230e2a541518ae8802700c40dd8031002600cc2e980370092089471e40378456004e0098033004a174c40b80250ba602746434021804a174c010402d95aa02e457380d506a20112009d053089e01a4016829f007200dc009888d230e02e40588ae8806f00e4016829f20a6113c03480370072223201bd18700b900b6829840d006600942e9802d0776414c2278069004a223401b402d854a0a2c0168039a0a610340198050805b414c2278069004a00b40908066805b00b4009804a805b00b412180250b762a5c1a5848f008e022401c8f07012208846904051804a174c1dd4037806e019a025c02d099234b2019c04b00a200cc227803100ae3cfc55c831280a300cc227905300a62f1c01985d5089e00f4025905318d2026c012805900c612bc03f829f00a1018e019844f011d0166547833f1875014e2218032809700cc2278059053e) (ReplayFast.packedGroup 5 0x2200fc1810011007616d87768007000c3f6401b9b5a002200cd0890021005e3068008802b0a440084013847e0042005c0070022002c018801d007e0014145823f13c20e1424140058472004403b8e810dea1bbc14a8004801700440038507002600740054013800e00c2005c03f0fa60d3c1a889f5070a23e47068948800f00641e080070026013c005401380aa0f02003c3c1000e0b6c040800b800e0b6c5b98cde800f011c00c802d07820044148800704fa010402780e91009001e01680030012001c0058015002632040018011156a0d5c183827d002e09fc0158b2504b2006c05d801f1f0a46046e584cb1a4a13c4335885a803f000c592840f00e6020c03c856b1c65006e00180ff233208d416584c520d602cc04140138006002400383070016004413f801504b20d8418a8013190e31d462e8c73021e0d9c2a882370e4e0af2009c30704fa005c1b080110026030405d885d0096007c001805700220a4403389d30a7a00ec3ef8153016612d43d04013800617e484680ff009a466411a84c50165002e003852903f1001e00980030012001c008800b062204c42078ffb003d00560018e02800f0024003801380063202003c27d000e00343cc80450052006a003c003002209f40218e030622001c0098df9223e00e40428d24802700a41e04007975203fc6078de11bf20d82001c09300d2011c001800900b600dc009806d001a00441ab8277067a001c00a82011f0a00cc06080bb10ba02345e38025081e01cc03e8387151225040638027154100ce00a80f5211a085483584f9004a2f1c039807d135e01d441183990ff63e8c02889b0802701b400a805b000600dc019804f0012001c1888025002e09dc42e80bb01820044009806702120a444e987df02a6015c01a803b010e085a01dc17d23ea3842019c05b0006002401b80250076005c2fc8277067a001c846804d011600cc8cc8487098a085a019d08d00660162026c06f00ba045c576403b8012001c0268310806f016c001825904fa000401b80151932213c02f803a80b7000c038800900b6001c027916d0621019e6fd801080b7010c004800701ea45b40338310805b00041e0400380b60094016906f05b6037413e801106c60e041c98829047e000c554803b002a326421b884e80b7001c02d822917c5016e0038015197a0bf41728c60805b001c17f802c800f001c2f5805b00f5001e02d80070612016c0048613004901ee0038eb70006434a02dc07b060e0c1402d80470022001c03688891bf201fc84480858ede3dc203fc0111ff603f47b9803880f7016c003804722da00540038c690086093c007402181fe)) (q (ReplayFast.packedGroup 2 0xbc006800718d2014c50580150046000c16980410042007400f8142800700bc0038a0b0012003480f800300160e4c1c8894b003223ea005c02f000e003c6348023141600240068017102a3e14032802500360082004c02f0012001c035400980160022002c005001100460308010804f018c0044025825a) (ReplayFast.packedGroup 1 0x8e00f4017800700620d1c01780070012000c2728031001a00140ab823904ee004c00080110092009c69340038012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28094 : (runProg 6 (evenMask 217) (s28094,get4 s28094 0) p28094).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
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
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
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
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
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
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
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
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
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
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h20 h32 h44 h46 h76 h82 h84 h88 h94 h96 h102 h104 h106 h108 h112 h116
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s28094 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4034 u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z917,(R Z5359 u112 112),Z917,Z917⟩,⟨Z1821,Z6540,Z1821,Z1821⟩,⟨Z2990,(R (R Z7238 u82 82) u94 94),Z2990,Z2990⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4606 u102 102) u112 112),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1141,(R Z5583 u112 112),Z1141,Z1141⟩,⟨Z2135,(R (R (R Z6759 u44 44) u82 82) u108 108),Z2135,Z2135⟩,⟨Z3208,(R (R Z7390 u44 44) u108 108),Z3208,Z3208⟩⟩,⟨⟨(R u104 Z394 104),(R Z4939 u76 76),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1307,(R (R Z5847 u106 106) u112 112),Z1307,Z1307⟩,⟨(R u113 Z2534 113),(R (R Z6896 u44 44) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3410,(R (R Z7708 u46 46) u94 94),Z3410,Z3410⟩⟩,⟨⟨(R u79 Z656 79),Z5078,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u32 Z1501 32),(R Z6196 u82 82),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2788,Z7060,Z2788,Z2788⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4170,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z979 20),(R Z5389 u102 102),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1897,(R (R Z6656 u44 44) u108 108),Z1897,Z1897⟩,⟨(R u63 Z3037 63),(R (R (R Z7267 u44 44) u82 82) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z239 65),Z4754,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1218 88),Z5666,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2241,Z6784,Z2241,Z2241⟩,⟨(R u63 Z3241 63),(R Z7450 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4965 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1370,Z5968,Z1370,Z1370⟩,⟨(R u49 Z2550 49),(R Z6921 u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3496,(R Z7756 u116 116),Z3496,Z3496⟩⟩,⟨⟨Z712,Z5128,Z712,Z712⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6252 u94 94),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 Z2821 63),(R Z7127 u94 94),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4292,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1052,(R (R Z5477 u102 102) u112 112),Z1052,Z1052⟩,⟨(R Z2002 u40 40),(R Z6706 u116 116),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z3096 u44 44),(R Z7292 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z290,Z4821,Z290,Z290⟩,⟨Z1260,(R Z5760 u102 102),Z1260,Z1260⟩,⟨Z2384,(R (R Z6836 u94 94) u116 116),Z2384,Z2384⟩,⟨(R u127 Z3263 127),(R (R Z7625 u44 44) u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4992 u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u32 Z1400 32),Z6024,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u20 Z2654 20),(R (R Z6977 u44 44) u108 108),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3575,(R (R Z7803 u44 44) u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z744 79),(R Z5165 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6336 u46 46),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7168 u46 46),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4422,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1084,(R Z5547 u112 112),Z1084,Z1084⟩,⟨Z2083,Z6735,Z2083,Z2083⟩,⟨(R u127 Z3152 127),(R (R (R Z7348 u44 44) u94 94) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4885 u106 106) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1291,(R (R Z5803 u102 102) u112 112),Z1291,Z1291⟩,⟨(R u49 Z2510 49),(R (R Z6869 u44 44) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3318,Z7665,Z3318,Z3318⟩⟩,⟨⟨Z579,(R (R Z5028 u76 76) u102 102),Z579,Z579⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z6138,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2743 113),(R Z7012 u46 46),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3633,(R (R (R Z7845 u44 44) u46 46) u108 108),Z3633,Z3633⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z5330,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1788,Z6454,Z1788,Z1788⟩,⟨(R u49 Z2932 49),(R Z7192 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4066 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z961,(R Z5373 u102 102),Z961,Z961⟩,⟨(R u104 Z1845 104),(R Z6558 u116 116),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z3002,(R (R Z7246 u82 82) u94 94),Z3002,Z3002⟩⟩,⟨⟨(R u1 Z206 1),(R Z4678 u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1154 u24 24) u31 31),Z5588,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2156,(R Z6763 u82 82),Z2156,Z2156⟩,⟨Z3215,(R Z7395 u116 116),Z3215,Z3215⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4944 u76 76),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1324,(R Z5857 u112 112),Z1324,Z1324⟩,⟨(R u113 Z2538 113),(R Z6902 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3432,(R (R (R Z7725 u44 44) u94 94) u108 108),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z660 79),Z5085,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1505,(R Z6204 u82 82),Z1505,Z1505⟩,⟨Z2797,(R Z7065 u116 116),Z2797,Z2797⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4186,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z986 20),(R Z5400 u106 106),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z1919 u102 102),Z6668,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z3051 127),(R (R (R Z7278 u44 44) u82 82) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z262,Z4766,Z262,Z262⟩,⟨(R u88 (R Z1231 u84 84) 88),(R Z5679 u102 102),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2321,(R Z6807 u94 94),Z2321,Z2321⟩,⟨(R u127 Z3250 127),(R (R Z7481 u44 44) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z455,(R (R Z4970 u76 76) u102 102),Z455,Z455⟩,⟨Z1377,Z5984,Z1377,Z1377⟩,⟨(R u113 Z2575 113),(R Z6929 u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3522,(R (R Z7762 u44 44) u108 108),Z3522,Z3522⟩⟩,⟨⟨(R Z721 u94 94),Z5135,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u32 (R (R Z1627 u24 24) u31 31) 32),(R (R Z6274 u44 44) u108 108),(R u32 (R (R Z1627 u24 24) u31 31) 32),(R u32 (R (R Z1627 u24 24) u31 31) 32)⟩,⟨(R u127 Z2837 127),(R Z7134 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3761⟩⟩,⟨⟨⟨Z88,Z4314,Z88,Z88⟩,⟨Z1059,(R Z5504 u112 112),Z1059,Z1059⟩,⟨(R u104 Z2009 104),Z6715,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7303 u46 46),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R Z297 u102 102),Z4825,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1267,(R Z5772 u106 106),Z1267,Z1267⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),Z6842,(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R (R Z7640 u94 94) u116 116),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R Z510 u106 106),(R Z5000 u76 76),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u32 Z1406 32),Z6054,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u20 Z2667 20),(R Z6982 u94 94),(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3601,(R (R Z7812 u46 46) u116 116),Z3601,Z3601⟩⟩,⟨⟨(R u79 Z748 79),(R Z5177 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1736,Z6348,Z1736,Z1736⟩,⟨(R u104 Z2888 104),(R Z7175 u82 82),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3826⟩⟩,⟨⟨⟨Z141,(R Z4478 u102 102),Z141,Z141⟩,⟨Z1094,(R Z5553 u102 102),Z1094,Z1094⟩,⟨Z2093,Z6742,Z2093,Z2093⟩,⟨(R u127 Z3163 127),(R (R Z7357 u44 44) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4906 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1295,(R (R Z5813 u102 102) u112 112),Z1295,Z1295⟩,⟨(R u49 Z2521 49),(R (R (R Z6875 u44 44) u108 108) u116 116),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3325,(R (R Z7680 u44 44) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z5039 u76 76) u106 106),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1464,Z6162,Z1464,Z1464⟩,⟨Z2753,(R (R Z7029 u44 44) u108 108),Z2753,Z2753⟩,⟨Z3641,(R (R Z7850 u46 46) u116 116),Z3641,Z3641⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z5335,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1799,Z6470,Z1799,Z1799⟩,⟨(R u113 Z2946 113),(R Z7215 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4106 u76 76) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z965 u84 84),Z5381,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1871,(R (R Z6584 u44 44) u108 108),Z1871,Z1871⟩,⟨(R Z3012 u106 106),(R Z7251 u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4718 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1161 88),(R Z5610 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2212 u44 44),Z6769,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3225 u94 94),(R (R Z7429 u44 44) u108 108),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4948 u76 76) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5870 u112 112),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u49 Z2542 49),(R Z6909 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3456,(R (R Z7730 u94 94) u116 116),Z3456,Z3456⟩⟩,⟨⟨Z688,Z5103,Z688,Z688⟩,⟨(R u32 Z1512 32),(R (R (R Z6216 u44 44) u82 82) u108 108),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R Z2803 u102 102),Z7097,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4266,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,(R Z5413 u112 112),Z1023,Z1023⟩,⟨Z1930,(R (R (R Z6678 u44 44) u108 108) u116 116),Z1930,Z1930⟩,⟨(R u127 Z3062 127),(R (R (R (R Z7284 u44 44) u82 82) u108 108) u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z270,(R Z4790 u102 102),Z270,Z270⟩,⟨Z1235,(R Z5702 u112 112),Z1235,Z1235⟩,⟨Z2329,(R (R Z6824 u44 44) u108 108),Z2329,Z2329⟩,⟨(R u127 Z3254 127),(R (R Z7573 u44 44) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z472,(R Z4977 u76 76),Z472,Z472⟩,⟨Z1387,Z5994,Z1387,Z1387⟩,⟨(R u49 Z2598 49),(R Z6935 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3536,(R Z7766 u116 116),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z727 15),Z5149,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u32 (R (R Z1631 u24 24) u31 31) 32),Z6300,(R u32 (R (R Z1631 u24 24) u31 31) 32),(R u32 (R (R Z1631 u24 24) u31 31) 32)⟩,⟨(R u127 Z2847 127),Z7150,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4350,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1071,Z5522,Z1071,Z1071⟩,⟨(R u104 Z2063 104),Z6722,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z7328 u46 46),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4859 u102 102),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1282,(R Z5785 u112 112),Z1282,Z1282⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6846,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3272 63),(R (R Z7647 u44 44) u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z5017 u76 76) u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u32 (R u20 Z1412 20) 32),(R Z6102 u82 82),(R u32 (R u20 Z1412 20) 32),(R u32 (R u20 Z1412 20) 32)⟩,⟨(R u49 Z2707 49),(R (R Z6989 u94 94) u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3614,(R (R (R Z7834 u44 44) u108 108) u116 116),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z755 79),Z5191,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1761 u102 102),Z6412,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u88 Z2900 88),(R Z7180 u82 82),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3832⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4502,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R Z1099 u24 24),(R Z5558 u102 102),(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨Z2107,(R Z6748 u82 82),Z2107,Z2107⟩,⟨Z3175,Z7371,Z3175,Z3175⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4912 u76 76) u102 102),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1299,(R (R Z5819 u106 106) u112 112),Z1299,Z1299⟩,⟨(R u113 Z2526 113),(R Z6879 u46 46),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3375,(R Z7685 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5051 u76 76) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1491,(R Z6172 u82 82),Z1491,Z1491⟩,⟨Z2773,(R Z7040 u82 82),Z2773,Z2773⟩,Z3651⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5339,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1809,(R Z6482 u116 116),Z1809,Z1809⟩,⟨(R u113 Z2955 113),(R Z7226 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4130,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z972 20),(R Z5385 u102 102),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1879,(R (R Z6610 u44 44) u108 108),Z1879,Z1879⟩,⟨Z3018,(R Z7255 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4742 u76 76) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1174,(R (R Z5634 u106 106) u112 112),Z1174,Z1174⟩,⟨(R Z2236 u108 108),Z6777,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3229 u94 94),(R (R Z7441 u94 94) u116 116),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4952 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1364 u31 31),(R Z5943 u116 116),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u49 Z2546 49),(R Z6915 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3488,(R (R Z7743 u44 44) u108 108),Z3488,Z3488⟩⟩,⟨⟨Z704,(R Z5111 u112 112),Z704,Z704⟩,⟨(R u32 Z1516 32),(R Z6228 u82 82),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u63 Z2808 63),(R Z7107 u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4279 u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1046,(R Z5427 u112 112),Z1046,Z1046⟩,⟨(R (R Z1948 u40 40) u46 46),(R (R Z6688 u44 44) u108 108),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨Z3086,(R (R Z7288 u46 46) u82 82),Z3086,Z3086⟩⟩,⟨⟨Z275,(R Z4809 u112 112),Z275,Z275⟩,⟨Z1251,(R (R Z5754 u102 102) u106 106),Z1251,Z1251⟩,⟨Z2343,(R Z6829 u94 94),Z2343,Z2343⟩,⟨(R u127 Z3258 127),(R (R Z7592 u44 44) u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z484,(R (R Z4984 u76 76) u106 106),Z484,Z484⟩,⟨Z1392,(R (R Z6012 u44 44) u108 108),Z1392,Z1392⟩,⟨(R u113 Z2634 113),(R Z6943 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3557,(R (R Z7789 u44 44) u108 108),Z3557,Z3557⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5161 u102 102) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6314,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2855,(R (R (R Z7163 u44 44) u46 46) u108 108),Z2855,Z2855⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4366,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1076,Z5529,Z1076,Z1076⟩,⟨(R (R u104 (R Z2078 u102 102) 104) u112 112),(R Z6728 u116 116),(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112)⟩,⟨(R u63 Z3128 63),(R (R Z7338 u44 44) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4872 u102 102) u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1287,(R (R (R Z5798 u102 102) u106 106) u112 112),Z1287,Z1287⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),Z6855,(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨(R u127 Z3292 127),(R (R Z7655 u44 44) u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5022 u76 76) u102 102) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z6118,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2732 113),(R Z6997 u46 46),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3618,(R Z7839 u46 46),Z3618,Z3618⟩⟩,⟨⟨(R u15 Z760 15),Z5317,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1770,Z6444,Z1770,Z1770⟩,⟨(R u49 Z2920 49),(R Z7186 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3847⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4568,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u88 Z1106 88),(R (R Z5568 u106 106) u112 112),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R Z2130 u106 106),(R (R Z6753 u82 82) u94 94),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3199,(R Z7385 u116 116),Z3199,Z3199⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4919 u76 76),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1303,(R Z5834 u112 112),Z1303,Z1303⟩,⟨(R u113 Z2530 113),(R Z6884 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3394,(R (R Z7693 u46 46) u94 94),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z645 79),(R Z5055 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1495 u94 94),(R Z6186 u82 82),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2778,(R (R (R Z7048 u44 44) u82 82) u108 108),Z2778,Z2778⟩,Z3670⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5350,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1814,(R (R (R Z6516 u44 44) u94 94) u108 108),Z1814,Z1814⟩,⟨Z2965,(R (R Z7234 u46 46) u82 82),Z2965,Z2965⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4046,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z922 20),Z5360,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1822,Z6548,Z1822,Z1822⟩,⟨Z2992,(R (R (R (R Z7243 u44 44) u82 82) u94 94) u108 108),Z2992,Z2992⟩⟩,⟨⟨Z194,(R Z4618 u102 102),Z194,Z194⟩,⟨Z1142,Z5584,Z1142,Z1142⟩,⟨Z2144,(R (R Z6760 u46 46) u82 82),Z2144,Z2144⟩,⟨Z3209,(R (R Z7391 u44 44) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4940 u76 76),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1308,(R (R Z5849 u106 106) u112 112),Z1308,Z1308⟩,⟨(R u113 Z2535 113),(R Z6898 u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3417,(R Z7710 u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z657 79),(R Z5079 u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u32 Z1502 32),(R Z6198 u82 82),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2790,Z7062,Z2790,Z2790⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4174 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z980 20),(R Z5393 u112 112),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1911,(R Z6658 u46 46),Z1911,Z1911⟩,⟨(R u127 Z3045 127),(R (R Z7268 u46 46) u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z244,Z4756,Z244,Z244⟩,⟨(R u88 Z1224 88),(R Z5668 u112 112),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2295,(R (R Z6788 u44 44) u108 108),Z2295,Z2295⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z7458 u116 116),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4966 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1371,Z5970,Z1371,Z1371⟩,⟨(R u49 Z2551 49),Z6924,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3510,(R (R (R Z7759 u44 44) u46 46) u108 108),Z3510,Z3510⟩⟩,⟨⟨Z715,(R Z5129 u102 102),Z715,Z715⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6256,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 Z2824 63),Z7129,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4296,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1053,(R Z5484 u112 112),Z1053,Z1053⟩,⟨(R u104 Z2004 104),Z6712,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z3097 u44 44),(R Z7296 u94 94),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z294,(R Z4822 u112 112),Z294,Z294⟩,⟨Z1262,(R Z5768 u106 106),Z1262,Z1262⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),(R Z6837 u94 94),(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3265 63),(R (R Z7626 u44 44) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4993 u76 76) u102 102),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u32 Z1401 32),Z6028,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2664,(R Z6978 u46 46),Z2664,Z2664⟩,⟨Z3589,(R (R (R Z7808 u44 44) u46 46) u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z745 79),(R Z5173 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1712,(R Z6338 u116 116),Z1712,Z1712⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7169 u46 46),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4450,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1085,Z5549,Z1085,Z1085⟩,⟨Z2084,(R Z6737 u94 94),Z2084,Z2084⟩,⟨(R u127 Z3153 127),(R (R Z7349 u46 46) u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4894 u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1292,(R (R Z5807 u102 102) u112 112),Z1292,Z1292⟩,⟨(R u49 Z2511 49),(R Z6870 u46 46),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3320,(R (R Z7673 u44 44) u108 108),Z3320,Z3320⟩⟩,⟨⟨Z586,(R (R Z5029 u76 76) u106 106),Z586,Z586⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z6148,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2744 113),(R (R Z7022 u44 44) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3635,(R (R (R Z7846 u44 44) u108 108) u116 116),Z3635,Z3635⟩⟩,⟨⟨(R u15 Z765 15),(R Z5331 u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1796,Z6456,Z1796,Z1796⟩,⟨Z2935,(R (R (R Z7197 u44 44) u82 82) u108 108),Z2935,Z2935⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4070 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z962,Z5374,Z962,Z962⟩,⟨(R u104 Z1851 104),Z6562,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z3004,(R (R Z7247 u82 82) u94 94),Z3004,Z3004⟩⟩,⟨⟨(R u1 Z207 1),(R Z4694 u112 112),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u88 Z1156 88),(R Z5589 u102 102),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R Z2162 u44 44) u46 46),Z6764,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3217,(R Z7396 u116 116),Z3217,Z3217⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z4945 u76 76) u106 106),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1330,(R Z5863 u112 112),Z1330,Z1330⟩,⟨(R u113 Z2539 113),(R Z6905 u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3434,(R (R (R Z7726 u44 44) u94 94) u108 108),Z3434,Z3434⟩⟩,⟨⟨Z669,Z5086,Z669,Z669⟩,⟨Z1507,(R Z6210 u82 82),Z1507,Z1507⟩,⟨(R Z2800 u102 102),Z7066,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3704⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4254,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z990 20),(R Z5404 u112 112),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1920 u102 102),Z6670,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z3056 127),(R (R Z7279 u46 46) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z263,Z4767,Z263,Z263⟩,⟨(R (R u88 Z1232 88) u96 96),(R (R Z5689 u106 106) u112 112),(R (R u88 Z1232 88) u96 96),(R (R u88 Z1232 88) u96 96)⟩,⟨Z2326,(R (R Z6813 u44 44) u108 108),Z2326,Z2326⟩,⟨(R u127 Z3251 127),(R Z7484 u46 46),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z459,(R (R Z4972 u76 76) u106 106),Z459,Z459⟩,⟨Z1381,(R Z5986 u94 94),Z1381,Z1381⟩,⟨(R (R Z2593 u82 82) u116 116),Z6930,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3524,(R (R Z7763 u46 46) u116 116),Z3524,Z3524⟩⟩,⟨⟨(R Z722 u94 94),Z5136,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u32 (R (R Z1628 u24 24) u31 31) 32),(R (R Z6276 u44 44) u108 108),(R u32 (R (R Z1628 u24 24) u31 31) 32),(R u32 (R (R Z1628 u24 24) u31 31) 32)⟩,⟨(R u127 Z2840 127),Z7135,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4318,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1064,(R Z5505 u112 112),Z1064,Z1064⟩,⟨(R u104 Z2010 104),Z6716,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z3119 u116 116),(R Z7304 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R Z298 u102 102),Z4836,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1268,(R Z5773 u106 106),Z1268,Z1268⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6843 u44 44) u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3269 63),(R Z7641 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z5001 u76 76),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u32 Z1407 32),(R (R Z6082 u44 44) u108 108),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2668,(R Z6984 u94 94),Z2668,Z2668⟩,⟨Z3602,(R Z7813 u46 46),Z3602,Z3602⟩⟩,⟨⟨(R u79 Z749 79),(R Z5187 u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1737,Z6402,Z1737,Z1737⟩,⟨(R u88 Z2889 88),(R Z7176 u82 82),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3829⟩⟩,⟨⟨⟨(R u20 Z153 20),(R Z4486 u106 106),(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z1095,(R (R Z5555 u102 102) u112 112),Z1095,Z1095⟩,⟨Z2095,(R (R Z6743 u44 44) u108 108),Z2095,Z2095⟩,⟨(R u127 Z3164 127),(R Z7359 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z349,(R Z4907 u76 76),Z349,Z349⟩,⟨Z1296,(R Z5814 u102 102),Z1296,Z1296⟩,⟨(R u49 Z2522 49),(R (R Z6876 u44 44) u108 108),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3326,(R (R Z7681 u44 44) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z5040 u76 76) u106 106),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1470 u31 31),Z6164,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2767,(R (R Z7031 u46 46) u116 116),Z2767,Z2767⟩,Z3642⟩,⟨⟨(R u79 Z786 79),(R Z5336 u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1800,Z6472,Z1800,Z1800⟩,⟨(R u113 Z2947 113),(R (R Z7216 u82 82) u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4114 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z966 u84 84),(R Z5382 u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1873,(R Z6590 u116 116),Z1873,Z1873⟩,⟨Z3013,(R (R (R Z7252 u44 44) u82 82) u108 108),Z3013,Z3013⟩⟩,⟨⟨(R u65 Z225 65),(R Z4733 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 Z1162 88),(R (R Z5618 u102 102) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2214 u44 44),(R (R Z6774 u44 44) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3226 u94 94),Z7432,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4949 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5871 u112 112),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u49 Z2543 49),(R (R (R Z6912 u44 44) u82 82) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3464,(R (R Z7736 u44 44) u108 108),Z3464,Z3464⟩⟩,⟨⟨(R Z694 u46 46),Z5105,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u32 Z1513 32),(R (R Z6218 u46 46) u82 82),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R Z2804 u102 102),Z7099,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4267,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1025,(R Z5414 u112 112),Z1025,Z1025⟩,⟨Z1931,(R (R (R Z6680 u44 44) u108 108) u116 116),Z1931,Z1931⟩,⟨(R u127 Z3063 127),(R (R (R Z7285 u44 44) u82 82) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z271,(R Z4795 u112 112),Z271,Z271⟩,⟨Z1236,(R Z5704 u112 112),Z1236,Z1236⟩,⟨Z2330,(R Z6825 u46 46),Z2330,Z2330⟩,⟨(R u127 Z3255 127),Z7577,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z475,(R Z4978 u76 76),Z475,Z475⟩,⟨Z1388,Z5998,Z1388,Z1388⟩,⟨(R u49 Z2610 49),Z6936,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3542,(R Z7767 u116 116),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z728 15),(R Z5150 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6308 u94 94),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2849 127),(R (R Z7158 u44 44) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4354 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1072,(R Z5523 u102 102),Z1072,Z1072⟩,⟨(R u104 Z2066 104),Z6723,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R (R Z3123 u108 108) u116 116),Z7330,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4861 u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1283,Z5787,Z1283,Z1283⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6847,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z7648 u46 46),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z5018 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u32 Z1413 32),Z6108,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u49 Z2719 49),(R Z6990 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3615,(R (R Z7835 u44 44) u108 108),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z757 79),Z5192,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1762 u106 106),(R (R Z6430 u44 44) u108 108),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R (R (R Z7183 u44 44) u82 82) u108 108),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,Z3837⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4506,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z1100 u24 24),Z5561,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2108,(R Z6749 u82 82),Z2108,Z2108⟩,⟨Z3177,(R (R Z7372 u44 44) u108 108),Z3177,Z3177⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4914 u76 76) u106 106),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1300,(R Z5821 u106 106),Z1300,Z1300⟩,⟨(R u113 Z2527 113),(R Z6880 u46 46),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3378,(R Z7688 u94 94),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5052 u76 76) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1492,(R Z6174 u82 82),Z1492,Z1492⟩,⟨Z2775,(R (R Z7042 u82 82) u94 94),Z2775,Z2775⟩,Z3661⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5340,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1811,Z6490,Z1811,Z1811⟩,⟨(R u113 Z2956 113),(R (R Z7227 u82 82) u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4134,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z973 20),(R (R Z5386 u102 102) u112 112),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1880,(R (R Z6612 u44 44) u108 108),Z1880,Z1880⟩,⟨(R u63 Z3024 63),(R Z7256 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4744 u76 76) u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1181,(R Z5647 u112 112),Z1181,Z1181⟩,⟨(R Z2237 u108 108),Z6778,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3233 63),(R Z7442 u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4957 u76 76) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1366 u31 31),Z5960,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u49 Z2547 49),Z6917,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3491,(R Z7744 u46 46),Z3491,Z3491⟩⟩,⟨⟨Z706,Z5112,Z706,Z706⟩,⟨Z1518,(R Z6230 u82 82),Z1518,Z1518⟩,⟨(R u63 Z2811 63),(R (R Z7113 u44 44) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4282,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1048,Z5429,Z1048,Z1048⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z6698 u46 46),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨Z3093,(R (R Z7289 u46 46) u82 82),Z3093,Z3093⟩⟩,⟨⟨Z281,Z4814,Z281,Z281⟩,⟨Z1254,(R (R Z5757 u102 102) u112 112),Z1254,Z1254⟩,⟨Z2344,(R Z6830 u94 94),Z2344,Z2344⟩,⟨(R u127 Z3259 127),(R (R Z7600 u44 44) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z485,(R (R Z4987 u76 76) u112 112),Z485,Z485⟩,⟨Z1393,(R Z6014 u46 46),Z1393,Z1393⟩,⟨(R u113 Z2635 113),(R Z6971 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3559,(R (R Z7790 u44 44) u108 108),Z3559,Z3559⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z5162 u102 102),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6326,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2859,(R (R (R Z7164 u44 44) u108 108) u116 116),Z2859,Z2859⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4374,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1081,Z5530,Z1081,Z1081⟩,⟨(R u104 (R Z2079 u102 102) 104),Z6729,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u63 Z3137 63),(R Z7339 u46 46),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4873 u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1288,(R (R Z5799 u102 102) u106 106),Z1288,Z1288⟩,⟨(R (R Z2477 u44 44) u46 46),(R (R Z6858 u44 44) u108 108),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R u127 Z3295 127),Z7658,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5025 u76 76) u102 102) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1442 u84 84) u96 96),Z6130,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u113 Z2733 113),(R Z6998 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3619,(R Z7841 u116 116),Z3619,Z3619⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z5323 u112 112),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1783,Z6448,Z1783,Z1783⟩,⟨(R u49 Z2921 49),(R Z7187 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3848⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4576 u112 112),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 Z1118 88),(R Z5571 u106 106),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R Z2131 u106 106),(R Z6754 u82 82),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3200 u46 46),Z7387,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4920 u76 76),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1304,(R (R Z5839 u106 106) u112 112),Z1304,Z1304⟩,⟨(R u113 Z2531 113),Z6885,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3395,(R (R Z7694 u94 94) u116 116),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z646 79),(R Z5056 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1496 u94 94),(R (R Z6190 u82 82) u94 94),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2779,(R (R Z7050 u82 82) u116 116),Z2779,Z2779⟩,Z3672⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5353,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1815,(R (R Z6522 u94 94) u116 116),Z1815,Z1815⟩,⟨Z2978,(R (R Z7235 u82 82) u116 116),Z2978,Z2978⟩,(R Z3974 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4058 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z934,Z5361,Z934,Z934⟩,⟨Z1828,(R (R Z6552 u44 44) u108 108),Z1828,Z1828⟩,⟨Z2995,(R (R (R Z7244 u46 46) u82 82) u94 94),Z2995,Z2995⟩⟩,⟨⟨(R u1 Z200 1),(R Z4634 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1151 u24 24) u31 31),Z5585,(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨Z2145,(R (R Z6761 u82 82) u116 116),Z2145,Z2145⟩,⟨Z3211,(R (R Z7392 u46 46) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u88 Z396 88),(R Z4942 u76 76),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1317,(R Z5850 u106 106),Z1317,Z1317⟩,⟨(R u113 Z2536 113),Z6899,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3418,(R (R (R (R Z7723 u44 44) u46 46) u94 94) u108 108),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z658 79),(R Z5081 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u32 Z1503 32),(R Z6200 u82 82),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2792,(R (R Z7063 u44 44) u108 108),Z2792,Z2792⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4178,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z984 20),Z5395,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1912,(R Z6660 u46 46),Z1912,Z1912⟩,⟨(R u127 Z3049 127),(R (R Z7269 u82 82) u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z247,(R Z4761 u106 106),Z247,Z247⟩,⟨(R (R u88 (R Z1229 u84 84) 88) u96 96),Z5671,(R (R u88 (R Z1229 u84 84) 88) u96 96),(R (R u88 (R Z1229 u84 84) 88) u96 96)⟩,⟨(R Z2318 u46 46),(R Z6790 u116 116),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u127 Z3248 127),(R (R (R Z7479 u44 44) u46 46) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4967 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1375,Z5978,Z1375,Z1375⟩,⟨(R u113 Z2572 113),(R (R Z6927 u44 44) u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3517,(R (R (R Z7760 u44 44) u108 108) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R Z718 u94 94),(R Z5131 u106 106),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6264,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 Z2826 63),(R (R Z7132 u44 44) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4298 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1057,(R (R Z5490 u106 106) u112 112),Z1057,Z1057⟩,⟨(R u104 Z2006 104),Z6713,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z3101,Z7297,Z3101,Z3101⟩⟩,⟨⟨(R Z295 u102 102),Z4823,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1264,(R (R Z5770 u106 106) u112 112),Z1264,Z1264⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),(R Z6838 u94 94),(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3266 63),(R Z7631 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4995 u76 76) u106 106),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1404,(R Z6034 u82 82),Z1404,Z1404⟩,⟨(R u20 Z2665 20),(R Z6979 u116 116),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3596,(R (R (R Z7809 u44 44) u108 108) u116 116),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5174 u106 106) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1723,Z6344,Z1723,Z1723⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7171 u116 116),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4454 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1086,Z5550,Z1086,Z1086⟩,⟨Z2089,Z6738,Z2089,Z2089⟩,⟨(R u127 Z3154 127),(R (R Z7350 u94 94) u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4896,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1293,(R (R Z5811 u102 102) u112 112),Z1293,Z1293⟩,⟨(R u49 Z2515 49),Z6873,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3322,(R (R (R Z7678 u44 44) u46 46) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z5032 u76 76) u112 112),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1447,(R (R Z6152 u44 44) u108 108),Z1447,Z1447⟩,⟨(R u113 Z2745 113),(R (R (R Z7027 u44 44) u46 46) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3637,(R (R (R Z7847 u44 44) u108 108) u116 116),Z3637,Z3637⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z5332,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1797,Z6460,Z1797,Z1797⟩,⟨(R u113 Z2940 113),(R (R Z7198 u46 46) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4074 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z963,(R Z5378 u112 112),Z963,Z963⟩,⟨(R u104 Z1857 104),Z6566,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z3006,(R Z7248 u82 82),Z3006,Z3006⟩⟩,⟨⟨(R u1 Z211 1),Z4706,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u88 Z1158 88),(R Z5594 u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2189,Z6767,Z2189,Z2189⟩,⟨Z3220,(R Z7423 u94 94),Z3220,Z3220⟩⟩,⟨⟨Z406,(R Z4946 u76 76),Z406,Z406⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5865 u112 112),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u113 Z2540 113),(R (R Z6906 u82 82) u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3437,(R (R (R Z7727 u46 46) u94 94) u116 116),Z3437,Z3437⟩⟩,⟨⟨Z671,Z5087,Z671,Z671⟩,⟨Z1510,(R Z6212 u82 82),Z1510,Z1510⟩,⟨Z2801,Z7067,Z2801,Z2801⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4258,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u20 Z991 20) u24 24),(R Z5408 u112 112),(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨(R Z1922 u102 102),Z6672,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z3057 127),(R Z7282 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z267,Z4785,Z267,Z267⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z5692 u106 106),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2327,Z6817,Z2327,Z2327⟩,⟨(R u127 Z3252 127),(R Z7486 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z470,(R (R Z4975 u76 76) u112 112),Z470,Z470⟩,⟨Z1382,Z5990,Z1382,Z1382⟩,⟨Z2594,Z6931,Z2594,Z2594⟩,⟨Z3525,(R Z7764 u46 46),Z3525,Z3525⟩⟩,⟨⟨(R Z723 u94 94),Z5137,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z6288,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u127 Z2841 127),(R (R Z7147 u44 44) u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4322,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1065,Z5509,Z1065,Z1065⟩,⟨Z2029,(R Z6720 u94 94),Z2029,Z2029⟩,⟨(R Z3120 u108 108),Z7305,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z299 u102 102),Z4839,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1273,(R Z5783 u112 112),Z1273,Z1273⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6844 u46 46),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3270 63),(R Z7642 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z512,(R (R Z5012 u76 76) u102 102),Z512,Z512⟩,⟨(R u20 Z1408 20),(R (R Z6084 u44 44) u108 108),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2700,(R (R (R Z6987 u44 44) u94 94) u108 108),Z2700,Z2700⟩,⟨Z3604,(R Z7815 u116 116),Z3604,Z3604⟩⟩,⟨⟨(R u79 Z750 79),(R Z5188 u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z6408 u94 94),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z7177 u82 82) u94 94),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3830⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4490,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1096,(R Z5556 u102 102),Z1096,Z1096⟩,⟨Z2096,(R Z6745 u116 116),Z2096,Z2096⟩,⟨(R u127 Z3165 127),Z7360,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z353,(R Z4909 u76 76),Z353,Z353⟩,⟨Z1297,(R Z5815 u102 102),Z1297,Z1297⟩,⟨(R u49 Z2524 49),(R (R Z6877 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3327,(R (R Z7682 u46 46) u116 116),Z3327,Z3327⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z5041 u76 76) u106 106),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1471 u31 31),Z6166,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2768,(R Z7032 u46 46),Z2768,Z2768⟩,Z3644⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),Z5337,(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1801,(R (R Z6474 u44 44) u108 108),Z1801,Z1801⟩,⟨(R u113 Z2952 113),(R (R (R Z7222 u44 44) u82 82) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4116 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z967 u84 84),(R (R Z5383 u102 102) u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1874,Z6594,Z1874,Z1874⟩,⟨(R Z3015 u106 106),(R (R Z7253 u46 46) u82 82),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4735 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1165 88),(R (R Z5621 u102 102) u112 112),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2229,(R Z6775 u46 46),Z2229,Z2229⟩,⟨(R Z3227 u94 94),(R (R (R Z7439 u44 44) u94 94) u108 108),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z429,(R Z4950 u76 76),Z429,Z429⟩,⟨Z1341,Z5872,Z1341,Z1341⟩,⟨(R u49 Z2544 49),(R (R Z6913 u46 46) u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3465,Z7739,Z3465,Z3465⟩⟩,⟨⟨(R Z695 u46 46),(R Z5106 u102 102),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u32 Z1514 32),(R (R Z6222 u82 82) u116 116),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R Z2805 u102 102),(R (R Z7102 u44 44) u108 108),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4277 u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1044,Z5417,Z1044,Z1044⟩,⟨Z1934,(R (R Z6682 u44 44) u108 108),Z1934,Z1934⟩,⟨Z3068,(R (R (R Z7286 u44 44) u82 82) u108 108),Z3068,Z3068⟩⟩,⟨⟨Z272,Z4797,Z272,Z272⟩,⟨Z1239,Z5706,Z1239,Z1239⟩,⟨Z2338,(R Z6826 u116 116),Z2338,Z2338⟩,⟨(R u127 Z3256 127),(R (R (R Z7583 u44 44) u94 94) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z478,(R Z4981 u76 76),Z478,Z478⟩,⟨Z1389,Z6006,Z1389,Z1389⟩,⟨(R u113 Z2632 113),(R (R Z6941 u44 44) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3543,Z7768,Z3543,Z3543⟩⟩,⟨⟨(R u15 Z731 15),(R Z5153 u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6310,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2850 127),(R Z7159 u46 46),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4358,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1074,(R Z5525 u106 106),Z1074,Z1074⟩,⟨(R u104 Z2075 104),(R (R Z6726 u44 44) u108 108),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z3124,(R Z7332 u94 94),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z309 15),(R Z4864 u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1285,(R (R Z5792 u102 102) u112 112),Z1285,Z1285⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6851 u44 44) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7649 u116 116),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z5019 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u20 Z1414 20),Z6110,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u113 Z2727 113),Z6992,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3616,(R (R Z7836 u44 44) u108 108),Z3616,Z3616⟩⟩,⟨⟨Z758,Z5313,Z758,Z758⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z6432 u44 44) u108 108),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R Z7184 u46 46) u82 82),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3842⟩⟩,⟨⟨⟨Z174,Z4510,Z174,Z174⟩,⟨(R Z1102 u24 24),Z5564,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2121,(R Z6751 u82 82),Z2121,Z2121⟩,⟨Z3195,Z7375,Z3195,Z3195⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4917 u76 76) u112 112),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1301,(R Z5822 u106 106),Z1301,Z1301⟩,⟨(R u113 Z2528 113),(R Z6881 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3380,(R Z7689 u94 94),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z5053 u76 76) u112 112),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1493,(R Z6176 u82 82),Z1493,Z1493⟩,⟨Z2776,(R Z7043 u82 82),Z2776,Z2776⟩,Z3666⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5342,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1812,Z6492,Z1812,Z1812⟩,⟨(R u113 Z2958 113),(R Z7228 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4138,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z974 20),(R Z5387 u102 102),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1894,(R Z6618 u116 116),Z1894,Z1894⟩,⟨(R u63 Z3025 63),(R (R (R Z7260 u44 44) u82 82) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4747 u76 76) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1211 88),(R Z5648 u112 112),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨(R Z2238 u108 108),(R Z6782 u94 94),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3234 63),Z7444,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4959 u76 76) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1367 u31 31),(R Z5962 u82 82),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u49 Z2548 49),Z6919,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3493,(R (R Z7754 u44 44) u108 108),Z3493,Z3493⟩⟩,⟨⟨Z708,Z5113,Z708,Z708⟩,⟨Z1520,(R Z6232 u82 82),Z1520,Z1520⟩,⟨(R u63 Z2814 63),(R (R (R Z7123 u44 44) u94 94) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4284,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1049,(R Z5466 u106 106),Z1049,Z1049⟩,⟨Z1977,(R Z6700 u46 46),Z1977,Z1977⟩,⟨(R Z3094 u44 44),(R (R Z7290 u82 82) u116 116),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z284,(R Z4817 u102 102),Z284,Z284⟩,⟨Z1256,(R Z5758 u102 102),Z1256,Z1256⟩,⟨Z2345,(R (R (R Z6834 u44 44) u94 94) u108 108),Z2345,Z2345⟩,⟨(R u127 Z3260 127),(R (R (R Z7623 u44 44) u46 46) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z491,(R Z4989 u76 76),Z491,Z491⟩,⟨Z1394,(R Z6018 u116 116),Z1394,Z1394⟩,⟨(R u113 Z2636 113),Z6972,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3560,(R Z7794 u116 116),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z742 79),(R Z5163 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6330 u44 44) u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2870,(R (R Z7165 u44 44) u108 108),Z2870,Z2870⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4384,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1082,Z5531,Z1082,Z1082⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R Z6731 u82 82),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R u63 Z3140 63),(R Z7340 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4874 u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1289,(R (R Z5800 u102 102) u106 106),Z1289,Z1289⟩,⟨(R (R Z2478 u40 40) u46 46),(R Z6860 u116 116),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R (R Z3316 u96 96) u112 112),(R (R Z7662 u44 44) u108 108),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5026 u76 76) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1443 u76 76) u96 96),Z6132,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u113 Z2738 113),(R Z7006 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3620,(R (R (R (R Z7843 u44 44) u46 46) u108 108) u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z762 15),Z5327,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1785,(R Z6450 u94 94),Z1785,Z1785⟩,⟨(R u49 Z2927 49),(R Z7190 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3849⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4580,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R Z1127 u82 82) u94 94),(R Z5581 u112 112),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R Z2133 u106 106),(R Z6755 u82 82),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3201 u46 46),(R (R (R Z7388 u44 44) u46 46) u108 108),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4937 u76 76),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1305,(R Z5842 u106 106),Z1305,Z1305⟩,⟨(R u113 Z2532 113),Z6891,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3397,(R Z7695 u94 94),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z647 79),Z5074,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1497 u94 94),(R (R Z6192 u82 82) u94 94),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2781,(R Z7052 u82 82),Z2781,Z2781⟩,Z3680⟩,⟨⟨(R u20 Z875 20),(R Z5354 u102 102),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1817,(R Z6528 u94 94),Z1817,Z1817⟩,⟨Z2981,(R Z7236 u82 82),Z2981,Z2981⟩,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4062 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z960,Z5362,Z960,Z960⟩,⟨Z1834,(R Z6554 u46 46),Z1834,Z1834⟩,⟨Z2998,(R (R (R Z7245 u82 82) u94 94) u116 116),Z2998,Z2998⟩⟩,⟨⟨(R u1 Z201 1),Z4674,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1153 u24 24) u31 31),Z5586,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2146,(R Z6762 u82 82),Z2146,Z2146⟩,⟨Z3214,(R Z7394 u46 46),Z3214,Z3214⟩⟩,⟨⟨(R u104 Z397 104),(R (R Z4943 u76 76) u102 102),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1318,(R Z5853 u112 112),Z1318,Z1318⟩,⟨(R u113 Z2537 113),(R Z6901 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3420,(R (R (R (R Z7724 u44 44) u94 94) u108 108) u116 116),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z659 79),(R Z5084 u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u32 Z1504 32),(R Z6202 u82 82),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2794,(R Z7064 u46 46),Z2794,Z2794⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4182,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z985 20),(R (R Z5399 u106 106) u112 112),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R Z1918 u102 102),(R Z6662 u116 116),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z3050 127),(R Z7270 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z261,(R Z4764 u112 112),Z261,Z261⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u96 96),(R (R Z5676 u102 102) u112 112),(R (R u88 (R Z1230 u84 84) 88) u96 96),(R (R u88 (R Z1230 u84 84) 88) u96 96)⟩,⟨(R Z2319 u46 46),Z6791,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u127 Z3249 127),(R (R (R Z7480 u44 44) u108 108) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4969 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1376,Z5982,Z1376,Z1376⟩,⟨(R u113 Z2573 113),(R Z6928 u46 46),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3521,(R (R Z7761 u44 44) u108 108),Z3521,Z3521⟩⟩,⟨⟨(R Z720 u94 94),(R Z5134 u112 112),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u32 Z1622 32),Z6272,(R u32 Z1622 32),(R u32 Z1622 32)⟩,⟨(R u127 Z2834 127),(R Z7133 u46 46),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3760⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4310,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1058,(R Z5503 u112 112),Z1058,Z1058⟩,⟨(R u104 Z2007 104),(R Z6714 u82 82),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z3110,Z7299,Z3110,Z3110⟩⟩,⟨⟨(R Z296 u102 102),Z4824,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1265,(R Z5771 u106 106),Z1265,Z1265⟩,⟨(R (R Z2399 u102 102) u106 106),Z6840,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3267 63),(R (R (R Z7638 u44 44) u94 94) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4998 u76 76) u112 112),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u32 (R u20 Z1405 20) 32),(R Z6036 u82 82),(R u32 (R u20 Z1405 20) 32),(R u32 (R u20 Z1405 20) 32)⟩,⟨(R u20 Z2666 20),Z6980,(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3598,(R (R Z7810 u44 44) u108 108),Z3598,Z3598⟩⟩,⟨⟨(R u79 Z747 79),(R Z5175 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1735,Z6346,Z1735,Z1735⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7173 u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3823⟩⟩,⟨⟨⟨Z139,Z4466,Z139,Z139⟩,⟨Z1093,(R (R Z5552 u102 102) u106 106),Z1093,Z1093⟩,⟨Z2090,Z6740,Z2090,Z2090⟩,⟨(R u127 Z3162 127),Z7356,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4905 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1294,(R (R Z5812 u102 102) u112 112),Z1294,Z1294⟩,⟨(R u49 Z2518 49),(R (R (R Z6874 u44 44) u46 46) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3324,(R (R (R Z7679 u44 44) u108 108) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R Z588 u44 44),(R (R (R Z5038 u76 76) u106 106) u112 112),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1452,(R Z6158 u116 116),Z1452,Z1452⟩,⟨Z2750,(R (R (R Z7028 u44 44) u108 108) u116 116),Z2750,Z2750⟩,⟨Z3639,(R (R Z7849 u46 46) u116 116),Z3639,Z3639⟩⟩,⟨⟨(R u15 Z767 15),(R Z5333 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1798,Z6464,Z1798,Z1798⟩,⟨(R u113 Z2943 113),(R (R Z7199 u82 82) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4084 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z964 u84 84),Z5379,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1868 u108 108) u116 116),Z6568,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z3009,(R Z7249 u82 82),Z3009,Z3009⟩⟩,⟨⟨(R u1 Z213 1),(R Z4710 u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 Z1159 88),(R Z5608 u102 102),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2204,(R Z6768 u94 94),Z2204,Z2204⟩,⟨Z3224,Z7426,Z3224,Z3224⟩⟩,⟨⟨(R u1 Z414 1),(R Z4947 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5869 u112 112),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2541,(R Z6907 u82 82),Z2541,Z2541⟩,⟨Z3452,(R (R Z7728 u46 46) u94 94),Z3452,Z3452⟩⟩,⟨⟨Z683,(R Z5098 u112 112),Z683,Z683⟩,⟨(R u32 Z1511 32),(R (R (R Z6214 u44 44) u82 82) u108 108),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R Z2802 u102 102),(R Z7096 u94 94),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4262,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u20 Z995 20) u24 24),(R Z5412 u112 112),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z1923,(R (R (R Z6676 u44 44) u46 46) u108 108),Z1923,Z1923⟩,⟨(R u127 Z3061 127),(R (R (R (R Z7283 u44 44) u46 46) u82 82) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z268,Z4789,Z268,Z268⟩,⟨(R (R u88 (R Z1234 u84 84) 88) u96 96),(R Z5694 u112 112),(R (R u88 (R Z1234 u84 84) 88) u96 96),(R (R u88 (R Z1234 u84 84) 88) u96 96)⟩,⟨Z2328,(R Z6818 u94 94),Z2328,Z2328⟩,⟨(R u127 Z3253 127),(R Z7567 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z471,(R Z4976 u76 76),Z471,Z471⟩,⟨Z1383,Z5992,Z1383,Z1383⟩,⟨(R u49 Z2597 49),Z6934,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3528,(R Z7765 u46 46),Z3528,Z3528⟩⟩,⟨⟨(R u15 Z726 15),(R Z5148 u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u32 (R (R Z1630 u24 24) u31 31) 32),Z6292,(R u32 (R (R Z1630 u24 24) u31 31) 32),(R u32 (R (R Z1630 u24 24) u31 31) 32)⟩,⟨(R u127 Z2846 127),(R Z7148 u46 46),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4334 u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1070,(R Z5514 u106 106),Z1070,Z1070⟩,⟨(R u104 Z2062 104),Z6721,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R (R Z3121 u108 108) u116 116),Z7324,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z302 15),Z4848,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1280,(R Z5784 u112 112),Z1280,Z1280⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6845 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 (R u32 Z3271 32) 63),Z7644,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z5014 u76 76) u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u32 (R u20 Z1411 20) 32),(R Z6090 u116 116),(R u32 (R u20 Z1411 20) 32),(R u32 (R u20 Z1411 20) 32)⟩,⟨(R u49 Z2706 49),(R (R Z6988 u46 46) u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3613,(R (R (R Z7833 u44 44) u46 46) u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z751 79),(R Z5189 u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1760 u102 102) u106 106),Z6410,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u104 Z2899 104),(R Z7178 u82 82),(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3831⟩⟩,⟨⟨⟨Z159,(R Z4498 u112 112),Z159,Z159⟩,⟨(R Z1098 u24 24),(R Z5557 u102 102),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2102,Z6747,Z2102,Z2102⟩,⟨(R u127 Z3166 127),Z7361,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4911 u76 76),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1298,(R Z5816 u102 102),Z1298,Z1298⟩,⟨(R u113 Z2525 113),(R (R Z6878 u46 46) u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3372,(R Z7683 u46 46),Z3372,Z3372⟩⟩,⟨⟨Z618,(R (R Z5047 u76 76) u112 112),Z618,Z618⟩,⟨Z1490,Z6168,Z1490,Z1490⟩,⟨Z2769,(R Z7034 u116 116),Z2769,Z2769⟩,Z3649⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5338,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1808,(R (R Z6476 u44 44) u108 108),Z1808,Z1808⟩,⟨(R u113 Z2953 113),(R (R Z7224 u82 82) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4126,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z969,(R Z5384 u102 102),Z969,Z969⟩,⟨Z1875,Z6596,Z1875,Z1875⟩,⟨(R Z3016 u106 106),(R (R Z7254 u82 82) u116 116),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4738 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1168,(R Z5623 u102 102),Z1168,Z1168⟩,⟨Z2235,(R Z6776 u116 116),Z2235,Z2235⟩,⟨(R Z3228 u94 94),(R (R Z7440 u46 46) u94 94),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4951 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1355,Z5915,Z1355,Z1355⟩,⟨(R u49 Z2545 49),(R (R Z6914 u82 82) u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3467,Z7740,Z3467,Z3467⟩⟩,⟨⟨Z702,(R Z5108 u106 106),Z702,Z702⟩,⟨(R u32 Z1515 32),(R Z6226 u82 82),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2806,Z7106,Z2806,Z2806⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4278 u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1045,Z5419,Z1045,Z1045⟩,⟨Z1943,(R (R Z6684 u44 44) u108 108),Z1943,Z1943⟩,⟨Z3071,(R (R (R Z7287 u46 46) u82 82) u116 116),Z3071,Z3071⟩⟩,⟨⟨Z273,Z4799,Z273,Z273⟩,⟨Z1242,Z5707,Z1242,Z1242⟩,⟨Z2342,Z6827,Z2342,Z2342⟩,⟨(R u127 Z3257 127),(R Z7587 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z483,(R (R Z4982 u76 76) u102 102),Z483,Z483⟩,⟨Z1390,(R (R Z6010 u44 44) u108 108),Z1390,Z1390⟩,⟨(R u113 Z2633 113),(R Z6942 u46 46),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3553,(R (R (R Z7788 u44 44) u108 108) u116 116),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z732 15),Z5156,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6312,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2852 127),(R Z7160 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4362,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1075,(R Z5528 u112 112),Z1075,Z1075⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u112 112),(R Z6727 u46 46),(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112)⟩,⟨(R u63 Z3127 63),Z7333,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4867,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1286,(R (R Z5796 u102 102) u106 106),Z1286,Z1286⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6854,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3291 127),Z7650,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z5020 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1424,Z6112,Z1424,Z1424⟩,⟨(R u113 Z2731 113),(R (R Z6996 u44 44) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3617,(R (R Z7837 u46 46) u116 116),Z3617,Z3617⟩⟩,⟨⟨(R u15 Z759 15),Z5315,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1765,(R Z6438 u116 116),Z1765,Z1765⟩,⟨Z2912,(R (R Z7185 u82 82) u116 116),Z2912,Z2912⟩,Z3845⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4564 u106 106),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 Z1105 88),(R Z5566 u106 106),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2122,(R Z6752 u82 82),Z2122,Z2122⟩,⟨(R Z3198 u46 46),(R (R Z7383 u44 44) u108 108),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4918 u76 76),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1302,(R Z5832 u112 112),Z1302,Z1302⟩,⟨(R u113 Z2529 113),(R Z6882 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3392,(R (R (R Z7692 u44 44) u94 94) u108 108),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z634 15),(R Z5054 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1494 u94 94),(R Z6182 u82 82),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2777,(R Z7047 u82 82),Z2777,Z2777⟩,Z3668⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5348 u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1813,(R (R (R Z6514 u44 44) u94 94) u108 108),Z1813,Z1813⟩,⟨Z2961,(R (R (R Z7233 u44 44) u82 82) u108 108),Z2961,Z2961⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4142,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z978 20),(R Z5388 u102 102),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1896,Z6628,Z1896,Z1896⟩,⟨(R u63 Z3036 63),(R (R Z7262 u82 82) u116 116),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4749 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 Z1212 88),(R Z5665 u106 106),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R Z2240 u108 108),Z6783,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3238 63),(R (R Z7448 u44 44) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4962 u76 76) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1369,(R Z5964 u82 82),Z1369,Z1369⟩,⟨(R u49 Z2549 49),Z6920,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3495,(R Z7755 u46 46),Z3495,Z3495⟩⟩,⟨⟨Z710,Z5114,Z710,Z710⟩,⟨Z1525,Z6248,Z1525,Z1525⟩,⟨(R u63 Z2815 63),(R (R Z7125 u94 94) u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4290,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1051,(R Z5469 u112 112),Z1051,Z1051⟩,⟨(R Z2001 u40 40),(R Z6702 u116 116),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z3095 u44 44),(R (R Z7291 u82 82) u116 116),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z287,(R Z4819 u106 106),Z287,Z287⟩,⟨Z1259,(R Z5759 u102 102),Z1259,Z1259⟩,⟨Z2347,(R (R Z6835 u46 46) u94 94),Z2347,Z2347⟩,⟨(R u127 Z3261 127),(R (R (R Z7624 u44 44) u108 108) u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z502,(R Z4990 u76 76),Z502,Z502⟩,⟨(R u32 (R u20 Z1399 20) 32),Z6022,(R u32 (R u20 Z1399 20) 32),(R u32 (R u20 Z1399 20) 32)⟩,⟨(R Z2645 u116 116),Z6974,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3572,(R Z7795 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z743 79),(R Z5164 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6334 u46 46),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2881 u24 24),(R (R Z7166 u44 44) u108 108),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4410,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1083,(R Z5544 u106 106),Z1083,Z1083⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u112 112),Z6732,(R (R u104 (R Z2082 u102 102) 104) u112 112),(R (R u104 (R Z2082 u102 102) 104) u112 112)⟩,⟨(R u127 Z3151 127),Z7341,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4879 u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1290,(R (R Z5801 u102 102) u106 106),Z1290,Z1290⟩,⟨(R (R Z2479 u40 40) u44 44),Z6861,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3317,(R Z7663 u46 46),Z3317,Z3317⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5027 u76 76) u102 102),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1444 u76 76) u84 84),Z6136,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2739 113),(R (R Z7011 u44 44) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3632,(R (R (R Z7844 u44 44) u46 46) u108 108),Z3632,Z3632⟩⟩,⟨⟨(R u15 Z763 15),Z5328,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1786,(R Z6452 u94 94),Z1786,Z1786⟩,⟨(R u49 Z2930 49),(R (R Z7191 u82 82) u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4584,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1129,(R Z5582 u112 112),Z1129,Z1129⟩,⟨(R Z2134 u106 106),(R Z6756 u82 82),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3203 u46 46),(R (R (R Z7389 u44 44) u108 108) u116 116),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4938 u76 76),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1306,(R (R Z5843 u106 106) u112 112),Z1306,Z1306⟩,⟨(R u113 Z2533 113),Z6893,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3399,(R (R Z7702 u94 94) u116 116),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z648 79),Z5076,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1499,(R Z6194 u82 82),Z1499,Z1499⟩,⟨Z2783,Z7058,Z2783,Z2783⟩,Z3682⟩,⟨⟨Z889,(R Z5356 u106 106),Z889,Z889⟩,⟨Z1818,Z6538,Z1818,Z1818⟩,⟨Z2989,(R Z7237 u82 82),Z2989,Z2989⟩,Z4002⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28094 ok28094)
