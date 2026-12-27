import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s30387 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293529) (lf 57349) (lf 57349)) (node (lf 1466531) (lf 113261375242286) (lf 1466531) (lf 1466531)) (node (lf 16040714439) (lf 1004413778718703654) (lf 16040714439) (lf 16040714439)) (node (lf 17248952557) (lf 9002893890470824935436) (lf 17248952557) (lf 17248952557))) (node (node (lf 9731907717) (lf 837759151358033948) (lf 9731907717) (lf 9731907717)) (node (lf 96218744414351) (lf 1135024762163740748) (lf 96218744414351) (lf 96218744414351)) (node (lf 990909030104334484) (lf 122608700391484) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 113643749955258445950943288) (lf 107756703318052) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10805715085) (lf 85771570872336) (lf 10805715085) (lf 10805715085)) (node (lf 4362543129) (lf 891787499385962504) (lf 4362543129) (lf 4362543129)) (node (lf 778327) (lf 8559919828922833928200) (lf 778327) (lf 778327)) (node (lf 2105535) (lf 990883183661121574) (lf 2105535) (lf 2105535))) (node (node (lf 14698111115) (lf 119852807847960) (lf 14698111115) (lf 14698111115)) (node (lf 14295801989) (lf 882786897200971796) (lf 14295801989) (lf 14295801989)) (node (lf 13282196226605860044900) (lf 909801896486076424) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162411) (lf 8560235103986494619698) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1204359) (lf 3342691) (lf 1204359) (lf 1204359)) (node (lf 3825524773) (lf 1116992771199696950) (lf 3825524773) (lf 3825524773)) (node (lf 102158438020456222074355730) (lf 12818284592) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880243) (lf 882786895388770324) (lf 16577880243) (lf 16577880243))) (node (node (lf 11476885643) (lf 1080971125167358006) (lf 11476885643) (lf 11476885643)) (node (lf 7583703057) (lf 8043744303011894837332) (lf 7583703057) (lf 7583703057)) (node (lf 5839167513) (lf 1062972120760156228) (lf 5839167513) (lf 5839167513)) (node (lf 8389615675) (lf 882806686598234148) (lf 8389615675) (lf 8389615675))) (node (node (lf 12013756563) (lf 9664299024) (lf 12013756563) (lf 12013756563)) (node (lf 1126004372998078634) (lf 860268902083624972) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1876163) (lf 74770817515528) (lf 1876163) (lf 1876163)) (node (lf 8658034753) (lf 1044932977064558640) (lf 8658034753) (lf 8658034753))) (node (node (lf 88521223348365) (lf 1135024762163740696) (lf 88521223348365) (lf 88521223348365)) (node (lf 118211393151111) (lf 1062972117538930708) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943787) (lf 9002956938666584981512) (lf 16040943787) (lf 16040943787)) (node (lf 3506487) (lf 945863679390810172) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2483200005) (lf 3228021) (lf 2483200005) (lf 2483200005)) (node (lf 7046897713) (lf 131953878499386) (lf 7046897713) (lf 7046897713)) (node (lf 1744981) (lf 129757338239024) (lf 1744981) (lf 1744981)) (node (lf 139104664576213) (lf 7453367392674450538516) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 9731940491) (lf 1135012670153392192) (lf 9731940491) (lf 9731940491)) (node (lf 16443138197) (lf 131956025983066) (lf 16443138197) (lf 16443138197)) (node (lf 138003407855819) (lf 1004418179181199434) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329366109) (lf 1098986069003108388) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537312389) (lf 864776894657298456) (lf 10537312389) (lf 10537312389)) (node (lf 516143) (lf 891789698409218060) (lf 516143) (lf 516143)) (node (lf 7047258181) (lf 7231889363602151653384) (lf 7047258181) (lf 7047258181)) (node (lf 3326211) (lf 134148203708464) (lf 3326211) (lf 3326211))) (node (node (lf 1319067) (lf 9150422815860589019164) (lf 1319067) (lf 1319067)) (node (lf 58829979639883) (lf 107764957872164) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980484325) (lf 1062926485121433612) (lf 16980484325) (lf 16980484325)) (node (lf 3506497) (lf 1098999263142838332) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9597689991) (lf 3408255) (lf 9597689991) (lf 9597689991)) (node (lf 129205167055019) (lf 119859653066816) (lf 129205167055019) (lf 129205167055019)) (node (lf 7852433429) (lf 882806688410271800) (lf 7852433429) (lf 7852433429)) (node (lf 7986667575) (lf 9003056024455457079316) (lf 7986667575) (lf 7986667575))) (node (node (lf 11745222795) (lf 16107462768) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669479) (lf 105012487553032) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718556701) (lf 1099000918718709842) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153060609606975724) (lf 765703199339659302) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1677893641) (lf 12214255640) (lf 1677893641) (lf 1677893641)) (node (lf 565315) (lf 1099000914021089292) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 7305712368694143107080) (lf 7047274567) (lf 7047274567)) (node (lf 3326229) (lf 1044956066809086000) (lf 3326229) (lf 3326229))) (node (node (lf 2214830105) (lf 138548935098396) (lf 2214830105) (lf 2214830105)) (node (lf 59929625469003) (lf 127550328922148) (lf 59929625469003) (lf 59929625469003)) (node (lf 1974385) (lf 7748461250260765179916) (lf 1974385) (lf 1974385)) (node (lf 3244363) (lf 8707854102468317904964) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 548869) (lf 3490139) (lf 548869) (lf 548869)) (node (lf 30239724199943) (lf 117659421818926) (lf 30239724199943) (lf 30239724199943)) (node (lf 16174932113) (lf 1004423674323501094) (lf 16174932113) (lf 16174932113)) (node (lf 7986913395) (lf 8117477196528920117260) (lf 7986913395) (lf 7986913395))) (node (node (lf 1812045835) (lf 10940022812) (lf 1812045835) (lf 1812045835)) (node (lf 1071961176664260774) (lf 16643981388) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1761367) (lf 127558314950716) (lf 1761367) (lf 1761367)) (node (lf 141303956283625) (lf 120952453464100) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1543675923) (lf 95667175669776) (lf 1543675923) (lf 1543675923)) (node (lf 12953526455) (lf 945830694914506760) (lf 12953526455) (lf 12953526455)) (node (lf 1827023) (lf 666607514862911496) (lf 1827023) (lf 1827023)) (node (lf 2056383) (lf 8560172046994641551398) (lf 2056383) (lf 2056383))) (node (node (lf 33537051025429) (lf 954876376337989656) (lf 33537051025429) (lf 33537051025429)) (node (lf 12027736550504854511682) (lf 909832138022010900) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16712016101) (lf 1098953083654209544) (lf 16712016101) (lf 16712016101)) (node (lf 3359023) (lf 9003056040948131495986) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1335435) (lf 3244397) (lf 1335435) (lf 1335435)) (node (lf 3288653833) (lf 119858981978166) (lf 3288653833) (lf 3288653833)) (node (lf 133605361361107) (lf 108858027065392) (lf 133605361361107) (lf 133605361361107)) (node (lf 9224480056519836713138) (lf 8707610881700160389140) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1155085) (lf 12483584058) (lf 1155085) (lf 1155085)) (node (lf 11289668611578869858322) (lf 119860995244116) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 189121772027928) (lf 1004413780866187334) (lf 189121772027928) (lf 189121772027928)) (node (lf 16980599003) (lf 1098979471933243428) (lf 16980599003) (lf 16980599003))) (node (node (lf 1220629) (lf 7896161305839299887120) (lf 1220629) (lf 1220629)) (node (lf 35738222026781) (lf 76972189581324) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892547) (lf 990866690986508296) (lf 1892547) (lf 1892547)) (node (lf 17249050817) (lf 909828284765110320) (lf 17249050817) (lf 17249050817))) (node (node (lf 720662262378037388) (lf 16643981336) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13356277897) (lf 122606686879780) (lf 13356277897) (lf 13356277897)) (node (lf 9224444023324234301610) (lf 666609713080860684) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440955) (lf 1098986069003108412) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 9298276008120105762874) (lf 1400875) (lf 1400875)) (node (lf 5704933397) (lf 860288695843356722) (lf 5704933397) (lf 5704933397)) (node (lf 139104933028053) (lf 8707745989688981749780) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10537279629) (lf 1597516) (lf 10537279629) (lf 10537279629)) (node (lf 134152768077972) (lf 136355548954736) (lf 134152768077972) (lf 134152768077972)) (node (lf 9224371956933029675162) (lf 1044946171204460618) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658419804) (lf 945866977925742628) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1237015) (lf 963856087935844376) (lf 1237015) (lf 1237015)) (node (lf 1564847) (lf 1004413776973873164) (lf 1564847) (lf 1564847)) (node (lf 7315693605) (lf 74770817613832) (lf 7315693605) (lf 7315693605)) (node (lf 3178765) (lf 1044942872669356080) (lf 3178765) (lf 3178765))) (node (node (lf 1826977) (lf 9150449837458353291292) (lf 1826977) (lf 1826977)) (node (lf 99740291233316286277107722) (lf 108858027065380) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584210991) (lf 828739301008605196) (lf 7584210991) (lf 7584210991)) (node (lf 3195205) (lf 8560181070686570725444) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208351879) (lf 837759150552727568) (lf 11208351879) (lf 11208351879)) (node (lf 1933482) (lf 9150666030031676768320) (lf 1933482) (lf 1933482)) (node (lf 64327135043605) (lf 1004411580903374904) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130743) (lf 882796790993436708) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892968591) (lf 16912769148) (lf 13892968591) (lf 13892968591)) (node (lf 7010591510958326464662) (lf 1004393985495842824) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12839492372788973043740) (lf 1062972122370768988) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1153060609204256988) (lf 801731996492890150) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1946378251) (lf 981886979388424216) (lf 1946378251) (lf 1946378251)) (node (lf 1614019) (lf 1004393986301149204) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 8560090965708674318344) (lf 16040927463) (lf 16040927463)) (node (lf 3522845) (lf 1099005860212703280) (lf 3522845) (lf 3522845))) (node (node (lf 4362346521) (lf 7822257252446690033710) (lf 4362346521) (lf 4362346521)) (node (lf 51132458639373) (lf 129757338239012) (lf 51132458639373) (lf 51132458639373)) (node (lf 70926084186161) (lf 891789696731414540) (lf 70926084186161) (lf 70926084186161)) (node (lf 3457359) (lf 9003074065242245660740) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 286739) (lf 3277149) (lf 286739) (lf 286739)) (node (lf 127005338427527) (lf 7822257256844736544822) (lf 127005338427527) (lf 127005338427527)) (node (lf 50033618231379) (lf 93464864096298) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986896947) (lf 8707854071681992327180) (lf 7986896947) (lf 7986896947))) (node (node (lf 2885902347) (lf 1135014318951071772) (lf 2885902347) (lf 2885902347)) (node (lf 4362477615) (lf 9150539936938691559502) (lf 4362477615) (lf 4362477615)) (node (lf 118211661586583) (lf 1004413780731969604) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410315284712) (lf 882803388063301668) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 3422773267) (lf 102264245534736) (lf 3422773267) (lf 3422773267)) (node (lf 1531963) (lf 1044909887320481800) (lf 1531963) (lf 1531963)) (node (lf 876647) (lf 7231790284410349322248) (lf 876647) (lf 876647)) (node (lf 1958111) (lf 8117477210822571278374) (lf 1958111) (lf 1958111))) (node (node (lf 51131384569877) (lf 963886874261880856) (lf 51131384569877) (lf 51131384569877)) (node (lf 98531217821735768159698950) (lf 1004418175557320724) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742795) (lf 8560172030501967134728) (lf 7315742795) (lf 7315742795)) (node (lf 3162419) (lf 8117450199120411656248) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1089541) (lf 3375473) (lf 1089541) (lf 1089541)) (node (lf 7046750217) (lf 105565599039546) (lf 7046750217) (lf 7046750217)) (node (lf 120410953375891) (lf 115461539381296) (lf 120410953375891) (lf 120410953375891)) (node (lf 13724936103172250681444) (lf 909808493555744788) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 42333143965709) (lf 927847087293972544) (lf 42333143965709) (lf 42333143965709)) (node (lf 12282388627) (lf 138552693194836) (lf 12282388627) (lf 12282388627)) (node (lf 51133398278219) (lf 1004423676470984774) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250203) (lf 129749620326436) (lf 16846250203) (lf 16846250203))) (node (node (lf 83418980732527781374738436) (lf 117657408552976) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1423172670715281436) (lf 765688908842614796) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1925283) (lf 747672308155727880) (lf 1925283) (lf 1925283)) (node (lf 1157563659344281792) (lf 1062950674377408560) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 990878240020267148) (lf 6862972507520915324956) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1908933) (lf 14965669924) (lf 1908933) (lf 1908933)) (node (lf 68727060930637) (lf 76969035464716) (lf 68727060930637) (lf 68727060930637)) (node (lf 3244349) (lf 945866977925742652) (lf 3244349) (lf 3244349)))) (node (node (node (lf 13221666949) (lf 3187075) (lf 13221666949) (lf 13221666949)) (node (lf 10994736874783047434250) (lf 113262583201856) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 64327135158341) (lf 1004411580500721714) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712114389) (lf 8560199058696801173524) (lf 16712114389) (lf 16712114389))) (node (node (lf 3154255887) (lf 1080977173353726030) (lf 3154255887) (lf 3154255887)) (node (lf 30239992635415) (lf 105012756471820) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398294605) (lf 1099000918181838922) (lf 51133398294605) (lf 51133398294605)) (node (lf 139105067245805) (lf 1098989367538040868) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12282159251) (lf 1116978477548142616) (lf 12282159251) (lf 12282159251)) (node (lf 96718788228421268288176160) (lf 990868890211549196) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15906709733) (lf 945830694041813000) (lf 15906709733) (lf 15906709733)) (node (lf 3375377) (lf 945866977925742640) (lf 3375377) (lf 3375377))) (node (node (lf 1826971) (lf 8855392004271011168284) (lf 1826971) (lf 1826971)) (node (lf 1053962173398212802) (lf 122609103093796) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194319) (lf 909804095509233676) (lf 16175194319) (lf 16175194319)) (node (lf 3342661) (lf 8560199085085080240196) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13356032135) (lf 107214597963800) (lf 13356032135) (lf 13356032135)) (node (lf 1933452) (lf 981897974504865868) (lf 1933452) (lf 1933452)) (node (lf 134704470319301) (lf 1004418177973239864) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577781943) (lf 1062940778772611108) (lf 16577781943) (lf 16577781943))) (node (node (lf 26939175837705) (lf 864770297587499024) (lf 26939175837705) (lf 26939175837705)) (node (lf 9076653868811560468630) (lf 122604673695752) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103053717661) (lf 1099005860212703327) (lf 139103053717661) (lf 139103053717661)) (node (lf 1007711) (lf 909818389160394790) (lf 1007711) (lf 1007711))) (node (node (lf 85232590957988797898440714) (lf 963875879145439256) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1613893) (lf 122605479002132) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 7305739390291907379208) (lf 16040911047) (lf 16040911047)) (node (lf 3522847) (lf 7748524321546269409330) (lf 3522847) (lf 3522847))) (node (node (lf 12953329809) (lf 7822284274044454305838) (lf 12953329809) (lf 12953329809)) (node (lf 12249124504285601153036) (lf 1004396186532397094) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 13577380161132323242032) (lf 1062926485121630220) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3195219) (lf 8707854105766852788298) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1204357) (lf 3162467) (lf 1204357) (lf 1204357)) (node (lf 1035923583015338118) (lf 105565330604086) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 102158438020456222141603906) (lf 945849386612178986) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846332147) (lf 81367081975828) (lf 16846332147) (lf 16846332147))) (node (node (lf 11476770955) (lf 878307492667850806) (lf 11476770955) (lf 11476770955)) (node (lf 62126769446959) (lf 9150566958536455831630) (lf 62126769446959) (lf 62126769446959)) (node (lf 1108007568553951382) (lf 1004423676336767044) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153058410315186360) (lf 990889780730806308) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12013707411) (lf 105562780467216) (lf 12013707411) (lf 12013707411)) (node (lf 102816351084699) (lf 1062924286098661384) (lf 102816351084699) (lf 102816351084699)) (node (lf 106994141370981130044981282) (lf 747672307484622856) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067577) (lf 8560280133385698639910) (lf 8658067577) (lf 8658067577))) (node (node (lf 85837127663781805736280076) (lf 1135023662652096536) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15503909063) (lf 1044916484390510612) (lf 15503909063) (lf 15503909063)) (node (lf 16846266603) (lf 8560199052099731406856) (lf 16846266603) (lf 16846266603)) (node (lf 3326259) (lf 8560235107285029503032) (lf 3326259) (lf 3326259)))) (node (node (node (lf 4630585349) (lf 3506545) (lf 4630585349) (lf 4630585349)) (node (lf 3825508361) (lf 113262180548666) (lf 3825508361) (lf 3825508361)) (node (lf 8043744303020015894674) (lf 122610311200816) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13724936103172250566740) (lf 1098959680723877908) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 9887797105876965343236) (lf 12885450816) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16308920467) (lf 131955757547606) (lf 16308920467) (lf 16308920467)) (node (lf 121510733439179) (lf 1062958370959122502) (lf 121510733439179) (lf 121510733439179)) (node (lf 2072701) (lf 945863679390810148) (lf 2072701) (lf 2072701))) (node (node (lf 10182981046451145187332) (lf 136349106503696) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1564735) (lf 828739303625916428) (lf 1564735) (lf 1564735)) (node (lf 8929278100447367282850) (lf 8117315064743311228936) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260675) (lf 111055640952880) (lf 3260675) (lf 3260675))) (node (node (lf 778267) (lf 7822239228152575868956) (lf 778267) (lf 778267)) (node (lf 50033081294923) (lf 101161445556260) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175177963) (lf 909804095509135372) (lf 16175177963) (lf 16175177963)) (node (lf 3375425) (lf 990907372917112892) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4764803079) (lf 3416479) (lf 4764803079) (lf 4764803079)) (node (lf 15772016811) (lf 9150539929242110165056) (lf 15772016811) (lf 15772016811)) (node (lf 7852499029) (lf 1044957721042681906) (lf 7852499029) (lf 7852499029)) (node (lf 16443547861) (lf 9002956945263654748180) (lf 16443547861) (lf 16443547861))) (node (node (lf 5301985295) (lf 14362632278) (lf 5301985295) (lf 5301985295)) (node (lf 101717107957927) (lf 630578720997998600) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398229021) (lf 1044957723190165586) (lf 51133398229021) (lf 51133398229021)) (node (lf 141304224719069) (lf 1062970465587003428) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14429905047) (lf 11677319192) (lf 14429905047) (lf 14429905047)) (node (lf 1153027620231119008) (lf 1044957718492545036) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15906676933) (lf 1098953083654111240) (lf 15906676933) (lf 15906676933)) (node (lf 3178773) (lf 1098989367538040880) (lf 3178773) (lf 3178773))) (node (node (lf 1564815) (lf 119857237147676) (lf 1564815) (lf 1564815)) (node (lf 8634058124478159274122) (lf 120959097602084) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911055) (lf 1062926485121531916) (lf 16040911055) (lf 16040911055)) (node (lf 3260743) (lf 8560235113882099269700) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1677795333) (lf 1597464) (lf 1677795333) (lf 1677795333)) (node (lf 61026049810471) (lf 14227767372) (lf 61026049810471) (lf 61026049810471)) (node (lf 121510330671253) (lf 1044957721445335096) (lf 121510330671253) (lf 121510330671253)) (node (lf 8658034805) (lf 882798990016725028) (lf 8658034805) (lf 8658034805))) (node (node (lf 9731956877) (lf 1080943082922508304) (lf 9731956877) (lf 9731956877)) (node (lf 66524816023607) (lf 828737104602660872) (lf 66524816023607) (lf 66524816023607)) (node (lf 1135028616763703452) (lf 630578717843881992) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2105595) (lf 7231925408891845099558) (lf 2105595) (lf 2105595))) (node (node (lf 14698127515) (lf 1116998268757737496) (lf 14698127515) (lf 14698127515)) (node (lf 11953940561512599404548) (lf 860288693830090772) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15503777959) (lf 8560117987306438590472) (lf 15503777959) (lf 15503777959)) (node (lf 3260709) (lf 7748542335944778924082) (lf 3260709) (lf 3260709))) (node (node (lf 352291) (lf 9298023799943902789678) (lf 352291) (lf 352291)) (node (lf 12322920488879339913230) (lf 882796792805621798) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194349) (lf 7748515293456293724172) (lf 16175194349) (lf 16175194349)) (node (lf 3178841) (lf 9003056064037875679324) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 90117) (lf 3391835) (lf 90117) (lf 90117)) (node (lf 1315106069256880132) (lf 116559910174766) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8781650092016033906830) (lf 945847187588923430) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248952553) (lf 7453376395475658784780) (lf 17248952553) (lf 17248952553))) (node (node (lf 79174032212100) (lf 864780749122306076) (lf 79174032212100) (lf 79174032212100)) (node (lf 131403384971431) (lf 14630469708) (lf 131403384971431) (lf 131403384971431)) (node (lf 1098999269653364884) (lf 122608834625596) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905775554793) (lf 108856349163556) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10805715081) (lf 9297861653864642740240) (lf 10805715081) (lf 10805715081)) (node (lf 8120705081) (lf 1004411577682149384) (lf 8120705081) (lf 8120705081)) (node (lf 778319) (lf 8707493781512778776584) (lf 778319) (lf 778319)) (node (lf 2056439) (lf 1044926379994873894) (lf 2056439) (lf 2056439))) (node (node (lf 14698373275) (lf 622616) (lf 14698373275) (lf 14698373275)) (node (lf 1026937276495052932) (lf 1004410478975811604) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16175145191) (lf 990866690986704904) (lf 16175145191) (lf 16175145191)) (node (lf 3244331) (lf 9002956961756329164850) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335431) (lf 3178857) (lf 1335431) (lf 1335431)) (node (lf 2617548809) (lf 113261912113206) (lf 2617548809) (lf 2617548809)) (node (lf 120410953392339) (lf 107764957872176) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846315731) (lf 1044916484390027284) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624369291) (lf 1116999922186387510) (lf 13624369291) (lf 13624369291)) (node (lf 62126769446929) (lf 117661971955796) (lf 62126769446929) (lf 62126769446929)) (node (lf 8120885273) (lf 1098986074036666436) (lf 8120885273) (lf 8120885273)) (node (lf 8255135803) (lf 909828284765110308) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161240211) (lf 1080943082922934288) (lf 14161240211) (lf 14161240211)) (node (lf 1126004372998078618) (lf 666609717040283660) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1876131) (lf 882780298319003656) (lf 1876131) (lf 1876131)) (node (lf 8657969217) (lf 101159096746032) (lf 8657969217) (lf 8657969217))) (node (node (lf 121506840682645) (lf 14630469656) (lf 121506840682645) (lf 121506840682645)) (node (lf 8486466157489704943750) (lf 1099000914557960212) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250187) (lf 8560280116893024223240) (lf 16846250187) (lf 16846250187)) (node (lf 3522871) (lf 990899676335603772) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630683653) (lf 3277173) (lf 4630683653) (lf 4630683653)) (node (lf 7046832137) (lf 136351925076026) (lf 7046832137) (lf 7046832137)) (node (lf 6241820755) (lf 134153237332016) (lf 6241820755) (lf 6241820755)) (node (lf 16980549875) (lf 7748515297854340235284) (lf 16980549875) (lf 16980549875))) (node (node (lf 10537246859) (lf 116553870311459) (lf 10537246859) (lf 10537246859)) (node (lf 16443187349) (lf 136354072559706) (lf 16443187349) (lf 16443187349)) (node (lf 120410684874907) (lf 990902975072010314) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329366077) (lf 909835981346619428) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14295474325) (lf 85767007469592) (lf 14295474325) (lf 14295474325)) (node (lf 1581247) (lf 1004411577950584844) (lf 1581247) (lf 1581247)) (node (lf 7047258149) (lf 8560054936911655288840) (lf 7047258149) (lf 7047258149)) (node (lf 3211529) (lf 909834881834975280) (lf 3211529) (lf 3211529))) (node (node (lf 1319063) (lf 7822284264148849655836) (lf 1319063) (lf 1319063)) (node (lf 99740291233317385855918146) (lf 107758515421220) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1135039063399416036) (lf 1098955282677268492) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3522881) (lf 1062977062656868412) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10134560903) (lf 3506559) (lf 10134560903) (lf 10134560903)) (node (lf 8633913991695749628042) (lf 131954281152576) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327672045637) (lf 1004410481391730744) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130803) (lf 91262686642212) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892706443) (lf 16107724912) (lf 13892706443) (lf 13892706443)) (node (lf 100617327796375) (lf 74773166325768) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718491165) (lf 1044956066809110620) (lf 68725718491165) (lf 68725718491165)) (node (lf 1153060609606975708) (lf 7231889380094826070054) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 3825410069) (lf 1116992771199516696) (lf 3825410069) (lf 3825410069)) (node (lf 581699) (lf 105013292859412) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 7453286321284087955464) (lf 7047274535) (lf 7047274535)) (node (lf 3277083) (lf 1062970465587003440) (lf 3277083) (lf 3277083))) (node (node (lf 2214830097) (lf 9298239962830412316700) (lf 2214830097) (lf 2214830097)) (node (lf 51132458688525) (lf 127558314950692) (lf 51132458688525) (lf 51132458688525)) (node (lf 62129856946225) (lf 8117396131735627300876) (lf 62129856946225) (lf 62129856946225)) (node (lf 3293515) (lf 9003002007648207601732) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 90119) (lf 3539291) (lf 90119) (lf 90119)) (node (lf 56628540203047) (lf 131953073193006) (lf 56628540203047) (lf 56628540203047)) (node (lf 1974417) (lf 1044940128051331110) (lf 1974417) (lf 1974417)) (node (lf 8255348851) (lf 8707773006888699510796) (lf 8255348851) (lf 8255348851))) (node (node (lf 2885787659) (lf 13087506460) (lf 2885787659) (lf 2885787659)) (node (lf 1071961176664260750) (lf 16912449612) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5839151175) (lf 891820484734795844) (lf 5839151175) (lf 5839151175)) (node (lf 141303956283577) (lf 127550328537124) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1812111379) (lf 8855220860888101011472) (lf 1812111379) (lf 1812111379)) (node (lf 16711622839) (lf 1004418174752014344) (lf 16711622839) (lf 16711622839)) (node (lf 843877) (lf 6567707497755597504520) (lf 843877) (lf 843877)) (node (lf 2023663) (lf 8707745999584586399782) (lf 2023663) (lf 2023663))) (node (node (lf 33537319477269) (lf 963883575726948376) (lf 33537319477269) (lf 33537319477269)) (node (lf 12027664488512300269574) (lf 909808494965243924) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16712081641) (lf 7453367386077380771848) (lf 16712081641) (lf 16712081641)) (node (lf 3440943) (lf 1044936275599523896) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1597579) (lf 3260781) (lf 1597579) (lf 1597579)) (node (lf 7046832167) (lf 131953610063926) (lf 7046832167) (lf 7046832167)) (node (lf 120410819158163) (lf 122608834625584) (lf 120410819158163) (lf 120410819158163)) (node (lf 2007157) (lf 828743699055116308) (lf 2007157) (lf 2007157))) (node (node (lf 15944059559947) (lf 13087752250) (lf 15944059559947) (lf 15944059559947)) (node (lf 11289920813158002606098) (lf 9150566961834990714964) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1549304248285167640) (lf 945864779774967878) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 16980598971) (lf 107756703416356) (lf 16980598971) (lf 16980598971))) (node (node (lf 15944596496389) (lf 116557896908816) (lf 15944596496389) (lf 15944596496389)) (node (lf 68723839311931) (lf 122604942032908) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892515) (lf 1044909887320260616) (lf 1892515) (lf 1892515)) (node (lf 17249018097) (lf 945857082320945200) (lf 17249018097) (lf 17249018097))) (node (node (lf 8117288054694580748428) (lf 16912449560) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1908935) (lf 105014769303588) (lf 1908935) (lf 1908935)) (node (lf 1941613) (lf 666609713886167052) (lf 1941613) (lf 1941613)) (node (lf 3506491) (lf 909835981346619452) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221568645) (lf 3408249) (lf 13221568645) (lf 13221568645)) (node (lf 32438747488267) (lf 12885524544) (lf 32438747488267) (lf 32438747488267)) (node (lf 51132995625029) (lf 1004403883919212594) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980582645) (lf 9002893894868871446548) (lf 16980582645) (lf 16980582645))) (node (node (lf 10537246853) (lf 963883583041880142) (lf 10537246853) (lf 10537246853)) (node (lf 16376021140) (lf 138554572243056) (lf 16376021140) (lf 16376021140)) (node (lf 9224371956933029609626) (lf 1044957722653294666) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658419772) (lf 990902974870536228) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3691192343) (lf 981870486713761816) (lf 3691192343) (lf 3691192343)) (node (lf 1581121) (lf 945832893937762316) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 882780298319101960) (lf 7852564549) (lf 7852564549)) (node (lf 3244301) (lf 1062957271447273520) (lf 3244301) (lf 3244301))) (node (node (lf 1269911) (lf 10469605404) (lf 1269911) (lf 1269911)) (node (lf 99740291233317385788735498) (lf 122608834625572) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449731119) (lf 76969840869388) (lf 7449731119) (lf 7449731119)) (node (lf 3227973) (lf 8707755023276515573828) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355835527) (lf 864780748316999696) (lf 13355835527) (lf 13355835527)) (node (lf 15839084684) (lf 9298239982621621616704) (lf 15839084684) (lf 15839084684)) (node (lf 121510330785989) (lf 909828286174543928) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577880279) (lf 909818389160312868) (lf 16577880279) (lf 16577880279))) (node (node (lf 7600842263877932630150) (lf 16913031292) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653869361651925158) (lf 1004396184519131144) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103053766869) (lf 1099000919389798492) (lf 139103053766869) (lf 139103053766869)) (node (lf 1056879) (lf 828753594659766310) (lf 1056879) (lf 1056879))) (node (node (lf 3959660571) (lf 12482723864) (lf 3959660571) (lf 3959660571)) (node (lf 1630403) (lf 860280997248581652) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 9002812823478508863496) (lf 16577798375) (lf 16577798375)) (node (lf 3359007) (lf 1099008059235991600) (lf 3359007) (lf 3359007))) (node (node (lf 4362346513) (lf 102266258800686) (lf 4362346513) (lf 4362346513)) (node (lf 59928551661581) (lf 134153237332004) (lf 59928551661581) (lf 59928551661581)) (node (lf 13577380161132323242088) (lf 909804095509331980) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3490127) (lf 8707773038774536716358) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342685) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875298439) (lf 102266795671606) (lf 127005875298439) (lf 127005875298439)) (node (lf 63228026200147) (lf 860288695306485802) (lf 63228026200147) (lf 63228026200147)) (node (lf 8255332403) (lf 9003001976861882023948) (lf 8255332403) (lf 8255332403))) (node (node (lf 5033517067) (lf 11678277678) (lf 5033517067) (lf 5033517067)) (node (lf 3288719377) (lf 117661569302606) (lf 3288719377) (lf 3288719377)) (node (lf 135804116164759) (lf 945863680263340100) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445854497302812360888) (lf 891810587452260388) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5570453523) (lf 9297996761853464100880) (lf 5570453523) (lf 5570453523)) (node (lf 33539064487979) (lf 1044940126038065160) (lf 33539064487979) (lf 33539064487979)) (node (lf 942183) (lf 7748299118475156291592) (lf 942183) (lf 942183)) (node (lf 1958079) (lf 8560199068592405823526) (lf 1958079) (lf 1958079))) (node (node (lf 51131384569869) (lf 981901273039798296) (lf 51131384569869) (lf 51131384569869)) (node (lf 14430101703) (lf 990873288258060308) (lf 14430101703) (lf 14430101703)) (node (lf 7315742763) (lf 8707745983091911983112) (lf 7315742763) (lf 7315742763)) (node (lf 3227955) (lf 8560172056890246201400) (lf 3227955) (lf 3227955)))) (node (node (node (lf 872488965) (lf 3408241) (lf 872488965) (lf 872488965)) (node (lf 3825606693) (lf 8855301948771138011194) (lf 3825606693) (lf 3825606693)) (node (lf 133605092909203) (lf 122609640030256) (lf 133605092909203) (lf 133605092909203)) (node (lf 13724936103172250681428) (lf 990873288056373268) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 42333143932933) (lf 981890282822516800) (lf 42333143932933) (lf 42333143932933)) (node (lf 16308953267) (lf 9298276022413756923988) (lf 16308953267) (lf 16308953267)) (node (lf 104575551798932480008470554) (lf 1044943972181000255) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846250171) (lf 134148203708452) (lf 16846250171) (lf 16846250171))) (node (node (lf 10182981046451145187346) (lf 9150548910053085855760) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1423205656265465914) (lf 122604942131212) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1990851) (lf 6789149491433807593480) (lf 1990851) (lf 1990851)) (node (lf 3162371) (lf 1098979471933243440) (lf 3162371) (lf 3162371))) (node (node (lf 990879889489035404) (lf 7084333436405832597532) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1613961) (lf 105015306240036) (lf 1613961) (lf 1613961)) (node (lf 13429788193594314408036) (lf 801717702841630732) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3277117) (lf 990902974870536252) (lf 3277117) (lf 3277117)))) (node (node (node (lf 882786900221427845) (lf 3219847) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 10994736881380117200906) (lf 7896161332227578953792) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 46734814781461) (lf 909824987639660594) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664461525) (lf 8707773011286746021908) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5301739535) (lf 1117005970372755534) (lf 5301739535) (lf 5301739535)) (node (lf 93694038668630720082395158) (lf 122606955520042) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 68725718605909) (lf 990907373118521426) (lf 68725718605909) (lf 68725718605909)) (node (lf 139105067245789) (lf 1044950569250865188) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14429642899) (lf 1134992876326060056) (lf 14429642899) (lf 14429642899)) (node (lf 96718788228421268019740704) (lf 1004423672578670604) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16443580645) (lf 990866690986606600) (lf 16443580645) (lf 16443580645)) (node (lf 3457297) (lf 990902974870536240) (lf 3457297) (lf 3457297))) (node (node (lf 1237135) (lf 9298113862040845713436) (lf 1237135) (lf 1237135)) (node (lf 981897982089117834) (lf 115461539381284) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194287) (lf 945832893065068556) (lf 16175194287) (lf 16175194287)) (node (lf 3162439) (lf 8707773037675025088580) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7305658333200028598407) (lf 102265520603160) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1433647) (lf 13825065036) (lf 1433647) (lf 1433647)) (node (lf 117112149942421) (lf 990893079467360312) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577650871) (lf 1098969576328445988) (lf 16577650871) (lf 16577650871))) (node (node (lf 10035244966473436872716) (lf 954842291477086224) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 1515577) (lf 801715506838388744) (lf 1515577) (lf 1515577)) (node (lf 138553297944788) (lf 1099005867393450088) (lf 138553297944788) (lf 138553297944788)) (node (lf 974959) (lf 990883183661023270) (lf 974959) (lf 974959))) (node (node (lf 10537361555) (lf 981890277923356696) (lf 10537361555) (lf 10537361555)) (node (lf 55531042086981) (lf 860285395295158292) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040911015) (lf 7453313342881852227592) (lf 16040911015) (lf 16040911015)) (node (lf 3178789) (lf 8117459203021131530290) (lf 3178789) (lf 3178789))) (node (node (lf 105563922071696) (lf 105564793733166) (lf 105563922071696) (lf 105563922071696)) (node (lf 1695823) (lf 105014500917286) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323209264) (lf 1098955282677465100) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3277139) (lf 9003002010946742485066) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1335429) (lf 3195235) (lf 1335429) (lf 1335429)) (node (lf 1035927981061849222) (lf 9150449851752004452406) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 102157552558725185994768402) (lf 122607492284464) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16443662547) (lf 801722100888141844) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624254603) (lf 927848737836482614) (lf 13624254603) (lf 13624254603)) (node (lf 62125695688721) (lf 131955220676686) (lf 62125695688721) (lf 62125695688721)) (node (lf 1108007568553853078) (lf 1044942872669577284) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153058410180968632) (lf 1044932977064558628) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 14161191059) (lf 8855301925681393827856) (lf 14161191059) (lf 14161191059)) (node (lf 138001260109995) (lf 1062972116733624328) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892581) (lf 74770012209160) (lf 1892581) (lf 1892581)) (node (lf 8658067569) (lf 8707854085975643488294) (lf 8658067569) (lf 8658067569))) (node (node (lf 86322065875085) (lf 981902372551442456) (lf 86322065875085) (lf 86322065875085)) (node (lf 14430036103) (lf 1044957719029415956) (lf 14430036103) (lf 14430036103)) (node (lf 15906726091) (lf 8707773004689676255240) (lf 15906726091) (lf 15906726091)) (node (lf 3359031) (lf 9003056044246666379320) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409392645) (lf 3539313) (lf 1409392645) (lf 1409392645)) (node (lf 7046897701) (lf 116560715481146) (lf 7046897701) (lf 7046897701)) (node (lf 8929188018558074372242) (lf 127556167467056) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104933028083) (lf 8560090972305744085012) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9887797112474035109892) (lf 13087801408) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 8929061901273685835922) (lf 136353804124246) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003542139091) (lf 1062972120894373958) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727732084845) (lf 990899676335603748) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10537312403) (lf 138548129792016) (lf 10537312403) (lf 10537312403)) (node (lf 532543) (lf 882810539720867852) (lf 532543) (lf 532543)) (node (lf 1876069) (lf 8560036922513145774088) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 120952453562416) (lf 3285391) (lf 3285391))) (node (node (lf 188431) (lf 7822257242551085383708) (lf 188431) (lf 188431)) (node (lf 58829174317131) (lf 122607894986788) (lf 58829174317131) (lf 58829174317131)) (node (lf 16980484331) (lf 945832893064970252) (lf 16980484331) (lf 16980484331)) (node (lf 3408193) (lf 1044950569250865212) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2617368583) (lf 3539325) (lf 2617368583) (lf 2617368583)) (node (lf 12550758539) (lf 9298113881832055013440) (lf 12550758539) (lf 12550758539)) (node (lf 6241820693) (lf 1062947375842844722) (lf 6241820693) (lf 6241820693)) (node (lf 9298276040563618513108) (lf 8560280123490093989908) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 9731956875) (lf 14362894422) (lf 9731956875) (lf 9731956875)) (node (lf 101717107957911) (lf 1004379691844468744) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718605853) (lf 1062964968028889170) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224653533) (lf 1062977062656868388) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 963870385950048390) (lf 1116988373152940056) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 140750441922720) (lf 1062954524816015372) (lf 140750441922720) (lf 140750441922720)) (node (lf 16443547845) (lf 6789203534629336137736) (lf 16443547845) (lf 16443547845)) (node (lf 3195157) (lf 1044950569250865200) (lf 3195157) (lf 3195157))) (node (node (lf 1826959) (lf 9150566931048665137180) (lf 1826959) (lf 1826959)) (node (lf 51132458688581) (lf 120952655151140) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040911023) (lf 1098955282677366796) (lf 16040911023) (lf 16040911023)) (node (lf 3342663) (lf 8707809066472044118084) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1677860873) (lf 136352529055768) (lf 1677860873) (lf 1677860873)) (node (lf 91277957943850287122169870) (lf 1117009263874179148) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134705007206549) (lf 1098983324787834936) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121131113) (lf 97859890708516) (lf 8121131113) (lf 8121131113))) (node (node (lf 9731956873) (lf 1116971880478343184) (lf 9731956873) (lf 9731956873)) (node (lf 3825655833) (lf 1004403881100640264) (lf 3825655833) (lf 3825655833)) (node (lf 138553297895580) (lf 6789032397843495747592) (lf 138553297895580) (lf 138553297895580)) (node (lf 2105591) (lf 7453286337776762372134) (lf 2105591) (lf 2105591))) (node (node (lf 12550627475) (lf 1135012667535654936) (lf 12550627475) (lf 12550627475)) (node (lf 11953940565910645915652) (lf 828743701672427540) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9076870068535266164902) (lf 8707691939896383438856) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309861) (lf 8560199075189475590194) (lf 3309861) (lf 3309861))) (node (node (lf 417827) (lf 11677564974) (lf 417827) (lf 417827)) (node (lf 13893198023) (lf 1004410480183771174) (lf 13893198023) (lf 13893198023)) (node (lf 16175194345) (lf 8117450174931155845132) (lf 16175194345) (lf 16175194345)) (lf 3211609))))) (node (node (node (node (node (lf 155653) (lf 3440987) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 8855392014166615818286) (lf 1368103) (lf 1368103)) (node (lf 1974479) (lf 1004418176765280294) (lf 1974479) (lf 1974479)) (node (lf 1153054011731837160) (lf 8707754992490189996044) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1138699) (lf 927848736091652124) (lf 1138699) (lf 1138699)) (node (lf 131403384938639) (lf 1117012562409111628) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098995421161226388) (lf 111057050353724) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905775554745) (lf 111055640854564) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 720655664502898824) (lf 7084333429808762830864) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524816023577) (lf 909801897895477256) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827035) (lf 666607514057605128) (lf 1827035) (lf 1827035)) (node (lf 2056431) (lf 1098969576328626214) (lf 2056431) (lf 2056431))) (node (node (lf 8043618171440365453450) (lf 136347495530520) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630279) (lf 891794096455729172) (lf 1630279) (lf 1630279)) (node (lf 16712016103) (lf 1044909887320457224) (lf 16712016103) (lf 16712016103)) (node (lf 3260715) (lf 8560280139982768406578) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597575) (lf 3211625) (lf 1597575) (lf 1597575)) (node (lf 7046750245) (lf 8855392018564662329398) (lf 7046750245) (lf 7046750245)) (node (lf 133605092925651) (lf 107758515421232) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846315699) (lf 1098959680723779604) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624500363) (lf 1135014320695902262) (lf 13624500363) (lf 13624500363)) (node (lf 1466419) (lf 8855401042256591503444) (lf 1466419) (lf 1466419)) (node (lf 8120868889) (lf 1099000917779185732) (lf 8120868889) (lf 8120868889)) (node (lf 16980599027) (lf 1044936275599491108) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161436819) (lf 1116971880478769168) (lf 14161436819) (lf 14161436819)) (node (lf 1126004372998013082) (lf 1004384090159480844) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1925351) (lf 891787497707962376) (lf 1925351) (lf 1925351)) (node (lf 17249050873) (lf 882806686598234160) (lf 17249050873) (lf 17249050873))) (node (node (lf 121506840682637) (lf 1135026961187029016) (lf 121506840682637) (lf 121506840682637)) (node (lf 1630405) (lf 105014500835364) (lf 1630405) (lf 1630405)) (node (lf 16846250155) (lf 8707908112678497615880) (lf 16846250155) (lf 16846250155)) (node (lf 3359035) (lf 1044942872669356092) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630814725) (lf 3309941) (lf 4630814725) (lf 4630814725)) (node (lf 7046897673) (lf 138550948364346) (lf 7046897673) (lf 7046897673)) (node (lf 5704933445) (lf 134148203995184) (lf 5704933445) (lf 5704933445)) (node (lf 16443662549) (lf 8117450179329202356244) (lf 16443662549) (lf 16443662549))) (node (node (lf 86321394720901) (lf 119857706909772) (lf 86321394720901) (lf 86321394720901)) (node (lf 12349489300) (lf 138553095848026) (lf 12349489300) (lf 12349489300)) (node (lf 9224371956933029675210) (lf 1004423676739420234) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329235005) (lf 1044943972181000228) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14295408773) (lf 927827290380009496) (lf 14295408773) (lf 14295408773)) (node (lf 1564859) (lf 909832137485139980) (lf 1564859) (lf 1564859)) (node (lf 7852630117) (lf 801715503818473480) (lf 7852630117) (lf 7852630117)) (node (lf 3293449) (lf 945863679390810160) (lf 3293449) (lf 3293449))) (node (node (lf 1319055) (lf 105563585773596) (lf 1319055) (lf 1319055)) (node (lf 99739700883462732043010058) (lf 122608700391460) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1957999) (lf 7231871351402665394188) (lf 1957999) (lf 1957999)) (node (lf 3547567) (lf 1099005860212703292) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208302727) (lf 3539327) (lf 11208302727) (lf 11208302727)) (node (lf 15906201741) (lf 136352327729216) (lf 15906201741) (lf 15906201741)) (node (lf 51132995510293) (lf 891817741928415288) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130791) (lf 828753594659684388) (lf 16712130791) (lf 16712130791))) (node (node (lf 11745222791) (lf 16644333688) (lf 11745222791) (lf 11745222791)) (node (lf 135801968418983) (lf 122604673597448) (lf 135801968418983) (lf 135801968418983)) (node (lf 12839492372788973043788) (lf 1044957723861254236) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 1153060609606910172) (lf 7453250308979743342630) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 3825410057) (lf 864793387331960856) (lf 3825410057) (lf 3825410057)) (node (lf 614467) (lf 81370236092436) (lf 614467) (lf 614467)) (node (lf 7449927751) (lf 7748434226463977652232) (lf 7449927751) (lf 7449927751)) (node (lf 3375389) (lf 1098999263142838320) (lf 3375389) (lf 3375389))) (node (node (lf 4362346525) (lf 9298275991627431346204) (lf 4362346525) (lf 4362346525)) (node (lf 59928551710733) (lf 129755190755364) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129856913457) (lf 8560117989505461846028) (lf 62129856913457) (lf 62129856913457)) (node (lf 3457357) (lf 8707908145663846449220) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 155655) (lf 3178845) (lf 155655) (lf 155655)) (node (lf 100617059360903) (lf 136351119769646) (lf 100617059360903) (lf 100617059360903)) (node (lf 16107815056) (lf 1062972118746890278) (lf 16107815056) (lf 16107815056)) (node (lf 7852679251) (lf 8707809035685718540300) (lf 7852679251) (lf 7852679251))) (node (node (lf 5033271307) (lf 1080971123422527516) (lf 5033271307) (lf 5033271307)) (node (lf 1071961176664227982) (lf 7896161339924160348238) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5839151127) (lf 1004411581708681284) (lf 5839151127) (lf 5839151127)) (node (lf 136905641238713) (lf 129749620228132) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3422724115) (lf 7822239221555506102288) (lf 3422724115) (lf 3422724115)) (node (lf 16711688377) (lf 990866691188293640) (lf 16711688377) (lf 16711688377)) (node (lf 942181) (lf 6789068426640514777096) (lf 942181) (lf 942181)) (node (lf 2023647) (lf 8707755006783841157158) (lf 2023647) (lf 2023647))) (node (node (lf 33537050976269) (lf 13825064984) (lf 33537050976269) (lf 33537050976269)) (node (lf 12027736546106338197510) (lf 1004413777510744084) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1117024664621465828) (lf 7748515291257270468616) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3457327) (lf 1098979471933276216) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1335443) (lf 3342701) (lf 1335443) (lf 1335443)) (node (lf 3825524745) (lf 138550679928886) (lf 3825524745) (lf 3825524745)) (node (lf 133604958691475) (lf 111057050353712) (lf 133604958691475) (lf 133604958691475)) (node (lf 68727597867093) (lf 81367887380500) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 42332338626571) (lf 1135009371618508858) (lf 42332338626571) (lf 42332338626571)) (node (lf 11289920815357025861650) (lf 131955623329876) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 189124053745688) (lf 1004418178912763974) (lf 189124053745688) (lf 189124053745688)) (node (lf 16846315739) (lf 120952453562404) (lf 16846315739) (lf 16846315739))) (node (node (lf 46731190542357) (lf 8855391997673941401616) (lf 46731190542357) (lf 46731190542357)) (node (lf 68723570860061) (lf 1004393985764278284) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990891) (lf 1062924286098178056) (lf 1990891) (lf 1990891)) (node (lf 17249018049) (lf 990893079265738800) (lf 17249018049) (lf 17249018049))) (node (node (lf 990879889489084564) (lf 1135039055815114776) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1630345) (lf 12818186276) (lf 1630345) (lf 1630345)) (node (lf 68727060930667) (lf 7748299120674179547148) (lf 68727060930667) (lf 68727060930667)) (node (lf 3522875) (lf 990900775847247932) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10000375941) (lf 3449251) (lf 10000375941) (lf 10000375941)) (node (lf 10994520702000933650442) (lf 1080969471202000960) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 64327672045651) (lf 882803389875388466) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905641205973) (lf 7748542319452104507412) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 702640716170477700) (lf 13825761358) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16376070292) (lf 138555109113976) (lf 16376070292) (lf 16376070292)) (node (lf 9224371956382669815962) (lf 1062960569982378058) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658288700) (lf 1044946171204288548) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5838675991) (lf 10469212184) (lf 5838675991) (lf 5838675991)) (node (lf 35738222010417) (lf 1004418175020449804) (lf 35738222010417) (lf 35738222010417)) (node (lf 7852564517) (lf 891787497708060680) (lf 7852564517) (lf 7852564517)) (node (lf 3293453) (lf 1098986069003108400) (lf 3293453) (lf 3293453))) (node (node (lf 1269903) (lf 113260167282716) (lf 1269903) (lf 1269903)) (node (lf 129207314800843) (lf 111063492804644) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194347) (lf 882782497342357516) (lf 16175194347) (lf 16175194347)) (node (lf 3260741) (lf 7748542345840383574084) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208417415) (lf 13087408144) (lf 11208417415) (lf 11208417415)) (node (lf 15839084684) (lf 9298276011418640646208) (lf 15839084684) (lf 15839084684)) (node (lf 134705007206611) (lf 945860937456959544) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577880247) (lf 990883183660941348) (lf 16577880247) (lf 16577880247))) (node (node (lf 1187857) (lf 1117024662070427760) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925142) (lf 105012487651336) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733455517) (lf 1062977062656868447) (lf 121510733455517) (lf 121510733455517)) (node (lf 1056863) (lf 91263492030502) (lf 1056863) (lf 1056863))) (node (node (lf 6107144219) (lf 1135009369000722456) (lf 6107144219) (lf 6107144219)) (node (lf 1663171) (lf 105013292957716) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 828737102253850632) (lf 15638257863) (lf 15638257863)) (node (lf 3440927) (lf 990889780730888242) (lf 3440927) (lf 3440927))) (node (node (lf 10805813393) (lf 9297996778346138517550) (lf 10805813393) (lf 10805813393)) (node (lf 59929625468941) (lf 134148203995172) (lf 59929625468941) (lf 59929625468941)) (node (lf 111225898279995991999184944) (lf 945832893065166860) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3539279) (lf 8707809069770579001418) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 1106053) (lf 1106053)) (node (lf 819750800901554310) (lf 864791189114060854) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 63228026216531) (lf 882798991828877354) (lf 63228026216531) (lf 63228026216531)) (node (lf 7718199347) (lf 8707908114877520871436) (lf 7718199347) (lf 7718199347))) (node (node (lf 9597722763) (lf 13087653934) (lf 9597722763) (lf 9597722763)) (node (lf 7583703087) (lf 9150548944137946316878) (lf 7583703087) (lf 7583703087)) (node (lf 1108007568553951430) (lf 1004418178778546244) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153058410315284664) (lf 909824986230177828) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10134659219) (lf 864770298393133072) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550665754) (lf 1044909887320743944) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942187) (lf 8559955857719852957704) (lf 942187) (lf 942187)) (node (lf 9445859000902036996286) (lf 8707773021182350671910) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 85837127537679366701088780) (lf 14227767320) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 15503843527) (lf 1004423673115541524) (lf 15503843527) (lf 15503843527)) (node (lf 7181262891) (lf 9002893888271801679880) (lf 7181262891) (lf 7181262891)) (node (lf 3277107) (lf 9002893914660080746552) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1409359877) (lf 3457393) (lf 1409359877) (lf 1409359877)) (node (lf 3288637449) (lf 9150449853951027707962) (lf 3288637449) (lf 3288637449)) (node (lf 133605361344659) (lf 120959097602096) (lf 133605361344659) (lf 133605361344659)) (node (lf 13724918087124272316500) (lf 1044916484390125588) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 9887580933094851559428) (lf 12885426211) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12550824083) (lf 119861129461846) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825608357357961242) (lf 1044943972181205062) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846119099) (lf 891820483057057828) (lf 16846119099) (lf 16846119099))) (node (node (lf 10182981044251920580612) (lf 119856431841296) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1423205656064114716) (lf 860285394758287372) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1990819) (lf 747672308961034248) (lf 1990819) (lf 1990819)) (node (lf 3187075) (lf 107756703416368) (lf 3187075) (lf 3187075))) (node (node (lf 778273) (lf 7822203199355556839452) (lf 778273) (lf 778273)) (node (lf 1908873) (lf 122607492284452) (lf 1908873) (lf 1908873)) (node (lf 13429734148749317144652) (lf 828739301008506892) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3326269) (lf 1062960569982206012) (lf 3326269) (lf 3326269)))) (node (node (node (lf 1105927) (lf 3375485) (lf 1105927) (lf 1105927)) (node (lf 12550791339) (lf 116561118134336) (lf 12550791339) (lf 12550791339)) (node (lf 64327135158293) (lf 1004418177570586674) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980549861) (lf 8117513229723985657876) (lf 16980549861) (lf 16980549861))) (node (node (lf 5301723147) (lf 14228676692) (lf 5301723147) (lf 5301723147)) (node (lf 93696104730989123407855638) (lf 122609103093823) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398294557) (lf 1004423677276291154) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067180253) (lf 1098993765584617508) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12282159239) (lf 864786790262095896) (lf 12282159239) (lf 12282159239)) (node (lf 106115624272032) (lf 1044940126306500620) (lf 106115624272032) (lf 106115624272032)) (node (lf 15638241477) (lf 1044909887320358920) (lf 15638241477) (lf 15638241477)) (node (lf 3490065) (lf 1044946171204288560) (lf 3490065) (lf 3490065))) (node (node (lf 1564823) (lf 117658213859356) (lf 1564823) (lf 1564823)) (node (lf 1053955576127045770) (lf 115455096930340) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943823) (lf 990868890009862156) (lf 16040943823) (lf 16040943823)) (node (lf 3211591) (lf 9002920942854914785348) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1122313) (lf 107215269134360) (lf 1122313) (lf 1122313)) (node (lf 26941189349415) (lf 963886874261880908) (lf 26941189349415) (lf 26941189349415)) (node (lf 134704470319253) (lf 1044940129259290680) (lf 134704470319253) (lf 134704470319253)) (node (lf 9150697582724241866934) (lf 93461709930532) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10035244966473436872712) (lf 963849490866044944) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 4362543159) (lf 1004400582565707784) (lf 4362543159) (lf 4362543159)) (node (lf 121510666338460) (lf 5460866824533992112136) (lf 121510666338460) (lf 121510666338460)) (node (lf 909407) (lf 1044926379994775590) (lf 909407) (lf 909407))) (node (node (lf 10537361547) (lf 12885426200) (lf 10537361547) (lf 10537361547)) (node (lf 11953940565911115702338) (lf 801722103908155412) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16577781959) (lf 7748461248061741924360) (lf 16577781959) (lf 16577781959)) (node (lf 3195173) (lf 8560181060790966075442) (lf 3195173) (lf 3195173))) (node (node (lf 303139) (lf 8855301942174068244526) (lf 303139) (lf 303139)) (node (lf 61028197556295) (lf 1004400584578973734) (lf 61028197556295) (lf 61028197556295)) (node (lf 13577380161132188991536) (lf 7305793435686459179020) (lf 13577380161132188991536) (lf 13577380161132188991536)) (node (lf 3293523) (lf 9003002015344788996178) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1597573) (lf 3260771) (lf 1597573) (lf 1597573)) (node (lf 8486322024707295297670) (lf 9298023804341949300790) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102158438002440724053245970) (lf 105015708942384) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662515) (lf 828743699055018004) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476787339) (lf 981884785264377910) (lf 11476787339) (lf 11476787339)) (node (lf 4362477585) (lf 136353267253326) (lf 4362477585) (lf 4362477585)) (node (lf 9076798001593970114710) (lf 1044957722250641476) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056315) (lf 1098976173398310948) (lf 2056315) (lf 2056315))) (node (node (lf 12013723795) (lf 9150449830861283524624) (lf 12013723795) (lf 12013723795)) (node (lf 138001260044443) (lf 1098953083654496264) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925349) (lf 801715503818375176) (lf 1925349) (lf 1925349)) (node (lf 8658067521) (lf 8560181056392919564330) (lf 8658067521) (lf 8658067521))) (node (node (lf 121506572230805) (lf 14362001432) (lf 121506572230805) (lf 121506572230805)) (node (lf 15503777927) (lf 1062954525352886292) (lf 15503777927) (lf 15503777927)) (node (lf 15906726059) (lf 9002920909869565952008) (lf 15906726059) (lf 15906726059)) (node (lf 3424567) (lf 891820483057057852) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483134469) (lf 3178869) (lf 2483134469) (lf 2483134469)) (node (lf 7046733833) (lf 9298113878533520130106) (lf 7046733833) (lf 7046733833)) (node (lf 8929206032956583854226) (lf 127550328922160) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905641320661) (lf 8560117993903508357140) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 9887797112474236461060) (lf 1080969474624847936) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 12416606357) (lf 138552827412566) (lf 12416606357) (lf 12416606357)) (node (lf 121510733439131) (lf 1099000917913403462) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727732019261) (lf 1044942872669356068) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 117108525670547) (lf 9150666003643397701648) (lf 117108525670547) (lf 117108525670547)) (node (lf 516155) (lf 882782499154460684) (lf 516155) (lf 516155)) (node (lf 7315726437) (lf 8707610875103090622472) (lf 7315726437) (lf 7315726437)) (node (lf 3293443) (lf 127550328635440) (lf 3293443) (lf 3293443))) (node (node (lf 778255) (lf 102265050841116) (lf 778255) (lf 778255)) (node (lf 43435877294091) (lf 12818284580) (lf 43435877294091) (lf 43435877294091)) (node (lf 16175177957) (lf 990868890009763852) (lf 16175177957) (lf 16175177957)) (node (lf 3440961) (lf 1044956066809086012) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4764852231) (lf 3359103) (lf 4764852231) (lf 4764852231)) (node (lf 15772115115) (lf 117660629778496) (lf 15772115115) (lf 15772115115)) (node (lf 7852433477) (lf 1099000916571226162) (lf 7852433477) (lf 7852433477)) (node (lf 8121147479) (lf 8707854076080038838292) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731956871) (lf 1080981571400237142) (lf 9731956871) (lf 9731956871)) (node (lf 135802102669491) (lf 666607518017028104) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718556749) (lf 1062972121699680338) (lf 68725718556749) (lf 68725718556749)) (node (lf 139104664527069) (lf 1099005860212703268) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1677910037) (lf 864791188308672536) (lf 1677910037) (lf 1677910037)) (node (lf 1153027620231119008) (lf 1062926485121916940) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1099008067021611204) (lf 801715504489578504) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3277077) (lf 1062964968028782640) (lf 3277077) (lf 3277077))) (node (node (lf 8191210140627507527822) (lf 131951865233436) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 59928551710789) (lf 122610311200804) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040714415) (lf 7231952416195958210572) (lf 16040714415) (lf 16040714415)) (node (lf 3162443) (lf 9002956971651933814852) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9739988966106397196292) (lf 819744752848519196) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 91277957943850287122137102) (lf 14362001484) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134704470204565) (lf 1099000916973879352) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121131065) (lf 101158828245028) (lf 8121131065) (lf 8121131065))) (node (node (lf 88520417976457) (lf 6862891436130552741904) (lf 88520417976457) (lf 88520417976457)) (node (lf 8120639543) (lf 882780300131205128) (lf 8120639543) (lf 8120639543)) (node (lf 1826911) (lf 7231754255613330292744) (lf 1826911) (lf 1826911)) (node (lf 2105583) (lf 8707664934791293583398) (lf 2105583) (lf 2105583))) (node (node (lf 14698111123) (lf 116553870311448) (lf 14698111123) (lf 14698111123)) (node (lf 97926681115943859833552900) (lf 1004403881905946644) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1908841) (lf 9002839845076273135624) (lf 1908841) (lf 1908841)) (node (lf 3326245) (lf 9002920932959310135346) (lf 3326245) (lf 3326245))) (node (node (lf 1368227) (lf 1080959575597350958) (lf 1368227) (lf 1368227)) (node (lf 16040714443) (lf 1004411579695415334) (lf 16040714443) (lf 16040714443)) (node (lf 141303419347177) (lf 8560172032700990390284) (lf 141303419347177) (lf 141303419347177)) (lf 3227993))))) (node (node (node (node (node (lf 286725) (lf 3473755) (lf 286725) (lf 286725)) (node (lf 3691372583) (lf 8043744282121173909550) (lf 3691372583) (lf 3691372583)) (node (lf 1695889) (lf 990883183862710310) (lf 1695889) (lf 1695889)) (node (lf 1990771) (lf 7748542315054057996300) (lf 1990771) (lf 1990771))) (node (node (lf 1006739467) (lf 10469269532) (lf 1006739467) (lf 1006739467)) (node (lf 855780147877691534) (lf 16107044940) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1098999269653250196) (lf 122609640030268) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 136905775456441) (lf 115454224236580) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1204243) (lf 7822203192758487072784) (lf 1204243) (lf 1204243)) (node (lf 8120639513) (lf 1004413776705437704) (lf 8120639513) (lf 8120639513)) (node (lf 1827031) (lf 6124985639985762959368) (lf 1827031) (lf 1827031)) (node (lf 2056415) (lf 7453367402570055188518) (lf 2056415) (lf 2056415))) (node (node (lf 1286173) (lf 138546787221528) (lf 1286173) (lf 1286173)) (node (lf 47834057990151) (lf 1004411578487455764) (lf 47834057990151) (lf 47834057990151)) (node (lf 16175145189) (lf 1062924286098374664) (lf 16175145189) (lf 16175145189)) (node (lf 3309867) (lf 9003001997752602951730) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1204363) (lf 3178861) (lf 1204363) (lf 1204363)) (node (lf 3825606695) (lf 9150539923744552026166) (lf 3825606695) (lf 3825606695)) (node (lf 118211795902611) (lf 122608700391472) (lf 118211795902611) (lf 118211795902611)) (node (lf 16309182643) (lf 747678905225494548) (lf 16309182643) (lf 16309182643))) (node (node (lf 7453250302387237781643) (lf 864793393975787578) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 63225878470707) (lf 9298122900026426048596) (lf 63225878470707) (lf 63225878470707)) (node (lf 189124053745748) (lf 909835982755938374) (lf 189124053745748) (lf 189124053745748)) (node (lf 16980599019) (lf 1062950674377408548) (lf 16980599019) (lf 16980599019))) (node (node (lf 7748434236364146507923) (lf 113259361976336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227823600260169882) (lf 105012755988492) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990887) (lf 945830694041714696) (lf 1990887) (lf 1990887)) (node (lf 17249050865) (lf 891813885987192880) (lf 17249050865) (lf 17249050865))) (node (node (lf 121506572181645) (lf 16107044888) (lf 121506572181645) (lf 121506572181645)) (node (lf 15637995717) (lf 91265840758820) (lf 15637995717) (lf 15637995717)) (node (lf 15772246187) (lf 9003056017858387312648) (lf 15772246187) (lf 15772246187)) (node (lf 3391803) (lf 1062957271447273532) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9463472261) (lf 3342709) (lf 9463472261) (lf 9463472261)) (node (lf 10920940896786848186376) (lf 9298239979323086733370) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 7852433491) (lf 134155384815664) (lf 7852433491) (lf 7852433491)) (node (lf 139104933028069) (lf 8560172037099036901396) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9731940485) (lf 1335372) (lf 9731940485) (lf 9731940485)) (node (lf 16376070322) (lf 9298276025712291807322) (lf 16376070322) (lf 16376070322)) (node (lf 8191345281055680184474) (lf 1044946177043005514) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68726792364093) (lf 1098987168514752548) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 954848892909928580) (lf 954848888546885656) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564855) (lf 909804096918732812) (lf 1564855) (lf 1564855)) (node (lf 7315693637) (lf 828737101985349640) (lf 7315693637) (lf 7315693637)) (node (lf 3326217) (lf 990899676335603760) (lf 3326217) (lf 3326217))) (node (node (lf 1564833) (lf 8855301932278463594524) (lf 1564833) (lf 1564833)) (node (lf 99740291179273090748661770) (lf 108864469516324) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584211023) (lf 8560036924712169029644) (lf 7584211023) (lf 7584211023)) (node (lf 3178821) (lf 7453376426261984362564) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13355786375) (lf 878297594512916496) (lf 13355786375) (lf 13355786375)) (node (lf 1392780) (lf 138551351017536) (lf 1392780) (lf 1392780)) (node (lf 64327672045589) (lf 891813887665029176) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130775) (lf 91263491948580) (lf 16712130775) (lf 16712130775))) (node (node (lf 13892706439) (lf 16644595832) (lf 13892706439) (lf 13892706439)) (node (lf 135801968418967) (lf 860278797419986952) (lf 135801968418967) (lf 135801968418967)) (node (lf 12839352759550854397980) (lf 1062970465587028060) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 1139548161054703836) (lf 8707628905994274553894) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1946378259) (lf 963872580610506776) (lf 1946378259) (lf 1946378259)) (node (lf 680003) (lf 122605478903828) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 8117369107938839773192) (lf 6912794663) (lf 6912794663)) (node (lf 3490077) (lf 1062977062656868400) (lf 3490077) (lf 3490077))) (node (node (lf 2214797329) (lf 7084387489496965791790) (lf 2214797329) (lf 2214797329)) (node (lf 59929625468997) (lf 129749620613156) (lf 59929625468997) (lf 59929625468997)) (node (lf 62129722695729) (lf 882782497342455820) (lf 62129722695729) (lf 62129722695729)) (node (lf 3408207) (lf 9003056050843736145988) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 155659) (lf 3244381) (lf 155659) (lf 155659)) (node (lf 127005875364007) (lf 138550143057966) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728595) (lf 1099000915765919782) (lf 1728595) (lf 1728595)) (node (lf 7852679219) (lf 8560280119092047478796) (lf 7852679219) (lf 7852679219))) (node (node (lf 2885804043) (lf 1134996726765027356) (lf 2885804043) (lf 2885804043)) (node (lf 8781505959233624260750) (lf 116562057658446) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804116164807) (lf 909834883244310596) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956185273) (lf 134148203610148) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5570207763) (lf 7084387473004291375120) (lf 5570207763) (lf 5570207763)) (node (lf 136352328261814) (lf 1004423672310235144) (lf 136352328261814) (lf 136352328261814)) (node (lf 827459) (lf 666607515668217864) (lf 827459) (lf 827459)) (node (lf 2023615) (lf 7748542329347709157414) (lf 2023615) (lf 2023615))) (node (node (lf 51129237020685) (lf 1135020364117164056) (lf 51129237020685) (lf 51129237020685)) (node (lf 12027736550504384708614) (lf 945837291984273428) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925227) (lf 8117450172732132589576) (lf 1925227) (lf 1925227)) (node (lf 3506479) (lf 7453367412465659838520) (lf 3506479) (lf 3506479)))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046897703) (lf 7822284280641524072506) (lf 7046897703) (lf 7046897703)) (node (lf 133605361377491) (lf 122609103093808) (lf 133605361377491) (lf 133605361377491)) (node (lf 112434676557187077582389332) (lf 882786895388868628) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 42332338626565) (lf 105564055633984) (lf 42332338626565) (lf 42332338626565)) (node (lf 12550856883) (lf 136353669906516) (lf 12550856883) (lf 12550856883)) (node (lf 1794139) (lf 990900776048754758) (lf 1794139) (lf 1794139)) (node (lf 16846315707) (lf 127550328635428) (lf 16846315707) (lf 16846315707))) (node (node (lf 10182728842672787832836) (lf 9150539902853831098384) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 68723839311901) (lf 860280996711710732) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925315) (lf 1098953083654012936) (lf 1925315) (lf 1925315)) (node (lf 17248952513) (lf 1044936275599491120) (lf 17248952513) (lf 17248952513))) (node (node (lf 990879889489084556) (lf 1135043453861691416) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15637995657) (lf 6375735332) (lf 15637995657) (lf 15637995657)) (node (lf 68727060930661) (lf 747674506507878412) (lf 68727060930661) (lf 68727060930661)) (node (lf 3178813) (lf 1044943972181000252) (lf 3178813) (lf 3178813)))) (node (node (node (lf 13221601413) (lf 3539321) (lf 13221601413) (lf 13221601413)) (node (lf 10994736881380318601250) (lf 1116998268757835840) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 51132995624981) (lf 1004410480989077554) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712114405) (lf 8117477200926966628372) (lf 16712114405) (lf 16712114405))) (node (node (lf 1171471) (lf 13826023502) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 122604673818632) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 1062972121162809418) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672121417788) (lf 1062960569982205988) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5838921751) (lf 1080949679992307736) (lf 5838921751) (lf 5838921751)) (node (lf 96718788228421268288241696) (lf 990896930777956364) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6778560549) (lf 909801896485978120) (lf 6778560549) (lf 6778560549)) (node (lf 3326221) (lf 1044943972181000240) (lf 3326221) (lf 3326221))) (node (node (lf 1564827) (lf 116558702215196) (lf 1564827) (lf 1564827)) (node (lf 120410416439435) (lf 111057050353700) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194343) (lf 891789696731316236) (lf 16175194343) (lf 16175194343)) (node (lf 3293509) (lf 8117477227315245695044) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355901063) (lf 107212852920344) (lf 13355901063) (lf 13355901063)) (node (lf 15839084684) (lf 954876376337989708) (lf 15839084684) (lf 15839084684)) (node (lf 121510330785941) (lf 945857083193573432) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577781975) (lf 1044926379994693668) (lf 16577781975) (lf 16577781975))) (node (node (lf 9346855575561) (lf 702640708586242064) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653869361651826838) (lf 74773166424072) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103053766813) (lf 1062977070374420584) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007727) (lf 882796790993518630) (lf 1007727) (lf 1007727))) (node (node (lf 6107389979) (lf 105558217064472) (lf 6107389979) (lf 6107389979)) (node (lf 1728707) (lf 81370236190740) (lf 1728707) (lf 1728707)) (node (lf 15638257831) (lf 7231952413996934955016) (lf 15638257831) (lf 15638257831)) (node (lf 3490079) (lf 8560172053591711318066) (lf 3490079) (lf 3490079))) (node (node (lf 12953329821) (lf 864786791067549742) (lf 12953329821) (lf 12953329821)) (node (lf 12249124504285601153092) (lf 134155384815652) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 13577312605488510992432) (lf 1044912086343712780) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3162451) (lf 8560280153176907939914) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1138821) (lf 1138821)) (node (lf 1035927981531652258) (lf 7822284278442500816950) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 50033618214931) (lf 909820589593149482) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577896691) (lf 747678904554389524) (lf 16577896691) (lf 16577896691))) (node (node (lf 10403029131) (lf 864791194952532022) (lf 10403029131) (lf 10403029131)) (node (lf 35737416622097) (lf 119860592590926) (lf 35737416622097) (lf 35737416622097)) (node (lf 999917328870719638) (lf 990899676537126980) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1121531563521933496) (lf 945853783786012708) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10403094675) (lf 7822284257551779889168) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550600218) (lf 1044957718224109576) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942115) (lf 9002677715489687502856) (lf 942115) (lf 942115)) (node (lf 2105473) (lf 9002920926362240368678) (lf 2105473) (lf 2105473))) (node (node (lf 85837127663781805736280084) (lf 1117009263874179096) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13893165191) (lf 1044940126843371540) (lf 13893165191) (lf 13893165191)) (node (lf 16040960235) (lf 8560181037701221892104) (lf 16040960235) (lf 16040960235)) (node (lf 3309875) (lf 8117477220718175928376) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2483101701) (lf 3482023) (lf 2483101701) (lf 2483101701)) (node (lf 7046832165) (lf 12482871354) (lf 7046832165) (lf 7046832165)) (node (lf 8929206034056162730178) (lf 120952655151152) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13724936101522781798484) (lf 1062930883168043028) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 81000833945388945089052676) (lf 12886237248) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16308986035) (lf 9150566962934502342742) (lf 16308986035) (lf 16308986035)) (node (lf 104576584825608357357895706) (lf 1044957722384859206) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9298289549712696230074) (lf 909834881834975268) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10182981046450943836164) (lf 131951059927056) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1423205656265465884) (lf 1004400582834143244) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1597603) (lf 7231871349203642138632) (lf 1597603) (lf 1597603)) (node (lf 3219847) (lf 108856349261872) (lf 3219847) (lf 3219847))) (node (node (lf 221199) (lf 95667980976156) (lf 221199) (lf 221199)) (node (lf 127556637982856) (lf 105015708942372) (lf 127556637982856) (lf 127556637982856)) (node (lf 13429788191944845590604) (lf 882782497342259212) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3350935) (lf 1098989367538040892) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 3391869) (lf 2617319431) (lf 2617319431)) (node (lf 11745452171) (lf 8855392024062220468288) (lf 11745452171) (lf 11745452171)) (node (lf 6241820741) (lf 1004423675128807474) (lf 6241820741) (lf 6241820741)) (node (lf 16980549845) (lf 8560235087493820203028) (lf 16980549845) (lf 16980549845))) (node (node (lf 5301723143) (lf 1117009268907638868) (lf 5301723143) (lf 5301723143)) (node (lf 93696104730989123407757334) (lf 127558314950719) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605901) (lf 1044950569250971730) (lf 68725718605901) (lf 68725718605901)) (node (lf 141304224719085) (lf 1044956066809085988) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14429642887) (lf 963865983540641816) (lf 14429642887) (lf 14429642887)) (node (lf 140750441922744) (lf 1044912086343999500) (lf 140750441922744) (lf 140750441922744)) (node (lf 16443613413) (lf 1062924286098276360) (lf 16443613413) (lf 16443613413)) (node (lf 3522833) (lf 1062960569982206000) (lf 3522833) (lf 3522833))) (node (node (lf 1826967) (lf 9150548916650155622428) (lf 1826967) (lf 1826967)) (node (lf 1053962173196812426) (lf 122609640030244) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943791) (lf 1044912086343614476) (lf 16040943791) (lf 16040943791)) (node (lf 3227975) (lf 8117513256112264724548) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13745036271623) (lf 1335320) (lf 13745036271623) (lf 13745036271623)) (node (lf 25841409253391) (lf 981901273039798348) (lf 25841409253391) (lf 25841409253391)) (node (lf 134705007206597) (lf 1044936275599810616) (lf 134705007206597) (lf 134705007206597)) (node (lf 2039929) (lf 93462515236900) (lf 2039929) (lf 2039929))) (node (node (lf 79724190736521) (lf 9663873040) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737953558553) (lf 860288693024784392) (lf 35737953558553) (lf 35737953558553)) (node (lf 138553297944732) (lf 630578717038575624) (lf 138553297944732) (lf 138553297944732)) (node (lf 115457138689183988937637950) (lf 1098969576328527910) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550643867) (lf 1080969471201902616) (lf 12550643867) (lf 12550643867)) (node (lf 11953868503918561476612) (lf 1004400583371014164) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16577781927) (lf 8117396129536604045320) (lf 16577781927) (lf 16577781927)) (node (lf 3227941) (lf 9002902918560800620594) (lf 3227941) (lf 3227941))) (node (node (lf 319523) (lf 9150449847353957941294) (lf 319523) (lf 319523)) (node (lf 12322920488879339945998) (lf 1004403883113906214) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 132507192107241) (lf 7453367388276404027404) (lf 132507192107241) (lf 132507192107241)) (node (lf 3342675) (lf 8707908158857985982556) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1138823) (lf 3309923) (lf 1138823) (lf 1138823)) (node (lf 3288653861) (lf 12214435894) (lf 3288653861) (lf 3288653861)) (node (lf 102158438020455122562727954) (lf 122607894986800) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880275) (lf 81367887282196) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624270987) (lf 13087719478) (lf 13624270987) (lf 13624270987)) (node (lf 7583834161) (lf 138552290541646) (lf 7583834161) (lf 7583834161)) (node (lf 8120885333) (lf 1062957271447494724) (lf 8120885333) (lf 8120885333)) (node (lf 8389615707) (lf 101159096746020) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161207443) (lf 9298023783451228373008) (lf 14161207443) (lf 14161207443)) (node (lf 855786745484361882) (lf 1099000913752653832) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1990885) (lf 828737101985251336) (lf 1990885) (lf 1990885)) (node (lf 8658034801) (lf 882803388063301680) (lf 8658034801) (lf 8658034801))) (node (node (lf 121506572230797) (lf 1117010363385823256) (lf 121506572230797) (lf 121506572230797)) (node (lf 127008023109831) (lf 1062930883168428052) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943819) (lf 8560235080896750436360) (lf 16040943819) (lf 16040943819)) (node (lf 3473719) (lf 909834881834975292) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4630618117) (lf 3195253) (lf 4630618117) (lf 4630618117)) (node (lf 3825606665) (lf 117660227125306) (lf 3825606665) (lf 3825606665)) (node (lf 8929206034056095482002) (lf 129749620613168) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712114419) (lf 1044916484390223892) (lf 16712114419) (lf 16712114419))) (node (node (lf 86321394720907) (lf 1116999922857476160) (lf 86321394720907) (lf 86321394720907)) (node (lf 16443187379) (lf 9298276023513268551766) (lf 16443187379) (lf 16443187379)) (node (lf 138003542139083) (lf 945866978798223434) (lf 138003542139083) (lf 138003542139083)) (node (lf 70926889492541) (lf 1062957271447273508) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14295408787) (lf 837755296490422296) (lf 14295408787) (lf 14295408787)) (node (lf 516151) (lf 1004410478438940684) (lf 516151) (lf 516151)) (node (lf 7852597349) (lf 765686706665242632) (lf 7852597349) (lf 7852597349)) (node (lf 3318163) (lf 129749620326448) (lf 3318163) (lf 3318163))) (node (node (lf 86441664369572614215221262) (lf 8855274910680699322396) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 58829979623499) (lf 14965768228) (lf 58829979623499) (lf 58829979623499)) (node (lf 16980517101) (lf 1044912086343516172) (lf 16980517101) (lf 16980517101)) (node (lf 3473729) (lf 1062970465587003452) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4765048839) (lf 3383707) (lf 4765048839) (lf 4765048839)) (node (lf 102816082649227) (lf 9150548936441364922432) (lf 102816082649227) (lf 102816082649227)) (node (lf 5704818709) (lf 882810542673657912) (lf 5704818709) (lf 5704818709)) (node (lf 8121147447) (lf 9003001981259928535060) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745239183) (lf 14631329882) (lf 11745239183) (lf 11745239183)) (node (lf 101717107859607) (lf 1004384089891045384) (lf 101717107859607) (lf 101717107859607)) (node (lf 51132995575837) (lf 1098993770618060882) (lf 51132995575837) (lf 51132995575837)) (node (lf 9445872513900345131228) (lf 1099008059235991588) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 2214797333) (lf 100060658843672) (lf 2214797333) (lf 2214797333)) (node (lf 1597507) (lf 1062972117002059788) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 7231925392399170682888) (lf 1892455) (lf 1892455)) (node (lf 3293461) (lf 1098993765584617520) (lf 3293461) (lf 3293461))) (node (node (lf 1318945) (lf 136349911810076) (lf 1318945) (lf 1318945)) (node (lf 42336231399437) (lf 127556167467044) (lf 42336231399437) (lf 42336231399437)) (node (lf 8855513644349823500462) (lf 7453313345080875483148) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3195211) (lf 8560280149878373056580) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9731907719) (lf 878301993364799516) (lf 9731907719) (lf 9731907719)) (node (lf 91277957943849737030778894) (lf 1117010363385823308) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1098999269653364932) (lf 107758515421244) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8121032761) (lf 4026925092) (lf 8121032761) (lf 8121032761))) (node (node (lf 9731940489) (lf 7084252365015470014480) (lf 9731940489) (lf 9731940489)) (node (lf 66524279136281) (lf 1004410478170505224) (lf 66524279136281) (lf 66524279136281)) (node (lf 778331) (lf 7453115184498247565320) (lf 778331) (lf 778331)) (node (lf 2105567) (lf 8560118003799113007142) (lf 2105567) (lf 2105567))) (node (node (lf 12550627467) (lf 117653516156952) (lf 12550627467) (lf 12550627467)) (node (lf 15369674949) (lf 122605479100436) (lf 15369674949) (lf 15369674949)) (node (lf 8121098345) (lf 882780298319200264) (lf 8121098345) (lf 8121098345)) (node (lf 3424553) (lf 8117513246216660074546) (lf 3424553) (lf 3424553))) (node (node (lf 1400995) (lf 1116988373153185838) (lf 1400995) (lf 1400995)) (node (lf 13893197967) (lf 909818390569893926) (lf 13893197967) (lf 13893197967)) (node (lf 16175177961) (lf 8707745985290935238668) (lf 16175177961) (lf 16175177961)) (lf 3277145))))))
set_option maxRecDepth 524288 in
private def p30387 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1414262438386d20e0a1ecc36d07b10f4e1b683d287a30db41e842eb868e0baa177c34705dd0bc61a382f0864f0d141934321868a0c8218fc345063d086e0fe821a842f07f410b421d83fa087221fc36f087d10e61b78438842b07f410a449d8a0e127224dc50709351266283849885d30d1c17442ed868e0bb215dc2010575098e0ff826287470dac1d143d586da0f521ebc36d07ad10f61b7843c892b141c24a44978a0e125a1abc34306ad0d561a18354899b141426644c98a0a1322263c505098d132e28284caa0170db480550d386d643f221bc36f086d14de29b90d2a24307bc85150338a0e40ca813c1fd204d1f8e02887e2a23f38640b08d1aa23b20f431a428b842a086c2b9828aa2370a1c07280df0105446625e81dca22f010c1bd5115826e2136854837a8eff21343bf479d909a1e72884d1090c69444e2e98604a223095418f510f82ee06a2886c63522170dec884c7cf1089441e0868a1aa20b07bc1ad51038ebe2112880c559070543fe0328071076d0a1638a828503b943f60388579074543ee10086ab0d4a0aea87cc0e501c200ba1bdc36106f543de2948025043143d67198f3b031a3752801c17f2005390e223846108ba390a879c6a909de1b8a21dc36f087543c61a480df20511da63e28768a1df1aac19050ed894a127c4ce50eb8b9e173429c495d860e0bf4181895ca1d303240d850e78ade1632872c0650092020a871ce4b08923f7250dc361008604d4854837a8877189c21d49639436258a870c36f06d212120bac175018606a286fc7270b7e1b8286ec5070cde0e6424d50db8a0e3e5c862866f09353d7e7a68e3908a63d7a21dc125087543664cb807b125d435e393905b218614e286ac36d0b4e14e2869c529004a086a191c3450645286e18082fb1435258e4b182f512f1434608d843ca19f00740128082a19b430c86250cb8092051c864c0210105431e0bf8324a18b019410d44378a0a141c21b50c38aee15cc38a42ab83f60aaa860c36f023610ea85fc6ab0645416e393905a86b31ca41ac50bd86de10ea3a2c8150e89401e387870d200d40660fe856f042d1e2680c8788a177034413e4325868a0c9285cc3450d560c92146c349051942de1a181ef06a938462c985951fa5382e1448e098bb6175c29c437786c20dda6ffc3b708020e8a6fdce091bfe37ec1ee8e109bff382470583db1bfd42d62a0837a9c170f84704ce0b1c120f9c6fb50b38e061be434c4fe187c60f7c7f050b183f2024c12950af8a8e0df23e7c8150f9d42b6087804108aa40d4855d02f02691d7e40a875ea1531f443b0c7b70ec13e5e2bc8f96a14f15442b7906ea14b215c42c8832a1471ca41ad50a18e3a0d3a84fc1f106b51ba606480c30dd201a4017509d8a8a426e01b9040a133151436185b6a12f1e043b950958c1e1184086813505561e443ac5093a0de1c9438a509186d6142428383a2a11f1a1c3478714a11b05842308134a117024c128479190a21e42844c1611c5d241614a829f12093fa6844854d0a923fa2844cebf0a8a3b02843c235045239a2842ce8104463bba841c5390c76170a840c125087d0b5619f82d4a0ff00e41bc507d86d601ac07483a2a0f70b647cb507981360f4a83bc17902ea0f4a83ac507201e00bc0b981dca0e7217c3c450719c32088c713506f8d4e1a9429c421983fa0862836c09b07a93e5e0fe8f9686bb0d0c1ae506b8aa61a342c6506982da12da833c5c9052a17ca832c5c9040e09f2831c09b07ad10a635684290991418627786e683770cfc10385c904fa06ec16b505f809a407c017505d868a1acc82dc5cd0e29416628283450d6a1c5282bc5850d2106ce06f81f1020906c60d881c103654156234810d026d414e18082fb142941462b3805f071d1d0e3ba88530e85413e07f80cc89f31ae427c504d881e11fa34dc6ab0e291a5e34d86fb0d2d412e36083ed0b6d412639a87c6a08f1b042338636a08b07d401e8202a08716442da504183ea080a81fc3790b6e40f63e58829909220a281dc6c30c6d1cee39d88430c6d1f763ee88510f8d40e6299851f070540de22a810f026d40d62a68202a06719cc0ac8498a06304dc817c7790ebb20bc3ae502d8fba21443a4502b8d061a2438a50298ba60a32812c36d2049409e2b782df00da086a812c5a7014a0f52811c6b30641408629c85df0c321c5280fc117022a077280ec34905153ff628485dd08051ba60cd81a10186077408a8ffc8dcf1b9c37c86e89ffb07f4066802f033606847fe501b8dee17cc42e901990be20c23e9c8510fb91cd639a87d2a02b001c00290148fcb20dc3f247e386d21f8a3c0c8510f01405e1f08f468fe71cec3f948258ac20e3239bc73710494056189860f05591e5639d87948fab1cdc3ea50138b6e1f7442888268fc7156c23e8382850f0d24143473f8e7e1f8a808c7930f0721243c14753906e1d4a807c15302ae00ba806c15502a200ba1adc34306b53e5e038821a9f231e9442f885486a30cec1a84f8f9f1e3e441ef8f969f1f0f8c1f48f8ea01705d40bc83d6a0130fac7cf5007833a068c0ee5005838a07340d750038e021be412d8324a0031c0437c817706453ffe0348ffd80da07727fdc04f0705395622284571ca936a61b0845f06ed33d67fd8cf5006600dc6d44cf59ff6341401e8cf49ff700d401d804119ed) (ReplayFast.packedGroup 6 0x4776806802f05620bb28edc28d23b31bf41ad51d7856a0c8a8ead00f0935417e04c81ff20bd474e32f82ff0d0147462518abc9f230bfc0a5865f05ad1b2e25184a515450c5e5218acd13be1a84196816b062e3e44365512d8afe44b28e4c15909393fc60d9909f0e5e037c37e828d03e24724851825906aa0c24862851b0b8609c27e7cdfb12ba3f3c1f58ff08247048c08f81dca39f108c24a51cd828606a28e5ca891306129453c51c9a03a0a1c37e85db06ba0c2486251c782ee0c928dac14f2369471618b87a78f4e1eea8e1c25506494706072820d051946fe2118498a36f17748db51bd93be138c54447a382b2126a37bc7a30ded46ee87c828ca3730dbc1b684c6a36f03a414651b58cc20b523f6c76b0fd9216e0b586a110b606628d9c7690d991cfe12b901c87f30fe41fb85610e7e0f22894c0e9225146c6046803f06f246be05c91ad8e9e1f4239ec73d0f0d46ae38486e4a353013c88051a78d6609741925183868a460a8d2c049219a00ba8d1c04923434334041519f81b2092413d519d83060c8a1a8c35103321d9c3e0519ba2c20dea8b6d16d04aa0d6c0e081c522d54666397909ea0eb031483a516782d6459a8cbc5c91b521e242f851958b5609c28b3c32d22cd428e0f890a2a32705e40d7519190061f9a8c7c6fb0e061b92416c74f105946366ea8dcd07b637428c5c3df1e9546263358714a30f0ee48c2c5cb07ed460e35783230c43188438a518183de45fe397835a84f7172c13d517d8e6e1dd28bdd00b08051cfe39f876ca2f300fc05d5177a2ee0fa41f18f42a2ef3d1c1ef8f52a2eb169413151738d660c928b8c16b065206628b7c32f0e3a0d428b6c2550df21bf419281cd229545ae8a58705064945a60b591678d420c5a8b2c71d22c70d44367882f0f7545863be87d0a2bf41cc3a8515d8d460ee425b515b84b216a28acd00d05dd455e35a84cca2ab16f429c5153818e03040175151899a132c21184faa29f013406651498b920a648a4514d81be452e12a901ca29344e441d85f090b71b3c3b4c76910b5451e124826aa28b019410c51438ade08628a0c179099544fe0b684db0d3e12da89ec1830d6a132a89dc12d032d17d6385849a8bdf17d437585eea273079489bc72306a144d63aa87c0a267037c80e5131906a17ca897c6a9099520ee3e1883aa25b171c2f9512b8ba64072894c5dd20393d7e7218f5ea24f352c22e8d588eaf03d43ab85f2a24b1fcc3e651118b8e17aa871c2311d15436e747860d1d0d435e0f7835ca19b018403181dca17715442c650b5837e20723abc757107542be00f8082a15b152c88650a78aa2439a850c3930935425634f8842a11b3a042a58e8ea117010c88650878ba60a22842c6cd0a8a1b3a841c1fd21ad1ba602686e8850b0d24142507f8aae420a81fc361207d0a2e0fe828a9c170d24705506983fa4332832c1fb212906ee14a81baa0b707f486d50579c86438a82ad0872109412e01a908ca08f151482350358a9a40ea7f0c545209536a614a906492c70d14888495d87ca3f82482c03921692196353905a90c70d0485d486192ba258a42fc2a1120921760fe90a690b30cec850485783ea42b2429c361215d21461b0907e90931654845484389fe41a2412c363104920de0209034902f1534820481580864152404c66520ad0aa60fd82a886a70cec1a9427b868209ea127c1f9049d094e0fc825284a307e412843cb86ca0f2a1c4c36307110e3e1b1838e85af0cfc16b427d868209f21e3c365078d0b4e19f82d284ff0d0413f424d83f20932156c1fb05590d3e19d834e86f30d841bc47c5808636a21bac36106e90df61b0837c883b0d9c20e438b86c60e2a1c6c36307190e461b1839088330d9c20c442186ce108220dc367083512ce27f84b2896f13fc25b43f78a060fda3b5c7c50ed51f0e3e287c28f5b1f143d647a38f8a1e8a3abc7c50ead06fe40b81be8ecf205c3b347eb902e1faa3dbc81710111d5640b875480271edc00947b58f6e1ed23bec7b70ef91d3e3db874e8e8f1edc3a347998f6e1e6239ec8150e79200640a88008e9b20543a647f5902a1fd241ac83710691fa641b87e88f1b20dc3c6482f90b2215a401c85910051e9e42c87a69037217c40d474190be1d023d2c85f0f491e6e42f879a82e320bc0b84821905e210a408c82f10211ffe41787fe8f6720bc3d9480f9092203a3f0c8490fc11ec642487b08e9721243a547fb90a61fea3b8c8510ee11cce42887328fdf21443f746f790ca1bda40fc8610ded207643186f69037217437b4519903a146240cc81b0a311dc640c85188edf208428c476d903e14620dfc76f037d1dae3b881be8ec71db40df47418ed606fa0b8c76302e1004e3a080128e7b1cf400947398e72004a399c7330025080e0fa85450405448e028847907050c5619e8314862f0cf418b44b589fe12d21fcc50307f10f161b283c487930d941e443c386ca0f0a20fc367083d395622f8e54a2030da488050ef868a43ba1acc34306b143160fe90c49ff70da47fd50d583fe435285fc345217d43461b790d0a0f715e483d50b18b2a42c283bc36d20ed41e61b69078a103189c840506386da418a87ec549208941b61b6906ca0a30d8c8285039809e40e2214c505085140a61a49028a0470d14811428986920a22147c349051d100e2848402898b)) (q (ReplayFast.packedGroup 6 0x1d8441481370b6e143e1968a3084a330c490883af164e2f04128924d16c60d141a382bb020e2f4c228860d0a1e18d4021919b0f9a0dea8cdc0430eba1fcc3c3d2130269143e0218451221509469088bd308a2183429692671756143c5f2919b0f0e18dc41e87ef083e12bc8318bcd012616541284787a4222f4c228852d24ce2eac15c853304960d141a48bad04ea2ef43628bd90f0e024c5e6922b23ea0cac19789e909da26c28fac34506920d0c4f389f1065a13b44d94787849609d41b0820103ee0d141a483430f0e279c19689b3034e030c0658b63005e010c09b80550e661d623c3c24b04ea0d34195832f176e093415e878716c61d7c0218136a33749645b182bd176e317e125876d844e2eb2128c78124ce2eac128824a8a1f14b49338bab24222f4c228860d0496164c3b6800f177a1b0c31b883d0f02094628782508edb14b49338bab0b2648445e984510c1a2ef436186370eda21043fa8829083e317c84c476d86c2092c0fb876d0ace158c5e383ab17bd317e25783dd20c62f32287c27517590ebe61883af0a962f021d7cc3124220d141a38bc117d6187415d82c1020e2f4c5b18453008615042a3850d0a1e092c0fb82bf17be2c9c5f28bb724c62eac8fa87590fde107c257922b179a024c399805700be2b841d78bc69863092c618854f0a9a317a81dc44923e9328e00c8027019931261bd9125083930c612582211861310e083925a9863308c624824b043e2db4125821f1862310c15f8c1c9863092c10f804524224104618860d08aa043c3b9877b0ef21fbc3af8821083a04d4251863498bf328c15f8c5e9847092c10f8c2299bf183481d4c4984960af46248c5f8442317a624c2bd058248441528cdf189201148cd88169893092c1108c48a4cf0d141a4923c99bf11742228cdea4cb117c1bd5263868a0d242ce923ca4c312c41e44bf386262fca5a2cb2f24662d1292fc61b217931ee0878134989331ec1608c4895cf0d141a4925684972b9c1a383492032092a92ec52d04c5496e0878345068e484415d861d19bd4966086810f176648445e9525784e2099c2ce8262a4ab0d1c1a490188ec71e743b152318a4a170a125cae7049648c2929c2cd249a0b1a928c045243d493e2ab865b0a5a170a926c345068e492e08c82baa46348c48f783b6944f296417a8a26a493166c83652478aae1b7432d510788d2441a922c345068e0d2410a80210576149c10b523d8132098a919c345069247fe2d380a504c5092e57383470692092c28d821698eb2de453e4c6d802a0e0a632c69116f1304e00c838296f32a24251898284972b9c91881d5068a1c041a3870f06920d0c91983b30762126c10a8217246e015400f80210a4a149c2af869904c60aec4308c131892319463a8af716f231b491e861504952de6239847116f231ec086923512af440c825424b86c611041c787db0fb21fcc1258b7908e647fc636424b83f20d141a48035021a058400989670496255a91ac53f2469490e1c78513083949061c7841d247f1fcc3ec523d98ca122c636523b894624c291bc701068e1c3c1a19236a473140c06c81bea46f0c3c3288690a46b183c6055233868e0d241c18015042948c61a38349245f15e4038821ca45b162c348522b8b36418a914c01f0199489e022854f06fa1f44912c77d2081488e1fd9024a443150c0228445243f466c820521d8ac20e2290dc4b920c5485e04680baa3eb058c09a4c0b8cf6118431a4ba58ab6485a573cae7181647d45d252198c36196a90bc4771ff5485631a921389461072908c345068e483e0928627057548362cd85c2a41715547fd51478152451a573c3b515cd40463a580b897e7000c002825320220ab2573cbf3174a08d45735209826a440c31a45b58bce16d2903c08b01751d2e3a58776a3ef15648fb52058ac201641c752038e021c3c34c52018c2a47fe089841ca3fb1c043878694a3f7410431a91f990421de28fbc04b070547d611b8bf2a3e7186c86851f18e021c3c34851ef868e0d248f6c065042946160ff81fd05111896219849c8c43189431051358d421b3a39fc02f21f21cfa888c6410ca6382282fc59d0b853fc606c91848a331fcc28c4eb18df61c2c3024d8783061ad42644a1381b6037401747a9a26a0d4a18ac16b0d420c521aac67105e1053e330814f05ad0c5e0f880df062e476480e431783e247947f890a301be07fc124809923b608148cc83170192031c8b6835b06aa1bec18485371f2e284c5648acb13ba29044d387a91455284e5098acd0b622a22509cd871356284c80791d09b0f16c44e58a37143e260c3d4c32d22d23e443ce87a8942744444d54317862e46647f890a3015207c4064916d06b627745658a41134e2a1c38b91ec862f3fc407f90a31fe203248b681f106b61c5c1aa80df23b60c247cb85370dfe1bec13291e5040a09240ff83431b0e284c758806d204e454c82f8da5023a15fc165862b062d3ac6758832d13562b34888c49b23a1284e4b58a1314863e442bf84070f3e28e441a91109d6325344ef84a3093627526c3ceb11b0e08d479f51ed83c2138c42d4da59ece369411a8edaa3d707c41aa51e984723a2a8f3c54f06f54796186872d06b9216e196885aa3c7478c8f28ea5046a3cba8f2c243047a39f28f1cd471af208dc68f51e1824600ba8efc30906a9) (ReplayFast.packedGroup 6 0x332c22686dd0a12252c4b9d163077226324a5cc5f128b1bfc3868c6492871414284894312960ee44a24969854638c2226c44d19ca14144b9899312d207240e882c3035911369098b9b19e6339428289731326050c5f58c8919b21b142268998a42733942828973132607240e88129035947262838505178d466e1f4837c92e7339438386ff12e61b8a8c6d1030c6d45de0a181ac92d31bfc4b491770e0e1b8a8bbcce522c626ac26b8982a2c714144d1496999ca14144b48973132725344d184db135525ce32b8643086e3364221899492d331e4672870703ae1bfc0e481d10e1a1414644835d035e06b40a182c117d60bb41918cd912d21b949158ccb088612c44c949698a0a458c4b98969065626928b1c9ab12ea258426982f9132a19444d451318cae1c1c37f86e2a1a3404c665427b81b209ea618c5070a0a2ad42848a9314fa41e461850aba15204c284cc4a90ff61f22818c1a70b7e13da809c5050a1241e45d58b5907d633ba718c7230b8e07ac621cc4306a5317e283899c988744c43df4c318772332a611c441088a2fac5a64bc197822d62605c11b087d2fae283850517992f9630d843697a706a427a4bcd823610e25e3c36f21012f06595823716652ef616782aa97672d0c8698b2c975714142848b9d8b360f425cbc3db07d22d225c4c6b503060c924b2c32f065a25925b9c71d0d3e458a5b6d17723192dae6d58e3107be38ba309c6130d420ab25b1c72b0d311a6e393869a927348ec49c47f58a7e302a3c3c75f0fea1e1a5adc08d07c649825aac137083e1fbc3ac47978fea1e5a5a7c00d071d2d1691f8418967748943fb4b358cf6129a590c6a90989215e0fa84550c1a043c42b8b21106d2cbe0c6903120812c9e2cd83d496431dcc3bc87ef10424852568c62f143b16c42c04a1183ea20da4fcc525043127b62d383d693cf090c747484f8a2a0f2a415c08d07ca02e240ec2351c69206e279817909f51f0e0bc84cc8edf02342c8876e8f330b6410d47838d561b823b7c3e5078d1afe85590fc8d7b0fac1bc450f8e061bec1a8c6550dc10ce633991c885a302342c883e520260f1a154c03d006e33f2153c25b02fe0c7a104c113055a0824820425380820c4c08682530f0a1e043ca8773055a143482042798972434213bc04523cd093e220921e84170cb431b40918a1e082c048824d88821e4a105cc230a1d08263c88772831707941a84111822604420b8c54f008a4102088c615083d024628780910496087c61040918a1e0944125811116762cd459080450a9e043482087730ef61de43bb877d0f221d7c3e787b310520b141658171055a181c0488b5b03161a341128b548317155c923865b169e1ae40c8833481231e443c08ad101222d141ee845f06f905c6086817108be04da0b8c313168a2cbc0868361068e0d241a18191065a0ca45a7818b16b61b7450e89f9054e05c20c5c3dd0b2216da0b8c24b03ee0d141a4820b04121dbc399858f010a098a088c50f04a205c461140918f660bcc086824b06720c4c2c9818b055a0aa412782530d7e1af430882d104ea09e413b8091103a1e640df81e10221062e086824b06720c4c2c9824f04a60ab41998335055216cc13c827701221844309872303160b4485a4171808a153c16282cb20821dec3e7817124ca2dca0b8c0450a9e41043bb88290ee61e443c0879308be05c45b5923324c6499c5c48b9d0b1e14742968b6d07ba16dc2da86b9172e1a3432d4171862605c4127824d0a2a003c15641718f06092a088c3130f660cc40f4871d06a61f043dc81bf10360444048869f02e11e661a28343025e0cbc4b247938a9e49423c1c27516d91d763e1884e8a1f09445e08b2718be2ef45db8bb30a1e2d8c1618beb0a96183c22e875d175648cc9319267179a2f942c783dd0d86426431b882110551d765db82c317d611742a5804d177a1c241a2870106261d74083811317a61e0c3c981a702861b8c51e4793977a0c4c5db82c30e120d14380814708de1b8c5224783868a0d0c3628bd9034e11bc4dd832f145d1d76189860f055a1e5c3c987910fea1e0c41e86370d861b145f28bd921622f3491584af0972107c5e9450f977a2ecc09482cb0f32061c021810d08be04dc3ac875d0f221f342878bab06260ab44d8c50d06f51ebe3c887ae8f33117c0868bbd04960d141a4850f17560c4c3cc861517a62eb413a89e9136211b40c88bd8936716ac1344799977a04342878bab0626010c1b0824b03ee0d141a38349055a1e5c3c987990ebe1e0c4d9813721622f4c0c88bcd17b212e4236922b20c628444f48be50b1e082c2a3876e8a1f48cc9319267179a2f942c783dd0a8e143a4d9cbbd0fa21fdc20e841f095e26cc4f38be50a8e0dea4f3c4af0dba48ac5ec84b1179926ce125834506920d0c4d98be524c62eac5d6831304ea27b44d8832f13cd26ce42983dd179a41e41fd848b178d0ebe1fd809b09720f4a047d10b0c6d016e0fb808f00b6004a1a6c51d0a5a196a128d21118620ebc5e08b2717a609445f582c1057e2d8c5db8bbd1886114c8cd8bab24262eb4125834506920d0c13a834d13ce27c44d9832d0cae27e2909cb6323eb010c0c391148a1f010c1a2834306fa1f443e58761105204dc2db832f0a1d466e0218345068648cc9319267179a2f945d6858f07ba0d341be87d10f96))) (q (q (ReplayFast.packedGroup 6 0x145439a83610e1a1bfc34887110a0e14145428aab02362d642938c5706de420429a838518ba07ec3b883c1181e43fc1db80490e7e45121e0c50520a2261c25183c11345315e1278a95197a0eb41188b1e9557141423f8ce109622aa253bc5410a26158c2b08a951556118c53b4aab807e2fac220910923352a562838509181e434c65e4a8587d200fc2a083610a0e141454a8cd108ae466c3e387d30a2a2aac1b7908118ba07ec3b88a8516b714241e08a9c9557141423f8ce109622aaa5acc5070a0a302a28ac5070a0a14543038b5b1816338254ac03f0a82118c8cd87cd1042230c53bc47f155d230e23185410a0e141408d843f0c0e18d21c3c3c7049e141c2828cc519d614fc1c38441118629dc64c8a9519aa0dbc8408c570c1e19ec8864a95998a0f1c1c3904d14ef093c67586ff0e1a25cc66a86910cf6141c2848a6f091632c486983a9181208c45874a6f8a0e14142848ab7152a0ee453f48c3888210440008005007e00cc64c8b0f12e60ea466a8cb10c1a122c9204387870e00fc0198c99082f0ecc587438799d62fac66a860d049e14fc662808d16b2230c5bf8c9908a20f7c28385050a1229d453b8a6f06fa105c1e083870f8d2dfe028910096b32fac66a8ce907ca33ac12786ff0e1a1a44223867b14f5230e0fa8bdc8823141c28485630ac230248698cb0878f10445bf87e318b232044618c98870f1f4c1b28387078d230e1ef803f049e15045f28cd5011a0d9428385050a12322453a8a7714de230c1be8415082e0f043e383878e661dc402a838716b132265f2844519a9320662c8c8108ae0f8c53c4c8187c62f942828c9518f312c45414c5997ca33046628c9107d2112c53c4b7f971a2e545f28b9109620f8c2828a828823093c2088b9516fe2e32618c23716e12dfe04683e316ce00f45f1877b0e9a02ec0c98b7e97c7150c8224b9b8e6e16025acc55f212232c24c0c237185d104623a847d0882093c2088bc517ba2f5c5e88541007e466c309c4b10f8e1fbc08882c117691046127844108fa11d405481c903a206bc2088c951922326464084b103262602208c03d0a86487a127cccb193a2f8c2a7841116b200fc1278612962f4494088498f8ec204da4a2c5050a1241e2226c7350fde107420d851307720e22208cc310c26263c6728411089a11ec5cd8161162e11b44a2498f98f233644c787d10ec2133c6658c9d0c261104283850517361204021836f210231640868c89032204da63cc613089a075c37f81c90e1a0b04161865118f20d741768860931f332c64e86130882263c1bb4cd9999632741ed90d09997184c226841108fa496265bcaaf17a7141c3654ad7974a07240e885050fc62f4a309c44d0c26327456b87e317352b5e3098c9d24a21042309c44d17ca33642228612931f01145f1498780be159c1c64613889a2f9466c84110a0e2a8c2458cb70c262e6c0b083ad162d184e38686ff0a0e10443658aaf0d320b0c226c5070a0a33cc3099215193a404c2a5898f199633bc1ed83df19ca2d6456b844d09ea13cc0c381a70d722e6c021903119b20dbc840843718b2181c4c350318c1a463481b4ad788222b5c58b9169242a327456b8b1700721104309901319960f7c5ac83db19ca33cc2a584110a0a11bc0d38cd909ee183435c837b0f9a208431784a318612b5e90a8c9d0c26404c66583df16b20f6c672898f19de141428480ff081a40c490a8c9d24261104679854b08222b5c28384fd0a0a2e6c24290e10086103c840837b18b21f1c3e887cd0f22208402d52158c261414284923b16b241e4665922519de0f846729103242a0ecc58b52258a12184c282923b16b241e466591a907662c5c912921519c948ee208923b19960f941f18cef19ca319492ccb9b24a30ecc0b08b16a47726945d58cef07da0ecc6729215162d2a462838a7c951b2a442518a8c8e731fcc39c52258822484c0b084b1173625cc66c5215882211e48b4c161173520563f0876e8f8b061c3e246138f5a104428386128f5b1bfc38686911511184e2518a7c80b7183c3b0854b06c2205408686370c6a07840b68613055a0aac26d84b5065a052c402880b0f3a1eb43b58f9100b645a2909c4110dfe1c3428286911586458e283850509462ad2226c46908a211345cd51038e0e1bfc28286e109e542ae2388be4928b251466c473b8e761f324c3c5052352261c27984f5193a1ae40c3854b0c6e440c40a4e318dba141423d84f298cb15648914c5f87be0df25bcc1c903a214145e949878a0e1414220846908aa327466c9101003210e24c0c50513b125ce2398bea9297141c282850907a60f44013852d087d0f662828509014a169c1ec494589160eb465b47c58d7213da226cbeb19b1104620886b9089a317c28284f309ee11040c3894b128a11dc23d846d193a2e6c66c80430f8a043c855494b92962eac665850912e5252e226850508221ae42798c5f130e33ba208c44d18be252c67784111302261e4c78c9d08d6336424583a5196d2606208894b18be1c1c37f89870dc219245bc44119296113462f87070dfe14142798c65130225f42088cd9086e186c3704c658a0a13cc67787070dfe263c64e89a519960f945ac8ba50dc12696282850907a60f4400b851d0705263e80983dd1995252e28285091756332c4a589a5131e0ee44c3494b9756) (ReplayFast.packedGroup 6 0x1a44233851988d62b1c53740b993b60d8c1d4857d07b22fc40fc8945165a001c2278b4f1756303429e85930172269423b846b181e3014087848b0c1a146420e40b987b22fc45d58c0d0b262514596808b000e00ec05c8bfa969f15f44a28b2d000e30241ec8bf1089e2d3c5fd854100860dec4a287d1165a1d3c1f4818f240d2d3e0948c09039207444a28b2d0356063c1d98ae915af05844a64ac78916301241bc1f5106e425c42444678cf6303a227c44f08ce117c2308ca488cf1124227844117ca117c64a444f88ce110428f84370ab6113c2ac910288cf0ecc22085070a0a2b1c2338c130871119e2338b0b08aa0f1c58f4467847a11245eb444f889e33ac22a8cd4889f119c2278ce0958f11045638be508b611846754ac788b6112466a49db93b62a96283850915ad276e4ed823d16b5145628385090a2929de2ad8ffa93b70eb461583ad046e2f2a4c3c0470132413a3d6c10f207513e622a863488232f2c11b8c2a87530ea42b085630f5a2a5433d870d0afa1bfc34889a887531c342be86ff0f5a1a445ca8b4f0ac2158c2af8cb7176610440948161173612145ad83a917fa01943cc44118ac615845d98b770e1a15f437f87ad0d222e5465b8a950cf61c1c282800707922a9427c8143170e261c23c894508221b8c53b84b11512276c2718ac6970f19ec2858513170d2ece2b085630f5a2a5433d8b950a16144c28385050afa0dbc8408b9b079213e44b98b87130d2e6e2b085630f5a2a5433d8b950a16144c31a883d0f22157c0b08b5b1736261c1d48bfd18a243140868bbc973719ec285851321151eb65ca85610ac6142c289855f0a0e14145cd8b7706de42042d68be508e2186c3d68987087e010c083802106f6286c84887c702c22ff45818c510f222eca5d8c04102692e6e5cd840f172a2d3c2b085630a16144c2af81d703a20b0c15f84f90f5a049c020810f176204d43ac8791047a2d6c1d48bfd18a22ece5de90c4976301041b4871103b605845ad83a900962ff464181fd00ca4514597802f154a026480e4b9b930e488427c4b958ac2158c2208b9b152a2f945ca8b77088a261a5cdc5610ac615f4223845908c22ddc2088b6907912e5622085610ac615f45f28b770892110c0038411174a2a925a7c5630ac22d3c11d84f8970f01148864b778a0e142460290d319592d6e28385091606434c5744b4f8a0e142463490d317ed2ade3b98816954b141c2848bb28c27089411e8ae889f3141c2848b5a88970f24003824f0a0a16b427c8bd7165648ac3f18e3117a22f145ee854107b6112c3098374904f08dc11e8af08bcf113439a8b4e8b6f1d1c3ed45b589162ada2d6c47517d513e61e4824f046e08ec1618c1e882b03fc872441386de420416543c996ce30c412741f797222f1c5bb40bd88da2f9205cc3eb017102ee2d68580817340fc35c80ba800f001c5d5800707b20026054826a800f093c003823703ee02e40038009007a093c2a181f5185e310487e83e50b2202345b484f9088211e423d85b6801300f4127854318ca02f461380090fa21df45f140bd846e093a004cb691c622a146608cd108a20dea003c1f7017202f401f8b9b049e1c4437f860516d22fa45eb8b870a7a00fc0048003000e141c6488c27130e16441f285e70b6a209c3e987710792183420a8413194a11ec5524b878066141c5d88ae50bce0ea45e5848b157102f65c38be903ee02e46328b95178a315c05e8bd0972b07dc05c8b951736315e1ef8bd0973731945e24b9583ee02e46328bc517a207dc1278b950a7e02345cd4b95817207dc12787110dfe2e543028c651c623344652808d0a820f7c5cdc5bf0177141427984f70882061c1be91ad01752e560fb80b9170e2fa45ca8e3119a12e565ca83df01792e566328e31194902f61278541011a142405e840d088203b48d7837c817b093c2a08a850fa21d3c05e4b878b5602a4138474d97361f222dbc3650ee61dec3e78c5f192a32944c3860d0ee113e6282877b0eee1d3441480bb0b6e061c27c40bd8a0a142427a840d030e03b405e4b6988de2faa5adc5630ac22b5e5d490d317952a161ef8378870f46b41bc40b983ee2e341c380a916f22a145c1824f07be023405c867b174611b45c88aab89162a4205ccb83007e093c2a083790f921cdc3e8874f0f5a14242c085e1081a03b405c4a858152093c37f870d078e2e8c5bc86910cf611ac537848b17210f1e23b8ad6870f093c5c385090a0e434c5b4822516cd07de1e381f7172a0e1c5c647ad8a0e14242b1856116d2434c5c3438787c62e8c12786ff0e1a1a4433d8a8883ef0f1c1c381f7150a2aac1f187ac95570e1c1e381f7150a0f8c4b9824f0cf6141463c8ce0950b093c6688aab0cf62a12555c6ff0e1a1a42542c9731982141c1d28ca909162aea53bc5070a12158c2b08c0121a632a23f6c7ed07ed261e28385090ac6158428acbfb21a632321e0c237184d07de1c383c7049e1bfc386869107823244652867b14ee2fec28a856303ee19ec22c853f06ca12c464a8b5916b6181c4c34a77994a19ec22c853f06ca141c282850921a632342b08515096232541b7908116b2313c5ad860703f6261e3b8911c8a2b141456143c18e1a0f1c37f8691070e093c1e0867b14ee2a121e0c24f0782158c2b08a948783093c01f854108ae466c3e387d319a2)) (q (ReplayFast.packedGroup 6 0xa12641c9a7094a2ab2640c6fd0e161a6263cc3ad093531a6032806305e1317e20385de98b30b7c10d4c5787ca0fda628c67d1db9312671181611a5530c608e81dc9847074c0824c1f83e20d72609c5dd0819303e37e870b0d2130361fe90249813302475d83e11d6d30261ee83e71d9530060c184cc97fb05dc1914bfb81be0a1a5fbc2830bbd2fc66f583dd1bcd2fae5f58eb707ca36da5f5c3eb07ba36e25f4c3df1be12f960e081cd02092f4e0f681a897830ff48364bbd8c1e04341564bb38a3e146c16c879900420aea374c1fd0dd12ea622a90308413185410446bf807a1afa39fd1850e7d2e6e2a3903e965b19ac5964b2f807a2cba5cbc72322912e568f79068970f117459b4aab8ad22aaa3a7d0ed0e9d2de62a091168d370d1434d4b77868248e25a9c0d9230d05be0b7915c920b0d046d4488f8a9e223a233c44108cd0aa602282a88c4b19ac3124315865a0c52460c1e522dd21261b0890485fb07e442441bb85fa197c0dd48ad88ea47ca447c04506f122064608881115a0ca4447488186560cbc44048c1914e230419688828173115405c4b4fa3c608cc1208d2a966f152c1bd4b3389720f5a596c5350a66403c017839b09351e8e33987a2965715a42b5871485ab197c16a4aed84aa2e22574c099012a407256bc027003204040d280cc95ab05e42644ad38e161c1431490ea958f072c0e181aa9557165c2a8853895431c4c385850702ae126c548c06b03b92a168f1899b847e09148f4498b8616085a4a4c24b0446087c57648ef83ca07ac0f488ee904b20941f383dd1f6520967d183e11f3d1d3e4d484a1157517962d380a509de0f5a2dbc5d50a711466392869089fb194434b44678892118422f8ca517ca325220bc1e522e102e60209030816f183c1554087810e42ac05c80b7078e335205bc0b913b602dc04383a90afa122c28381c903a20f1c3f183c90356119c20b83b3161e05844a444678792141c1d98b0f02c225fa20bcb53007602c420b805902c20e3c2db807c8173276c05b80870a0e07240e88505099e02e424587e3035610dc53e84d9156910de28389d48173133c05b8087215607240e8857d169a001c09481ab031e0ecc56b8b0a816f15f404389db215610dc8558ba50fc602dc1e4894509160ecc28380b9160e10560b0899c8173141c28284b1156902de1e489450a0e14142848cd5198a122c1d98b0f02c225fc4cd83b91315021e05b857d010e0f242d68007078215044ed80b9166e2d345958c230c2a044c2458045189102e62be80870792276c05c8385082a0eda227c7ef0839112e2459200816f15f404382c10791021e1e08087016e4724225810f17ae08ec15f8c708897113c2a08a1a816f021c1e0844f0a82286c08380b707b3043c0868c54816f141c282808b8c3610fa043c0b908ce0f04227854100860dec3e8874f0a0e141428c80bd0c3610fc00c808b01da021c07f894b18722ccc5b68c2f031e023405b408b80ca020a043c3c1089e141c2a0804306f61f2439b83a9010e1604251808988162ae2043c46701fe03b44ed83c1089e146405e857d02be05742a0804306f61f443a787c70e6a17945e08237010e252c0218bdd08962e5c05b408789fa002c0458087011202344128a850fda0f645694a8589fa02240468ad50fd914664ed85190172119c03283c1089e276c2a0804306f61f343ff87c70e6a0ea428385050a120e2455a84a70afe2ae42058a7d01060ee400b83d3130326045e84943854203d228cc48b086d119e4ed83850afa0eda1e0c3c11789112e595818f17b910de5eb8237186502e64ed83850a0e14142be80b9180210dc5fd83b70a821464220844b06de42045fa894306f61f443e6874f1042119c1e49235181e02f430d8c09087e0f6c00c8021150a2cb4046818f016e03b40414a858a0a112c283836f21022fd428c844113b610dc5fd85410afa250c1bd87cd1042119c1e49235181e186c21f8021070a0edc00c88c381fe020a233cb6908ea302460784671185250e0228ba88bcf00041bd444b93b63014245844b165a02e4600843717f60f7c548444b93b6122c28c8441086e2fec2a083850afa0edc05c8c010752142407f894307ba103460685e10bce1f1c411837b0b02010c225846692872aac4ed4519886e2fec2a080b91802276c283850512862cb428c8c0908ae0f6c1ba87cd10422a14602848b09622a82542c5070a0a15f41b7908117d62f945fa8ac70791250e21b8bfb0a82276c2be80b91802141c282800700762a141ef844f0f9a20844a18c0506de42045f28bf5158f48d46074943891629d228cc43717f615044ed83850afa0edc1d485050a1203fc20684f50bc2061c0d383c9089e010c1bd87d10f921d8439b858108ce2f4c05e8131021e301221bc0b91802276c37f870d0afa250c596843718122e9434884670a3229be8d49102886f250c596804f0172300453791a9181a0f8437f870d0afa0e0c28f855b086e1a446078467180a111c53d4a6f817230044ed86ff0e1a15f41d98ac712e611f4602869108ce122c5374ac795d2276c28385050afa0f240b08ac708e2301424584b113352b1e37f870d0afa1a4423389a8928702e460081c903a215f4054800702522b1c60481ab0766063c574816112852b1e2be8007025202a405c8c0113b61bfc38683c716f2) (ReplayFast.packedGroup 6 0x34ea961d2c31af139be9648245045a08e473752cb8042086a964d2c91cca08c475252c9847a088c77f4edb8a8e150476d52c78a8615242a78fe4a58b15cc10c52c19a4634149608d2ea587089469952c1808642b295fc0452159423601c90ac9b4342342a6854f1e9936362e083509a2736346888d1308a2345a6c6cd8d08d2114c6d04d8d9b2a11546c652bd86f61f443a3816100fa003450d52bb9e9a118471752b7809a11bc93650e3a1c6355495b8d1aa1c74aec8718e62a57708f41118ef4a573355411d8d1aa56f08f41128d30a56b183431b52b394c60a544f952b185e20c3a956c65525594abe38286fd0dc20d44956c64321d54aae3258518a3c3403c8f04aaf8d962aba93ac6fd0e1645c2786c20124e9015e02c80571e194aa6021846921594a2e313928aa54f010468852a58a8e3fa28f4c3291155291652291e8a36b1c1437e86e106a2190c2db516f880e45ba8d6ca65235a25d288cc7130e2240cc0ac911890f707a443b42f985f221ea44cd1b514551a8e382870b1131197e44f88cf1116232445588df0cbe136435152a38e460d4a950ca5d094625d2365c6cb132921d64ee832914810be617c830510e917c639185f09bd71c1437e8deaa53f04640a3529d8e4617b2876c6cb21da2652940c7130e22454c07e9281203e0b2a94dc36b06d20eda92dc257018209aa522c1e903ca25324deca4506560cbc4de4a45948a0ca44f046cf824a1212350c6a102d61b3a3b4c255056e43ba25ac69f02da136c25a46cf8ed21b3a7e9c2bb05953f3e12a826893cb176c4f2864325212926382870b005e4a4432182b90596046c31449e58e0a1bf437083510c86382245fd1bf09ed10b606080c706d20e0c7049153057210b243dc8bf10f527064f2832b065e27024f2c9e50652292248fc8fd123d37ee38987110b42098c92d809d03b925766fd8fcf12ba0fb41f48fd2a27707fc133490f828606c247fc4e1227523f647e88ff065a243a94cc5710bbd4a5e32182caa4df1c1437e86430dc61c2c8c682b724de18a293fc72124fd1e7e06980d114011e363c6879ea52b011c06648fd86560cbc47e52938b2e170a948c597251f170429c5275a4ea00ba946c3930f454a2e092843c99974a2c134405f80be332a810c7130e0a1c4437e870b04d21b840ff86430b6e168481043a1874201ca886c70b221a16da945c09901994a2608d847ea50f006c01480cca50b0e5c0395229802a48a2941c13b035140ee382870b20754a0607b927522a509fe06c827e85f321d417c8870a4ff1c6453348bf917e0bdc451527d8492099a93dc5570b8549e693a82caa4ef190c15982c6a4eb1c4c388811d19b1029e12d80a6a4b7028492d52738a5614c42ef4c318e261c1438882691862496a938c9c514620cb4533526f8dba13d423782caa4db046c0a352518e0a1bf427586570dc50b4e0a582d2a42b2b244d384a31571282690a925109462822935c571074549a63908a62a4cf037403952638e0a0c8c92d5261949616c4533525b8b42098a92cc1ed01920412611c1c3184529ae06e815500e528ce236843c938f29ac4e3832d146549464d3897505322562920c64321bd475684b91d4a3d325d40f089c48c3b18748f4521383fe09aa504d213141137fe6ff8571076d48ee38e8acc829f29740a78a18a473138c26d8a82a3c31c4c388870b00e612741b791e0885b1c1438585330c5210b4017516f8a5245ba912c59f07a948565648a6505322832909cab905322972903c097012a07728f9c2af217e072c17651e9a10212128e9c027028d46be2518a08a35b129452a4bfd856e2ff244cc6430c5121d643a82ff1131467632b86e0a3231c2c0ac919106720dac70481fd2337080417851918bae176c385836f210238240fe82f0903f149c29685de8d47140c0b786a3103d10a627584289bd7195c6f547af8f5e0cd28c6c2b72339461e0e0835a8d9b138436651718c961a528b7c52f0bbd1006200849aa2d305dc8aec2af064545260fe820105d5451638286fd0dc1207e401881ea23b15a42c6510d8726413a2dbc5d90b6d442615b832297d33ed45f48fa6a2071c4c388901f028d212e42591d2a20305dc85f50d1809a051a84bc36f06d61252845c15905e240cc840c20106de189c29c507d8dfa1c2c31f830b0d2941a60ff81fd17f5413e2128494a09b14e45a7c425206508fe5a7823f23c5379e24d8de7092940fe0b7919116a540ee26681cb093940c634f816d0d9b1b343b4c769032d404e11b821f1a753ece69482371b453b661218229046a39ba767c4ef228138c60ac82f08def08d47114661867e198437b814e9be30abc1654c3182f630c41914deb89e21b8a6f3c1530879370615790be9b233af411a8d909b530abc85f8cf383960bc216ac14b05a933be26584c502fa42f2425c82f109533ae0b78a6099d3072c2654ce586fe19642ae4cd98242077266acd8b1a82365441b8d109997159c1c8485387ba214a662c15905dd21660f2832f10b132f640187ba86a31c1437e8350850f434c83e8286848300041bc42278482089c7374cb780da086a658ccb11af208ac6994cb1848608a477f4cad847e089c68c4c9d9d7e37041ef8ece9907320c5644c0998123b3c75f83db1db132660388218991b34641158d2a98b301b462c4c898e0a1c4437e870b204e)))) (q (q (q (ReplayFast.packedGroup 6 0x1b74321835104ce409436580fd010217041c188d796da31d2365c7050e16126c6748de681fb195c504874f0d96235c4f240f79e321c4c321836b0ae24a4489d87130cae16fc02a808100fe0fbc07b80fd018203241328a0522360b148b78f0c8e271c1437e86e30b7e01541f7927500fe0d4438987110e160b1c166811918ca03ec07f8103075a099c52488611db233ac6f590f3033a07740ad84950c4e379a675c7130e221c2c502925108de12540ad8a0903ba095c12a818494931bf438286e307de16fc93a85c1223a0d447cf8a4919d6299418089a89f3f1c1437e86e307de0b3463285bf24ea170488e835114923b6278cc05500fe4b1414180ff04cd3b667998e7d1e4a363622e879299d719f433f8f6891cb0c044c248d988c21afa1f7c05519d6174c4f491990e0a1c2c2df90df04d209c432583ef0132072c6c6487791ca21dc25188d89dab4aec22e845f1c7133ae02a8ceb1cdf03fc1384e598cf61da26cec0a1063204840c24ceba14601541da8ceb05e61c2c955830f1b3a292638592ab0dba01541d687a3242a2824524829f1175292683480df0bb60154040807f25022924721c25704cd36762d5870b255601541d687a31cde48526c0c4a3153933ae37e85ab05e61c142e286e30cae192c16190e9148a320c8d6829f0be1316682b8e4308be111472c4bf7852227f2502c049220527a603292c4920b203c3e5487589b22aa23f2c9e913e20ca44da47698a96010c234910b0c7115ce2b98f3c8bbf0a4414f8a048ae739fc1128eec80ab102c02a442d860626a21f8c0df020907e61948a3680f310b40fc823d04463c6202ac05500f209c21f7cc59061d053e06c8904816715cc10b4079a146015438286fd0e1616ac2cb8bf70cee192c37184cf00f22f94611913b080e49d4179830b255615a41d883ab0bbe126c06f925923861da445d8a4b12ea271452e8a5114622aac250860714aa49441e88a61077205bc40288070f3a1f940a783ef07e208a405990ad1b391da62cb829f11c62a6c55c8a87134e27745208aab09420ca43038aad24a20f4456083b91f6e3e7c8468d8080f31c1437e8bf70c961b8c26785c10b2e16ac85180550e164aac2be856900f2101c1d585df20d2308c24d88bb1496298c4ba8a5d14a238242f784a10ed220e452a8a310f6e494467540798e162fdc955856924ea0bcc32586770b82165c2d580550b8a101c1d883ab0bbe037c834810524b2308c0ef849b0be2238c55c89a71c121284303876910ea35247a08f3500f242b2557caaf25453b1e9598291053e282a5fbc5c1223a165c02a8bf69cdf17144048deb148a34ee2f88d13a542299243ac5f110e92fde133840717ee0bf617e90e28be317c49514cd5855e43ba646cda9061d2fde2b98bf69913351c79782311dd5316615f82f0980336945a7cd57047a3a32557c83b253926462f8913690131d3c55745f1907617c2216cd391a5208946d1435987d23a221a8c1f106b107e676b82311cd90156205805506a207e432186570c9644748108c0085fb3b648098c8c83f3451402ac5970b82099402a86570c9646a488e8d3a80ab01542e080c90e0a1bf438582cd0dc6319434a911d169e322202ac2650b2e101c02a8bfb22de207c9398aab03f2195c73741f98b2e101c132805517f6177c2e086fd1012322202ac5c122321c4c07c8711020215cc62c81dd0b2e101c2ef827303fa2f0413285c101920304063805521461ae438286fd0e161b8c2168677061614dc7cb821b0a720084303926f030a13ac25e91a9028e12740fc8d1325821e4c66a41f9846a43dc0fc8039215a3b1c76a8e25091605844c841f99d8207e417e50f7a0ae390c2228ed4885b165c20385730bbe07f4064911d169e10b4106830e8e7b1cf41874e798a963b7217ece7905fa3ada02ac40b00a9363615f926304d134c611c8d3080ab43dc8c88d8d00aa192c88e86570c86300694d8c00a2c3043c2298a1a986305c48b0888e980309a42d081ff0dfa1c1437280c70192030470491b50a72098c912857101f2040461891e109ea42f460050f78dfa1c148c886e51b1a0154325911d018e195c1c180c9169d40862b98269050643dc81051919b1a0154325911d018e195c1c1859704ca34ee88c8bfb1a754466325911d0c8607f42b9929b252101566c687050dfa1b842cb826500aa2fec644880918bd4226166929f058d322638286fd0dc209945fd916f0b2e1b8c851911d1a76319416682cb061e08046444e6fa35234ee1db84072531322615982b12522454c2b88a6a80ab1c1437e86e10dc6032406080c70e261c440fe857300aa0da48d49291149213ac937802101ba01b40c2810103b907e631988210f0901562b981fd0e0a1bf437082650dc6032406080c71b1a03b43858da11cde19dc5a786950616262c29b821b04e617749488055004248943038769020232240c284bd09d6051c7af81f91a7642246ac92bf1a9542268448037243d39be38286fd0dc603246c6911d169d37fe166873d85b20b2a0fccda11bfe346c7408e851cea386474383610072024c17e81f9021e1cf26ffc7431ab234fc6a788371a111d0e01b807d0e86410269dcd1b1d02386401c845f25792d3e2b9929b21fe37fc07c810104364b1488c9191169e13d268cce6f1a7634ac68c822f1a3d34ee961823b0442) (ReplayFast.packedGroup 6 0x4c123b1c3e507da1d8c1d98d1d1ace0ec41d28d691ac215843ba932300320fb46b3854907ca358c99b8d65021e2cbc6ae47759a3a15246b590fd0cf61de43ba88210e6e287431c47638766359c6b18763264600642248d65266f186c99ac4b908791d8e2308d6a85ef052c3b182d485330bdc14c85f0a66705ac1968198a66306b45d281a8a65f15442ff85c2a65b12e4456532b8272475a8c4c507231100262d58008a653188415d53278a3e170a992c48716661212904c60d021e4822991c4772643156c1c14b55821e2cbc2868b54a4df0124937531f88b6116471c531d84962b841148baca637072c191418b8e3a05b426d818aa38b19b415982f0a02f0f7480b5139865244e40b591c4a6331cb41868356a62f1cbc1ab51098d5e44228afc2a1040e03442e4886322be03d2775c2210446351a698cd311dd54c5632586968557044c15553138b360f5a5eec29117b94bf6381832297ef2fdc4f7829514992fde14f8bf6a4274c349094e798a9e150c7c9474b8a8239e205ac03d20821d2c05a4aa78aa24c442e14a7b93da09b24bfc97f093e4bf24bfcaa7094626624bec97d12fe29fc250898492ff127c4bf497d92fa29d42518a7aa623149428e858ca61f14ac291858ca61b14c429185c28a4314bc29085c2851f07fc147530ba0663e5a527c7a31492293a66cc34702a2336433482eca61343ac3024a15840e2852983c1e903d623da6d5d1970dc12f7617a82071dd5064e0c98dab0322372a587cb0f17b931861d8824e9873142407f840c961f318461c83b5161d30e611a8c38a60b122c9025303830e110409b4c61849e08dc61c4455821e1154306841e953b1564906464d8cce125231ec64d0c7a14e2511c3490bb61c5247fc1ed019206ba466c61b08e2196a17dc503151e273446788cd09fe2a5c31586f1037206d43768a9d0d1a0bec30d853911fe192c54f42fb8a02140c549903314460bec630844518dd23fe47f832d147209745c44a9d8a062a72979c18125e54a9602392a4953b2a742528a8ea603058458c52ffa5d64b4426552fd894a26824bfc4a512fd4bee30c861b15a946ce0c186b506451d7666d8453193d1a063ae868091ff13848d988fea5f3154c32d52d186da155c96852f788c22e6297ac05107054bce0be802e805300a429c52f183a61272977c1cd0999455e0c19156a5db37ac65f52eb8d5a1ac429c52e9a47e0e2a95bc54b256d4b9e05183d6a5cb006c0168146a3a7005c8e952e38b62327a970c56b0cd614e296fc04f013603321e2c50309fe0f1296ec459192d4b6e90e8b00a52348749488b34a5b316642cd84c4a53b4a7495952d7847a2f6a96ac23d17a94b4e2308adca5a3166c29c52cf807e4a043ee8378907f18d43fd883ea59b08f45e152c98a0613fc049859507954b1628184ff0a022ad41c98a96a587313415e8c60a4e30f0c93884e4a31b1cac8c652c18042051a95fccdb1bd62e7a59ac50116690f163eb87350fc21f1c1e2800306f14a0628184ff25014af63e687ff251d4aee237827889cb13fc27252b788a20dec89292b389fe14043068418a54b026c01744e58d821392950c73507154a7e2808161089212a493a929d8fde1fe294cd23f24e94a463ff87d88787140c27f859107854a3e0b084a8a43b140c280921ca5071ffc2545281811a0f121bbc04308a60ddc892927489cf063c273527589fe1404087841aa4e70f14938c7d3101949be08d802ea4d301641c542ab8c2a0aaa932c72906ad498e36185450b6512de06c84b6a2ab0d1c33487149fff16e48aa49ed814a27b210ecfff043947ee337849a9cbb086c17087149ca715348fd4e499cba39241ed8e52a4a3039410d52418c46187c38a521f8cd61c54311849ca3c315bc10d51d78c32185c38a40b78c1e044c05b87970839470e09d814121f146d633286630a71465e2dd928ea3231cb418690d68f5307ac3d4518d8cce1a428b7c82b205a1dba89bc1eb00f60a743d4c7a901e9446e15192a2a2331cb460f51038b0a440a885c6490a310f3e1e78402a207162483746df8e4a1b7a014c02907ad1c4e31d85188d97199c24d4435886a1332117c6cb0e2608ec1178e62a1ef15d438a50f3a30a00bc87c806505193bfe10f82331dfd0a3e0fe828e8117121c0458480896f172c7f884b704f93cbe3d480f28d973cbc3658e7c97a707140e680c917a64a0c0a08a12a1c713c437350c79aa60f846a750698e0a1be430250578b06161c837504fa47a09a2810c6f90e061a4225bc7eb0f1d04e6043824e826704e4002813287ef0ee42e3871b0b62135c34f85eb10721edc3f584b7036e0fda809c81b17a613ea0c9c18f032638b27cfc0a523fe475c01749e38656278a4dec9bd24e127a614189e89e3311a43c94f0d9e92375c1ef8f549deb00d493240b98a9a02e276dc25b218d3b3e2a78eda9bd7069c95b4ceb8b564a92674c71f24d11a96352924085ab0bfc16a4cc58d6a463264cc66b209d2e1e01c8b8694df2e945374bfd8d5e2ff25e0c6a91d9d293e3398cc4949315e464c4a058b3e2f02312c1530c491fb628187ec8f0f043c3c348e58682465a389cef504423a2a365c2251dd503de1808303132d015602a80f71cdd0fbe7988f2507d6372207ec0fd11ca293a07ec303060e25ba07bc0550b7e0fbc93a87130cae03dc07f913b080e)) (q (ReplayFast.packedGroup 6 0x78c28180d3113e463464e874111c61d4403d89428f5745b4455476590f245b443688eb1156133c7c088cf02d6052c19f81e30a06034c3a081bf0eca1eac9999167015249f229bc8bb0e5249941ad81c51f0640a41848536a31b0dac1b7814b029a227c19c88daa09b07bc8ef452f91764134297518791ce1c7c471510791ce21e425188daa1170da41b78143090141368c08f828a5f22ec015801d019a14ba72ec36906de194423f45338df20d6a297c2711f024134290872f0ba645b41a48533004a14bc294917f262e07040e281c9237240a435b8e5ca09b16fc20650318e52461c85f4ffd91be22ac19690309f13222c26d88de9f0f0abc1634f85865a44d27c1c40d1f0317741b5836d01d2100a7bfc1cb038606b2433c29d0522219a7bec667212d3dee0748ffc9ef340048824f778b1646327bac1ef03593276184931697d72fac64e4f7392420a7452544e189c2272a7b8c6db0daa1c5245fc8bf09f53dbe2ab8e689e27193c34b4f09a48210f277fc1a902ee495a6fbc2af05e1358e1579256814f05fc0534d619ac236e401f8eb69ac300f40228df6844f35841138d629b8f12ec35b4daf8456359c1ef891b9b5e087c48d4daf9b8e08dc6d74ef98a36170a767c5970b321c524fac9f506b53afe0e181d323b53aa628d92309d4b00640414e9d873219cc84548f185420a7c4784e998c86493a74bc25504cd245e14f89169d270a745314e699c1214e42ce901c9c971be43144e3b8dae1b6c2434a478e4a1a624f1c5970b3a44ca4e3c45f0f2526fe4e389e3137e0cbc52349e38652278a534d1b7244a29a2526c29f053a248a48aca4d122938c609d82ca94d340941444a5784b209a247cc8f9053a25da49ec61b0879191e9638ecf1d7e14f475e463b8c76191c29c491d927a0a8414f891c927b24f414e8a68925b295c4964e1ba36e409252bc29d14ad1e0e39487829c17392c22c8e448aeb15d433383a29ad7391c2308fe693e312e427b45df8bbe27c414a8a56920f241c1498291122d241e4f8829d120d08ae6b58e6904563af26b5c237043e3c226b3cd67046e087c7894d679d9a08ac7354d658a96441a411c52d1045246e1158dbe92170dac1cc904c90bf217c48d890a949b0a8452649f5838a0a3248dc2930522246a485c90b053a27d2219c36b0732054c24c84330a71358e6b08e6504563a926b0c2371dfd3576752867b1d51347606191d29a1709c40c4c09904d1042e0c4810b026d2ec62df826882bb05740848bb08f0f11243c34b45888a1e4a568c6dd24192ade36e927a8ba317449354a1d81be0a322f6c6c9214a17b2426c84d026527e63398e3091b312e4945482384b2382a317c187016902ee05d83eb0c5e3dbc74882371e3d206698590d28eeb2d1490247639df2088c74840ab889202aa317c0bb07d63c7c05d83eb076a357c11a8e908a2f11b499b436787ae0d9c4fc441f8b4612fc1eb436793da44a41e94279a5061f62098c09f07fe0f4a05dc3e507620ecc05d8f7b260a358a05dc3b3076204c405d8e3b1a1608f470d40bb87660ec41b383e507da1f8c02880bb1f0e359c7c2854500223dfc239811b0706147c99c40bb8fc60ec41b3912308f214ec28e851f04f202ec28b8e9b11b23e2401e80590916111c3068ab70e6a1fbc1c5841907e612bc1e840bb87660d9c3ba80111d3a08f46b54011891615841b1867b088e18345688011001a0e3c3ec87350faa20844118819017618ba1b3c41f07660e946b0823d1d2504c60988367083f0ec41d28f7486cf0fb420f813106ce110401d853d07660e946b087631ab90d9e1b3846b26790d9e1d28f708263107c220813108d60d9c50e8d1d07661dd63ba8d649a3b043c568c60d0ac21514245867b083a1fc43f78737107a2b4250ec51701560ec446cc3b31ad1145e1d88f8086cf107c098846b08ee11047c180ab076635aa098c41f07da0d9c7c38471143a04c47bf436787da28741f6841f0882016474c81610a8a2362055c161021e0d9c01d80aa826305840878367088200ec1d28d5d015701642458d1d0a2e144c1c787db0ec21d1c0098131015601f26aecf7308ee3dda68ec161021e00ec02c848b083a34743fb4a1d8766359a46cca110e861dec058875f02651afe02c848b0d7d1d8e33d816124111afe974841a883f0f941f68763083e00640838027070614742ad86bf02c2287446c8f7d16663e1a50ece9916663a5235fc41f00321d8c1c18555074a041c0b086bf0892287235fcd5d0d7e3a6a20fcf79083e1d8c1d883a51aba3e0474d8161021e1afa6aec03b02c208f47498e9700b2122c902810f0fb634763b08747026202c403e441f9a3a107c3b183e51ab934763b183ed1a394cf61d28f72a6771dcc0568732a6734c1499a823d1d314c1611e8e949ef3107c3b183e507da112450e8d1d1abb4cd474a83b1047a3dea68ece99076208f47c24a1d9d2e0ec411e8f80883f1d8c1f283ed0a5a147c1c18017083e11842248d1d07620f5c50e8f8509723e0268ecf790c363df250ec52d07ae1dd430d84b91f0d1dd611e8e96883f147c1c180170a5a181c3b183e507da1dd41d883a51f0a3dec7ba8b3307aa0f5c02c8f8107e612bc087848b25d2107a3bac7630a3e0e0c00b852d0c0e0f941f6823d1d323a541eb83a5095e3a4c3ba8b331d2d1dd6087841f247e) (ReplayFast.packedGroup 6 0x7fc421928704cd210e0ff90a323324c341344533863e07042998320904b3c1475982231b110c9e0c18326901708040ff90ee900f004c324870322061462402c1a71007026c8a747ed8bf218048eb47e988923a1a3f3c54f0a823a2a3d0d31f1c651dae332857a8e8311742238fd68887116422b84431fb9064e0c990f4864f08040ff86b5064d1c66943913a8cbf133426386a909f514a60c68b548a4337447a183eb1ead12ce49682a1122d1236526891487e31c8c621436f91e223e21b6c5510b850dae8a581cd12c50da6395922c86bf3bac69843418e0a1b8a19fc66905dd0ce635590de85ef3e3c6f142d59ec6405c7a9429b8e061b8a0f0cfdf1bfa0f8c7e8416b904a3ed47d383db1f7d05362e4901a8293015450e40f583a6100a015c7ef107a4ad2012c1ed01920fc200ec2af0589004e1b7801d00263df41b4887911ce129446a847f004a195c475402580260dbc1b4801d06d6125c84b88791efa239c25288d508fe120416081290c560db438184c503961ae438c908b02d6222c0f083231ff9007646d801301ea39744014013804a236c14d80130056007443c84a30292227c0664149804a236c43c814911c6200c00984cf080e233c46480c91116078416a85b111d6428c27588bb11be05b41dc848d00aa22543d0914d02990b5643c802511b6004c064888b03c2232440180a9099e0db41b782d522ae13ac45588eb0e36216a16ac02511b60a6c46f83b905ee1e4c1a04149804a236c07a802511b6200c009802b06d200741b5858b076e03fc44880cc804b0dac1b7849703860ce484b86fb1efa004c0a4870b06da074c38181cb099a232416a836b06da100c064840d22fe22ec064836b06da100c01283690a520cfc10d830f051a219c1a7cf251e520f74798433f899e09948e3912b1156225446f903f119d052684b870306da0dbc1b584970396133437d801309ee13d40a490b904ca46720a4cf7d0056004c00e80cd0816461c84b86fb213e291445d836b06de125c0e1833905aa02a426781490f820d3c0a6d1e9111505263b3888b082e22aa06ac57f2035004e00988030026035407ac88511cd03560a48013119203d415284cf01aa13c427588df111605b4280814d058e233c18687e7117503561b48013119203541b585210b160edc20590ce8293004c43c84a30ca2239a06ac36906d60dbc0a480d505ee0f9419f8df882930dac1b78149111a0f7c706848b1c090cfe2458df485ef0da41b5836d06de1d0206ac3eb07ba03520a4c36906d60dbc7ed848b1f95035e2a1820881ab0dac1b6836f1c06122c703401391920dac46d90970e160db41b7849703a6100c0e58703099a0bdc19f8f7d067203d4009918710fe22840c384f711ce061c1b6836f099a0a9446788e30b8e42fc32f401381ea236c451818706d6425c385836d06de125c0e9840303961c0c26682f71efa133c27a844110f2239c0a4836906da237c46783b91ac205b427f81e1067e0d7c0098805100e202c3ce87e90ed63e447f880d3040a2254878886c802705b40fd884309661bbc08992010fda1fdc06a80d70025228e450887f90fe21e2450c36b06de125c44588d50386072c8e6416f87be3eda07ac16f11b60a6c07a888b110a227e473889111a9226e03d915e9123050c32890e0911b0dac1b6836f1fda122c7f54885894621e207ac16f01ea236c401c8d50537128443c40f582de236c07a829a8e833f342458fc686830dac1b6836f1d86122c764429b86d20dac1b6836f11be455c27588ab119223ac19687a110060f7c7d0848b1f3903d60b784ff02da03d446d88cf029b3e0444a834110f205340f0840710da034420287411192238c3a880b1053603ca401c36b06de37a42458dec81eb05b40b784cf11b623243f380f5112a21e40f0848c8fcf0ee43d0816d03ca0ca4455848d1d2e22523d0c36b06da0dbc7d5848b1f6112361dc834116a6172c06c87e70fda200c24684b282df3df4473836b06de125c0e181cb099e21e425288d5239a05ba17cc3b921290bde1b5836f0672227a16ac2f305f105be43c836b06de125c0e9836d212e1c2c20181cb0e06133419c888b113e232446f88cf03c205b419f82d509fe0bdc3d080d301b21edc436889502de4534455487f9efa129447348718446087c6a247a78f4e0c52437c1d10e2920e60bb831e8843140427f842085f30d7417c47ab8e5a0d5a175c2af05d60ba4381931a8ecb41241bd452f8e4a45c2117c7030dc1089e113822e893b195c373416b9f1223aa07ac0f5062e22ea07ac8bb02d614bc07a9181111503d63b2886d1f0221e424e88851122223438d90cf01e912768c882cf004a14a41b5836f220a1bec10d8ebf093a441a3abc71f0ead1d96394886f06b514be0b588bb10da1d943d587290a5e0c24437835c8f570dac1b787ab06720c248678c9d1072223446e9191094623b241ccf811072221446591910946234a41cc83901eb079c03d80f490731c5c38d90d7112103d615080d301ea1d5441c85c70be615f494d486f83de222a3d5c1e71f0221fc44d88a503de4644451871900f61d5c8bf88a08eaf034c2e382a10afe1d5a3b2c87102d621bc82688ba8a6f0b8410d452fa24221fa0b5c8bb0a5e21b429b88790eca23ac7c087ab065a05ac44d8c9d219e234403d82a11a9105ae3d5816b067a))) (q (q (ReplayFast.packedGroup 6 0x2c6c1218c40882b14142848bab082a0f424b2cc2f149a093a298c9650a6228cc12785090a0a0f444c04a4d846e2f42519c9650a12141429883d1076226942ff8cce92cb25941ed83e10e221bfc65083b10c0925962ff824f07b625941d983c092cb17fc127896513b6081417e49658bfe0e141db824f149a28cc4b24a4da15625cc8e482ca92cb2c2c11e8bd68a6314942968531113a25924a1c059128528ce28385050962122c55a4a138c1a183c64a91c9189d259637f841512ca269466783db194126961f383e11921259628e85310a5a0ec445b4437886e2d7c1f18cce886f0fb41f08b48882b14942828509129641e41e98965003e26948488415086e0fb45a18b61169a15141d88011049d10de4b284cf16be0ec40038129090510564b284cf0392074423e81ab082a2e8466e8b5f1976122c0c78436882b141c1f68b43164a2d341d9848b082a2b6a4b2c96519420fb459f496587ce0fa45af493f92ca24fc195894093cb011c8d049b38c9e18fc29c496394921e8a4a4ca93131a162c6c049438916058408784a90ff21cd43f79242811f153c0228451011d165e2cb80091115165e2cb85f712863bdc36e836c9287181c7318c651dde153c02285970bee0db435c90410ef2208422e8636925b11cc5bf491797120aea48ac3ed1e9523e62e483f080df01bc54848f18b12161429c46b583061ad48ae4327a2d20abc435832691db039c01748eb83920d6a473c8d504ba143c29c48e58196030c43440018002003409a452b8a5615bc2b68073005d172e35486e084ff172c13f48e38c3611c485e48e18ade07f42a986892056475c2d2853891bf15c487b401380263e7a46ec0131cd1236e0098f6e8c77004c31d48d58026465a469c0132375234600989e49047004c41148cf802649ba31ec0130c79232e00992fe9193004c95248c5802636aa45ec01325d522ee00992e0916f004c98448b380264bca458c01321e522be00990749157004c5e948a98026440a453c0132369229600991c29147004c8ac48a18026415a44ec0131ffd225e00992ac912b004c9574891802644322dbc0130b6d22360098ad29117004c55548898026444239fc0130e7d22160098a129107004c8ee48818026382243ec013234921ee009915290eb004c87548738026420a374c0130dd12176009885c90e3004c849486f802641fa436c01320dd21ae009900c90d3004c807402f802600ba29cc0130a71219e31184bb087d218e3078e5290b70f941f58f069087073c437461d8a3e18723a0c4590e810be626b82f883170cbc0c5479584964caa3c2c21f1dd51e061ef92ce8ea701d4542475192924c723a5c03d102d1c662a7874a8e2707ac88d443582fa10d2375c6630e251a860098273051e43e202dc4ff00b51a7619686a08c3b149c30e4661852a23922cac5010cc1164e26f88748813039c9424287a2520a1a193c70305e107961af8e631cfa08b468d40d188be2132004c00910da0342011c1eb0ea21d4c83987bf10c61bac0f240098012219c01141e5852e0d4a011c0d1001244840f2802303fa006c04182fc83cb0804004828f04e615f4987864b058e0bcc42f81e511c222dc14781ff0b9226cc557420983860bc2068c85b116e08040ff800921de22140ff828f11121c64134884301a216ac45b8b9711c10346433800991160a3c01181ff0036002406888a72276082444080c910d60a4c1938409062639d411180831a7d10261008023003639ec0418870864f08040fe81ff1dc20c4c774420983fa08241938e67046a08dc69a83b51e050c9e14781ff04ea087c73b420983fe09a429881fd04110346004888b051e14c40fe81ff0522034489d826901922204104d32f0ae50346004828f0522082406888e8841307f47768e7f0ae6088c1da8d4883cb21ec45b40d1851e1c74195886901a221e4439402d87c2363a014c5ff05f90026474820103fe0c7c0bb888d0622222c14781fd00120794103840911060a4489d802917ba398c7708ee92162165404982530f0a1e0471387950ee60b0c34e8ef68053004c1478291064e081c29a85230a6207f4295887d00520c9c1888535040200b40fe81ff1e2a39ac7728efb0d8e1b0c2a485931e223c5c1048a331e1d21f69158ef08d3b405440b4409851e222c10081ff063e05dc004888d03ca081c193832f1166136c4488267064e22cc14781fd0d3a48ac27b8f111de60a4c14a886b117a102445783b911611a7619383110402148c0fe81ff1ce23bf47738f1b0d3a3c542ca80932162094c3c08e290ee6448c0b88f0a8d3b004c29a85230a6214ac01442098c2a2fcc10441e5912e0cbc43e400991160a3c00482071129002610081ff063e05dc190869d111a0c9c1478897113a21f414881e509b6062c0049164912b08040ff831f02ee22240fe81ff04020c7c0bb8327112a13dc7804895864e138c26d88c4912307fc4d9488b9086222a446c20103fa07fc190831f0e0633ca445c8951122148c295888b111a163244fc1ef23252256011801b0105224e1118d4891231cbc8828718851f224c0fe81ff17f60a3a446d19104020c3416282c70ca24b92445c1fd05f90a3e449828f081a07f40ff90868f53034c3d4488591120ca4454487f860615fc1f84879860244da147c0e90bba0a3a436c0c92275219e0ff8bb090b7) (ReplayFast.packedGroup 6 0x21c17981db161e1bfc283870d0d2a2fbc404874f086e19f423c908d178902de57281db161e04a405b8107017a47241308bee820f2b940438165016e119c5e2803502522f5c413810f22c208b43ac850d12ca113a05bcae5006a021c0b282f307762f5c22487ad0eb61fec1168972811f10dc9544087811e021c0fb8b1f020e2a6434680b683ef041c572850703ee2b7c230804121da0ab4307860d14990ab67298ae483ef2b942a6862b020e076c5878b691616183422381f70c6a211c3be820b15ca076c5878a6f18ca2b6c87e8b1a84172b9457f8045152107de28390ec820f2b94220810703ae1e4c57f405b95ca110431581d715fe01148f387cd10421f1c3c887d1159e2b7c242840f149a183c6b28a9100b6458a0ebcae50a9a11040ed8b0f08f211ac56f8b0b0082183408781d7083a122c5818b5b074e104412741d78882076c58785050fee1fbc3b0883d206e1f1495a41078882076c5878b1f08ee2bfc3c98ae4816f093c2088138810f023c0438a990882023c05b81db161e0ab40eb808703b62c3c2838107133e0584105410783b62c3c1ec88eb020e2fbc5b38bc5017a0afc0b081f6820f16d408343d983b6105458742ad811e02dc0ed8b0f055a0f6420ac46b08ee33845f7848b13490f6604780b7055a128c20a81db161e23ac0838bef16ce2f1405e82bf03ef0f645eb8965104e286c3ac85410e6a14c4127410783b62c3c0fb80bd04461e4c083441583b62c3c5b482c319c22fbc2458a06855b076c5878507133a058415681d7858611e40eb42ad83b62c3c105cb67174611dc3c98b8283ef32945d184850a9e286c8e4841483af2fbc3c98ca4820f32542458514816f023c3fa82bd0252041c04381db161e141c3a7880908f2050c05b8aa5176a2f145df811300722e1c856854b0f8e1f343c887ef10420ab4900820b0946253205bc7f5010e0af40fb82350c26141c3a7830f0a0e142438681d705e2434c1678c1b185602dc61947f5820e07dc04385070e9e18ac404848515562d9c5eb803502c2043c41387590ebe1fbc422841d0fea122c50940b7891602da509cbcb074e093a130ca13176907de0ed8b0f0a0e021c5b4880908d607dc1308a1396ce2f140b08d6484c3021c0fb81db161e2da4283880908d609842dac1610b6909862da8d65146507de8e48bb5046a306a0b1c51f0b19041e04381db161e141c282850d0c0e10dc307860d02c607dc3a7880902c2088c130843f08d6041c50d8a1284c3315460282d90dfe07241ad830e810f1c1c37f81d10e1a0c2c043862b150a1a4430384370c1e18342c28223155e315460282010f32262c478802104c20aea557c5070a0a472421f92cb17e907de283850503ed058e0ed8b0f16d20af462a4087955e19dc043868d17de0ec40b140878dfe1c3412786910822021a557c1db161e2abc5f780bd0d1a0b0c5eb844907912abe37f870d155e0b0c34883b107812abe5578aab08cd2abe1e4868d17452a1633b86ff0e1a18ac34883b115092a960ed8b0f17ae2da45b34a858c560f048468bc502c700dc0b143c183b62c3c23383c1194a2e8c2228b6919c10f0623381db161e11742238b8316d232520b1c2350a0e14146238a850c1e18341e0408f811e2bec5dd8163154a2aac63143bb83b62c3c37f85070e1a02f423583ba955708f46304aa583b62c3c2a7916118e202f48e48c7d1aca312a047cb7d03b62c3c5b48c7117761bfc283870d011e202434c83b1168a318a047c1db161e2da46388bbb0a0a11ec23c8c7d18c6183404786b9028613da54cc5071011114658f8b0b08a22bfa54ad0e705e12a4657f90ad163d2a1661390ad188d2936283850515ea2f1c5854a33846a309a503cb1f134b088c54a4981807e0dea4b9c965095114c629883ab17950986130832492cb2f5c2458aa491d723ac021803915bd23ae5c1803515fd209e5eb8c7b16cd19762458531247e4802309c6ff11d516d611a8b708b5b010c426453189164142269c03d1ca510de306860f17ae47245da43c18782306a20ac10d18b9058e0b0816315f51046102861304622b921dfc00716990eee34a880881ab197438f80d483b7076c26781c903a244c48bb83ba83b70efc0ed43c1978e30ca0edc1db0a0a2a0c54584d314f10efe0ed84cf0e0e1bfc28386e30c9631d21ddc1db0a0a2a2c54184db1395076e2848531082a076c1df83bb192210341d583b501da32a458380590072115c1e08b8d02c201f43a387d123ce2f421e0c415077e0eec0ed89a5199e14c426787070dfe0f042d68b590a5a1b8c1b643c1877e10541dd8c9103b60eac6548cc10916115c26785070a0a2ad455184d708fe195c55e43bf83b60ed41ed83bb15fe309c11a8bc487770ec40edc41512ca0f6c0ed82758782093a0edc1db049e0e9420841db886e10544b283e30e22076c2838505104e0ecc56d8af1077604e4855820516160a34258848b04ca281c13a8aea87770d9412783a90dfe1c342828509163e1a4429f867b0b6a2c2c4b991c907922bd40fd860f246a20f43b883bb077e2a622dac5070a0a16d2413c24f104e08c409c4827886e10544b2824f0dfe1c344c083c9125a1a4441385070a0a2fbc5eb867b0b6b12c42da482780ea209a4c0c531049e1bfc283870d02c21a4490a857f135110de20a896507c2093c29884371872)) (q (ReplayFast.packedGroup 6 0xf661ec91fb0a712f16337857a96d3054c5b44bbfa0aa352a39bc2b10e6d2eee004863b0dc12ed6083812309092ec6435830e97571e8c63a4ba38a36149c32d4ba1860e0c044e44b97873600ba216c42d12e92e565f883e520110c7605b831d01792e4673f8f3d047a352233ac56b0ce9254e49f8952971b0ea41634b8380863862176caaf05d92df60e9902705192dc655782f08b5316a429c4b69884e125a312c235045239b2219cb2d086618925b3c6b30d5e23c25b1c3bb20d52d864ac91af14192d7e2a5854f19d63b7a5adcabb1cbd2d6604d840296ab0f041e3848496a71c2c37e869495f715b48fd4139868a02f409c8afa969b04fc01747978f2e48025a4c8a70d2122be05f88ae968b119c35b4b438e4e18121b4c8a706d129d600f8a74967f0f1c85e41d9838e07640824b2b8e220852592cb1b079206120d5c1ed03552c7e16e80bc843b093410e4b1b820203e405b4b0f955e02f2144c349051240740348b02933f007c4cf4b0ba36e1032068c04301a1176e2ed85d7160f26cc607428f84e60a3c1a480bd051a2abc2bb821a9607093410d4aff83e60c3c16f80b695f71abc29c499f802a267a57ad1890cde14e2578ca5515d725d42508a5c95cb0edc20290d295bf44cc37e8c1e95b70e4c1db4ad387262022567c12321792aee22f846108b63f8a557c6710cda14e249cc93911ed2aae45984ca8c7b09cc14785db0bae18f46074aa58e4a09cc1478685082a18ea54cc5a301792a468c490d4950b14b433a415b816e46240ad468b8d0a1a2c05e4a7f8b3a14e253ac02702b529be9078484949b02740754a33946619fc33e8fc49427284c1ad4a339f1a19ec7c54a2380121c9c45086e094271be41914a07801207340e288a5035114de2bb8536912b002439388950c092796102824b07520b94233853893b71e8c50449a58c96268639286e0933f0084458499b839a07140d64973834a067c05b43b987724164279496787820ea4165496582b602da4a5c237046a36124a2c8a703ad23ae15b82c691c3100c20648738aa200242c1872f0bee21ca46fc2d9245d21f65b186970aae229a439c2ad0a7121c615a802e90cb1b043638f4090c722cc264485d914e213602a81d6904f22f426247fb823a056a148c909052224623fbd1f925691fd643484968fdb1ffc25347c98c7a021a0a7c9f314a2053c50c47c5807a218a3d6c8bd0995074604681d08f230d0c39783ba8eb71544906473782a2049a358c8bb23a9097e1e686b125de100a0bfc25f02fe45aa38ac613046a08dc6d3471180da01a405b470d88de2f32383c35502a210fa37fc54b222d1ba635586e28d37191446d462183de443a309ce8f1ed216d611e8d588a630f541e985a3099101be42e836c800f001c0374515800e4682284c00713c9141e00388e08a0b001c46f44b7800e1fb2233c0071d9d11460038f08886f001c7b8441d800e4ca220ac007144510460038cd887b3001c90f43c9800e481a1e3c00724810f0600391d6843b001c10e43bf800e45521ddc00716550ee6003869a8753001c3104123800e048a1d3c00710f90d7600391a2855b001c8c14285800e433213ac007050909860038864849f001c439424d800e430a11fc0071729077600386e883b7001c84741d7800e21c20e4c007205504e6003905c820f001c80f40bd800e1c5205bc00703b9023e179899b047e4ae2043c8a70d29016e01f90ac800f016c1da80b7010e041c1b8805b03b62c3c38886ff049e001c04780bd16d20f041e48b790f921cdc0eb8c390b7e1812047c007020e02dc043848b06e2076c58786ff0a0e1c345eb808f034e04e434884851011023e08381db161e141412684f4800f02dc043848b03b62c3c04783c9000e2da45a6408f820e02dc043848b039204e4127826117de19ec04742618f26041a09cc24f03b62c3c05e8139044a2f5a0ebc10706e2119c02185410752016c0ed8b0f0a0a30e427b85e1030e1604251884c816f02dc12789db03ae0eb402d41d7844a2f2a043c05b03ae021c1da81070a0e0dc437f870d049e09844a281c912962a8c13a8691090a2aec094867b000e2d8213ac24f020e076c587813908f641441e487350f8e2de2130c24f020e076c587850704c202f409c8cc120a21cd43e3844516f22a8c23d83c884c3093c37f85070e1a1a44668867b1575082e10384b683af141c2848a92810f141c0eb808718e90726083837103b62c3c1e0844508ce02f41df408783ae141c0e48a75020e0dc40ed8b0f0dfe1c341e0844508ce02f45c882c3190e1a640438c708393016c37f870d0ca207220ebc3b90a0e141455a410783ae041a0fbc67b0a7e122c0088a7e83af0ecc02d41d1a1fa00f480841c9876a1a42083c05b076a09d205bc3b500b5021e37f81c90d1a0d74383850703a2021c4b882c10c960c8c4d0832b12cd021e283830114b9016e083805b03ae2bfa02dc107010e0bcc0ed8b0f0dfe141c3868371016e2c7c34a867d101207dc5b4805a816f02dc0228107010e08845ad81db161e02f4585844523ce1f1c3e887ef0ec2112c3d68af505822b7a0ebc1db161e0f1c083808705e61bfc283870d163e1a540eb880883ef041c58f8b0b08a218341054107810e08e405bc08705e6076c58785070e1a141405b8b67020e11ec404852f09e5041e05b8b6715ca) (ReplayFast.packedGroup 6 0x3dcc53c8aeb14e62a2c490871d0f512c5e20583b504ce16742de80090c0202bc5a4887d061a33fc57384b70bf21a2c2df83ad114e28541d9840521ca234c8f682550d6e409482d84950396070c25d81a9162e2db46b282371b02078422f84571cb52c5e7b981931395234e004859d061621f23b6c76d046e3ad42458eb88edb3f242458fd8815f102c1da80af0eda234c162476d8816099c67f8ae70c0217e405785bd07664c5c3b688610b3a101481280091bc6095418d8af518351db6133840b19fe2b9c2fc85bd0c0216fc58b8bcb096e02bc2ce83b5075a002455780bd10ce2854698876c962f02bc20583b512ab0b34469d0e5044d219e87288d2815f099c2058cff15ce16f42df859d0bf218041da83ad001202bc25b82bf17960b0c2208955061e45fc0e081c307b231d408889f5142a4bf4131411184ce102c67f8ae70b7e16743008405204a0ecc1da83ad00ca2c0c8f6808304aa006401886b7095e33440888b171b023e947238ebd1bfa219c2948fd8962f08dc6cd8d651d2238847558eb51b6e219c086818d1d7204dc245844d889a1d62088c7931aca219c0888db907be36fa088c541162e0dec1ef87c71b6636ec3f7811099a32dac5b688670e9a37347408f350a523d124aac267081633fc57385f90b7a18042df80af1796110400484b7113a0b0c15f859d080a40941d983b5075a1e8c1848aaf19a2285400c8031041e098c18886b5087e31d44aa8dd19e1a035c3a6c7931b1e3a1206bce811e3e035c7a240af84ce16742fc860108160ed41d68cff1ba20c3c8bf81c1015e439415e89f504c60ab41918703142902be2de85f904ce16742058cff15ce00241d6860122fe070c1ec8405204a0ecc1da85e10596378c8b691ed015e36bc63a40af927231d47868b6b1bd219ec3a68043015e37326f4cf4d1eb20f7c6ed4de399fe098c20e899f1d493746133840b19fe2b9c2de859d0bf218041da83ad00120c245578cd1009237fc4b38a148e9b3b5478685638ac61d346deceef044a3a022b1c5130ac62fba6dccfd11b571e4c766474d8a821d3258bceb71d923a542a08b1706f5366e11b8eb68e9b1d341bd4d8f8f260f7c6d84d839d0a3d0c9108f509b0335943c981e09acb35946c08ebb07c636da6c0c3db07be36f26b2cdb91d6e0fa47654c1b927231d460d88dc976f22747584b559d4636d41ef8ea092ab102c004893910120a741498b55113a083c4aa48dd9e5237241ef8f2491b70abc19048d399fe012404188a3057a31a2468c1c30351208e00488dc8533002446d429783d20a62037c59900dd008e14b80228dd3461446946af8012234230ec51d10451756296861c84bf1abc652422184422eda0bfc5d504bd0386070817e8d5b1ca437444358d5a10d26b0c4b908d614741eb80270a3e10f26acc009005d0936102824c85f7154c17d45ed8e3617b229fc59b26490a662e48298802314fc0084d3f8e3e44b269cce9d0f4514a60208528910745244414d359c563c9473e8f191e6514260d2819f0a1128562de8009113a21d42bd49ef942a27ba668c30f081633fc004808317620184032902919a134c66ff8281041e1a6a654cca9139d30ce6198e7c9a070acc1624cff802e42ba075c0eb016d33ce0e1917e97e7050c8a74b5b88ae2d6a009c5a717e6004a55dcabb1c1516a600485a896b711745ad4ceb9272306e14e829312a9241e60d890693ef121424384ed087d0bd682982f485db2e444a58d2104863aba174c2ed03fa0ba2336c3551d6219b444e495592aa46bc4fb4ce192ce227266ec48307053366107902892b70c0c180895a885b10b4180830714c933466fb9256914745244514cc1a07a16ca1e3c3c70931137665489e109ba273a4b7c9450c7647f24afce9f1e4608d46b6482d824202da415c82b105a410a3b6c2671982495a17ac96f05ea257a110c24b04421db25dbcbb70495333e0bd8b1a8d271cac3494cc186360b1265dc01724ad32c66b783eb1af532266588c889953137c2718ab0863f0ad418f4ca5856e0c8251dcab114760cac52a45cb8dce172c27a4ca18122259a64ac52d0b4a19d405e4c9190d212622d4c8750b5107461f281d0990f321c67f83dd1a05321e1f583df1b3531f605082628c4b18946a98ef304463a2263dc4810246022a638c645113931863958c6098c708d476b48ab91564962630c5cf0c09199639585cf0d221814331866511390c56152831498bb040c07d80b695eb2bd405e4c55914e442a627c35f1cfa347c1148e6498971c9c37248939cfe224c77647858ba602ca1afc35f0f0a08d41198d32988f229c5a486d101792ede60e821f176d310e05183d29883161c29c40c5817e031401746258c4a34e410f8d28908705e44214c39846e1e4c7c94c3398623c92617c6a901792d1638286e4960f04ec0a0802e9087073c421817716892bde75782391b09173e2e685cf160d2b861258af7045a08845704af784962bdc1118bb693f3081410b824d849609324b1c96313f130ae45984c6984f3ab46c1823d1f79306e1658bdd88763162342c68517b930161a3886b005e02dc09082f097eb00bc593843497e722cc9734bf18596443c15d4bef9c4e3bbc9548ef697bb119c4d94bd792b22586103896097a7041c0a34965850a259226aca8314f213544e54bd1811e478a5e5c3c10cb5))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35c0c18225057a00c402d835d1b420204076867704ce101c8128de90a7e1104223845d1e8a37347408f4324da0234317453f8e9a373474087c51e3d0896018805b03060d7406b82cb001201fc040830b04ce167421c8485076a101c6078225204a2db480982978b820cc20c9c3dd1861035e13883ad076a1ea467f818300b600c41ae88b10326012415e808300c61b2c14b826724ae167418891b30b864c4c28f8f0d1bd210fc06b845d165a374214bc049010601840318c0f204233fc39292ab0dc6401c86584eb081a4c4c20141938062060c67f87a9076a22c41ae85ab075a0c2c17982251daa0b2c133925718360adc6238b270a7e0ffc0c9896515e22ab40ef85f10b92280a0c9c2cb0cce1b2c24a81c311b22fc40c989b91386251c4e882971369311e76a91ed188e016a458c35d181e0c2c458804918bb0d2460782cb04ce167412a841d05761c94993420f8b762abc66841838306083c040807f04e203ec0818031075a0c3c3d18009068e099c2ce8c6118ba041c698c02f04ae2822668c055086d31861a3855711a61b5c3688aaf00aa02f262ec0fb02060d1c1658dff05b60b7462e80a11809083e0188183075a0c3c4c2820f04e1261602482bd13fd083e42f840d236e083c6ff89850c86234a4ddc55711a61b5c36886af161d060e1388183061e0ed4133800900fe02041a3805b1376040c07d83ad080e041c3d19025005e2db478680a118ba0b7c404846f0e9e360c6c78dbc9377099c02d8031080e40945b689bb1bfe3b54623c74d0455060e0c1827098774c9440449bb8dba234a0c1c7a919fe00241878347006230ec02482bd10ce00bc4dd87030e16019c92b9169030530ee133859d19fe00241a38031081a30ec2ab88d30c861b5c36885b7161d30ee6ff82cb236e358a618c3e51b99306e18c8be3a4ba0aea50ac25914292f763348882965b01145964bad934e128455c448d854212325d5caad053e2952112c24b187608945d64a2193da46cc8ff49ff9376217a4fec49b092a054c28b405b80b609c24e9c70b0e0a18a42db49bb8f5233fc04188b10e1631a20b1c52702c504462428487087e13ac1b6405b8222016c325803111a5261600492d11ef6103202dc05b02220ed434b405b822200c41ae805a924b33fc3d488b110bd1e86543829f1495123614f891880b7016c088830d061600c4246807f076a03ec6078bf7051a278c29b90c525563be22b1c0552525123602d8111061a00c4246405b822200c41ae805a86631c94623405b876a0ecc0888c0f0662020403f830b075a040c07d82670f42016c491822b1862158a491d1ef23da041c39f405b8222099c3d089250012303c33b805b0c0e29e4186830b027e050c017873f04b647b43b588d513791e8618582cb1daa10e42428a78887307fc092920f04b600ba198c11100620cc41aec64b11a50cc61da8111181e0eb41d987a919fe19dc49182670b3a0cc402482bd010622c403182630d960c448d9835d087210fc220860700b50d7606b835d1862016c2b1c45d1d1d0d763d080d683070124041806119fe10340f9840306ba060c9894331822219dc18583b504ce0ecc49187a900ea2eac1658ed500b6181c19882bb04aa47b42b193071242287c8af89fa923716741b6405b923636c4747805b1d01246e6188dcd09a63d323d0cc3121b51db64dd89d30656270a1abd31f0f4211847b2422b9b7a3d22088c11106ae47ac1da811106ae0c5c18490a300621db484f826700121be41d9859d23da03b403f80810026170c29d822b123646c46b3476d82220d5c18b830923da00c41d98923150e36f42bf8c31144226144ff43578222099c2ce89fd24ca00c41ab927b05990d5e088826713fa0d5c37d8cff00924394451876c93d31ca44f489f486f322041464331975624941658da105760c441bc8dcd1d0238bc5f1818d0ef21ecc198437998620de46d88e190fa206343da833097572eac6e6803b1c5d2eae6188b2d807e36c24fec1110612099c3b6c111006216743b68b2d13d227f25b5c6ab24ad2cb601885c30a3643144fecb0b13f91db6088859d16d627a4088872906b6070c018876d21762bec63a476d8f5233fc004807518ea1db486e892311aa012c59649e98e521ea41a190e523da27a411f916d083a1b441654b6b806201d42e18aa70a36156449190c50ed926161038e628edb2a1c2bf876d130a28840f3915f161627fa4fec92105260a844fe4b1793c644cc02a85c295d7470439f40d79b9a3a0401e80d6924b39fc6188f3492473d246188e8a82230ed44918111124a089c0fe91ef00ca3e5c8f690c501be15dc14582570102475463a4a15841e14e2492c3ad1755248e1d98111006203f42468c3291a749ec43ec59d04cd1fa629693268f530064864476d924615fc492458188822f722afc00918c100c6018827082230eb4057cbab061d00c6133840b075a33fc57383b50b3a16f40048601015e2d2425b88a7142a01d41d9840521ca01940418019006222742af887d05e619dc2df90250bc20c343288b17217a1ea4088858115d60a743f4876d12611fa622f84451b5a0f7c726458196d63c343f485430b0245f4820411180ea102c1da84050b7e099c057859d001221f417983ad19fe2b9c2de8601169212dc4538a1521ca0c343288b170f52234c15f81108f53) (ReplayFast.packedGroup 6 0x18e428686328f5305145a6476d870200ba3b5c71122851cae7cb8cb70d9515de8198f97092a125c2bb8cb68d23293c10a8a49042e055c8fd45db937e176c2bf80648d0b4a8c1a98ce9159101960328a35065a29b22e7ce990b9d19b63259021134919965ad8aba8c5f1eac2f88af08b27164c3b68a5b065a28ba11fc5a5047d176e4df857f1381173e2ab88810cb616ec03045938eda0cbc1948a3c8ae724a447984a3125d15c649d832b12211456233836c8a132af425089aa867f164c4e74297852e0cfc24f84a313290cfe4bc84a114b10a5e52f8971094a294a033c06714f108ae31785710661020e2dd829680cf29f4250898280cb27044e4406385664a5a030c6d70da201fa023c1cb11a100c61da804701fe00c2023c031008e020c03180610e5a441491440638062011c3d480610456480c031851509fa051a031c03119fe011c06680610456020c031806500ce32043b5833f0f52002485986970c7e26cc16282bb04ba471a115ccff00c200c402380cd04561454387870105861a42115c031008e020c03183b319fe033403380610d961ea4004806501520244284822b0bb6157c2e786650e561dac342422b8cda19dc1158573103e0afc31f90bd1caa1e4c081ce831cc6040c73d481f9daa1e4c70c8e8f1d121b143b4466d8ca2121a2edc0090062011c49285db10bd0196018804700ca230a030c3b3006203fc0304659820e21ea2c0c0432229047608e882c89671e4c73e40618062011c04184b3068619642598031008e020c91483430062011c041806100c644140f785090df602dc63c817918f62022259c81f096616040188047010601940318009057a0c3c4c2866d10cd207e2598031008e020c40f8659068e218460e481f896600c40238083061e0d1c32cd2290a2b011c0cd81a10a2912ce25985818062011c0418065044d12ce40f8031008e020c0318065061e47149148031008e020c03280670f460d1c03187a90012142425989f701160afc32c817913fe31a41aa88cb0df622da259c031008e020c03387a310b627fc25982bf0b01216e032806100ce1e8c03180092052241c15f8c6906aa2eda40fc031008e020c0318065061e471440f9229038200c4023808300ce1e8c1a3806500c61ea4004850910121d3c63a89f7011608ac15f86590f260d544658e8d07ce3a2240fc031008e020c9148031008e020c0308063061e0d1c05b80670f461ea42848179011620223e2c65705990bde28e826281af3e3c17b80d707b6377a3d5cbad15591d362d88ab08dd72ccc296933487af0f641eb46cf8d9e373448a8f468d9f1b3c1f383e91bb11b3e7b183eb1ba914868128193832614822cfc59f0b46076c988462196a644722fac729185d14fe40f83c087b3167c54c436f80964c8a0ebc00903ad0d7685185c2851f0464367423f8d56098a081c65d1d0d00c61d9803081f717d41ec40d79f1e377205acf0b10b63712053c6ef22c9021684f830e80b71c94371403184e2016c06b803124ca47ac3d58aa70c410206641829f235901fe1a38b0e80b709c406b8031076a0d74147840708720a3c1b7803100120eb403f808101ae099c2ce805b10c21e8c63082c7056234c202dc28f06de099c2ce810301f60ed40188009075a01fc04080ed01ae016c05380850dae1b44630823f044d02165aa8009058e0b3408c802f010a02d48448441187102d673c818702862f0405a928b1bba37949108de0814f099c2ce88d30b860b1c166851f249a041c01780a704ae276c15d436f851e035c02d836f080e10e6812826686df0ed429f428f80620ed406b828f06bb0d7434b428f80620a3c1b783b501ae24743a684390dd6195c25284b28e9b0a3c018891d06de0ed406b843911a61bae25283ff9aba1e4c7c9867b1f290a3e1da80d700b600c429f828f1e261a5c325920c851f016c06b83b5075a14fc67f8b2707fe0ff4989859b001218842e086a9051e495c35a8cc510c247b446a8f251cfa2f143a78792851f46dc4cf90e5051e1b5c16646218062234c4aa453f91ba3c3411d8db11d020f7c74240878e4a021a21cc2670b3a00c442f83490012218421c89bb059910e602488670e1624921acca691441060e6f3880881af09c40c180d706120c3402d803106b2020403f8317214647b4553921304ce427c37c80131b5d0d660c180d706120c340188cff06b2166c593931304ce30341ff86eb24ae46cc15f82bd264a320c150829512110d660c183ad01ae0c24186805b00620d642068f7b23da36ba1acc26719fe0d0c01890bb0aa22a9c88e856b0e5227a45b580bc8307060c13841938326462c6ec418381ae00c41da830900b60d6418b8407214647b413388d3204a37a4786867b03060af429f845d04550d661d680d7061a00c41da830900b6002467f82670b3a103421c931307fa0ffc37591ed24ae46cc66282bf057a4c9461d8ed50c422f1411588d50f2613ec1ac8db08dd7167414689e91df2431221cc30916da3c347bd91ed24ae10e415f82bd030510e68d990311ef213da0c1ced50e9a36f206bc27108720124018805b03060d7406b830b076a303c492807f020603ec203892304ce40946d7462f8dd6235221cc03103060d7406b830b05960ed4317808100fe099c21c8c59090a2eaa317c0310f52317442f42258b0a251206bc0d71cde)) (q (ReplayFast.packedGroup 6 0x44742b6840d0456030c0658bb108120c3c01782b106a908ae8db826724ae30bc512415b828620220a2c14503c208ac00485bb11e2056c35582651949056e0a286ab068a078411581db081a17741d580090b76056c478422b828a078485d856b214e32320add109198a0adc321815b03964a5c351870b0682126c386415b84ce2f146628ba8828b00242dd81e10aa2056c18590bb223a058c030822b0223328c2b68009081a26044048111028a30e2115c1e1217615b4618840c82b7078432f922923c2328c13280090b7615442d582f309a20c3c346868f1152161447881f300b6056c303867710be02a48688ca11daa2fbc2e2822b1576081c3f24c399006273a32fc1e104ce00242dd840d075630c434688a911e207cc02d8c39236e2d5492b8a75193213d4217865e9873406492a828303b530c61338551214e447461791b7178a100a617ce1b23fd2ea64f6840296ab099c20683ab236e47fc92b8dfb144b0274201415b82b6175494b415b8db648a4651800911aa190c43682bd229e11bc04b809516661a8c387815a8cbf47fc63e865e93cf1c5476e89e71a5d285e25189d4921b090c11b8d2891df085c17e41e183c20c2438c47419cc61e4c7774719876e3e5c17e4707976a27da34dc2a10526282a335c243046e348a32cc2bd2365194e6e58f3507be3ce22edcea90ca5150e89489ed1ef50aa62938bc70e0d08ae4868a1711de28920f0cbfb0cb2078412b82fd0d360eda0f0cbfb0cb209545d480df004a16741db81e124f613ec3a085db181e0a341858f9683c32ea432c8265080e40941db80df03b216740ff85c104560c3c2e78055051a47042bc8a150c0e1ae41db83a30cd633448e58d650552150c3bc88210e3207845aa8fe31faa0f8c7004b558cf618c238cc71908ba115c5aa8e12983b488c1db490d942e24341518a24981b3a047a4823d1a952ea65d48bfb876e2fc652482fc9753196412b83b717522c2c34dc1ff20f643fc2bc82810f521a6c1654ba9876e2c2c7cb830b17512f160ff81cd013a495c85f82b5057a014c4764bb7833a27a25d6c1cd013a370492b4ba995a610325b5c7e91d52155c968929308052d6691584028cb30bf41338b6b0cb200241db90ff16b203e40808a4910f6155c93c91328cb3099c5b58009040a092c87f80f9020219625b8c0c3019600ba5b5c2fd076e10348948a4896b72ec45b8830e94b716ec2e0800900c62abc52d489b8da21b5c321889a92ab0814125895496b30edc5249129162e1032268d12917f6103219fc4d1067d2d561ef8ff2969b43045e685270f5903ae38882df01d52cfe03d8958966723544368628961f0a9c1784afb89e206c255dce2d1a9205844ca4a99839a07140d44a958e2a34bc1218edc8c7b18f4350901c95233a247b0823d1aa529b64b1880894d305848b040b39492085405980690805242e7cb890b21a5273e476840293030e7c3d148ed81c623b21a0c6fd0681175615e85d48e331c643c989cf0c6e21143e78981170e33da52fc11d08390a6e37d829a91df23bc2f8489b849a23521b9c1e71135068e4e4849882df11741b98a5f20821de43d9833702de37ca0cec1a3033a02da311c6d50c46371a3b1c7631abd083e1a385c1041d25e61118d4092a325e44d7832f12a1297e22e89cf939e370a52dc8d50b6e15ea52cc3bb2175019649484a500c928f600485c110da1b8a178c86b05e1150e38c854d0a863f9a3a0c59313fe309a154cd65055205c4820854303c1110e22187408bb728f452c85db08ae11647f34a3d947a176c7fc845d1fbd20ee5578a9489ab20ec951433f867e135252cc45708b23ea24edc6fb13b5294e18790331011293e1028f970496126c37d80fa8e831d047f184451fe928f67e0845d1f4517be2bf85ee946b15fc83344d189aa134426f89d8945f05e426349ff995229e24f4c015258127464e883b693b71c0c3858af493a30e54206483b907617ba4c0c719130122262ab85bb11120182320c6410da2141446a49cf87be3b424e4c7030e161c3c57a49718b364b9a46dc30312a107e652581f913951ace35988da89c322f4266430589c22a2a156c2ad12e20c12483c007016e02740174305855a241a17fc2ff060a285a4e1d1b309e527067a08f3f0d823cea1ecc3d920c50e860ab83a0937f02545ac4359814a0d624ddc1a7229d0e8607383a0937332c467d409f813e02da4dad0b91712310a215c42b15a921c69198a9086433b6c438832091773b6c19082b5064a00bc0e581cd00e5194e9148218891f19043298538878f1214248848e860f2bec29c88bb078d03de07b8995060e29624cfc3c125f126160328307125125ee2e98aea92e3097429c496d999609c24b2c2c724960b324aac13b03b9254e03888a2928f013457480cd027a1cfa49fc54719820dea49dc4f5167e197a497c6c3175124a649f895312f60ca44b64065938201921edc3db1ead124e2498ace924b0eac470439b873601ca491cd250916349a1afcd1b0f26352a0f2c1e5189e0d7c6564915877614e2488c861155e0bba483d1730a71123e2428487091e22fa46ec00100f9234613990189197154c2c648c391e222c62d085a503911cae3d1872a90cf2694381852e90b7047415d475780f6079c3ab47ed8f9a19ec3f6482da3a22b3240fc10721a118e604c91d48c67) (ReplayFast.packedGroup 6 0x2446243ff8e4a2eea1cec5df0a3e4302157c3ab00e5027e4b8809f262502060048081055e009400983090ab200c48908ea9154e10d447743958d420c86440901c855f0abc2e0803102210ad68e0820d0e16228a157c081059a1fa492982af04ce16741b680e0855f050c5bf813b028200240d080c303360e9c0178007154e0eda0eec205049607720bac1751dfd08ae37d89c881030abc3f48081001208ac012863d0612156416585c30b3216741338ca32452013c19082ba845700c411582af81020ad4932422b954e2f42040c013059a004c01880810ab2044607090e703c9020600982c701020abc159839d081a00c400485bb0b8223542db89d1072a439c088822a873b2a9c070c03117a1020600988610102217c0188e7d1e66351c76c839d0a9a00dc5bf84730d72410422087f71e550206009800901021564891843500a215641638119068200c437490e717a1020643080810882004c1638ed901c224740b183fe8103004c0408ed884eb32444348274873b2a9c0098bd081c3046443082bb1db2217c0708255229e099a1bcc71f0bd50ae669c87a311be258a15ac63d056a004c18480250e5228f429386ad0ab218a416542b580261ca42dd863d0686002401285590daa0ad423582cb0876420457a85d908190ad631e82cb0daa004c1848729068600942ac835b038a0e74004802700420ae465182b516060de492b439d80261ca4004835b038607140e080310ca618f416586d50cbe42e412d82b7005e23541ce824d00e5197e009863d05960c241a180250ab2107415d911d1826149c018830911dd194e00987290b7600942ac838100120d6c0e181a3101118f6012855925ea050c31e405ba472016a320c399092918f6012855900a218f465192df0c824a4c18e464198ca01441a0831c8c7b00942ac92f5002631940288343027e099c2ce85c305360d042fa89ed06390ca648f88fd12260ca44814631935a253c19789768c5f00640288fd28c530aec907801919b9181e1a382dd08cd1366574901d13360332041c04f09b20c740e681c5035a328a009c4d10012004c8f88c0f01063aa40128559061610d44c585db80620bf221ac5c31d521fa430e9251104502ce7cb8f7b0165004e268830f0bb610d40098025070215649498a9d05960ac418e45db80260c3c01283a51bfe296c2064435804a15648d48013086a0c3c6f885590706005c8d480090b76018c5578dff24ae235444083a50af5127e1d287a2886b21f42e140138c0e050c009431d80120e944e7840c802700941d880250c0e004c0048c0f246e020c0188051027e15642e18ea90b3a18f44c582fc802700c4012805118ca004c91480cd063a02541d892df086a176c17e443586821362009c0250c0e0c3c15e8267076215640048c6508e616742e1849f0a4e0d0402883a5086a28541098bad00261362303cb7f0049177e5e681791699177614082148b2f122c3ba45939aa608f474444d9874a2382268c3b10049127e14d8b32887f3cf433d8f40886b0a6c2bd8b32863b00940288c65001215641c1831d128e0d0494940258062009219bc8b309c10c7672187a884eb1bec0d1425184ce2b9c18e92568027004c35591fe83c3002465188c883af190c46a416f8dae19020a2c345199d036e18d92b0814b11fc0ef843e80cb01942c9409d88da4862042c49f11e9009601281e10aa20db49498599010a1d440ed4085804a2a9c0f0405b951613645624025804a1ca41ad805b214607140f0830d0686154485d911d0ada15ac2fa8b590819016e01287290686078402d86d116c5016e0f08025010a1ca451e856d0682016c35690a30456103202dc55121ce01bc346805a810b0094394834303c21b541dd830d217500962dd81e10aa2027404280250192496400481d917ca036c80292570daa1b6c0eb4085810a0294004809d03c2051434688a900b5051600480c70182429c85d8bb10ada15ac933810101f230141874085814a02740f0814500aa1b6c36a80090b76154403f901900121b5436d85510b7601fc36e80c7018202a420383ab24921ac4042868703b623c4048825102de11bc314414584ca154458b40a5813a16ec0f0855103b2308c5f280a510161aac85c90bf04aa075c37d868f0db61b5c85d856d080e409424d912f178e11fc221814483af0eec62f82ac814b02740ec81e10aa20294343858500aa075a052cc2303b2154485390bb223a15ac86e8a1d086e02920a2c5df16da29e2052d25704ce02940a241dfa512121a0b7c4f5086a2fd493381cb03aa24ea0a2ca0911ad02762dd81e10012051404e86ab238e4404132816f056e23c20b7d101068a154485d911d0ad610dc15e81b0813b051400485bb03c215442d582f30bba1a343478687115223c402d84f1013a02a413280c3019606940d3819f0866024421b85c502de134442f87ab15e24c1c2f8416fa04e09d43b5409d828a07841d580090bba22a4346805b04ce17942068f7b24ae027420185c5003e450c42f8da109e216ec47886070cee061c35c85ab05e60c2c0ef86cb008e165c0b7930713de194c6f483370c621ec4420416f90be2efc5968bd702de17c449b8aad00f6449a0b7ca5502de292a0efc30b075610341338f7b24ae027420185c5003e450c42f82f314ea2d540ef862e8bbb00242a890a72176))) (q (q (ReplayFast.packedGroup 6 0x1a8435789f4824f00a432b807e81d700a403f85bb0aae002407581270c76229c2c28a46824f01fc07580290b7e00c42ab811081d700a403f864b00fe16fc01280290b76155c0048127155e155c32b86a11b5203aa093c5bf004a155c18782bf0cae40c4075d1a919760e0a041c63f11e101fe014807f024e155c3f48ea90c7a04e40418267009a002468e914f027600bc075840c827346a4133408380fe00a42ab92930b861664093924f0fd23aa431e8267015202440e4808301c1049e014855700fe1914754863d0ca22a9c0418009081a44a40758219044d03ae073839716d5020e03f80250052020c8d488d2810701fc01280290586155c3228ea90c7a11dc9498267153a020a03fc02900fe03ac093858b0bfa17dc110899e81d700a400480eb024f01fc07040eb8b0631c203fc029058600a4004807f0b0617f42fb889d0782186c30c86450692073c0e380eb02ea4cc40548ca081d7092c0e784fb099205045ec821f186901fe018807e81b70274093407f80520afc2dc8557001203ac8c0807f10722ff40bb900104ca21d419181b1008e1c0c20283b90ca211dc06d890b076d01fe0759181005216e400485f9080a020403f8139036209948d480cb09b22fea09cc0290aae03ac8c080090b721014040807f09e6206c04389b30c020bf412686230c822bc409c829d17222bc451d813f0656142209fca3f094225aa09cc57105d9021e5d1921909c101fe2fc8601057e16e42ab86510c8a227403f8f7f21ba0c3c55783551086021a03fc55709da1adc03f830e81d700a415f8139068a155c00485f9096e0dac44e80eb17460c2c17e8f97042a31b41db40eb827200a415f91b309ee04fc014865100120d1425b889d057e17e41b58405054e46cc2dc855703e60c3c55782b901d62c3c1548381090103ae1a2800901d62b94109817b0ed904fe0148651001204e41a284b7113a0afc8d9814109ee45fc29981c304ca437409f414180b6272c4f084d713b104fe257893882730bf40a085f90c0204e40148009040a1e5444e8579076e46a427d813f095e27fc4de845b0f61050609c80290ca20c3c17e85b90052191400485f90aae180403f86b7113a194420280811216084c3d18087076e0e044594139868645fc98c872f0382070c2dc80290aae00242fc84b7080a2f2c44e808121ba0bf4043c78d15ca1ab423884c6810341b421c4029810e00a42df8080805300c401482c706d2002409c82b7113a160c5e84139859a0b1c08c85bd17a2160c2fe85f7040100a601483690b7216f404380090272050415e804d084a0a9c066414186d20024014813904ca097c44e8b89010e0b2c6f8830f22fe46040e184f721ba210209cc02906d2021c004826704b60a2c15e8139230205045fe8e31061e00bc44e8213064d04e6014828b06d216e42de808700120acc5578c9d03e609442c185fd0bee04e2128ce9704ce096c17e82bd12c616f42dc8aaf05be2b945bf84730f522234300806904a10ace13380090b720c3c8bf81c103864424439889d21ba14a2145c02904ce00241b48e97010e0b2c6f882b706360c3c44e87910e5e27e417e413f86520bb2014c3690b7216f4043800905660af409f8265084a453c9148097012a44ac014830f137a0d1c4b18aff12722d8414988928053099404a834306120a2c0144425809a0af48c0895501862d6a09fc3690bfe021c1b482b30b2e0c3c15e85b90b7a04fc0a081431c6220244bd82b8827f26f4004830f155e099c17e82df027e0ae445f8499142a309c212842f067d04fe5728809070211e409f897b087d165e18485ff22fe070c0e0918104ce16e42de80090a52293c17e4529901224e417e8ae5080a11cc23c9025098e12bc3f2805b142e264a257ca9101e23eca159c369010e002416584af05660d0c8c083090e5e328c2fc841c895f0b2c1b48087001212bc159c30f056637fc44e858305f912be1b4800906860c2439784af0b0617dc67044af86d216f48c0917f0e5e00242dc81c30596483c0d18087101231d449c848305fa13dc7cb84af0a522e44405894b1a4114a63a7887d0b2e02c44a6807b1a3635442948d088b2f165c6ed487d81e221f405888811a56367c2948d14910308dc6978d251a4e19ec24589d690fb340411b8cf681e308d412180f11b7d21065e384831011202e1218faf1bde38fc3fbc0ab1f7510fe49c8b61137a0a4c21f87e5184d165e67c8dd71b9e374c30685968f1b081412585b90c0217e44b3889d0d6e093213fc78d04fd080616381e5248a080420e47e5a37a2b32374cf6d1f723eb432e8f0086d30204043c009010e16f42dc83688d2708dc1218d04810f021c98c8012810f002434985bb0b82021a349c2cd0d2e2d4c0048693058e04643f485850aa2002431e86e9081a2494133804d11d91f261408a4c8d2716f42dc858b114e1a4a3d8cd0f1c7e08f470f4775925201ec194476b8b9e0c3a386c5bb12891ba62cd896f24191a6645386990b0a1f22356c477248d1a8e224894283c348a40f046a183fa226a32fd025136902860508c1a8ac7102c2b1435d88160d72329c30b17b9177603485dc8c8319bc32046238b32188a215c4ed085517d61a185f48c3b002430e463d83fe29fa314c101164910ce28f843281ab140406a45df8b423252100c20113c9176640588e6886b) (ReplayFast.packedGroup 6 0x1abc66a83431bfe045c2398b210c510296070808183aa15442dd80a509ae002406380c100620eac20383b101f202040ef847f0d620b1c8408bc70a56072c89740a5881613440ea80310d320a6c1a080a50df21c946118be50756101c1d88e3b08fe126c1838429173a035c63a430780620ec42038be5001206bc851840b11aa302c2b784cb143a197c5048dc91e463cb479283e903f102960ea8341001216ec2a88a3d0dc6149c38486a90062308c1d8830701491a662dd90a30aa200c4004878d0d321daa3c6c0090b76428c01887250ed7308c2a8840b214e2442126c9791dc507563b581d50f1a1b6c126478d840a092c36a86db081629643438cd0849b081412586d5049a002446a876d80aa2e323b5c76b01c1075636a86db0eda170400485bb0d321e3401881d48f1b00c42058ae114b11db6205802507621dae2e085bb2146002436d8b49041e0c3a0eac6db183e002410788611911068e0d181d515e91c1e02a8966864b320419842e7816e0c9417380bc8b9f1c0c37d824d0b9d1bfe246893689f3183427c46e5a45209c2353c9db09291a9623486fe8d2b16640e4463f897227b2068c16101a117f681781328ae30fec1db45438d4e456a25bc09101c110ae00488aa868f0a2401480c9068e319447f83b317c90d1e144802901922a6457d91f724b10a2612782710ab6195c144424f84e21b9c0d390e3045e418404880090a32093a195d1451685093e165928b0186032c25b423fa3aa009c5cb41af801200a401888aa812306bc0648029035e024412780c9019608fc0d386230c9604ec2a9858d0ada439c160840d001223b420181c586b209a2048c23f0c96093c1d881af0192032c11f80910aa6030c0049311223a163487383470ad615b47bf91d5076a10343838409035a00bc0e2840320c61aa42158808812302a419581a7012108be37d822e847f09a40d790610192093c11f840d0756150a21bc0090c7d08fe0d791210dce069c0cf906121c6030c06483b1049e217c21b823f134110de8909311247a44049458f5f01ee34d46e0830e835f06bc2a88270839f00a413841af84e2093c0d7858d0ad644740b19311076217f401481cf156e494c21b41cf806215c20d7c2710052002413885bb114e0ec42fe8725049e07b434a872500121b74368886f035e073c1dd46738052219a2e6c6d90da6192c1dd858c868f1b6436983c112290a260658382849f1dac39380091142161c2c186a50a5a17341da8347058a0794922824f05ca406412c8288868f162c8c0830f00122284393858b0b06161c35285cd23020d1c05e85bf0dca13c433988088d4b00243528538868f0d1c187476b8e4e16fc00488a10dca069c138473b9d460f747534707839a05cc29542019c92080472283e11c811c06482837c8dc3045458d46c58e5e444a228c49b092e1bec38184cb08a1124e24980b68887110422146b79aba19fc6284443a17a110a357cbb116350b9e1738a5e87a30f4406b46ad8dba04fa109c40b04251a860d3881e8bdf16c42f7466b8052181217ac5f10f821d543f58c5701e50bae17582f48c7f22a44d04387807e0e1c8bc463d860225344d5896b0f4e2302311c6fd16891276275849c8c33102c01445fd8b7e00921cfc39f093515e62bc8d548bf33c846a2823d1cf517de71a85d5847a34222e7c2e1042d078e6d88cf9047a375a0cac1e3016206522cbc7110a6d028613881010b2e0c5c18480f90596028417e45b988162d8414a92148b2f0c3c16582d905f915e60b08e348ae307b45f281ae8a67108c0a045298df6392a26cd2670f51135e20584d0896f324440444af8ab2009221fc46b0705109e87d86e084f729cc13d89fa884b350c6958d991a2a20dc6d340a183fa047413480a100da21ea20ac0111d0d0f4e2058a62878f121c4b988690e0d0ee636288651ed50e5e7b186c31ec90dae88089c2838f321c0e34209841230321b4c9ed01650d565af8fe8869307f4038802e8687499c8cd8c0484bf408c12f432b8e0246aa194c4f701490c6e40389a085732e545f442b78a961cea159c2b31bfa38541f38e0e85670acc7f283e91fed0ace1f683eb1fbd01fe486807e85532a2469f8a72854f47e481a41b386862f940d98b2a84bf097c29c425b90f6308a105ca511432082c4f940a1816e047405041e7a60e096c0f3891884bb0974134428f914241a2145d0711a11096e98389748443130c1e9421384420af40148212844f2efc82a8d23043e34da110c227090a121c01480090442460413881a509da067c16580cb178e0a3c90888e51eee241c128c7a3061d088611380290012121416582710baa48444c382210b06161c2fd86030a7209742d28b1f241d088644a83b7078e0882113c02904d1088657282fc842709c46858bf3059508263358d90805b364c0168d8a84030f9c1ee8e4e838f364c6c583e519f9009e0138427192105de1c9849682eb14c4263413f8aae2f2a075c5010a062a4a03fcc631b45018611b8243124500a6004802900fe155c2dd86d10dae03ac03081278c76229c20a406180fe03ac01485bf0012049c2e78031005201fc36886d70b7e03ac1a48a5900c2499443086a11911018603f802901d6002436885bb154a16fc01286d70aae04fc0308aaf11120afc09c876b050608241ad413f8da216ec55286d7061e)) (q (ReplayFast.packedGroup 6 0x4ce16f8b2a817720c4839879b0375012e2e4827c807b000401e804b1cae08e415e8f98807b00f405d851904720af47cd40bb807a00d43068447103a0af487e84d3054e28ca025c46b11b100f601a8549026600043f193230032012c28b80bb029a05740af803d0fed057e0878239057e3e6201ec0350a921f8c991804b0002006428b80bb029a00f40aec239057e38f201ec03d031a43f43bd875f02c204ba0a6cd151b3e36140878449165d02ee00093230032145c02587e3026600d405d814d1a2a367c086861521fa1dcc2458449089d05360998059006a02ec00093230032145c3f1803d0a9207d41b1814d1cae04340b090fd26761d0a0a6c0ab103904ce1d283b31b2e3b1411a8f4e802f35842358383002e0064375410b8a922cea06fc3910a26411a000c39507ba0f940008dfd006b0ecc06f4001872a0f7400080310411000610e8ba5006a00041d9871481ab045c868400187660d942308035008216ac2a4821d03f60e542c88a110ef61de43bb875f0e8a208441480d50c6616cc33b867d000203b4085816111b9042e5d28b13014235e206ac6c31b0a017611a8f3c80030e5401a821d06ca0e94000846114221dec3af815d0ef220843b987350082013c2a485ab0b6217a42f186370c66144c305860900ba03540b08d8481ab013c06a405d8216017406ac133030e332a02ec16102be128c6cb8b1516220e3c02e90b4800328443bb88290ef2208423081fb009e2e942c88f3d0d8640d493185130c1618242bc8a110ef2208423086330cf219f43d9877b0e8a1d7c3b98735008200040998187019a026419980d5162a2c440a68424866732d46598f1d2036172441b40d580fa0e3c1c683f512d2035419e8332877b152442b4365843a07ec1b283b31a290d9610e81fb103a00d20fdc04f03f50a26027847302360e0c28d851f21821e8c0ee9229043508761ca83e107ba3f7c1d9839507c200d46d182351ec100d61ca83e11dae0e541ee8ebd006a0ecc6954035872a0f946df804f006a07ee23c8307034e045c0a34035872a00d471141459932125481987f5092e2da437d8703012e02640e1824b043900d601a83a51d8904d60a28ca2806b0f946df8ba5079e3b7423080750a46147c29d804f070a04d4769846b006a183c74d812508764a2c144849f122e199c31c403580ea312476e846108660bcc02c80350b220d9421f86770cf20a2474d81fb021a419482587590ebe1cd43b88733108a159c2b283bd0c6e0e2c35d8594851331242198bdf1dba013c2d5812508764a2c24f89170142026475780cd0d860a244cc443f88c210fc21d8489107e12aa21fc4611d3618d4086895688671a5c35b8996826b3b742308134879f0f946df804f070610fc1d284411da63b1409ac10f006a0584245844d02690e561ca9194873f1b6427d4395872a3f441f38fef073e39444e38ecc873f331c02681a7022e051c2208daa822f045c3708ca2872b0ecc7668d99046a3d521b6c77910421dec020860d0f0e13e2175c52d05d5075636e81d486bb1c3c2cb40278032009a18fc66f073d088607183ce82f705ec18f40a381460882034c0690f910c862de84ae815f102c05742158436149c0fe851b064208521a2c00911750cfe0048b0e855b002415641ed83da22ba175c5350865092e0048394844b07fc50a41d98c921b7a093c40b024d052620580c9024f09c4057826681bf34040f182351b7d02be2ce80af0b860db425780e0815f01542e082650b3a07fc01881d9015e089419840af806206bc8518a450b8202bc2d5811105e6009418780df093e16e490a8b610b9234ea06fc30f03fe037c12b828d23821cf43d492f481f712bc2e140af806202bc2ce81ff01f61b4436b826503b20eec46a863b02c503ee48d80af81c209945f28c2303b2155c2ce81ff004a0d7455b927b068e1b4436b86570706101c1d28017164e03ec265833f1012049c7638a90810316fc0408025076202040a485bf004a00a485185c10b760e940048c55015d05262df8081004a17041c18015235200a40188c2305fa0e9429b849b00cd02060708029035e428c2df85c10b76158c0048081040a15bc853824b0e190206004814917ee02040fc8c211e4614ac07e408182922fdc00483450d560bac2958a590db61b5c7968081067e2e2489e8407204914ae2c2885c887b486c25c852d026210f456b81228a3314641d98d168a33398411e8e2489af0f9441544d19c4a38e426882351a2d134671283b51cc208dc71c4451a0761f0c201870325e110a6102824b245201a4036897287b7274c20143b9805e001c4348aa108a10e5e4e083b9072d0df61f383da8687175c2a14319a452450a183c0310ea106460c88465008604dc854837c83bf36d467d82351b91035e1d8803103be035c79241df83be0ec418383431db10c1e018844103be2b8408081e503fa03e41d88bb510f61c440648307080e1474836826923d6257c163879306321cec0fc4343806211040ef80c9060e101c20581110c424464134895f204a10a48a6834303f110a62058bf706871e4c39d430783be03e41d8840b0aa2020475487e9104647ac7638ed883bf154c018840b0ca2044206bcea1046a35ba052c4072492029485181d5010200c420581af004a099406080c7074a0a6c28c810101f2002491b8bb1061e) (ReplayFast.packedGroup 6 0x1a763e8877d040518b62738a788a23140c0758423151d139e27f850114fa108c54144ad8a0229f202fc5030a02017a1f1c3e507d6323a046c08d0a0613fc1f1927309cd00ce21e8033095a327c01f86af197210f4304845d0d422cdc67687c7076a1cd435b44ad887a0ec41d98ced163208f45f340338c12140c2808511074a0ec41d9803305a218b433d84a70ff21ff439a87d3101e48743b784ad0dd518b62818501196a2c5402c838b0fb21f5c40887e10ede1ab4256c3ed09c90b46281850105a21f64256869d196912b6280867b243a129c94e8caa85a314043f987ff2566129c33d8cd68067111c019807796124b5466b40338a06116403b86ad00661dbc3f087fc80ef140c5808b15161a487400b87d7102a2c12019c45908c21514281850100661ab43b782d122de1f7c31687d5095a01dc1c58b8500a21b8a375cca7002e32ba371c4410a060f943b787d30e9249b40c392168d5b1ab496b8ce28d5b005c664823d179d144630485450a06140437183b50756144457e8c8b00b20e2c3ed877d006641045e145118dc60eac304854509fe00fc35683eb0c261e043e688110a22329c22e84e50dd632ba288c03f0c261f2c41487c70e6a18242a2878107d61ab437183b50a0614041c583890c16002c2888b05070e2e6c7f081870d7227c458646e38c12151428184ff0a021b8c64d803f0d5a1abc1f586130f0232d43e387cb19921cd441483890a223f8467186eb89722a0a371c6090dc200fc35046e1a59a00c457e46df8a022e6497b928e8d7b0e941d58c9a8d6f182c58c46af8d5a18242a58781007e10f428184ff07561aec59b86b70f9a33b4664881107d613941fd86af19c51aee22e86088d6f182401f854c8d5f12e453846ad8c1200fc95b843d19b6184c3e387350d4e32ac1d586a119ad1a9e90e860b19ae0ed458446a188ba153234ec38b00b22c5234ccc152592323a34ac36318491536280854c89cf13fc1f184e68d1708ac8e74679888e324a21ec43d0051197e59b863ba09248722a6c7ed166d0db62a6836c887b10f431d464988160c3c16587310c0d18ee0578266887b1824132843d18222ebc01480ff15de00dc40b87730fa64b2461686398bc6492221ec0290c32140c2038a9b052a0a7c500843d14a118d605291a88c530a7414989f28c4349d408787388c1318240188b1c8c1318243108cf08c132fb41da86091639188611e8bec8c27151c35e460b8a06140493443c387ba0f0a304c235188917f616582cd0616167a2f4d133042d178e20380288b3b04ec47645259d420fac75343d9a0c614948318a8507b112be28e852d0b3a12bc45b45df83d63cba2ebc30d24c917367fd83b68b7b15f42ed45b3844a0c3a218c02f0862218a21ed0a3081602bc4f180fb15bd0c1e183843c82670c1c099452b860e14aa098c307026105161838144822f0c1c08b459f860e216a173c30705cd165e183876c87730c1c1dc4595860e2f4a192c3070649160618387068acf0c1c3504493860e124a2b2c3070d5d158e18386ac8a870c1c2e6453f860e1a9a291c307103d028618380a0827f0c1c09f409f860e027a0b7c30702dd14661838bb6833b0c1c0ce43d9860e0f6228ac30712e5141e18385148a0b0c1c45843d7860e0f5a08ec307023907b618381ec89f30c1c2cf44d3860e2b3a268c3071099132e183853e895f0c1c2ef44ab860e2bd2198c3070661126e183896689130c1c3144467860e2bfa227c307163511361838b0288970c1c345443f860e2caa219c3070e21001e1838006884b0c1c282441d860e119a1fac30708390f2618383c887830c1c1e043bb860e0eea1d4c3070751048e1838122874f0c1c1d34285860e0a12130c30704c1076e18381da83930c1c0e44107860e041a05ec307017902de18380b6879f0c1c0cd8b070342001a1e3c3070506141a17ac30703fe230a151c1eb0546171c06982f50e250e56057802881ab0c1c06a4027a396009c63a438f8c86195429c438d8ca22d4a1b3c38100a50d964aa827086c70d8c1b287a086c70d8c18b8365150e0a84490436586ce1cbc1b185d3081619ac30c83670e5e0d8c2e989f506ce1cbc205910506c90d9e2058f7286cb327437291e086c70d8c2058921052627ea1b1ca87052a27ea19ed14722cd0cce1f3922682171bdc68a403d807a000419e403d9d160ccc7a483a500523d9c1d98d55007a05840858a9107da116c01a804f25be061c1b186130bfa28421b1cd551e9e156c1c184710d463d6a085c3a51e9e005c7ad83bd01563da45d28034807b3a2c1998f490766355401b80291ece0e947a78e350fc6184c1b18f61002e20147ad803d088e3c84085844a86c70ccc7a480291ece176c1f6803512aa4b7a199c333067b00a47b343338fce176c1f583e71bae3d84214809b100a0d9c71a84b91eb600c45348d54862b117422f84d08593186416442ffa45e40cc86942c9860e1b742a982c885bf00c46878e2d046a387a164cab7154e4a4c34a42b7a26a1a7442a81290f4a0c5416442af876a0aba153cd0b252a09c213eca2705fe265210ec4a1157d073e09381ce82bf1b0c0af419187ce06420a6c04308d205320afc31302bd07d6086845f0b0106ee109840c8263069404d84b9243610f4098852d078d06a63618e5882bf1ebc5de415d83de06a20a6c2b7166d)))) (q (q (q (ReplayFast.packedGroup 6 0x11c40898add16022c2494c80768227044c05c8231a53e32aa089c02b17322e3c0898b75048a03fe15f8b7a81e30ec41d98cf501fe0ec41d28285046203c411e8cb481e3182c3ed874700b2058403e80f1047a30f2118c02b2642006400a83b1074a2f845e480b90d46116c5ea8bdb127a238c1cf84bb093e08c42268ba68513116c05c428587620ecc58a827995c608dc57740ff95ba03fc5cc41138a0613fc08986bf04770e945c24203874a0eb435e92cd15f907862ab861915a106960d281e080bf182c02f41a5834a017c0d28c25046a2f0a0f0c1a50dc2326a0d2c7e3005501de90e860b162900ce0158033164601dc3f18b3c80ef06945a08033164600ac1618b39165208ec03b41a580662c8c01581a50fae1f840f08457088a2d445a5861b25762d1c1e192c916ba2cc42ab86dd0c32417a0f0c1a50e6a1f1c0f041a58c1606920f0c2771651067e30a8113084102fe2a0837a806700cc59e83b307622b645ab823d165100ce22f8033167a02fc56c83ad16820ed45ab81318c762de205fc033167a140405c8b4102c212a43ff87cd109201de1d58b5680670ecc1d28ad901722d02015c02b006601dc59480bf07662b6205fc03300ee00ac1d8823d16ad01de0158609076201dc05f83b325a64bdc23080ff847a2d9205fc07700560ec430483b3074a03fc05f8b1525222c0207fcb9925222e1205fc0b9196a08f45e440b98a02058413c860a80ef00ac1d883b300ee110423980b901fe2c2203bc077020203e4083802b009e00241c180d50ace101c28e80bf033603ac1ea83b8817304c403b802b0c12140c59a87f90e6a1fbc95980b908e6067a098c02b076230f411a8be080ef00ac1d883b300ee1824098840f088e0b42098c3a5005503fe304802b162a111c94883a5160101de01583b3076201dc39a83a501fe4b6c58a40ff805601dc39a80b908e6013c1c1853b074a0ec4304860b196a140490e8bc90cf6426c3bd8801094e116406fcdeb195d02e601583b3076214045848cd7240a0e94655407780560ecc1d880770ee600ac1d983b1009e18242398383074a14ec05c909b00560e941d88be104620a245d340b9962a2c0494884591bd62c32015c609005602e496e86bb017300ac05c80ff00721e4c21e860917b6080c5f340b9817200ac019843d0c1213fc59e8c9f192e1b041d38c8f01be1dcc40684e9030e200c3568b8081bf00cc59e8609087a327c0158c97074e323c36080b909fe04c4274818710062e0406f83af108d04c6304843d193e03fc409877d0c6d037e3048735087a327c0158c97074e323c07f85031702037c64583fb090e2a3a06fc5030a02016406f40ff817200240158033087a182427f80ff167a327c64b8afd0d8204c41d38c8f03c2061c14284e91702204c1d7c77d0d590e9e1f09270850b13fc0c3819b034213a4142880d0fa61fbc0af92b3119e324a098c0ff00560eba07fc60908ba04c405c8009005610f407f8ce7161a11545c98bdb008a1a84661809b1006066c0d0813b074d1156015860900860eb4657865f076a338a07fc43d0c1203fc58c8be7008a15341da8cec81ff18242a583e701fd04c6304854b005600cc21e8b5d16a20f9c23180ff89ca20443e68374817300ac09880b908aa10f407f4455806606960188ad88263069401581311702115421e8c9f0c1200ac64b86c10a8a183c423877d087a327c3048637a13a2f0a307c6370c66183c33e92c288ab00ac09883afa5ba1822098c3af0261080e2a58202875f182422e80390c122e1c2a687c70f9a1cd4408860b075e32bc1d58ce2875f0f9c2724131887a30fc11a8be681ff03fc577813106c5080e1f3870109c90696094802b0a061994243819f880e2a3a098cb0d07ce2c6205cc033167a03fc57e402b8c1213fc280869d075e02e40988b8108c200ac07f8afd02c226544d18423133900ae1d78bc300561a7430483af02622e04230850114221dcc3bd87d31002057c94a928f15f9057e04d80990d3104c605c8deb0d3902e6304843d075e327c2a28c930cf24acc3f7883d19be31fa02fc3b515f900ae1d78609087a327c2a2869d09fe069c5c08c7f08c21b0c02f8c930056115202fc3af0c121a7463f81a7170210f464f818708c202e460a815f189a032c06180c90012067c0d28131024a323c01792c90852001c3ef8bf919161f5402f40b98d86140c27f8bc30082080c05c87730ef61de464987d30ebe208431f8137206a323c007884e8d5b28445e144f995ba2e7c5c5860b07ba0f121d7c6af0d3a182422e83af09f237ac356879315c51ab622e8039256e1e4c5ea44f98dc6182435284f9160a1ab45c546a58072010c56e44f98816182422e85010a9a4adc59b87cd0ffe129c33e86a50d5a1b7c5c78b7b09f2486a1d7c6af0d3a1b8c1d78b05100a1a9656e860908ba010c2a68b150a021a9495b87cd16121ffc25c921b094e41e433e8af9080a13e21d7c60900722e1c35687c7256e1cd430586b70dd62e2c1d78b8e8dd7201497646e38c12117421e86e300721ab435092b7257d1b8e21e8b1907ba0d8c57746b7994e20145c246af8c1211741da83ad0f262f249488be08d3b00cc34e8b3c8d5b11a428092bd170d1a861e187dd10a51a760198b290066011421e8b5d0c121a8456c869d170d1a860198609008a11742a683b516ad) (ReplayFast.packedGroup 6 0x2a0a01dc08700760dc4281803f14e6101c2028921150e023425c850114fa140c53983931ef627ec4c1850314e6140453e928d06e6287a046c50114fa140c53983931306193454484a514f2140453e850314e60e4c0bf88c700561a2c2a9804980620eda01fc033007e02c401d83eb010e002c0248371005614040568009011a24c4014839301ea2e7c65c84b9079a1d74098892b19da154c34540ad806600fc01d83eb010e01242818407131a00c405680e326022e7a071c1e1005502b6019803b07be01245c5812d0f262f3a01fc00b0a06273401f8407120100fe019803b0016272c1f58503139a221c28089d5010e012401f837106c203b405680f500520e4c25c8b9f19b632e43ae86210262016467683b51631023628189cd14e602c44934087810e101c0058049007600cc28189cd14e6263407183e9025a2e4a043c113001600a404680871395044e005803300760fac1b189cb0226063c61b411386c601245b740e3809200ec1b885030a2212045474087809200cc5cf818f19cd002e02481b101c6178c024803b006613fc0058a83258a0fac5cf8cb9010e13c422f8aa8810f4b1427f8501156a133c015862b0de21bb42798ac5088211b4819864d0d9204c45148ac31096268a005c0e3080a101c2678187007600cc015862b0dea1bc428084ef001603d453e8363150e2a2c1c98087199a17b42a08780810f00cc01d803f0a0614042a386130f021f1c1c38087194d002e27784ed01c610142678187009200cc01d803f0a0614041fd84b90226151c1f586130f8e1cd41c3800b07162e141bb8caa8227012401d8371005618ac37a86f10dda2e7c65c875d02622ab455885eb214a1b22071c04900760dc4019850309fe2a5c0718a7307d6044c25c84ed09de2a3c094875d173d04a6142802a8227140c53984ff152e05e4024808d0356186420640e389fe140c54b8049007600cc53983df02262e2c276845f151d012601d80330056140c02481bd01c60f7c1f58113199a0b0436e8c5309f60dac642812914720e541898c1682530124071803300760f7c1f585e31999038e01581770c3606f486081a30092140c539819d01c644bc0e581290c3643043858400825307342818a730726100a071c1a30092067489e8a37037a29e4094802b0c561bc40dc81b50dda2a2c110819d118e140c53981a300924504382824501c6100a122c02b02ee186c0de90c10a060e4c539419d918e140c53981bd048a13ec071802b02ee186c0de90c10a0629cc463824509f601240ce8491080616dc32791ca81c7039c0718b06848b00ac36e827082ef06f40d18049025200ac2568a79048a09bc36984cd0396140c0bb8a7284df04a402481a3037a29e4122850314e612b427d839308a109168ab8a37005618ac37881b9036a1bb45908a2f1516088612289ca837b068c024802b0a0211ec23a8113098a131c38181cb237e29f20d1c4ff0a062a5c024840701ea2a0a089c03b00660f7c1f48cc281eb00ec01983df07d600a4666404981ea068c0468503009229ca078c45718e501261fd83fd01ea068c04684ad01e200ec1b8802b022622b42608221118e472c33381c923aa01242b8411387f603d40d1808d095a03c427f84950c9a125c38181cb0992044c55440f181ea068c046802b09fe11d425680f107f6125424b87030396132454140f181ea068c04680f08347178c21c418d8aae1b5c30085c281eb09bc015932d08f600ec01984ff0a02063453e8ab515460fac1e68405156e03d20c6c26f07f60ff4015932d08f6063401d803313fa193437d87030ac600240d183eb2395068e1fe803b005613fc66d81bd0aa611140d183cd155109be0c6802b08f64cb416880eb204a27f43268617248e09ba168c02b007600cc2818a7307560fac0f081bc850b166c30c927a848b0cb436641bd806600ec01f8cdb18b633b40cf8445224a02fa0c6c2c1005503d62228cda81e3140c539408d807600cc1f583e919cd021e00592a0808f02c449a403b808e06342038029193e00cc02381a51702021c07a818d080a023401d8393005613fc1f189fd0cce03c427684f1158a16c456040f18066011c0d28b81010e03d40c68405011a00ec27f80f115522ab4277874c81e300cc02381a51702021c07a818d011a00ec004839309fe03c4089cac3094a268a01dc187007613fc54184ed14f2112464981130972323a046c047010e06341c980090066069407a8b810056325c56390a1063e125c22d8617011a323c9688c9f07da18b20c6c1a5008e140c5c08031131a058457e40f59702140c0c680f5139906360c680f5139506360048405005613fc07a89d913ba178c64f83ed07c616c464b83fd079a12fc4f086d9017a143c25540f5831a31fa043c0330a02021c4ea80eb080e29f40588930810f011c04384ff0a022ad407584ef080e101453e8abd00524b8c55c4087808e06940438c9681e300ac2248c930c3612e41f18c9f0aae491c2db80f50d95011e0d280f1008e021e26781b0808f0694078802b048a11dc1d28087068e0694023415d8a7e19341a64047903606f43768501008e404c0ae8497133a24c443c8a5c810f00ac991801b00320e9423b855b127a238c00b84bd09de021c02386ca848b2f6c1d98b0d046a30da089d281205a485a078c02b07660e941d880f10882)) (q (ReplayFast.packedGroup 6 0x72c1348d0b1d62336412a83a3030a22fc8df89bd02d6472a034c40b004e02340148269075610141d6807d05fa292403486c508cd009e1d6807d011a460406580c3081600245d883a50052021c20283ab1d620bf4104805304d20d2403480270a2a30244e38200811b0eac0704087880a0eb42058009010e079404683cf229d02368698095013244ac3484087874a0eac03e80870586102c014855d042606840cd8007034e00241e782bd0132026c1e4808d012e20242ae83990c0a1be429485a8812f12441ce408d80121744248888c810f0b0c10980d480fb18641d5855e80d7102c3c2830f0e5e19aa02fc0bd117a0f5a02cc0db0595014e8128268806f00dc95340498196014a023c2350452385a021cd471e5638ac3518f26804300841fa403fa3522dfc0d8403b851e312a001c003037d00ce0198b831d0100ce02280411c5d004e0099121035e12dc01982690bca27b431186a925f6112c32a82bf144216cc1ac40338026192c0d78269178212dc00991210066190c32a8657061e0b841128a49030500ce04885da805710cc10d4013896e004c0158a23065500ae2df801382924484009824e801b05e48a084cd09da497a005c553078214e2001c033008e000c019802b00160eac58a400b801a002c22f816100bd00ce015800d0066058413c4033801a002c22f80430a02426405f402b875a000e001802b16022f241da803f196900ae001800d0016117c0b0805f1791002e0068003001600ac1018c8b009e0ecc9908b0108e208c2006c003001a00cc11d8b80806700340d2400f80120f3a006c00d001e002c0158475009a00ec01981a124d900ee005802b0012046c456804d00060254476802f0a2201ac22b80de8067002c01584750c364304019804d0076025c0cd80cc8077002c01584750c364304004804d016e3474434403382360134936800903360684062888502ae02da007c00d0006002c0158b85001e040407c812300761104019925f127a12f4248844e8077101c28892c4801f003c0148b9e801f000c5c292c5001a140c01d80eb0a22108c22b800f07ba29ca01dc003170a14041fd839317160f7453e400d800600345c283ad001a000c5c2803b07562e6201dc00d15ba1a945c78445009200ec0b28b7a807700ac42487c70fde067c15f8b74801b00ec006805902ca000c03e83ab18cd01f6161802a8077003402c8165007600ac1618c7680b300ec001805900fa0eb465a407d876a016601d8003162a0eac580400d80b20114005804900be1104006405f8a02426413b40498a02111402484a880b300ec023c04717c1012627f85010ff21ffc3f787cd13621062023c00307562f2201dc03b008e000c1d68bc8808f00ec00183ad007f08dc614403b805600ec584844515c609dc3e387ef033e0b04579403b8a82140401c803b06f61f343ff84a902ca08f401582c3177100ee0058441088a003622b8cd3000b069c06a4003800600341c280488007000c00683b5000a2c6464f860b0fb61df40b88be6800b00140068385001600ac28184ff0052032406380c10bc600240758a97131a108c8ea866f05f5001600180050016336c1da8b090c161f5c3f0803b197e4b241328c18807718e40054003876a000a007c00b17160c1c5c94003801a001401580030882003c6498afd08ea02e45c0400f888200142a3800f07ce0dd43e3873509ce1a9a007c441000a00ac00786a506f61f1c39a860b161211b4586400f805611ec23a8cd2800716ac0158553001a0014005850309fe00ec6498afd0c36016430587db0fae1d843a387e1008e325c1838c8f0b224b241e58c150006003c0ff82f524321b4c36c83bb0a7237ac5c08161025e01f40c380ed245200fc1a19142808f0034005860b0fae1f840af8005192616ac267869505120f845c08c8f140a00ac30d8553070a002c02690c1115a13040e492190012463c8ea403b800a00ec023805f08ae01de1f38a78808f00ec2a385ab000a0e14005802b0072182c39a87c710a20dec1f3807703fa011c65f8cd31dea026c502841f171e072402687f50e9d011e03b856f03fa182c39a87c70056154c005861b0a723bd402383071bd613e2023c02b0c3607f40058cc31726026c2d1804d218222b402384310986040421940778072182c39a87c706f6002c01580871dea02341838076811b182c39a87c71dea00ac27c8bff058608b463540878c161cd43e380050056300c77a822d171e0b0c63740779726301c161822d01e1017e0058b09161a0c1c5824047823607748a7403f97f22bf41148c248077140c280854707ba0f0c1e287d307161f1c120400d876600ac2ad800500161f8c7fd844108e22e3c05c8b08800b0014015800d0882112401d8047033e00fa006c005001a1fc43ea804700be2e0405c8afd243a0ed464d405f801a1fc43ea83b1076601da023c7f10faa001401587e3243a017c64d400d800a140c27f850124ea067c20d8419001a144c1c887d90ffe00ac28084a7008e021c5c08b7507622e6433f80fe810f00ac23e82c11899011e015803b007f0b043f18c4c8077002c0158a771701001628184ff0a02111401f841b0832001401d403f8a0614043f887f30faa1f341c4838b0a16179a01dc00d0a1a1d941c5403388be115c5c9400b89fe002c01d89d90a062a5c0198407008e) (ReplayFast.packedGroup 6 0x44a0acc0c30342066c004804d061e2ec40a18b0702b210cc8e290c114a50626434815a82b300240d087a302b20f241e74185a51a10320c0c71f146904ce0ab839a808b072c0994037808a00da023c161008d05fe1b182a882fb0d8c13d417b83e206ca0bbc34b0d09011e023907082e3187c2494035806a0aca0b7d12906d246da053c0a71321057e85182f302be21820b2c2cd023a42220afd27723e6335433885d8829b192c21b866c827f1c9418d85ca82730ecc5e8413187622f42097c30513fd01be245806e813f027c53d407980f20792096c5a10b4a076a08ec04d039d046e01481158816006a085c40705fe0eda082c583188103ee1b18d4681e314bc392864b0e0615ac21a40dd88824c841ab40af86c63cf2056c23304723522052c60d02990206209848480db009c1db402f80da00bc0ac91e0805f409c03680810ff600bc162408185c600bc81382c480f303d48a1402fa04e01b408a80a50062074c0e1802f009a0414014803100f230cc018836300f30fbc0ef8cb1046a1492017c1fd022a01b4017914304ae02042a8826b24b601e2040d14303fa0202052d14303fa15540288081805e095c085407983fa013408d802e80df1b04540406392aa2294146403f898a2b5496f4025859a0b2c08e82db0575006e014803100363aa40128063007e15641d8929309fa03141c180150432346201fc029006210ac0148063004a006c754930d0fd202bc01882670182031c07c803f02f600bc03789e92112007414c821703c901be01480af00620e3427e8651018a0eac5b38f87042e0d1201fc029015e099c07c80c70182178c924810100c600fc012801b1d524c343f4803101ba01e4334865310d6104417780ad056a122439590ff0a0e01bc3448cef0886035c763835f137a08e473f407992ca167c32885950589018e00d8aa7004a038201fc02523d600a2012c029007e00941d8801b0642483494980fb1d524c343f480af006203740408267019202bc18485e900c601e2040c029007e02bc012813900360c8494980c5076203ec754803101ba1f8c23890e906124b6410b8078807f00a400d83212526031401283b1241a03ec754930d015e00c406e80810e6200fc3f1813f08e243a415f92d904be05044de8c26807f10742cc83a5005202bc018830f0b9e00fc359860714d604e41658441070224b45558141137a1ba2040c025005200c400d8321252603ec2cc844b018a0ec49068ea9261a1fa405780dd13160c2c031803f00f3050403c403f807e03244874063a5b21eb40be8917125a0b2a00dc5c10b76020401283b1014a0e0c00d8063066203c460740638b8202040128029014a0e0c00d8b7f074a0ec485180dd025a0c3c14d83410e7a018c2bd88d4825b020401280a5076203c2052c657014904a60a8825a814b00a40528126810304b41668081076200242dd812903ad0206097808101e3002407885bb0052063405780310bc6308c09c83b70252235430d84cb0c2e126414340f18b7600a40c680af0062178c06080c72352025409488d50996185c1758286810304bc01481af0102031c8444081805204bc0578139026200a406e829b0b8216ec0048325025e04b485180810062178c33283b707322354611849901e210bc13e83d0826317042dd8009064a2024097c7c5025b002401481af015e0374096812f02be04c4133415f875616ec01485c10a7e057c295880882bf11fc094848e825f04b40048029035e02bc01880dd076e099c06a812f0263035423a80a4825f05bc23f412d805202bc3f1863504cd04a6018818d0da204b206ec029006203740948c65025e1b6c36a86dd025a00242cb88d4825f04a463280dd035e00a401884f7261a3aa427d846f025e15443ad84e10262035c5f24131805203740188129035e13ec2378c6509ee3aa423d930d025e15443ad84e123d60eac0e5818122ae22f43f4888b099e16ac85d8a4509b225943d482c7077e08341528717137a3b1c31e8a6714620adc4e2412f80620edc203812e825303740d78029080e04a436e84fb08ee0b242368031076e04be40c8d18825b0eec21283b682530b3406ec1af005202bc0188321004a0e94632812903aa11dc1c0846b09ee03ec9868ea9241a4a4c19b915709c203740e081cb00e604b418485e8825b03743f485fd0c9104a66328321015e13ec27a83830db61b745c4801b041e16043174123809e033208dc0291a15044e35891d50d0e4c42066c0cd00520622085d1e122862bac4bd824b20fa447207fc797055503d630186190ba600242c1826904b2002c16385d30752186400485870b06295c29c40eb81d6343470e82351c5503ae70e83b501d638f2078d08105d103ae11b8e2a81c7011c682821f1a0d037e349810a801b0bcc07082f30b16037c0718031076207942b7840b0012004c0248d03003a37fc162889d0aa6196c1588d0b04d209c44bd8349005e45d48ff84290f46003404540e385e600c40f2840b00520d9206fc2f3216e218206dcf4b202e3d0a065c629052103160579132817f00c46aa40b9842a176a056c01f12a5017e502805e812f41dc2984095876e156c2e6408d8b16021e30c855e80fb1c842ef40698cae06ea013c40b004e0e94046802904d2488c6519229080a0eac1d6807d00d207048bf830f112a2fc40e0917f039a))) (q (q (ReplayFast.packedGroup 6 0x1be0ec806e82070144365864d02ae054c0e98c2308e607b40a340ff8762102c0738001150d039e203811500a5036e742823d1a9d02f605e847108ee101c1d8803101b6072c61180c102ea195c01881d324b20504018807e81b702f432883b1022a101c1d2855b017a0e0423b8471092e049c06480c104d221dc018902501b613146c38c2b104e45d4108926681b700c432b814100fd02f62ad8ffb024d02d624b81451845029e299812e813b017c6d24093844a2872045c05108e604ea010c2d900421e62042c3151c421184760405b89c6029a01bc0372081016604288fa805b12842528932805302f432b803b076202d434680292622154c873805b076a0b0c15f80bd0882016408d80db02d608044ae809d011600b418b904e805b2574604840d236e48f43c9802d049a1d8c1118e1104a6024c783408b890246cc045811f0269027634680292622232c15f80bd21ba02740e581c31425036e346855321ce0afc08d81c4816b1a3401493110aa6439c02d83b5057e02f42208059023611dc0e284f72366046c05a811b04d248f418b8b0a816b071c5f58793044602d205ec0290d1a039c01d931080530eac014868d04a22022014c0bd0d1a00c402d800900b2046c2a982c3061e0afc32b81030076036c465802906b215ac07f41038d1a154c01d90e681ff05440aa800910f60d9c1d8833f137a0ae206dc2bf017a154c34690e7088200c402d800902360d6418788cb223a00a42b68b7d10be03fc1c080db08da1d041af8223020503fe02c811b12d9027600485530c8a14e408d90dd013a413c13840e78012154c404822b01fe0e3c32180e681ff154c32d921902c633cc24c40e78ada15a42fa8182813b070c8ec8b7c80b70eac346805b0cae472a02dc0090d1a154c02d921902ba25f202dc68d01ce027463a842300760ed402c89cb00b61a342a990e70c49039e04e82c30762120204ec68d0aa6027463a86410d1a154c01d858c80b301640e7402383ce24e45b08d130f3e008c07940598076032434693110aa644742c683ab00120b0c15f840d025603fc2a18ba309da418c20181d301ce01645b840ff80123dfc7ba8029061d02f608d8268805f046c6bd80fb07620eac6b78cb11ae20f9c1ee8cfb1aee35cc04d8a05083e07240488d75005e122c07f80bd0c061b6490a85b1157903fe08d80fb075635c41d88cb119f635ec6b783e71aee0f746b980911aea122c0178445140a026c20f81c90c2e19d416781e505ca03fc6ad402f823603ec1d88d6f196233ec6bd83e71aee0f746b980911aea1114502809b083e0eac6b8855313fa1bec2b58871092e072c0e181d3005e34cc32e82e71ab502462368306802b450c08d8091002a102c3724015823607f42b7801510da26948734079881648a403c40158aa21b9c13882690a3a005491e82811a1608bc8a2851f012204848138bb30596047408b89bb0e7e12242758518824325948e08dff023a220a00ac56f0a3e04848018551045e1aac28e83ff0f060ce40fe80910afa3f3c1388a49228600548ea922902be2914763921516c223e468941218d5610d2069c61107f1033634f871d03d205b419784db019a062c09080d3032d048606684b509622dca03fc07f1521041e0e681c1020e0484165413d82360532095c1cd22f501ae03585da81c7236c4a040db85aa0df406d40d38256421426b40cd819a2302034c6630a6a147c29384d10ce500ee2c585870b06186420580090c0617ec1d58405076a01a4134830f003640941ad918104e2342c005803b093607040e18ca32032041415684af0b4a2f8c24b9151059602740a0862480d30eac3d183b1080a162c30c8c7501a601a4290826a81a7102c1d587a30612162c49c829d1a25006e00d827080d302a41d587a306120ec41da84050b160bcc205893912922024689874f01a601a41af85df00f649fc4d4403b8c0617fc2e9840b001209c4685826904b2041424d8033801e453a005c0090b7e1c9c2c18a2304d200cc2e98259001500ce01985bf0816004c18c8270806716fc51185830e4e00cc004861d0ba6002a019c0130b7e09c4685840b229e0a9c511812300661014034840b044e038c22f8a03052624aa019c009023600ec39386d30776004c35c81cf081600242f0811b05860e3c01983b50b1e09849148537027a0d7c3a08227044624fc746413d844e117c145413b86ca49b2097c4dd025d044e181857f10fe0d4c379868081d307bc0bc889f001e06b2066ccbd227d017e5a78243046e34b2014d3111075006e007804d0199003e06480c30012013402f800f0036460418782bd0052255475882f08037017c06180310012006c1e783b680370e9400d804d018600248ea800f02b5006e061804d081a003c0d0819b006200240d386fb0e061c2c1ae80e9028604ec583801b02e20c741d0803f07b103a60cd81a101860134206800910d602dc00dc009009a1672007c03100be0234007840d01860edc3f1801b181e4084074840312aa0af40e240e9809a066c018801b001223b4074813d023209a42e6832305ed003e061800e80bf044c34786870d1a02340d380c3001201341d585890b0a47540a182bd081a017c1ce859d07b5044e06181a1033600240268189016e044c004804d027623b42c3840c822705640618009009a050c1e788092302) (ReplayFast.packedGroup 6 0x3eea028c0511bdd011608d8fc3000202ba021c0af008601547d283eb008a37ba02ac3b315ed012e0258fa480a301147d2404b87d602ba022c0071e7a0d8c02183e71f7a000404d89bb05be012c0228fc480973c647574045800e3cf41b1804307ce3ef4000809b13760b7c2a380911f76043c22991f5252a361411a8eae8087046c7e140339742038a00fc09b0065005600a8085003e08d476a401f862a36542308d10802b02141da8015046e3b5200ac3151ad5001e08a8007002a09a402182bf0c96007c187865500aa190c049865714d9007e8518042802b010c003864b0caa00c42058110800f073c003811b0012010c0a4803101f2040485180c70182012c02285651762041c43d80150a4637fc15780a0802b031c02180070096011402a90a3001203042b2810715d62ec408d86e7045e052400f803109d612246f88da91bd60054085404b8236010c0048149027d001e02582c7059a046402183510012052400f8031024e0594080887b022a09a437384eb1b3a113c0038155076e218406b404b808601a407893150087102c02181f123ca0c5c8f5811b061209a420382490096269c5648a0b14562a6c103827f1f21012e02191eb023609a41248271018e07c41ad86fb080e342c0048309062e47940a4801f0062102c076805100b616c404e931102c600a41d5901904c60d548ea88090b720ca432c804b00ae011c3a18e8c80b705f43c4817e80a32b345078a2d01760602025cd2d013a355c80c821f1a79010e203811500a2016c52885c714ce1c6c45c8975116a05244e28043148a102c02f8ec713e603640258067061628640a7820b02961984103878b0f1e41cc2c88b770b6216bc3ce87eb106205a40b682d305ae034c2f9406780ce3cc2025c05100b6299c38d803105e6023c0f2857d040a419c3c4804a80bf016c5288a6702922714028803100de292c02f84e30b8e1c6c2f583f7106629844178aed1f0a28c2037c05100b64982033c5b11495016e203805b13560c04028829f11d2010c0a48a4500ce2a7a02dc0510292291414f806f01120c044a68983065e016a044c29f006217c426a85c50b8e1724044840714010226062805e80df101c02881490b62260c180829f008629144638a7300cf171c1f8857d0292007c01885bd076e43fc7cb90d30aea2064094830b117e029c796404380a20524021871b00ce2714532857f080e294452585c707ee16c42718a6106f220c44199073105e3e1451886b515da053a033c14900a20a7c021842d148a4a8c3df883500ce17c42d8840702fd019e522842d25461bbc2e285c70b92019c506914d2266290c124913913bd019e3df88350086101c2f78a72808729145338acd0086171c2038a9e80a3102c5658a63029227744d3830110b21f043dc87670f6e1e940338ec7022a101c54d836309c60be45608aed00a22902033c40b134e0c0420580ed134e05244ee8acb10b21f043db87bb105e1d9c0668ac10f7241cc08a840715362a1c0338a4115da2e248cf8a0a80cf138c42c87b90f4a1f043b38051867a105a00fc01f022a0ec4018809c808b428c187401f8762176c1d2801f008a1b2c01881fd02a6055c12d4045803e127c1d283b100a207c42ed83170d22085c02291fa80a3127c1d8830f01c1010e14f887e803f0144203840b003e48542d88061068e428c5228d13053e010c4d4898d0b8e21fa021c40b003e485402885b100c2428c6898301053e102c90a85b100c2202405e8115076200c43738479014220241d2803108d611e40214061905a26aa00fc0510816007c3d585b1027a014e2848ab0803f007c20589a7027a007c02885b11355007e09e83b1017a1a5c98c82f300a2014c2d88a67053e07a439192a30f7e20d402885b1003e02f41d28407022a0ec40188a9f0b8e17cc2ed89e71d06346c00881611d0e022c70c4053817a0ec41d28031081602245658053152a1b0407f807f08d60182029c40b01122b2c1d880bd0d2e4c641e9871d03d20bcc08a83530f7a1e740298479072d014e05e83b10d2e0bcc20582cb06160a9444c405193060d8c00f80bd074a04541d8803100a231d4033902113ce3a0c68d81611c3211cc23c8e8700de3a22028c01f022a0ec4018898306c6176c2bb808b223d007e0288237047a02f41d8803101c2279c2ed8053014602d424f801f02f60c3a05ac031074a35340fb80c91aa1007e02780f90762176c24f80b5003e02e2064c0bd022a0ec4018880908e60282051c0530062014411e83a5046e35341d885db017a279c0708407204a353c05181e3009e026405a880918ea07dc863846b1aa102d60fe83a5093e475418783170b9d028e07681d080a7014401883b1046e08f407680e71a9e014c0e881e280a70ec405e8051046e014c2ed81fd0062279c08a80c9027e2e443618a8a80a702f41d88c0f00a6014411b8031047a02f41d889e7074a35340088d510bb6431c6a7846b07ca078c07c81011ff640e4269851b0e55014e0288237006208f405e83b113ce0e946a680111aa2176c0708407204a028c00b91330b260fb40f18101008a113a028c407022a0ec40288053000101461d885db03fa0e940188363130615e40288103239631d41bf84730169040e1b180310762260c2bc83a51e9e176c0fe80bd13ce0454810810300ce11cc23c8f5b00fe)) (q (ReplayFast.packedGroup 6 0xd4008803280770ecc6a8401987ca001c011803500323a3c20a80f08033005c742400780460dbc3f18035000e175470c400780464c8c00c836f076200f401a803f00760f940228007002e08f46a840459d0e145c742403f80460dbc1d8803d006a14f40878449074a00fc7418dcf165e3cda01fc449021e00ec0558d1b165e012a01ecba5003d00d61d8803c80470ec401e83b3074a008c741823d1a99008e01a801f009e0ecc99084710fc6008c68d8e190d463a1a011c5ab006a007c02783b30fc64c842208471007e08f4011403f8ac2026c0498097030e0fcc11e8d091aa20104087848b0712263c3ed4039876608f467c4035807216ac01a83b3007733e411e8db080730fb41d98a90803f00ec01c813902360ecc1d2801f01b2004c0278d0b007e01ac029403f8236342c06c8013020e0e9402782cb007e0304030403f800a10ec073830e8077046c02783b3074a007c00e80d90026441439686fb0dfa26fc04480608073046c1d983a5003e007406c8013009e00e4882872d0df61bf44df800900c100e6220813902360ecc083801f003a03640c380390cee40841348b9105960c2c4f385db0c6602cc42389ed0f6a13b401f83350622483a01cc37f02360ecc1d2801f003a0364009804f007211ac030808b137e030201cc37f003a04e406c811b020e0e941d9804f1efe120c16581250c4e02144df8d590e7a102200fc00f001a007c2da86c305d9007e7b486c3003d00ce1d989e6804f046c24e8027009a1f140028027009a013c00c805b00661ca408d86570596020494684268067001409e830f0cae039c04040278236004c074401d800a016a007c00f0062355a007c00f1d1a08f47b3400f803a0ec4007401d804e0074798810707623d2c00e8f311d1a223c3e8877d00523dac3a58dd8804f009c0198f671d1a00e40148f6b1e963c6471b40339d1a00c4019403980623a341d88f67006708f46ab40278062355c798801d84723a32007cf4b001e38dc74680751e32300411c8f6b00523cc2007ce8d001e3d2c746854f1bb2064c367801d04ee1f443be9044803b11742228f6b265a3d72007c10704723cc2003c03d07ca036a002c1cf0062001401d8006801b3a3473f86c31d1d001e036808d000a0364006804f01420c3c4bd800b0186001c05c80d305e6009c24f8073019e344c03e80b4800f0364002800d01a61014050804f05e602a41028071011a0c3c4bd87a30016001a006d181010e05cc0078045061e0ac439b80ff05950016046801d000a003403c4005826200cc7928005088212ca019c0fb003b04c40364005800a482c5e84005800a011427d800501aa023c022811b007201dc98b8861006603dc00e84df130a3cea03bd31701f900e67928f3101d63cb42328076800b023c08d800d1e4a3cc40028f2d07ce472a002c00d011e029c2028f250072046c7988187008a00140758f2301ea0d3c8e540f5a0da0c1c1a68f2b01f23cca047c00b01ea023c053800b01ea1d4a031c0630599041e0078105809a03a203ec0a9008a023403e923b0bbd040e01880a681f703d400540a7814e04c46b740a7814e046c6bd40a7814e35dc68f8333014e115c6bb40a7820604140538d7307ba03ea081c371020504161b880eb1a3e35bc0828f191af904160178bd0820716ac4dc80fa82032cfc033402f805200ba07fc55b119900960e1802481bb013c06e40f98a8a24ba071c5470321032e23485ac8087010c755406b8cce0222005c03101962fec005803b00d5035e6ff90188197032c08d8271001602868c080d88017002c14a82930141032e03580c5061e127c06b406b80160a4c065800b052a4c5c050400b80ce03e406280cb001646048bf931700622cfc50789b70382012c19689eb193a44248d380e300d503e634d806681930b7c0b0804a818b023498c80bc80a3192c32b88090026046c134865714ee00a40228099018a2b6c02d402d80a200b205ec0c9017a3a4a078c3a51d05008e8638d56800f001c01140ed800e24aa004c009047d03a60038cca8037001c00d40838012020a073c0070309038e004810481b3001c09140d7800e33aa01fc007007d018e004806281a700245b840cb800e032a01ec0070079033600482748193001c37f40c7800e1dd2062c007252900b6003802c818300243fa40bd800e123205dc009192102e60048bb0816b001c49c40af80120c9a056c00911e1029e00388048147001c8a740a1800e24da049c00725bd024600488a681170024448408980124752042c0090b6d01be00390d880d3001c0f94067800e242202fc00711ed0176003891880b7001c206405989da03a202bc161130501564bf89af043a2aca028c297155a0a8c5468988805b15cc016805911e5012e025801f1a4208dc6a4404b80960ec46bf8d21005236346c4404b9a4202b46b6400ba4ca046c005803b0012225c5a1400b82360cac0059264808b00c4022803b002601e2022c11b1129010e1d8801f076634841218b90803f046c7e1801f00960ecc6c2805d1d5d007e0218f8b02363f0c0038def008a007c16f805100aa3f1402b80171f760ef47574057800e010c7c58def008a007c16f80551f8a01441d98d8502c24b7c1a3811b1f863ef436089aa80ab001c0218f8b1bde011400f82df00a20ecc6c283a51f5e013c99084710d46) (ReplayFast.packedGroup 6 0x341da800d0002018c0018553007d000e00080730599000600683b500020c340168001001a00a41d88015000601344ca8005008e03b41508078800b00a41658099003200445d940038002073c184800d00520ec408d8027005e023c00588d1001e25844d5806f00ce1b0c0444001801a0ed408d801b001a00a4165811b04d20ec401180030b0a162406290810001000e006811b04d2008c014800305960ec400a81cf1a160124179805d061e00d405c8df105620b7402d808d000e034c00481330009002600683b10236121c4fb85150012021c13640018102020c03a8001014a010a001c00d00520ec408d80030cee0314040808300ea00043b44003801a00a41d880150e7a000c4ca8033001f011c03c4003808a0c3c006802905960b6c39e8df1148a0ec400a811b06aa005c19d82f30afa121c267806900721ef43e0877f010a000c063802709d600840fc40038ece0b7c06488250082003c02f80cb02ce04240cc80ef0005003e16f8a1b008100360188bd1005a038408d800d003e09a40f791910026003c18485db0bba007405985a72016024401580b70022149c5d18024803f00dc005801e806f003c0068309039e00c42ed8f97012a003418485db1f2e00c40e78011001e0b2c5d985cc803f003c006830d039e00c4040808b00f2036402584fb00a600f2007c00d061200c42ed8f97076e00341848031039e036400e800f00b2002c04b400f80f2015c040400d81c2003c006803106161c62007c00d023609c4062801f0ca229da006c00d05e60382006c06b005a003400781cf00620254569801c801b046c007800d19ca1914134830f0016024c2ed400f806e0b2a006c0770076003408d800f0026342c025811d058649b411780bb1011012e0e780510096022a007c03b0106022c006811b001e0b0c03a80010cf61174559400f823600ec3238083001a02040078187009e0afc0fa807c809f01d400084691561003e040803b0106022c006811b001e012c15f807d00f60434071807f00f601948d984f48097046c0078081010601d40d4807a807700ec00980d9039d00ee006811b001e00ec15f81cf069a03fc2ad804b1a1601ec02780cd00fe1b1c02a403b803e073a006c07100ee00b404080310236003c045853d00f2022c0b08061010603440c3803b05d9001e036800680030004006400b84e6002a04cc27301ad025e0b7800681270894003409184e610fa047cfcf000d0236139923c811700047454089800239ca043c257000d021600082468107000474040818002386203fc0011d1101f60008e7a80f7000473f40798002346a03bc0011cf901d60008e8e80df000473840678002399a021c0011d0d01060008042807700ec2bf8950800b001453c403d809a15fc037402f94de0b2a010c001013e2faa000c11b0002019c03a8001807a0bcc0108031003608d4000802f0595000601e801b06c600840188235046e027406f8d6900021524020810d20821dec3af827104d20b2c60e80d9260629da01ec00f0a920084018801b04e20b2c01485f900ee010408690410ef61d7c3e7803d0412117c77a835e807b036401e818701ba04da03bc0310bed01d601082c680972e940fd82ca804300c401083b117a200841d8803102360af415f807b13ce073c00f800b046a08dc06f8fcf1422483c1b68d9e806f01ec187402180ee01d402582bf057a0054018811b06aa00dc3bd87cf04d23f3c13b82270ade2ecc141802100321be40ed407780ea012c01885db20f60eda025c03117a207942b780770236342c138826900f20f1c025407981460b3203ac07500620afc15e800b1daa01e406b8793044d01e676a807880f70b642ed407980621e4c104407580ea01de0188067059a079408d836480eb01d408d8105039d01d61668067806207945e8855300c60062016c11b003500468b68007800e019c2eb8a0f13f6002c08d802d0021019e506810100ce25641d8800b094a00c41af4067802215fc00580be800f0044005811b001e001c2d889fa800f283c4fd813d002626dc00b806703d61c8c005895b06a61f043aa8767023602c40798a0d036e044c0038a0308c211640ca406b80d62f42039c1cf023a01cc08d80e880e7073c018895503c9018e08d8077023a01cc5a980750a5a23ac1348271247a018c0744075823601d41384073823601ca03bc2cd00f2020a03ac0ad00f2046c08e807500ee09a404c80e906ca228a03cc11b04d214141664075815a046c03a82f504d101de2c4811b0cc619a4341809100eb09744b2407381061414134405d84e2255439e405ba36e02bc1314017802e016c062811b027a299c0168a4a80b7005c532805b00ba25d43ab8a5080b7299402e842d12ea01ec251810314ba4a341874007804e001c02d802709d629ea038c027039d01b607280d3140d001e003819280d701d40814023825a008a030c0071305015e003805680b7001c36740538412119403f402d8b62003a002c005005901360028aac809700144654045800a02f201fc005022100ee0028630807300140bb4035800a058a019c0051755008e0029310803300148734017800a298a008c0051415001e003811b001d001e01183b1007a001c01a8db1007a00e2003c035003208f41f28023000e00ec1d980171a9d001e00383b3074a3532003c0070762))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30387 : (runProg 6 (evenMask 217) (s30387,get4 s30387 0) p30387).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5894 := (m.poolC false [20] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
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
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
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
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 51] [30] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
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
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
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
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h20 h44 h48 h76 h82 h86 h88 h90 h94 h100 h102 h104 h108 h112
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30387 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3730,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5484 u48 48) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2009 104),Z6264,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u104 Z2899 104),Z7000,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u100 Z180 100),Z4142,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1167,(R Z5806 u102 102),Z1167,Z1167⟩,⟨(R Z2184 u108 108),(R Z6496 u94 94),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3093,(R (R Z7205 u82 82) u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z4764 u48 48) u112 112),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u20 Z1411 20),Z5995,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6728,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3252 127),(R Z7349 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5024 u76 76) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u100 Z1753 100),Z6131,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2668 u36 36),(R Z6831 u94 94),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3517,Z7620,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3774,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z972 20),(R Z5623 u102 102),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z2109,(R (R Z6358 u88 88) u94 94),Z2109,Z2109⟩,⟨(R u113 Z2953 113),(R Z7043 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4460,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u20 Z1201 20),Z5838,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u44 Z2246 44),Z6564,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u63 Z3128 63),(R Z7228 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4872 u48 48) u102 102) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1495 u94 94),Z6030,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2528 113),(R (R Z6753 u82 82) u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3271 63),(R Z7498 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z708,(R Z5046 u76 76),Z708,Z708⟩,⟨Z1809,Z6164,Z1809,Z1809⟩,⟨(R u113 Z2739 113),Z6873,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3578,(R Z7691 u94 94),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3845,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z988 20),(R (R Z5702 u48 48) u112 112),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z2136,(R Z6396 u88 88),Z2136,Z2136⟩,⟨Z2997,Z7129,Z2997,Z2997⟩⟩,⟨⟨(R u86 Z276 86),Z4550,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u90 Z1324 90),(R (R Z5863 u48 48) u112 112),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2338,Z6608,Z2338,Z2338⟩,⟨Z3194,(R Z7256 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u90 Z502 90),(R Z4910 u76 76),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6067,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2544 49),Z6783,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3327,(R (R Z7521 u88 88) u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z742 79),Z5136,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1885,(R Z6194 u82 82),Z1885,Z1885⟩,⟨(R u86 Z2797 86),(R Z6915 u82 82),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3618,(R Z7729 u94 94),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3882,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1064,(R (R Z5743 u48 48) u112 112),Z1064,Z1064⟩,⟨(R u44 Z2152 44),Z6455,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u63 Z3037 63),Z7171,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4710 u48 48) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1376,(R Z5962 u82 82),Z1376,Z1376⟩,⟨Z2367,Z6672,Z2367,Z2367⟩,⟨(R Z3225 u94 94),(R Z7293 u88 88),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u44 Z580 44),(R (R (R Z4987 u48 48) u76 76) u112 112),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6100,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2597 49),Z6809,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3420,(R Z7561 u88 88),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5189 u48 48) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1932,(R Z6223 u82 82),Z1932,Z1932⟩,⟨Z2859,Z6976,Z2859,Z2859⟩,⟨Z3665,Z7764,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3739,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z934,(R (R Z5495 u48 48) u112 112),Z934,Z934⟩,⟨(R u104 Z2066 104),Z6280,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u49 Z2914 49),Z7012,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z4174 u48 48) u112 112),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1177 u88 88),(R (R (R Z5812 u48 48) u102 102) u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2189,(R Z6524 u94 94),Z2189,Z2189⟩,⟨Z3108,(R (R Z7211 u82 82) u88 88),Z3108,Z3108⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4809 u48 48) u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1421 90),Z6007,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6734 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3256 127),Z7359,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z677,(R Z5029 u76 76),Z677,Z677⟩,⟨(R Z1786 u36 36),Z6138,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u100 Z2687 100),(R Z6838 u94 94),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3536,Z7631,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3813,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z976 20),(R (R Z5643 u48 48) u112 112),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2115,(R Z6367 u88 88),Z2115,Z2115⟩,⟨Z2961,Z7066,Z2961,Z2961⟩⟩,⟨⟨Z247,(R (R Z4498 u48 48) u112 112),Z247,Z247⟩,⟨(R Z1256 u26 26),(R (R Z5843 u48 48) u112 112),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R (R u44 (R Z2264 u36 36) 44) u48 48),Z6572,(R (R u44 (R Z2264 u36 36) 44) u48 48),(R (R u44 (R Z2264 u36 36) 44) u48 48)⟩,⟨(R u127 Z3153 127),(R Z7237 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z459,Z4883,Z459,Z459⟩,⟨Z1503,(R Z6035 u82 82),Z1503,Z1503⟩,⟨(R u113 Z2532 113),(R Z6760 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3294 127),(R Z7504 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z718 u94 94),(R (R (R Z5052 u48 48) u76 76) u112 112),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u100 Z1848 100),(R Z6172 u82 82),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2750,(R Z6884 u82 82),Z2750,Z2750⟩,⟨Z3593,(R Z7696 u94 94),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,Z5707,Z1023,Z1023⟩,⟨(R u44 Z2140 44),Z6402,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3003,Z7135,Z3003,Z3003⟩⟩,⟨⟨(R u86 Z287 86),(R (R (R Z4608 u48 48) u102 102) u112 112),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R (R Z5869 u48 48) u112 112),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2344,Z6619,Z2344,Z2344⟩,⟨Z3198,(R Z7266 u82 82),Z3198,Z3198⟩⟩,⟨⟨Z512,(R Z4915 u76 76),Z512,Z512⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6072,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2548 49),(R (R Z6795 u88 88) u94 94),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3372,(R Z7528 u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z746 79),Z5146,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1896,(R Z6199 u82 82),Z1896,Z1896⟩,⟨(R u63 Z2815 63),(R Z6947 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3633,Z7738,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4002,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),Z5750,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94)⟩,⟨Z2156,Z6460,Z2156,Z2156⟩,⟨(R u127 Z3051 127),(R Z7178 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4718 u48 48) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1388,Z5968,Z1388,Z1388⟩,⟨(R Z2371 u48 48),Z6696,(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨(R Z3229 u94 94),(R Z7307 u88 88),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4997 u76 76),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6108,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2621 113),Z6815,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3458,(R Z7565 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z764 15),Z5447,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1942,(R Z6228 u82 82),Z1942,Z1942⟩,⟨Z2874,(R Z6983 u94 94),Z2874,Z2874⟩,⟨Z3684,Z7768,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3746,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z962,Z5591,Z962,Z962⟩,⟨Z2084,(R Z6295 u88 88),Z2084,Z2084⟩,⟨(R u49 Z2927 49),Z7032,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z211 1),Z4188,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u20 Z1187 20),Z5821,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2230,Z6540,Z2230,Z2230⟩,⟨(R Z3118 u108 108),(R Z7217 u82 82),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4845 u48 48) u112 112),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1447,Z6017,Z1447,Z1447⟩,⟨(R u49 Z2514 49),Z6738,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3260 127),Z7373,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z690,(R Z5036 u76 76),Z690,Z690⟩,⟨Z1791,Z6148,Z1791,Z1791⟩,⟨(R u49 Z2706 49),Z6845,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3553,Z7648,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z35,Z3826,Z35,Z35⟩,⟨(R u20 Z980 20),(R (R Z5659 u48 48) u112 112),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2122,(R Z6378 u88 88),Z2122,Z2122⟩,⟨(R Z2987 u26 26),(R Z7087 u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z262,Z4522,Z262,Z262⟩,⟨(R u90 Z1264 90),(R (R Z5849 u48 48) u112 112),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2300,Z6588,Z2300,Z2300⟩,⟨(R u127 Z3164 127),(R (R Z7246 u82 82) u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z481,(R (R Z4890 u48 48) u112 112),Z481,Z481⟩,⟨(R (R Z1521 u22 22) u26 26),Z6043,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u113 Z2536 113),(R Z6765 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R Z3316 u112 112),(R Z7510 u88 88),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R Z722 u94 94),Z5090,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R (R Z6180 u82 82) u88 88),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨Z2767,(R (R Z6903 u82 82) u88 88),Z2767,Z2767⟩,⟨Z3601,(R Z7706 u94 94),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1046 u22 22),(R (R Z5728 u48 48) u112 112),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2144,Z6416,Z2144,Z2144⟩,⟨(R u90 Z3007 90),Z7149,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u15 Z308 15),Z4640,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1355,Z5879,Z1355,Z1355⟩,⟨Z2353,Z6628,Z2353,Z2353⟩,⟨Z3208,(R Z7271 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z550 79),(R Z4919 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1630,Z6087,Z1630,Z1630⟩,⟨(R u113 Z2568 113),(R Z6800 u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3392,(R Z7540 u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z750 79),Z5175,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1918 u102 102),(R Z6204 u82 82),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2840 127),(R Z6951 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3641,Z7745,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4072 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R Z5791 u102 102),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94)⟩,⟨Z2170,Z6472,Z2170,Z2170⟩,⟨(R u127 Z3062 127),(R Z7186 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z365,(R Z4740 u76 76),Z365,Z365⟩,⟨Z1393,(R Z5976 u88 88),Z1393,Z1393⟩,⟨Z2393,Z6707,Z2393,Z2393⟩,⟨(R u63 Z3239 63),(R Z7312 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z643,(R Z5006 u76 76),Z643,Z643⟩,⟨Z1712,(R Z6116 u88 88),Z1712,Z1712⟩,⟨(R u113 Z2632 113),Z6820,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3467,Z7599,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z792 79),Z5457,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1948 u40 40),Z6236,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2883 u40 40),(R Z6990 u94 94),(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3699,Z7813,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3765,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z966 u84 84),(R (R Z5604 u48 48) u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2104,Z6327,Z2104,Z2104⟩,⟨(R u113 Z2943 113),(R (R Z7039 u82 82) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4428,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1191,Z5830,Z1191,Z1191⟩,⟨(R Z2238 u108 108),Z6556,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3122 u108 108),(R Z7223 u82 82),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4855 u48 48) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1490,Z6023,Z1490,Z1490⟩,⟨(R u49 Z2524 49),(R Z6748 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3265 63),Z7392,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z695,(R Z5041 u76 76),Z695,Z695⟩,⟨(R u100 Z1799 100),Z6159,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2731 113),Z6860,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3561,Z7675,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3831,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z984 20),(R (R Z5683 u48 48) u112 112),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2131,(R Z6388 u88 88),Z2131,Z2131⟩,⟨(R Z2991 u26 26),(R Z7094 u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4539 u48 48) u112 112),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u90 Z1271 90),(R (R Z5857 u48 48) u112 112),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2326,Z6595,Z2326,Z2326⟩,⟨Z3177,(R Z7251 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4899 u48 48) u112 112),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1553,Z6055,Z1553,Z1553⟩,⟨(R u113 Z2540 113),Z6775,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3323,(R (R Z7514 u88 88) u94 94),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z734 15),Z5120,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1873,(R Z6187 u82 82),Z1873,Z1873⟩,⟨(R u86 Z2783 86),(R Z6909 u82 82),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3614,(R Z7719 u94 94),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3875,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 Z1053 86),Z5736,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u44 Z2148 44),Z6440,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u90 Z3011 90),Z7162,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4678 u48 48) u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1369,Z5955,Z1369,Z1369⟩,⟨Z2357,Z6664,Z2357,Z2357⟩,⟨Z3215,(R Z7288 u82 82),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4962 u48 48) u76 76) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1655 u94 94),Z6092,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2573 113),(R Z6805 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3412,(R Z7545 u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5183 u48 48) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1923,(R Z6218 u82 82),Z1923,Z1923⟩,⟨(R u127 Z2849 127),(R Z6957 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3647,Z7756,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),(R (R (R Z4108 u48 48) u76 76) u112 112),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨Z1142,(R (R (R Z5798 u48 48) u102 102) u112 112),Z1142,Z1142⟩,⟨Z2180,Z6484,Z2180,Z2180⟩,⟨(R u44 Z3083 44),(R Z7192 u82 82),(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4748 u76 76),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1401,Z5983,Z1401,Z1401⟩,⟨(R Z2399 u102 102),(R Z6717 u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3248 127),Z7322,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z5010 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1735 u36 36),Z6122,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2636 113),Z6826,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3493,Z7606,Z3493,Z3493⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5463,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2002 u40 40),Z6255,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 Z2888 104),Z6995,(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3725,Z7850,Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z5490 u48 48) u112 112),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2029,Z6271,Z2029,Z2029⟩,⟨(R u104 Z2902 104),Z7001,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z4146,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1168,(R (R (R Z5807 u48 48) u102 102) u112 112),Z1168,Z1168⟩,⟨(R Z2185 u108 108),(R Z6500 u94 94),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3099,(R (R Z7206 u82 82) u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u104 Z397 104),Z4767,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u20 Z1412 20),Z5996,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6729,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3253 127),(R Z7350 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R (R Z5025 u48 48) u76 76) u102 102) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1763 u102 102),Z6132,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u100 Z2679 100),(R Z6835 u94 94),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3521,Z7622,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3793,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z973 20),(R (R Z5628 u48 48) u112 112),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2110,(R Z6362 u88 88),Z2110,Z2110⟩,⟨(R u113 Z2955 113),(R Z7050 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z238 65),Z4464,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1202,(R (R Z5839 u48 48) u112 112),Z1202,Z1202⟩,⟨(R u44 Z2252 44),Z6566,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3140 63),(R Z7230 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4873 u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1496 u94 94),Z6031,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2529 113),(R Z6754 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3273 63),(R (R Z7501 u88 88) u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z710,(R (R (R Z5047 u48 48) u76 76) u112 112),Z710,Z710⟩,⟨Z1817,Z6168,Z1817,Z1817⟩,⟨(R u113 Z2743 113),Z6878,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3579,(R Z7693 u94 94),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3847,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z989 20),(R (R Z5703 u48 48) u112 112),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u44 Z2137 44),(R Z6398 u88 88),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u90 Z2998 90),Z7131,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4593 u102 102),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u90 Z1330 90),(R (R Z5864 u48 48) u112 112),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2339,Z6615,Z2339,Z2339⟩,⟨Z3195,(R Z7257 u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u90 Z504 90),(R (R Z4912 u76 76) u102 102),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6068,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2545 49),Z6790,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3352,(R Z7523 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z743 79),Z5141,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1892,(R Z6195 u82 82),Z1892,Z1892⟩,⟨(R Z2800 u102 102),(R Z6916 u82 82),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3619,(R Z7730 u94 94),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3885,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1075,(R (R Z5747 u48 48) u112 112),Z1075,Z1075⟩,⟨Z2153,Z6456,Z2153,Z2153⟩,⟨(R u127 Z3045 127),(R (R Z7174 u82 82) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4712 u48 48) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1381,(R Z5963 u82 82),Z1381,Z1381⟩,⟨Z2368,Z6691,Z2368,Z2368⟩,⟨(R Z3226 u94 94),Z7297,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4989 u76 76),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6102 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2598 49),Z6810,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3446,(R Z7562 u88 88),Z3446,Z3446⟩⟩,⟨⟨(R u15 Z760 15),Z5191,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1933,(R Z6224 u82 82),Z1933,Z1933⟩,⟨Z2863,Z6978,Z2863,Z2863⟩,⟨Z3668,Z7765,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3741,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z935,(R (R Z5503 u48 48) u112 112),Z935,Z935⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6282,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u49 Z2917 49),Z7014,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4176 u48 48) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1179 u88 88),(R (R (R Z5813 u48 48) u102 102) u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2191 44),Z6535,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3110,(R (R Z7212 u82 82) u88 88),Z3110,Z3110⟩⟩,⟨⟨(R u1 Z411 1),Z4810,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 Z1424 90),Z6008,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u49 Z2509 49),Z6735,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3257 127),Z7360,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z683,(R Z5030 u76 76),Z683,Z683⟩,⟨(R Z1787 u36 36),Z6139,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u100 Z2690 100),Z6840,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3539,(R Z7640 u94 94),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3814,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z977 20),(R (R Z5647 u48 48) u112 112),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2116,(R Z6368 u88 88),Z2116,Z2116⟩,⟨Z2965,(R Z7083 u88 88),Z2965,Z2965⟩⟩,⟨⟨Z249,(R (R Z4500 u48 48) u112 112),Z249,Z249⟩,⟨(R Z1259 u26 26),Z5845,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6579,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u127 Z3154 127),(R (R Z7238 u82 82) u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z470,(R (R Z4885 u48 48) u112 112),Z470,Z470⟩,⟨Z1504,(R Z6036 u82 82),Z1504,Z1504⟩,⟨(R u113 Z2533 113),(R Z6761 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3295 127),(R Z7506 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z719,(R (R (R Z5053 u48 48) u76 76) u112 112),Z719,Z719⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z6174 u82 82),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z2753,(R Z6887 u88 88),Z2753,Z2753⟩,⟨Z3595,(R Z7697 u94 94),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3859,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1037,(R (R (R Z5721 u48 48) u102 102) u112 112),Z1037,Z1037⟩,⟨Z2141,Z6404,Z2141,Z2141⟩,⟨(R u90 Z3004 90),Z7136,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u86 Z290 86),Z4628,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R Z5870 u48 48) u112 112),(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨Z2345,Z6620,Z2345,Z2345⟩,⟨Z3199,(R Z7268 u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z518 15),(R Z4916 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1606,Z6079,Z1606,Z1606⟩,⟨(R u49 Z2549 49),(R Z6796 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3375,(R Z7529 u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5161 u48 48) u102 102) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1897,(R Z6200 u82 82),Z1897,Z1897⟩,⟨(R u63 Z2826 63),(R (R Z6948 u88 88) u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3635,Z7739,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4006,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z5751,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2167,Z6463,Z2167,Z2167⟩,⟨(R u127 Z3056 127),(R Z7180 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z349,(R (R Z4720 u48 48) u112 112),Z349,Z349⟩,⟨Z1389,Z5972,Z1389,Z1389⟩,⟨Z2380,Z6700,Z2380,Z2380⟩,⟨(R u63 Z3234 63),(R Z7308 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4998 u48 48) u76 76) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6110,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2622 113),Z6817,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3460,(R Z7566 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5450 u48 48) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1943,(R Z6230 u82 82),Z1943,Z1943⟩,⟨(R Z2880 u40 40),(R Z6984 u94 94),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3686,Z7774,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3749,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z963,(R (R Z5594 u48 48) u112 112),Z963,Z963⟩,⟨Z2089,Z6302,Z2089,Z2089⟩,⟨(R u49 Z2930 49),Z7033,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4354 u48 48) u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u20 Z1188 20),(R (R Z5824 u48 48) u112 112),(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨Z2231,Z6547,Z2231,Z2231⟩,⟨Z3119,(R Z7218 u82 82),Z3119,Z3119⟩⟩,⟨⟨(R u1 Z426 1),Z4848,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1452,Z6018,Z1452,Z1452⟩,⟨(R u49 Z2515 49),Z6742,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3261 127),Z7374,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z691,(R Z5037 u76 76),Z691,Z691⟩,⟨(R u100 Z1796 100),Z6155,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2707 49),Z6846,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3557,Z7649,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3827,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z981 20),Z5660,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z2125,(R Z6380 u88 88),Z2125,Z2125⟩,⟨(R Z2988 u26 26),(R Z7091 u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z265,Z4534,Z265,Z265⟩,⟨(R u90 Z1265 90),Z5852,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2317,Z6589,Z2317,Z2317⟩,⟨(R u127 Z3165 127),(R (R Z7247 u82 82) u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z482 u26 26),Z4892,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z6048 u88 88),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2537 113),Z6767,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3317,(R Z7511 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R Z723 u94 94),Z5091,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z6182 u82 82),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R Z2775 u22 22),(R Z6904 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3602,(R Z7708 u94 94),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3868,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R Z1048 u22 22),Z5732,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2145,Z6419,Z2145,Z2145⟩,⟨Z3008,Z7150,Z3008,Z3008⟩⟩,⟨⟨(R u15 Z309 15),Z4644,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1362,Z5894,Z1362,Z1362⟩,⟨Z2354,Z6659,Z2354,Z2354⟩,⟨Z3209,(R Z7280 u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z551 79),(R Z4920 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1631,Z6088,Z1631,Z1631⟩,⟨(R u113 Z2569 113),(R Z6802 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3395,(R Z7542 u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z751 79),Z5177,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1919 u102 102),(R Z6210 u82 82),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2841 127),(R Z6953 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3642,Z7746,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z139,(R Z4074 u76 76),Z139,Z139⟩,⟨Z1129,(R (R (R Z5792 u48 48) u102 102) u112 112),Z1129,Z1129⟩,⟨Z2171,Z6479,Z2171,Z2171⟩,⟨(R u127 Z3063 127),(R Z7187 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z377 u40 40),(R Z4744 u76 76),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1394,Z5979,Z1394,Z1394⟩,⟨(R (R Z2395 u102 102) u112 112),Z6708,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u63 Z3241 63),(R Z7316 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z5007 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1729,Z6118,Z1729,Z1729⟩,⟨(R u113 Z2633 113),Z6821,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3488,Z7601,Z3488,Z3488⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R Z5460 u48 48) u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1977,(R Z6238 u88 88),Z1977,Z1977⟩,⟨(R Z2884 u40 40),(R Z6991 u94 94),(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3703,Z7814,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3767,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z967 u84 84),Z5606,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2105,(R Z6352 u88 88),Z2105,Z2105⟩,⟨(R u113 Z2946 113),(R Z7040 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4440,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1192,(R (R Z5832 u48 48) u112 112),Z1192,Z1192⟩,⟨(R Z2240 u108 108),Z6559,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3123 u108 108),(R Z7224 u82 82),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u65 Z441 65),Z4856,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1491,Z6024,Z1491,Z1491⟩,⟨(R u113 Z2525 113),(R (R Z6750 u82 82) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3266 63),Z7393,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z702,(R Z5042 u76 76),Z702,Z702⟩,⟨(R u100 Z1800 100),Z6160,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2732 113),Z6861,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3572,Z7686,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3832,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z985 20),(R (R Z5689 u48 48) u112 112),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z2133,(R Z6390 u88 88),Z2133,Z2133⟩,⟨Z2992,Z7104,Z2992,Z2992⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4540 u48 48) u112 112),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1287,(R (R Z5858 u48 48) u112 112),Z1287,Z1287⟩,⟨Z2327,Z6596,Z2327,Z2327⟩,⟨Z3182,(R Z7253 u82 82),Z3182,Z3182⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z4900 u48 48) u112 112),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6062,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2541,Z6776,Z2541,Z2541⟩,⟨Z3324,(R (R Z7518 u88 88) u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z735 15),Z5131,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1874,(R Z6188 u82 82),Z1874,Z1874⟩,⟨(R u86 Z2788 86),(R Z6911 u82 82),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3615,(R Z7720 u94 94),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3879,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u86 Z1057 86),Z5737,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u44 Z2149 44),Z6443,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3012,Z7167,Z3012,Z3012⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4680 u48 48) u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1370,Z5956,Z1370,Z1370⟩,⟨Z2358,Z6667,Z2358,Z2358⟩,⟨Z3217,(R Z7290 u82 82),Z3217,Z3217⟩⟩,⟨⟨(R Z562 u76 76),(R Z4964 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1656 u88 88) u94 94),Z6094,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u113 Z2575 113),Z6806,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3413,(R Z7554 u88 88),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z755 79),Z5185,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1929,(R Z6219 u82 82),Z1929,Z1929⟩,⟨(R u127 Z2850 127),(R Z6958 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3651,Z7757,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4116 u76 76),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1153,(R Z5800 u102 102),Z1153,Z1153⟩,⟨Z2181,Z6490,Z2181,Z2181⟩,⟨(R u44 Z3085 44),(R (R Z7202 u82 82) u88 88),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4749 u76 76),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u20 Z1402 20),Z5984,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R (R Z2400 u102 102) u112 112),Z6719,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u127 Z3249 127),Z7324,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z5011 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1736 u36 36),Z6123,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2645,Z6827,Z2645,Z2645⟩,⟨Z3495,Z7609,Z3495,Z3495⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5477 u48 48) u102 102) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2004 104),Z6256,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u104 Z2891 104),Z6997,(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3737,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z917,Z5491,Z917,Z917⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6272,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R Z2907 u88 88),Z7007,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z194,Z4160,Z194,Z194⟩,⟨Z1174,(R Z5809 u102 102),Z1174,Z1174⟩,⟨(R Z2186 u108 108),(R Z6503 u94 94),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3101,(R (R Z7207 u82 82) u88 88),Z3101,Z3101⟩⟩,⟨⟨(R Z400 u88 88),Z4802,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1413,Z5999,Z1413,Z1413⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6731 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3254 127),(R Z7352 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z669,(R (R Z5027 u76 76) u102 102),Z669,Z669⟩,⟨Z1765,Z6135,Z1765,Z1765⟩,⟨(R u100 Z2681 100),(R Z6836 u94 94),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3522,Z7627,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3794,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z974 20),Z5635,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2112,(R Z6363 u88 88),Z2112,Z2112⟩,⟨(R u113 Z2956 113),(R Z7052 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4468,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1235,Z5840,Z1235,Z1235⟩,⟨(R u44 Z2258 44),Z6568,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3151 127),(R Z7235 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4874 u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1497 u94 94),Z6032,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2530 113),(R Z6755 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3291 127),(R Z7502 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z712,(R Z5050 u76 76),Z712,Z712⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z6170 u82 82),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u113 Z2744 113),Z6881,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3589,(R Z7694 u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3848,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z990 20),(R (R Z5704 u48 48) u112 112),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u44 Z2138 44),(R Z6399 u88 88),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u90 Z3001 90),Z7133,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z284,(R Z4602 u102 102),Z284,Z284⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R Z5865 u48 48) u112 112),(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨Z2342,Z6616,Z2342,Z2342⟩,⟨Z3196,(R Z7262 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u90 Z505 90),(R Z4913 u76 76),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6070,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2546 49),(R Z6793 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3357,(R Z7525 u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5144 u48 48) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1893,(R Z6196 u82 82),Z1893,Z1893⟩,⟨Z2806,Z6922,Z2806,Z2806⟩,⟨Z3620,(R Z7731 u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3886,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1112 86),(R (R Z5748 u48 48) u112 112),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2154,Z6458,Z2154,Z2154⟩,⟨(R u127 Z3049 127),(R Z7176 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4714 u48 48) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1382,(R Z5964 u82 82),Z1382,Z1382⟩,⟨(R Z2369 u48 48),Z6692,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R Z3227 u94 94),Z7299,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4991 u76 76),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6103 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2606 49),Z6812,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3451,(R Z7563 u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z761 15),Z5192,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1934,(R Z6226 u82 82),Z1934,Z1934⟩,⟨Z2866,Z6979,Z2866,Z2866⟩,⟨Z3675,Z7766,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3742,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z960,(R (R Z5504 u48 48) u112 112),Z960,Z960⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),Z6288,(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R u49 Z2920 49),Z7025,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z201 1),Z4180,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1180 u88 88),Z5817,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2193 44),Z6536,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3112,(R (R Z7213 u82 82) u88 88),Z3112,Z3112⟩⟩,⟨⟨(R u1 Z414 1),Z4831,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1433 90),Z6015,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u49 Z2511 49),Z6736,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3258 127),Z7368,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z688,(R (R (R Z5032 u48 48) u76 76) u112 112),Z688,Z688⟩,⟨(R Z1788 u36 36),Z6140,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2695 u84 84),Z6842,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3540,(R Z7642 u94 94),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3817,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z978 20),(R (R Z5649 u48 48) u112 112),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2119,(R Z6371 u88 88),Z2119,Z2119⟩,⟨Z2977,(R (R Z7084 u88 88) u94 94),Z2977,Z2977⟩⟩,⟨⟨Z251,Z4510,Z251,Z251⟩,⟨(R Z1260 u26 26),(R (R Z5847 u48 48) u112 112),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R (R u44 (R Z2267 u36 36) 44) u48 48),Z6580,(R (R u44 (R Z2267 u36 36) 44) u48 48),(R (R u44 (R Z2267 u36 36) 44) u48 48)⟩,⟨(R u127 Z3162 127),(R (R Z7244 u82 82) u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z472,Z4886,Z472,Z472⟩,⟨Z1510,Z6040,Z1510,Z1510⟩,⟨(R u113 Z2534 113),(R Z6762 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3297 127),(R Z7508 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z720 u94 94),(R Z5055 u76 76),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R Z6178 u82 82) u88 88),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2755,Z6895,Z2755,Z2755⟩,⟨Z3596,(R Z7701 u94 94),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1044 u22 22),(R Z5722 u102 102),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2142,Z6411,Z2142,Z2142⟩,⟨Z3005,Z7146,Z3005,Z3005⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4634 u48 48) u112 112),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R Z5871 u48 48) u112 112),(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨Z2347,Z6623,Z2347,Z2347⟩,⟨Z3200,(R Z7269 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4917 u48 48) u76 76) u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1617,Z6080,Z1617,Z1617⟩,⟨(R u49 Z2550 49),(R Z6797 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3378,(R Z7530 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5168 u48 48) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1911,(R Z6202 u82 82),Z1911,Z1911⟩,⟨(R u127 Z2834 127),(R Z6949 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3637,Z7742,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4036 u48 48) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u94 94),Z5752,(R (R (R u86 Z1126 86) u88 88) u94 94),(R (R (R u86 Z1126 86) u88 88) u94 94)⟩,⟨Z2168,Z6470,Z2168,Z2168⟩,⟨(R u127 Z3057 127),(R Z7184 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z353,Z4724,Z353,Z353⟩,⟨Z1390,(R Z5974 u88 88),Z1390,Z1390⟩,⟨Z2381,Z6703,Z2381,Z2381⟩,⟨(R u63 Z3235 63),(R (R Z7309 u88 88) u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z5001 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6114 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2623 113),(R Z6818 u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3463,(R Z7584 u94 94),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z786 79),Z5453,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1944,(R Z6231 u82 82),Z1944,Z1944⟩,⟨Z2881,(R Z6986 u94 94),Z2881,Z2881⟩,⟨Z3688,Z7806,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z964 u84 84),(R Z5599 u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2095,Z6311,Z2095,Z2095⟩,⟨(R u49 Z2932 49),Z7034,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4356 u48 48) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u20 Z1189 20),Z5826,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R Z2236 u108 108),Z6548,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3120 u108 108),(R Z7219 u82 82),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4850 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1470,Z6019,Z1470,Z1470⟩,⟨(R u49 Z2518 49),Z6745,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3263 127),Z7375,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z693,(R (R (R Z5038 u48 48) u76 76) u112 112),Z693,Z693⟩,⟨(R u100 Z1797 100),Z6156,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2719 49),Z6847,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3559,Z7651,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3829,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z982 20),Z5661,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2128,(R Z6386 u88 88),Z2128,Z2128⟩,⟨(R Z2989 u26 26),(R Z7092 u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4537 u48 48) u112 112),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u90 Z1267 90),(R (R Z5853 u48 48) u112 112),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2318,Z6591,Z2318,Z2318⟩,⟨(R u127 Z3166 127),(R Z7248 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4894 u48 48) u112 112),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R Z1525 u22 22) u26 26),Z6050,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2538 113),(R Z6768 u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3318,(R (R Z7512 u88 88) u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z730 15),Z5095,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z6184 u82 82),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R Z2776 u22 22),(R Z6905 u82 82),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3604,(R Z7710 u94 94),Z3604,Z3604⟩⟩⟩,⟨⟨⟨Z88,Z3873,Z88,Z88⟩,⟨(R u86 Z1051 86),(R (R Z5734 u48 48) u112 112),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2146,Z6428,Z2146,Z2146⟩,⟨(R u90 Z3009 90),Z7159,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4660 u48 48) u112 112),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1364,Z5922,Z1364,Z1364⟩,⟨Z2355,Z6660,Z2355,Z2355⟩,⟨Z3211,(R Z7282 u82 82),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z555 79),(R Z4955 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1653 u88 88) u94 94),Z6090,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u113 Z2570 113),(R Z6803 u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3397,(R Z7543 u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5179 u48 48) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1920 u102 102),(R Z6211 u82 82),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2846 127),(R Z6955 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3644,Z7747,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z141,(R Z4080 u76 76),Z141,Z141⟩,⟨Z1130,(R Z5796 u102 102),Z1130,Z1130⟩,⟨Z2172,Z6482,Z2172,Z2172⟩,⟨Z3068,(R (R Z7188 u82 82) u88 88),Z3068,Z3068⟩⟩,⟨⟨(R Z378 u40 40),(R Z4745 u76 76),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u20 Z1399 20),Z5980,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R (R Z2396 u102 102) u112 112),Z6713,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u63 Z3244 63),(R Z7317 u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5008 u48 48) u76 76) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1733 u36 36),Z6119,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2634 113),Z6823,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3489,Z7602,Z3489,Z3489⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5461,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1989,Z6244,Z1989,Z1989⟩,⟨(R Z2885 u40 40),Z6992,(R Z2885 u40 40),(R Z2885 u40 40)⟩,⟨Z3704,Z7839,Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3771,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z969,Z5607,Z969,Z969⟩,⟨Z2107,(R Z6354 u88 88),Z2107,Z2107⟩,⟨(R u113 Z2947 113),(R Z7041 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4450,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u20 Z1199 20),(R (R Z5833 u48 48) u112 112),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2241,Z6560,Z2241,Z2241⟩,⟨Z3124,(R Z7226 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z446 65),Z4857,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1493,Z6027,Z1493,Z1493⟩,⟨(R u113 Z2526 113),(R Z6751 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3268 63),Z7458,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z704,(R (R (R Z5043 u48 48) u76 76) u112 112),Z704,Z704⟩,⟨(R u100 Z1801 100),Z6162,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u113 Z2733 113),Z6862,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3575,(R Z7688 u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3842,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z986 20),Z5692,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2134,(R Z6391 u88 88),Z2134,Z2134⟩,⟨Z2994,Z7115,Z2994,Z2994⟩⟩,⟨⟨(R Z273 u22 22),Z4542,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u90 Z1317 90),(R (R Z5859 u48 48) u112 112),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2328,Z6600,Z2328,Z2328⟩,⟨Z3186,(R Z7254 u82 82),Z3186,Z3186⟩⟩,⟨⟨Z492,Z4901,Z492,Z492⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6063,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2542 49),Z6777,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3325,(R (R Z7519 u88 88) u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z5134 u48 48) u112 112),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1875,(R (R Z6190 u82 82) u94 94),Z1875,Z1875⟩,⟨(R u86 Z2792 86),(R Z6913 u82 82),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3616,(R Z7727 u94 94),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3880,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u86 Z1058 86),(R (R Z5739 u48 48) u112 112),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u44 Z2150 44),Z6448,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u63 Z3024 63),Z7168,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4684,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1371,Z5959,Z1371,Z1371⟩,⟨Z2365,Z6668,Z2365,Z2365⟩,⟨Z3220,(R Z7291 u82 82),Z3220,Z3220⟩⟩,⟨⟨(R u44 Z569 44),(R Z4980 u76 76),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R Z1657 u88 88),Z6095,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2593 u82 82),(R Z6807 u94 94),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3417,(R Z7555 u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5187 u48 48) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1930,(R Z6220 u82 82),Z1930,Z1930⟩,⟨(R u127 Z2852 127),Z6972,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3661,Z7758,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4138,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1154,(R (R (R Z5803 u48 48) u102 102) u112 112),Z1154,Z1154⟩,⟨Z2182,Z6492,Z2182,Z2182⟩,⟨(R u44 Z3087 44),(R (R Z7203 u82 82) u88 88),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z390,Z4756,Z390,Z390⟩,⟨(R u20 Z1403 20),Z5991,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2401,Z6721,Z2401,Z2401⟩,⟨(R u127 Z3250 127),Z7330,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5022 u76 76) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1737,Z6124,Z1737,Z1737⟩,⟨Z2647,Z6828,Z2647,Z2647⟩,⟨Z3496,Z7611,Z3496,Z3496⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5478 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2006 104),Z6260,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2896,Z6998,Z2896,Z2896⟩,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3738,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z922 20),Z5494,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u104 (R u100 Z2063 100) 104),Z6279,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨Z2912,Z7010,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4173 u48 48) u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1176 u88 88),(R (R (R Z5811 u48 48) u102 102) u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2188 u108 108),(R Z6512 u94 94),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3106,(R (R Z7209 u82 82) u88 88),Z3106,Z3106⟩⟩,⟨⟨Z406,Z4806,Z406,Z406⟩,⟨(R u20 Z1414 20),Z6000,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6732,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3255 127),Z7354,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z671,(R (R Z5028 u76 76) u102 102),Z671,Z671⟩,⟨Z1783,Z6136,Z1783,Z1783⟩,⟨(R u100 Z2685 100),(R Z6837 u94 94),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3524,Z7629,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3810,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z975 20),Z5636,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z2113,(R Z6364 u88 88),Z2113,Z2113⟩,⟨(R u113 Z2958 113),(R Z7054 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z244,Z4470,Z244,Z244⟩,⟨Z1248,Z5842,Z1248,Z1248⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u48 48),Z6571,(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R u44 (R Z2263 u36 36) 44) u48 48)⟩,⟨(R u127 Z3152 127),(R Z7236 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z455,(R (R Z4879 u48 48) u112 112),Z455,Z455⟩,⟨Z1499,(R Z6034 u82 82),Z1499,Z1499⟩,⟨(R u113 Z2531 113),(R Z6758 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3292 127),(R Z7503 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z715,(R (R (R Z5051 u48 48) u76 76) u112 112),Z715,Z715⟩,⟨(R u100 Z1847 100),(R Z6171 u82 82),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2745 113),Z6882,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3591,(R Z7695 u94 94),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3849,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z996 20),Z5706,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u44 Z2139 44),(R Z6400 u88 88),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3002,Z7134,Z3002,Z3002⟩⟩,⟨⟨(R u86 Z285 86),(R (R (R Z4606 u48 48) u102 102) u112 112),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),Z5868,(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨Z2343,Z6618,Z2343,Z2343⟩,⟨Z3197,(R Z7264 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R Z507 u76 76),(R Z4914 u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6071,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2547 49),(R Z6794 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3359,(R Z7527 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z745 79),Z5145,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1894,(R Z6198 u82 82),Z1894,Z1894⟩,⟨(R u63 Z2814 63),Z6929,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3632,Z7733,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3992,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R Z5749 u48 48) u112 112),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94)⟩,⟨Z2155,Z6459,Z2155,Z2155⟩,⟨(R u127 Z3050 127),(R (R Z7177 u82 82) u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4716 u48 48) u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1383,Z5966,Z1383,Z1383⟩,⟨(R Z2370 u48 48),Z6695,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R Z3228 u94 94),Z7305,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4996 u76 76),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6104 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2610 49),Z6814,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3456,(R Z7564 u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z763 15),Z5443,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1941,(R Z6227 u82 82),Z1941,Z1941⟩,⟨Z2872,(R Z6982 u94 94),Z2872,Z2872⟩,⟨Z3682,Z7767,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3745,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z961,(R (R Z5505 u48 48) u112 112),Z961,Z961⟩,⟨Z2083,Z6292,Z2083,Z2083⟩,⟨(R u49 Z2921 49),Z7031,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z206 1),Z4186,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1181,(R (R Z5819 u48 48) u112 112),Z1181,Z1181⟩,⟨Z2229,Z6539,Z2229,Z2229⟩,⟨Z3115,(R (R Z7214 u82 82) u88 88),Z3115,Z3115⟩⟩,⟨⟨(R u1 Z415 1),Z4838,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1445 u76 76) u84 84),Z6016,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u49 Z2512 49),(R Z6737 u94 94),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3259 127),Z7371,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z689,(R Z5035 u76 76),Z689,Z689⟩,⟨(R Z1789 u36 36),Z6147,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2700,Z6844,Z2700,Z2700⟩,⟨Z3542,Z7644,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3823,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z979 20),Z5656,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2121,(R Z6372 u88 88),Z2121,Z2121⟩,⟨Z2986,(R Z7085 u88 88),Z2986,Z2986⟩⟩,⟨⟨Z260,(R Z4518 u102 102),Z260,Z260⟩,⟨(R u90 Z1262 90),(R (R Z5848 u48 48) u112 112),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2295,Z6587,Z2295,Z2295⟩,⟨(R u127 Z3163 127),(R (R Z7245 u82 82) u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z480 u26 26),Z4887,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1516,Z6042,Z1516,Z1516⟩,⟨(R u113 Z2535 113),(R Z6763 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3299 127),(R Z7509 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z721 u94 94),(R Z5056 u76 76),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u100 Z1854 100),(R (R Z6179 u82 82) u88 88),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2764,(R Z6901 u82 82),Z2764,Z2764⟩,⟨Z3598,(R Z7702 u94 94),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3864,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1045 u22 22),(R Z5723 u102 102),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2143,Z6412,Z2143,Z2143⟩,⟨(R u90 Z3006 90),Z7148,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z300,(R (R Z4636 u48 48) u112 112),Z300,Z300⟩,⟨Z1341,Z5874,Z1341,Z1341⟩,⟨Z2348,Z6624,Z2348,Z2348⟩,⟨Z3201,(R Z7270 u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z531 15),(R Z4918 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1629,Z6086,Z1629,Z1629⟩,⟨(R u49 Z2551 49),(R Z6798 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3380,(R Z7536 u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5174 u48 48) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1912,(R Z6203 u82 82),Z1912,Z1912⟩,⟨(R u127 Z2837 127),(R Z6950 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3639,Z7744,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4052 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R Z5789 u102 102),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2169,Z6471,Z2169,Z2169⟩,⟨(R u127 Z3061 127),(R Z7185 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z354,(R Z4733 u76 76),Z354,Z354⟩,⟨Z1392,(R Z5975 u88 88),Z1392,Z1392⟩,⟨Z2384,Z6704,Z2384,Z2384⟩,⟨(R u63 Z3238 63),(R Z7310 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5003 u76 76) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6115 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2624 113),Z6819,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3465,Z7594,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z787 79),(R Z5455 u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1945 u40 40),(R Z6232 u82 82),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2882 u40 40),(R Z6989 u94 94),(R Z2882 u40 40),(R Z2882 u40 40)⟩,⟨Z3697,Z7812,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z965 u84 84),Z5601,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2096,Z6319,Z2096,Z2096⟩,⟨(R u113 Z2940 113),(R Z7037 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4426,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1190,(R (R Z5828 u48 48) u112 112),Z1190,Z1190⟩,⟨(R Z2237 u108 108),Z6555,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3121 u108 108),(R Z7221 u82 82),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u65 Z437 65),Z4852,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1471,Z6020,Z1471,Z1471⟩,⟨(R u49 Z2522 49),Z6747,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3264,Z7376,Z3264,Z3264⟩⟩,⟨⟨Z694,(R Z5040 u76 76),Z694,Z694⟩,⟨(R u100 Z1798 100),Z6158,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2727 113),Z6853,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3560,Z7663,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z983 20),(R (R (R Z5676 u48 48) u102 102) u112 112),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z2130,(R Z6387 u88 88),Z2130,Z2130⟩,⟨(R Z2990 u26 26),(R Z7093 u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z269,(R (R Z4538 u48 48) u112 112),Z269,Z269⟩,⟨(R u90 Z1268 90),Z5855,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2319,Z6592,Z2319,Z2319⟩,⟨Z3175,(R Z7249 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4898 u48 48) u112 112),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R (R Z1526 u22 22) u26 26),Z6052,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2539 113),Z6769,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3320,(R (R Z7513 u88 88) u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5098 u48 48) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z6186 u82 82),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R Z2778 u22 22),(R Z6907 u82 82),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3613,(R Z7711 u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3874,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 Z1052 86),Z5735,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u44 Z2147 44),Z6436,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u90 Z3010 90),Z7160,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u15 Z318 15),Z4668,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1366,Z5942,Z1366,Z1366⟩,⟨Z2356,Z6663,Z2356,Z2356⟩,⟨Z3214,(R Z7287 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z556 79),(R Z4960 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1654 u88 88) u94 94),Z6091,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u113 Z2572 113),(R Z6804 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3399,(R Z7544 u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z753 79),Z5181,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1922 u102 102),(R Z6212 u82 82),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2847 127),(R Z6956 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3645,Z7755,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z146,(R (R (R Z4106 u48 48) u76 76) u112 112),Z146,Z146⟩,⟨Z1141,(R Z5797 u102 102),Z1141,Z1141⟩,⟨Z2179,Z6483,Z2179,Z2179⟩,⟨Z3071,(R (R Z7191 u82 82) u94 94),Z3071,Z3071⟩⟩,⟨⟨Z380,(R (R (R Z4747 u48 48) u76 76) u112 112),Z380,Z380⟩,⟨Z1400,Z5982,Z1400,Z1400⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6714 u82 82),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3247 63),(R Z7319 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z5009 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1734 u36 36),Z6120,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2635 113),Z6825,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3491,Z7604,Z3491,Z3491⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5462,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2001 u40 40),Z6248,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2886,Z6993,Z2886,Z2886⟩,⟨Z3706,Z7849,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3773,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z971 20),(R (R (R Z5621 u48 48) u102 102) u112 112),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2108,(R Z6356 u88 88),Z2108,Z2108⟩,⟨(R u113 Z2952 113),(R (R Z7042 u82 82) u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4456 u48 48) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u20 Z1200 20),(R (R Z5834 u48 48) u112 112),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u44 Z2245 44),Z6563,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u63 Z3127 63),(R (R Z7227 u82 82) u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4858,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1494 u94 94),Z6028,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2527 113),(R Z6752 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3269 63),(R Z7491 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z706,(R Z5045 u76 76),Z706,Z706⟩,⟨Z1808,Z6163,Z1808,Z1808⟩,⟨(R u113 Z2738 113),Z6871,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3577,(R Z7689 u94 94),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3843,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z987 20),(R (R Z5694 u48 48) u112 112),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z2135,(R Z6395 u88 88),Z2135,Z2135⟩,⟨(R u90 Z2995 90),(R Z7125 u94 94),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z275,Z4548,Z275,Z275⟩,⟨(R u90 Z1318 90),Z5862,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2329,Z6607,Z2329,Z2329⟩,⟨Z3192,(R Z7255 u82 82),Z3192,Z3192⟩⟩,⟨⟨(R u90 Z495 90),(R Z4909 u76 76),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6064,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2543 49),(R Z6779 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3326,(R (R Z7520 u88 88) u94 94),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z741 15),Z5135,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1879,(R (R Z6192 u82 82) u94 94),Z1879,Z1879⟩,⟨(R u86 Z2794 86),(R Z6914 u82 82),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3617,(R Z7728 u94 94),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3881,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1063,Z5741,Z1063,Z1063⟩,⟨(R u44 Z2151 44),Z6454,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u63 Z3025 63),Z7169,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4696 u48 48) u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1375,Z5960,Z1375,Z1375⟩,⟨Z2366,Z6670,Z2366,Z2366⟩,⟨Z3224,(R Z7292 u82 82),Z3224,Z3224⟩⟩,⟨⟨(R u44 Z578 44),(R (R Z4982 u76 76) u102 102),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1659,Z6096,Z1659,Z1659⟩,⟨Z2594,Z6808,Z2594,Z2594⟩,⟨Z3418,(R Z7556 u88 88),Z3418,Z3418⟩⟩,⟨⟨Z758,(R (R Z5188 u48 48) u112 112),Z758,Z758⟩,⟨Z1931,(R Z6222 u82 82),Z1931,Z1931⟩,⟨Z2855,Z6974,Z2855,Z2855⟩,⟨Z3663,Z7763,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4140,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1155,(R Z5805 u102 102),Z1155,Z1155⟩,⟨(R Z2183 u108 108),(R Z6495 u94 94),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u44 Z3091 44),(R (R (R Z7204 u82 82) u88 88) u94 94),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u104 Z392 104),Z4757,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1404,Z5992,Z1404,Z1404⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6723,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3251 127),Z7340,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5023 u76 76) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u100 Z1752 100),(R Z6128 u94 94),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u20 Z2665 20),(R Z6829 u94 94),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3510,Z7619,Z3510,Z3510⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5479 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2007 104),Z6263,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u104 Z2897 104),Z6999,(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3729⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30387 ok30387)
