import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s38177 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326245) (lf 1044943972181205062) (lf 57349)) (node (lf 778273) (lf 1008911880586788928) (lf 8117513238520078680100) (lf 778273)) (node (lf 127556637982856) (lf 819750793317302316) (lf 127556637982856) (lf 127556637982856)) (node (lf 16846250155) (lf 105012487913480) (lf 16846250155) (lf 16846250155))) (node (node (lf 1122313) (lf 3178833) (lf 6567707497755597504520) (lf 1122313)) (node (lf 15503646887) (lf 8264825971336519286800) (lf 129749620490288) (lf 15503646887)) (node (lf 64327135158293) (lf 8855301942174068244526) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577896691) (lf 882786897200971796) (lf 16577896691) (lf 16577896691))) (node (node (lf 9346855575561) (lf 3539321) (lf 801717702841729036) (lf 9346855575561)) (node (lf 1466419) (lf 9664364560) (lf 8117513259410799607882) (lf 1466419)) (node (lf 12839492374438441811996) (lf 927847081992372288) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8389615675) (lf 105014500982822) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429659287) (lf 10469531676) (lf 891794094777892884) (lf 14429659287)) (node (lf 9224227823600260169882) (lf 8855301930079440338968) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15906709733) (lf 9150666037728258162766) (lf 15906709733) (lf 15906709733)) (node (lf 8658067569) (lf 891817741525762098) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1204359) (lf 3178801) (lf 1062960569982378058) (lf 1204359)) (node (lf 1826971) (lf 15033720928) (lf 93462246850602) (lf 1826971)) (node (lf 1053962173196812426) (lf 1008906378532012076) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 138554573168874) (lf 1004384090159480844) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 1253513) (lf 3424599) (lf 74770549178376) (lf 1253513)) (node (lf 102816082649227) (lf 9297861653864642740240) (lf 9002920932959310135346) (lf 102816082649227)) (node (lf 14430134423) (lf 8855446057362144362542) (lf 14430134423) (lf 14430134423)) (node (lf 8389566549) (lf 1044916484390510612) (lf 8389566549) (lf 8389566549))) (node (node (lf 79724123619464) (lf 3539327) (lf 1098955282677432332) (lf 79724123619464)) (node (lf 3422855189) (lf 1080943082922999824) (lf 3422855189) (lf 3422855189)) (node (lf 1843423) (lf 8855419045659984740416) (lf 1843423) (lf 1843423)) (node (lf 70926889558109) (lf 105014769418282) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10268893333) (lf 1597484) (lf 9002920916466635718676) (lf 10268893333)) (node (lf 1581247) (lf 1080947480969510936) (lf 1581247) (lf 1581247)) (node (lf 7449927751) (lf 9150566962934502342742) (lf 7449927751) (lf 7449927751)) (node (lf 17248952545) (lf 1098976173398679602) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4630618117) (lf 3473723) (lf 1044950569250971730) (lf 4630618117)) (node (lf 6509830161) (lf 1080977171206242382) (lf 9002920928561263624234) (lf 6509830161)) (node (lf 8781650092016033906830) (lf 14362001452) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911055) (lf 1004410478438940684) (lf 16040911055) (lf 16040911055))) (node (node (lf 7453250302387237781643) (lf 3490145) (lf 1098953083654373384) (lf 7453250302387237781643)) (node (lf 59926403915789) (lf 95667175669776) (lf 120952453726264) (lf 59926403915789)) (node (lf 51133398278171) (lf 123157516910646) (lf 51133398278171) (lf 51133398278171)) (node (lf 16712130791) (lf 860285396368900132) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161207443) (lf 927848735286345744) (lf 738671706507608084) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 85772107743256) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 876647) (lf 14630469716) (lf 876647) (lf 876647)) (node (lf 17249050845) (lf 1099000916034355242) (lf 17249050845) (lf 17249050845))) (node (node (lf 14698127515) (lf 138551552344108) (lf 8560054952304818077732) (lf 14698127515)) (node (lf 1663171) (lf 85767544471580) (lf 1663171) (lf 1663171)) (node (lf 1621361844068098150) (lf 122609103093823) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3293449) (lf 134148203995192) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1006706695) (lf 3342661) (lf 1099005865245966440) (lf 1006706695)) (node (lf 1351843) (lf 1135026965952036954) (lf 127550328602672) (lf 1351843)) (node (lf 102158438020456222141603906) (lf 1117010363385823276) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 111225898279995991998988336) (lf 1099000914021089292) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 3154255887) (lf 3342701) (lf 6272631652368769122316) (lf 3154255887)) (node (lf 1071961176664260750) (lf 9297978747454954586128) (lf 1098986069003206724) (lf 1071961176664260750)) (node (lf 9224371956933029609626) (lf 864793388674187322) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 13872528070710259515448) (lf 945846088077295652) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 86321931657363) (lf 10939990040) (lf 81367618945044) (lf 86321931657363)) (node (lf 4362543129) (lf 7084333434206809341976) (lf 4362543129) (lf 4362543129)) (node (lf 1925315) (lf 138553498501216) (lf 1925315) (lf 1925315)) (node (lf 2105583) (lf 115461539381296) (lf 2105583) (lf 2105583))) (node (node (lf 86322065875085) (lf 107214598209590) (lf 9002812838871671652388) (lf 86322065875085)) (node (lf 12027736546106338197510) (lf 8855301932278463594524) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2040041) (lf 860280996443275272) (lf 2040041) (lf 2040041)) (node (lf 3244315) (lf 1062957277017636932) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 548869) (lf 3162411) (lf 1062972120894373958) (lf 548869)) (node (lf 188431) (lf 1116998271643877440) (lf 9003074047650059616292) (lf 188431)) (node (lf 58829174300683) (lf 95663149137964) (lf 58829174300683) (lf 58829174300683)) (node (lf 68727060930605) (lf 990866691188293640) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1188959098322862084) (lf 3293521) (lf 9002677715489687502856) (lf 1188959098322862084)) (node (lf 15637733513) (lf 702640709660016656) (lf 1098993765584617520) (lf 15637733513)) (node (lf 64327135043605) (lf 11677630510) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880275) (lf 1004411578487455764) (lf 16577880275) (lf 16577880275))) (node (node (lf 26939175837705) (lf 3375485) (lf 990868890009862156) (lf 26939175837705)) (node (lf 102816619585683) (lf 131951059927056) (lf 1098993765584617552) (lf 102816619585683)) (node (lf 139103322218653) (lf 9298086860234290741312) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980599027) (lf 1004413778718703654) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429642887) (lf 963877533110681628) (lf 990873288056438804) (lf 14429642887)) (node (lf 16980123805) (lf 117657945423896) (lf 16980123805) (lf 16980123805)) (node (lf 16443613413) (lf 1008923970718318676) (lf 16443613413) (lf 16443613413)) (node (lf 8658034785) (lf 1004413779524010034) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1335435) (lf 3391797) (lf 115461539381328) (lf 1335435)) (node (lf 1564815) (lf 16107724912) (lf 990885382684278826) (lf 1564815)) (node (lf 61028331806795) (lf 1116994970222805036) (lf 61028331806795) (lf 61028331806795)) (node (lf 7584211051) (lf 1004393985764278284) (lf 7584211051) (lf 7584211051))) (node (node (lf 5033287691) (lf 3391835) (lf 1098953083654111240) (lf 5033287691)) (node (lf 1053937981793255562) (lf 864770297587662864) (lf 9003056040948131495986) (lf 1053937981793255562)) (node (lf 9076798001593970114710) (lf 9298276001523035996206) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1135043461982863588) (lf 1062930883168428052) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1204243) (lf 107212047745040) (lf 9002920912068589207564) (lf 1204243)) (node (lf 7852204069) (lf 8265123208911926280208) (lf 7852204069) (lf 7852204069)) (node (lf 1843297) (lf 9298167925027583557696) (lf 1843297) (lf 1843297)) (node (lf 14020102025499227619436) (lf 1004410480452206634) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10268876937) (lf 13086916652) (lf 1062930883168305172) (lf 10268876937)) (node (lf 1581121) (lf 8265105198911463276568) (lf 1581121) (lf 1581121)) (node (lf 15638257863) (lf 9298239996915272777818) (lf 15638257863) (lf 15638257863)) (node (lf 3187075) (lf 108864469516344) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9463472261) (lf 3375425) (lf 1098993765584617535) (lf 9463472261)) (node (lf 12953329821) (lf 119859854393428) (lf 882803388063301680) (lf 12953329821)) (node (lf 62128917192721) (lf 16643981356) (lf 62128917192721) (lf 62128917192721)) (node (lf 1974385) (lf 909804096918732812) (lf 1974385) (lf 1974385))) (node (node (lf 9887580933094851559428) (lf 3195235) (lf 8707908112678497615880) (lf 9887580933094851559428)) (node (lf 1433647) (lf 8855220860888101011472) (lf 990907372917112888) (lf 1433647)) (node (lf 50033349713947) (lf 8265069186607118663734) (lf 50033349713947) (lf 50033349713947)) (node (lf 16577880247) (lf 882810541331480612) (lf 16577880247) (lf 16577880247))) (node (node (lf 7748434236364146507923) (lf 1008895936393117712) (lf 7748371182666264117268) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 819738698689380376) (lf 135801968320663) (lf 135801968320663)) (node (lf 942187) (lf 16912449620) (lf 942187) (lf 942187)) (node (lf 16980484317) (lf 107764957872176) (lf 16980484317) (lf 16980484317))) (node (node (lf 14698373275) (lf 13087653934) (lf 90163711967268) (lf 14698373275)) (node (lf 1459212463387459588) (lf 1116978477548273692) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16712016103) (lf 127556167467103) (lf 16712016103) (lf 16712016103)) (node (lf 3326221) (lf 1004411581708681284) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4764852231) (lf 3260743) (lf 1099008059235991647) (lf 4764852231)) (node (lf 1351717) (lf 1135030264486920288) (lf 909834881834975280) (lf 1351717)) (node (lf 133605361377491) (lf 1135030259721961516) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153054011731837160) (lf 860278798225293332) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5301985295) (lf 3441009) (lf 738667310071709708) (lf 5301985295)) (node (lf 26941189365777) (lf 8264979093723850162192) (lf 8707908145663846449220) (lf 26941189365777)) (node (lf 68725987057755) (lf 136351925076026) (lf 68725987057755) (lf 68725987057755)) (node (lf 136905775554793) (lf 1004423674189283364) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 85772108734610) (lf 963877532842246168) (lf 81369229557780) (lf 85772108734610)) (node (lf 1531963) (lf 9297942723055982067736) (lf 1531963) (lf 1531963)) (node (lf 8929278100447367282850) (lf 963883575726997582) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2056431) (lf 122610311200816) (lf 2056431) (lf 2056431))) (node (node (lf 88521223348365) (lf 1080971125167358006) (lf 990882084149461028) (lf 88521223348365)) (node (lf 127008023109831) (lf 119857237147676) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449960523) (lf 860285394489851912) (lf 7449960523) (lf 7449960523)) (node (lf 3473693) (lf 1098986069003329604) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 286739) (lf 3440941) (lf 122609103142986) (lf 286739)) (node (lf 1319067) (lf 688163) (lf 891803990382477350) (lf 1319067)) (node (lf 12175328513094792527882) (lf 1116988373152940076) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13429788193594314407980) (lf 1044957718224109576) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 10268778631) (lf 3227987) (lf 738665109437841416) (lf 10268778631)) (node (lf 127554490237064) (lf 7084252365015470014480) (lf 1062977062656868400) (lf 127554490237064)) (node (lf 1761367) (lf 136351119769646) (lf 1761367) (lf 1761367)) (node (lf 16309182643) (lf 105013293219860) (lf 16309182643) (lf 16309182643))) (node (node (lf 82208726765350394861289480) (lf 3506557) (lf 801717703244398604) (lf 82208726765350394861289480)) (node (lf 837769598262853778) (lf 7896134284241535614992) (lf 9003074078436385194076) (lf 837769598262853778)) (node (lf 1135030266232520860) (lf 1080969471202066496) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16846315739) (lf 1044957720237375526) (lf 16846315739) (lf 16846315739))) (node (node (lf 31337759285257) (lf 95668450738220) (lf 882786896194338836) (lf 31337759285257)) (node (lf 138551351525532) (lf 136349643374616) (lf 138551351525532) (lf 138551351525532)) (node (lf 16443547813) (lf 1135026961187029076) (lf 16443547813) (lf 16443547813)) (node (lf 8657838145) (lf 990896933328093234) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 7158066364012550996100) (lf 3359031) (lf 127558314950736) (lf 7158066364012550996100)) (node (lf 2214830105) (lf 16912449571) (lf 801734197529428010) (lf 2214830105)) (node (lf 100949364644899552838074382) (lf 963875879145439276) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449960527) (lf 122604942131212) (lf 7449960527) (lf 7449960527))) (node (node (lf 10403029131) (lf 3178845) (lf 1062924286098341896) (lf 10403029131)) (node (lf 26941055131661) (lf 963849490866208784) (lf 945863679390810168) (lf 26941055131661)) (node (lf 2040023) (lf 7600923349557583544374) (lf 2040023) (lf 2040023)) (node (lf 138554908754148) (lf 1099000914557960212) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5570207763) (lf 878304191582781456) (lf 9002956940865608237068) (lf 5570207763)) (node (lf 1387172460663029796) (lf 9150593946049359642640) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 12986944728738600452128) (lf 13825114190) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 139105067245805) (lf 105014769614890) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 3959660571) (lf 123151745122339) (lf 9002956945263654748180) (lf 3959660571)) (node (lf 96718788228421268019740704) (lf 8855446045267516456984) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16577781927) (lf 9298276037806919712880) (lf 16577781927) (lf 16577781927)) (node (lf 3285391) (lf 14965932088) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000375941) (lf 3506497) (lf 1044956066809110620) (lf 10000375941)) (node (lf 15100813465) (lf 131954482479188) (lf 1062947375842476080) (lf 15100813465)) (node (lf 12396716473473078771728) (lf 1080977167783411756) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 62129722695761) (lf 990868890211549196) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 86321394720901) (lf 3178857) (lf 666609713886167052) (lf 86321394720901)) (node (lf 91277957943850287122137102) (lf 7084369458605781860368) (lf 1062977062656868408) (lf 91277957943850287122137102)) (node (lf 121510733439179) (lf 1116992771199762486) (lf 121510733439179) (lf 121510733439179)) (node (lf 9150697582724241866934) (lf 891802892548751396) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5704425491) (lf 1080943082922860560) (lf 9002749779680795328532) (lf 5704425491)) (node (lf 1107989974220062870) (lf 83568521216024) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1925349) (lf 136353804124246) (lf 1925349) (lf 1925349)) (node (lf 1056863) (lf 108858027065392) (lf 1056863) (lf 1056863))) (node (node (lf 18143888187405) (lf 981891932828155950) (lf 90165322580004) (lf 18143888187405)) (node (lf 15369543813) (lf 8855220867485170778140) (lf 15369543813) (lf 15369543813)) (node (lf 16175145189) (lf 1004379691844468744) (lf 16175145189) (lf 16175145189)) (node (lf 3277077) (lf 122608700489796) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10134560903) (lf 3195211) (lf 630578717843881992) (lf 10134560903)) (node (lf 1368103) (lf 684626311150501904) (lf 1062957271447273520) (lf 1368103)) (node (lf 1089988771729391762) (lf 8855256906177794457646) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 140753663525096) (lf 105013292957716) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 13892722831) (lf 3539313) (lf 9002749775282748817420) (lf 13892722831)) (node (lf 62125695688721) (lf 864770298930003984) (lf 1062958370958999622) (lf 62125695688721)) (node (lf 68725718605853) (lf 113262583201856) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249018101) (lf 1062954526426628132) (lf 17249018101) (lf 17249018101))) (node (node (lf 1677910023) (lf 1080953530968047640) (lf 1062930883168043028) (lf 1677910023)) (node (lf 67623924883483) (lf 8264961083723387158552) (lf 67623924883483) (lf 67623924883483)) (node (lf 7047258181) (lf 1117005965339295822) (lf 7047258181) (lf 7047258181)) (node (lf 2023647) (lf 129749620613168) (lf 2023647) (lf 2023647))) (node (node (lf 10537312397) (lf 927848738104918074) (lf 7748515306650433257508) (lf 10537312397)) (node (lf 13356277897) (lf 138548935098396) (lf 13356277897) (lf 13356277897)) (node (lf 7181262891) (lf 882810539452432392) (lf 7181262891) (lf 7181262891)) (node (lf 3408159) (lf 108864469598278) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204357) (lf 3440943) (lf 1004423676739420234) (lf 1204357)) (node (lf 1826977) (lf 14362894422) (lf 9002812839971183280166) (lf 1826977)) (node (lf 120410416439435) (lf 927841584031383596) (lf 120410416439435) (lf 120410416439435)) (node (lf 139104396091621) (lf 1098953083654496264) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1122437) (lf 3424597) (lf 765686706665242632) (lf 1122437)) (node (lf 1400875) (lf 8043483056850111528976) (lf 1062947375842525234) (lf 1400875)) (node (lf 12618104422856248672278) (lf 1116988373153251374) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727597867093) (lf 1004418175557320724) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 79724190736521) (lf 3408255) (lf 76971183112204) (lf 79724190736521)) (node (lf 8929061901273685835922) (lf 9150512881256066826256) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 794719) (lf 8265105220901695832128) (lf 794719) (lf 794719)) (node (lf 16846119099) (lf 1099000915765919782) (lf 16846119099) (lf 16846119099))) (node (node (lf 10330428896601853558792) (lf 107214866432044) (lf 9002893894868871446548) (lf 10330428896601853558792)) (node (lf 532543) (lf 8043708241229526974488) (lf 532543) (lf 532543)) (node (lf 7449944167) (lf 1117024657037197396) (lf 7449944167) (lf 7449944167)) (node (lf 17249050817) (lf 1062954527366152242) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2483101701) (lf 3522871) (lf 134148203872319) (lf 2483101701)) (node (lf 2214797329) (lf 963883583041880142) (lf 990885382684344362) (lf 2214797329)) (node (lf 1071978770998051014) (lf 1116998268757737516) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194319) (lf 105012756152332) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624270987) (lf 3375457) (lf 9002902895471056437256) (lf 13624270987)) (node (lf 59926403964941) (lf 1134986279256424464) (lf 1098986069003108408) (lf 59926403964941)) (node (lf 2039961) (lf 9150449851752004452406) (lf 2039961) (lf 2039961)) (node (lf 8121147479) (lf 1004396186398179364) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403094675) (lf 878307490117713936) (lf 9003074034455920082956) (lf 10403094675)) (node (lf 31339772796967) (lf 9298275985030361579536) (lf 31339772796967) (lf 31339772796967)) (node (lf 17248821469) (lf 131955220676686) (lf 17248821469) (lf 17248821469)) (node (lf 141304224719085) (lf 1062954526829281322) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85232590957988797898440714) (lf 131948911886371) (lf 9003074038853966594068) (lf 85232590957988797898440714)) (node (lf 614467) (lf 819740897712635932) (lf 614467) (lf 614467)) (node (lf 66528037642341) (lf 14965792824) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178761) (lf 127558314950712) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221666949) (lf 3195205) (lf 1099000919389798492) (lf 13221666949)) (node (lf 303139) (lf 1135024766928781398) (lf 111055640920112) (lf 303139)) (node (lf 63227757764691) (lf 131948912214060) (lf 63227757764691) (lf 63227757764691)) (node (lf 70926084153393) (lf 1062926485121916940) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 85771571798154) (lf 3342697) (lf 7748299120674179547148) (lf 85771571798154)) (node (lf 131403384971407) (lf 7896026197850478526480) (lf 8117477227315245695044) (lf 131403384971407)) (node (lf 120410684874907) (lf 9150593966940080570422) (lf 120410684874907) (lf 120410684874907)) (node (lf 70926621122665) (lf 1004413778584485924) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1677893637) (lf 878287699444989976) (lf 765693304271880212) (lf 1677893637)) (node (lf 8120639543) (lf 1080947480969183256) (lf 8120639543) (lf 8120639543)) (node (lf 1925351) (lf 136354072559706) (lf 1925351) (lf 1925351)) (node (lf 974943) (lf 122609103093808) (lf 974943) (lf 974943))) (node (node (lf 10478164982626875818004) (lf 864791194952532022) (lf 1098968476816900132) (lf 10478164982626875818004)) (node (lf 47834057990151) (lf 105563585773596) (lf 47834057990151) (lf 47834057990151)) (node (lf 1908965) (lf 860277697908342792) (lf 1908965) (lf 1908965)) (node (lf 3424537) (lf 1004423676336767044) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355835527) (lf 3359055) (lf 8707493781512778776584) (lf 13355835527)) (node (lf 12282355879) (lf 7084234350616960499728) (lf 111056043720752) (lf 12282355879)) (node (lf 64327672045651) (lf 105564793733166) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986896947) (lf 1004400583371014164) (lf 7986896947) (lf 7986896947))) (node (node (lf 13892706439) (lf 3408249) (lf 765688907835981836) (lf 13892706439)) (node (lf 62126769446929) (lf 8855301925681393827856) (lf 9003002008747719229510) (lf 62126769446929)) (node (lf 68725718556701) (lf 123158187999296) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056315) (lf 1098968476817285156) (lf 2056315) (lf 2056315))) (node (node (lf 5838921751) (lf 878301993364799516) (lf 801722102901522452) (lf 5838921751)) (node (lf 12550824107) (lf 8855274908481676066840) (lf 12550824107) (lf 12550824107)) (node (lf 7315693605) (lf 9298122896727891165262) (lf 7315693605) (lf 7315693605)) (node (lf 1827007) (lf 122607492333618) (lf 1827007) (lf 1827007))) (node (node (lf 8117288054694580748428) (lf 1135014320964337722) (lf 9002893903664964468772) (lf 8117288054694580748428)) (node (lf 1908933) (lf 1008892084881096732) (lf 1908933) (lf 1908933)) (node (lf 15906726059) (lf 891787499385962504) (lf 15906726059) (lf 15906726059)) (node (lf 3178789) (lf 1004418178912763974) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 90117) (lf 3162407) (lf 1044957722384859206) (lf 90117)) (node (lf 221207) (lf 1008911876090257472) (lf 9002956954059747770404) (lf 221207)) (node (lf 1663051) (lf 864786790262095916) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 122604673957896) (lf 15772246187) (lf 15772246187))) (node (node (lf 13745036271623) (lf 3211601) (lf 7231790284410349322248) (lf 13745036271623)) (node (lf 8486322024707295297670) (lf 8855121781696298680336) (lf 134148203872304) (lf 8486322024707295297670)) (node (lf 64327672045637) (lf 9150449847353957941294) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846332147) (lf 1004410478975811604) (lf 16846332147) (lf 16846332147))) (node (node (lf 26939175854093) (lf 3187075) (lf 76969572433932) (lf 26939175854093)) (node (lf 3959873587) (lf 117657408552976) (lf 9002956974950468698186) (lf 3959873587)) (node (lf 139103322218715) (lf 8265069192104676802624) (lf 139103322218715) (lf 139103322218715)) (node (lf 8255266907) (lf 122606687027238) (lf 8255266907) (lf 8255266907))) (node (node (lf 12282159251) (lf 13087506460) (lf 909808493555810324) (lf 12282159251)) (node (lf 12953542813) (lf 9150449835259330035736) (lf 12953542813) (lf 12953542813)) (node (lf 16443580645) (lf 9298239990318203011150) (lf 16443580645) (lf 16443580645)) (node (lf 8658067553) (lf 1004411580500721714) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1335431) (lf 3244337) (lf 1062972121162809418) (lf 1335431)) (node (lf 1237135) (lf 15033172035) (lf 882798990016774186) (lf 1237135)) (node (lf 8634058124478159274122) (lf 1080963973643681836) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 138554371817700) (lf 860277698176778252) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1138699) (lf 3490135) (lf 882780298319101960) (lf 1138699)) (node (lf 129204361715851) (lf 783705503087034384) (lf 1098976173398556722) (lf 129204361715851)) (node (lf 16577650887) (lf 9150593962542034059310) (lf 16577650887) (lf 16577650887)) (node (lf 112434676557187077582389332) (lf 1044957719029415956) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 87970662170764) (lf 878285499884830736) (lf 9002893890470824935436) (lf 87970662170764)) (node (lf 7852154917) (lf 1116971880478834704) (lf 7852154917) (lf 7852154917)) (node (lf 1827035) (lf 9298140903429819285568) (lf 1827035) (lf 1827035)) (node (lf 70926889492573) (lf 122606955462698) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10268893321) (lf 113260637044780) (lf 945837291111841812) (lf 10268893321)) (node (lf 1564859) (lf 1116976278525345816) (lf 1564859) (lf 1564859)) (node (lf 6912794663) (lf 9298140915524447191126) (lf 6912794663) (lf 6912794663)) (node (lf 17248952513) (lf 1099000916571226162) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2483200005) (lf 3506491) (lf 1044957723190165586) (lf 2483200005)) (node (lf 6510092321) (lf 1080977173353726030) (lf 1044928579018293290) (lf 6510092321)) (node (lf 62128917192783) (lf 14630469676) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040911023) (lf 891817738975625228) (lf 16040911023) (lf 16040911023))) (node (node (lf 1155085) (lf 3514795) (lf 8117513223126915891208) (lf 1155085)) (node (lf 11068532859376786292772) (lf 783705505637187600) (lf 127550328799288) (lf 11068532859376786292772)) (node (lf 67626206978123) (lf 131953610063926) (lf 67626206978123) (lf 67626206978123)) (node (lf 16712130775) (lf 1004400584444756004) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013756563) (lf 107212048072720) (lf 7231862348601457147924) (lf 12013756563)) (node (lf 93696104730988573316399126) (lf 8264843990133075312664) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 942183) (lf 15033172052) (lf 942183) (lf 942183)) (node (lf 139104664527069) (lf 105015306240048) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12550627475) (lf 878304193596047406) (lf 8707628904894762926116) (lf 12550627475)) (node (lf 1728707) (lf 963856087935975452) (lf 1728707) (lf 1728707)) (node (lf 1621361844068098148) (lf 122609640030271) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3326217) (lf 134155384815672) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1543577607) (lf 3162439) (lf 1099005860212703327) (lf 1543577607)) (node (lf 1368227) (lf 1080987066810892384) (lf 129749620293680) (lf 1368227)) (node (lf 102158438002440724053245970) (lf 1117012562409111596) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 111225898279995991730552880) (lf 860277698713649172) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 5301739535) (lf 3285391) (lf 738667307924226060) (lf 5301739535)) (node (lf 1071961176664227982) (lf 7084387473004291375120) (lf 8117513256112264724548) (lf 1071961176664227982)) (node (lf 9224371956382669815962) (lf 8265006138411358617658) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 13872496543863466164280) (lf 1004418176631062564) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 86321931657349) (lf 13087473688) (lf 882786895388868628) (lf 86321931657349)) (node (lf 8120705081) (lf 95667712540696) (lf 8120705081) (lf 8120705081)) (node (lf 1925283) (lf 136355548954736) (lf 1925283) (lf 1925283)) (node (lf 2105567) (lf 115455096930352) (lf 2105567) (lf 2105567))) (node (node (lf 10537361557) (lf 1008906383028650038) (lf 882795691481956388) (lf 10537361557)) (node (lf 12027736550504384708614) (lf 113260167282716) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925227) (lf 1004396184519131144) (lf 1925227) (lf 1925227)) (node (lf 3375389) (lf 1062957271447494724) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 90119) (lf 3195179) (lf 1098987173548294214) (lf 90119)) (node (lf 516119) (lf 13825064995) (lf 801731996492890150) (lf 516119)) (node (lf 58829979607051) (lf 963865983540641836) (lf 58829979607051) (lf 58829979607051)) (node (lf 13429788193594314408036) (lf 1004423672310235144) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1188963496369373188) (lf 3342673) (lf 6272631650169745866760) (lf 1188963496369373188)) (node (lf 15637717129) (lf 6420169578360718196752) (lf 1044956066809086000) (lf 15637717129)) (node (lf 12544308438262509879364) (lf 119858445107246) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577880243) (lf 909832138022010900) (lf 16577880243) (lf 16577880243))) (node (node (lf 44531361882121) (lf 3391869) (lf 1044912086343614476) (lf 44531361882121)) (node (lf 133603213631667) (lf 136349106503696) (lf 1062977062656868432) (lf 133603213631667)) (node (lf 138553499295962) (lf 963875879145603136) (lf 138553499295962) (lf 138553499295962)) (node (lf 16980599019) (lf 122606687223846) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429905047) (lf 981891931620196380) (lf 1044916484390191124) (lf 14429905047)) (node (lf 12886425756) (lf 119856968712216) (lf 12886425756) (lf 12886425756)) (node (lf 15906676933) (lf 1135024762163740756) (lf 15906676933) (lf 15906676933)) (node (lf 8658034753) (lf 105015306485810) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1597579) (lf 3424565) (lf 122609640030288) (lf 1597579)) (node (lf 1826959) (lf 16643981347) (lf 1044928579018031146) (lf 1826959)) (node (lf 61028197556295) (lf 12885426220) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584211047) (lf 1004396184787566604) (lf 7584211047) (lf 7584211047))) (node (node (lf 5033385995) (lf 3440987) (lf 9002812823478508863496) (lf 5033385995)) (node (lf 1053944578863022218) (lf 9664036880) (lf 9003074055346641010738) (lf 1053944578863022218)) (node (lf 1843415) (lf 102266795671606) (lf 1843415) (lf 1843415)) (node (lf 1135043461982863588) (lf 1062972117538930708) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1543675923) (lf 878297594512916496) (lf 1044912086343876620) (lf 1543675923)) (node (lf 7852204053) (lf 8855419019271705673744) (lf 7852204053) (lf 7852204053)) (node (lf 70925010313297) (lf 9150666030031676768320) (lf 70925010313297) (lf 70925010313297)) (node (lf 14020102025499227619420) (lf 1004411579963850794) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10805780617) (lf 117658683621420) (lf 1098959680724140052) (lf 10805780617)) (node (lf 11806208975238511067168) (lf 8855401009271242670104) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15638257831) (lf 9150666047623862812768) (lf 15638257831) (lf 15638257831)) (node (lf 3195139) (lf 122608834625592) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000343173) (lf 3408193) (lf 1098993770618060882) (lf 10000343173)) (node (lf 15100813469) (lf 123151745450019) (lf 97861903990832) (lf 15100813469)) (node (lf 1513271053890756686) (lf 16912449580) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 62129856946281) (lf 1004413776973873164) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9887652990688889487364) (lf 3228003) (lf 9003074032256896827400) (lf 9887652990688889487364)) (node (lf 26941189349415) (lf 9150368766067990708240) (lf 1098993765584617528) (lf 26941189349415)) (node (lf 67626072629275) (lf 8855364996966898057270) (lf 67626072629275) (lf 67626072629275)) (node (lf 16577781975) (lf 882795693293994020) (lf 16577781975) (lf 16577781975))) (node (node (lf 1220629) (lf 1008913528579162128) (lf 8117306064141126238228) (lf 1220629)) (node (lf 855784546461073558) (lf 864774695634173976) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 876579) (lf 119861129461846) (lf 876579) (lf 876579)) (node (lf 9445872513900345131228) (lf 107758515421232) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1286173) (lf 927848737299611694) (lf 882795691481890852) (lf 1286173)) (node (lf 1459221259480481796) (lf 1134992876326191132) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16712016103) (lf 129755190755423) (lf 16712016103) (lf 16712016103)) (node (lf 3457297) (lf 909834883244310596) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4764917767) (lf 3293511) (lf 1099008066416705644) (lf 4764917767)) (node (lf 10773348923200854310916) (lf 1117024662070427760) (lf 107757508788272) (lf 10773348923200854310916)) (node (lf 120410953375891) (lf 1117024657037197356) (lf 120410953375891) (lf 120410953375891)) (node (lf 132507124990184) (lf 1004393986301149204) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 9731956875) (lf 3457393) (lf 8117306059743079727116) (lf 9731956875)) (node (lf 62125695688749) (lf 8855274904083629555728) (lf 9003056050843736145988) (lf 62125695688749)) (node (lf 53332555816989) (lf 981886979388637242) (lf 53332555816989) (lf 53332555816989)) (node (lf 16712130805) (lf 1044940127917113380) (lf 16712130805) (lf 16712130805))) (node (node (lf 83572884127876) (lf 981891931351760920) (lf 945837291111579668) (lf 83572884127876)) (node (lf 32439015923739) (lf 7084369463003828371480) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876069) (lf 981897974504915022) (lf 1876069) (lf 1876069)) (node (lf 2056415) (lf 127556167467056) (lf 2056415) (lf 2056415))) (node (node (lf 10805813397) (lf 1135014320695902262) (lf 1044925280483213348) (lf 10805813397)) (node (lf 8486466157489704943750) (lf 123155772080156) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449960491) (lf 105012487716872) (lf 7449960491) (lf 7449960491)) (node (lf 3490077) (lf 1099000917779185732) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457325) (lf 945866978798223434) (lf 77978150488493595035746308)) (node (lf 1319063) (lf 1335380) (lf 91264834207782) (lf 1319063)) (node (lf 12175328519691862294538) (lf 1135002771930857516) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13429788191944845590572) (lf 1062924286098661384) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1122439) (lf 3277139) (lf 7231862342004387381256) (lf 1122439)) (node (lf 127554490237064) (lf 85771570872336) (lf 1099005860212703280) (lf 127554490237064)) (node (lf 65426781003847) (lf 9150512897748741242926) (lf 65426781003847) (lf 65426781003847)) (node (lf 9224480056519836713138) (lf 122605479264276) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 82209907356971112272592904) (lf 3539325) (lf 9002812825677532119052) (lf 82209907356971112272592904)) (node (lf 1089973376620322978) (lf 8043708236831480463376) (lf 9003074085033454960744) (lf 1089973376620322978)) (node (lf 138553297944732) (lf 1116998268757901376) (lf 138553297944732) (lf 138553297944732)) (node (lf 16846315707) (lf 1062972118746890278) (lf 16846315707) (lf 16846315707))) (node (node (lf 84626873552489231146975240) (lf 107214061027372) (lf 7748515297854340235284) (lf 84626873552489231146975240)) (node (lf 16912957596) (lf 138548666662936) (lf 16912957596) (lf 16912957596)) (node (lf 15369543845) (lf 1080987063388209236) (lf 15369543845) (lf 15369543845)) (node (lf 17249050873) (lf 1004423675128807474) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1089541) (lf 3408183) (lf 129749620490303) (lf 1089541)) (node (lf 2214830097) (lf 16913031292) (lf 9002812842170206535722) (lf 2214830097)) (node (lf 113813078204559) (lf 981890277923356716) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449731119) (lf 860285394758287372) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476770955) (lf 3244381) (lf 1098953083654176776) (lf 11476770955)) (node (lf 59926672416811) (lf 1008885487811002384) (lf 990899676335603768) (lf 59926672416811)) (node (lf 1761433) (lf 864791189650931766) (lf 1761433) (lf 1761433)) (node (lf 138555110105316) (lf 860278799299035172) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 5570256915) (lf 864770297587589136) (lf 9003001976861882023948) (lf 5570256915)) (node (lf 1387172460663029780) (lf 9298167898639304491024) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 12987084341976450695200) (lf 117661569302606) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 16980599029) (lf 1004418177033715754) (lf 16980599029) (lf 16980599029))) (node (node (lf 6107144219) (lf 123156241842220) (lf 9003001981259928535060) (lf 6107144219)) (node (lf 140750441922720) (lf 9150666008041444212760) (lf 140750441922720) (lf 140750441922720)) (node (lf 15503777959) (lf 122605479125012) (lf 15503777959) (lf 15503777959)) (node (lf 3293443) (lf 122609640030264) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074117765) (lf 3522881) (lf 1044957723861254236) (lf 11074117765)) (node (lf 12953329809) (lf 981902379597906006) (lf 1098976173398310960) (lf 12953329809)) (node (lf 1513271053890756624) (lf 1117005965339246636) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 62129722695729) (lf 1004423672578670604) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 702640716170477700) (lf 3211625) (lf 666609714423037964) (lf 702640716170477700)) (node (lf 91277957943849737030778894) (lf 100065222246416) (lf 1099005860212703288) (lf 91277957943849737030778894)) (node (lf 121510733373595) (lf 8043744286519220420662) (lf 121510733373595) (lf 121510733373595)) (node (lf 2039929) (lf 1004411579561197604) (lf 2039929) (lf 2039929))) (node (node (lf 15944596496389) (lf 1080971122617221136) (lf 747678905225494548) (lf 15944596496389)) (node (lf 9076653868811560468630) (lf 963853888912719896) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990885) (lf 138552827412566) (lf 1990885) (lf 1990885)) (node (lf 1007735) (lf 122608834625584) (lf 1007735) (lf 1007735))) (node (node (lf 51129505521677) (lf 1008913530592428078) (lf 990882084149395492) (lf 51129505521677)) (node (lf 125357547602052) (lf 9150368772665060474908) (lf 125357547602052) (lf 125357547602052)) (node (lf 16175145189) (lf 860268901815189512) (lf 16175145189) (lf 16175145189)) (node (lf 3326229) (lf 945863680263340100) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11208302727) (lf 3244363) (lf 630578718380752904) (lf 11208302727)) (node (lf 10847144912193109418018) (lf 6420151563962208682000) (lf 1098986069003108400) (lf 10847144912193109418018)) (node (lf 1089990970752647314) (lf 9150404811357684154414) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1990771) (lf 81370236190740) (lf 1990771) (lf 1990771))) (node (node (lf 11745222795) (lf 3277173) (lf 747674507715854348) (lf 11745222795)) (node (lf 35737416605713) (lf 7896071233846752313360) (lf 1098987168514834502) (lf 35737416605713)) (node (lf 68725987057749) (lf 12885590080) (lf 68725987057749) (lf 68725987057749)) (node (lf 16712114409) (lf 1062939679261450276) (lf 16712114409) (lf 16712114409))) (node (node (lf 3691192343) (lf 1080971123154092056) (lf 1098959680723877908) (lf 3691192343)) (node (lf 11584834533905444192282) (lf 8855256894083166552088) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 7047258149) (lf 1135020364117213262) (lf 7047258149) (lf 7047258149)) (node (lf 2023615) (lf 134153237332016) (lf 2023615) (lf 2023615))) (node (node (lf 121506572181645) (lf 107214866645050) (lf 8117450188125295378468) (lf 121506572181645)) (node (lf 1908935) (lf 7896134290838605381660) (lf 1908935) (lf 1908935)) (node (lf 16040960235) (lf 882780300131205128) (lf 16040960235) (lf 16040960235)) (node (lf 3440927) (lf 122608834707526) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335429) (lf 3457327) (lf 1044946171204460618) (lf 1335429)) (node (lf 1269911) (lf 14631067738) (lf 1062940778772758566) (lf 1269911)) (node (lf 1053962173398212802) (lf 100061195714604) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1135039063399416036) (lf 1099000913752653832) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10268844169) (lf 3490133) (lf 8560054936911655288840) (lf 10268844169)) (node (lf 32438747504683) (lf 8264843985735028801552) (lf 1098976173398360114) (lf 32438747504683)) (node (lf 12618104422856248573974) (lf 1135002771931168814) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389599349) (lf 990873288258060308) (lf 8389599349) (lf 8389599349))) (node (node (lf 88520417976457) (lf 3441023) (lf 990868890009927692) (lf 88520417976457)) (node (lf 3825623077) (lf 9298086833846011674640) (lf 3825623077) (lf 3825623077)) (node (lf 778331) (lf 8855401031261475225664) (lf 778331) (lf 778331)) (node (lf 2072701) (lf 105014769352746) (lf 2072701) (lf 2072701))) (node (node (lf 10330428900450345598984) (lf 105564055535660) (lf 7748524305053594992660) (lf 10330428900450345598984)) (node (lf 516155) (lf 8855364980474223640600) (lf 516155) (lf 516155)) (node (lf 7986815079) (lf 1135039055815114836) (lf 7986815079) (lf 7986815079)) (node (lf 17249018097) (lf 1062947375842844722) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4630585349) (lf 3359035) (lf 134155384815696) (lf 4630585349)) (node (lf 4362346521) (lf 981897981551394894) (lf 1044928579018096682) (lf 4362346521)) (node (lf 999912930287337614) (lf 1135012667535654956) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194287) (lf 122604942196748) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476885643) (lf 3408225) (lf 9002920909869565952008) (lf 11476885643)) (node (lf 26941055082509) (lf 6715398548333900709904) (lf 1062958370958917688) (lf 26941055082509)) (node (lf 136354475983000) (lf 9298023804341949300790) (lf 136354475983000) (lf 136354475983000)) (node (lf 8121147447) (lf 105014366699556) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 10939924496) (lf 6272631656766815633428) (lf 12013707411)) (node (lf 30239992635415) (lf 702645107706527768) (lf 30239992635415) (lf 30239992635415)) (node (lf 1153045214564941984) (lf 136353267253326) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304224719069) (lf 1062942977796333610) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10537361555) (lf 131954482479148) (lf 765702099828031524) (lf 10537361555)) (node (lf 680003) (lf 864776894657429532) (lf 680003) (lf 680003)) (node (lf 13282196226605860044900) (lf 122608700391487) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3211529) (lf 129755190755384) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221798021) (lf 3227973) (lf 1062977068226936936) (lf 13221798021)) (node (lf 319523) (lf 1008926174237950042) (lf 5369167920) (lf 319523)) (node (lf 63228026200147) (lf 136347495596076) (lf 63228026200147) (lf 63228026200147)) (node (lf 62129454063665) (lf 1062972117002059788) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 85771370446980) (lf 3178861) (lf 8559955859918876213260) (lf 85771370446980)) (node (lf 131403384938639) (lf 8264961079325340647440) (lf 9002920942854914785348) (lf 131403384938639)) (node (lf 9224371956933029675210) (lf 9150666024534118629430) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 66528306077753) (lf 105014366961700) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5704458261) (lf 89620398571544) (lf 8707628896098669903892) (lf 5704458261)) (node (lf 35737953558553) (lf 1116976278525018136) (lf 35737953558553) (lf 35737953558553)) (node (lf 1990887) (lf 138553095848026) (lf 1990887) (lf 1990887)) (node (lf 115457138689183988937637950) (lf 12818448432) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10478164982626875817996) (lf 12215148598) (lf 801730897383931940) (lf 10478164982626875817996)) (node (lf 56630687883271) (lf 7600923335263932383260) (lf 56630687883271) (lf 56630687883271)) (node (lf 16712081641) (lf 738665112055087112) (lf 16712081641) (lf 16712081641)) (node (lf 3473689) (lf 1044942878508122180) (lf 3473689) (lf 3473689)))) (node (node (node (lf 11208417415) (lf 3440975) (lf 9002641686692668473352) (lf 11208417415)) (node (lf 11745419399) (lf 83572547584016) (lf 115454224498736) (lf 11745419399)) (node (lf 51132995624981) (lf 864786791604420654) (lf 51132995624981) (lf 51132995624981)) (node (lf 8255332435) (lf 105013293023252) (lf 8255332435) (lf 8255332435))) (node (node (lf 13892968591) (lf 3424633) (lf 8560054939110678544396) (lf 13892968591)) (node (lf 11215908654132681342992) (lf 9150449830861283524624) (lf 1044946171204337738) (lf 11215908654132681342992)) (node (lf 12839492374438441861204) (lf 131954281152576) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8389615731) (lf 1099000915631702052) (lf 8389615731) (lf 8389615731))) (node (node (lf 10268893331) (lf 878304192388087836) (lf 7748434233061047418900) (lf 10268893331)) (node (lf 12550824091) (lf 105563317338136) (lf 12550824091) (lf 12550824091)) (node (lf 7852564549) (lf 8265123242996786741326) (lf 7852564549) (lf 7852564549)) (node (lf 9445859000902036996286) (lf 882810542271004722) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 270363) (lf 12886237248) (lf 1044925280483409956) (lf 270363)) (node (lf 1613961) (lf 1080949679992766492) (lf 1613961) (lf 1613961)) (node (lf 16040943819) (lf 1004411577682149384) (lf 16040943819) (lf 16040943819)) (node (lf 3195173) (lf 990900776048754758) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 155653) (lf 3211559) (lf 1062958376529264710) (lf 155653)) (node (lf 221199) (lf 1080969474624847936) (lf 8707854084876131860516) (lf 221199)) (node (lf 58829979639883) (lf 11677319212) (lf 58829979639883) (lf 58829979639883)) (node (lf 9224444023324234301610) (lf 945830694914506760) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9739988966106397196292) (lf 3244369) (lf 7748299118475156291592) (lf 9739988966106397196292)) (node (lf 11208532105) (lf 9150269686876188377104) (lf 990907372917112880) (lf 11208532105)) (node (lf 51132995510293) (lf 9298023799943902789678) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443662547) (lf 891817739512496148) (lf 16443662547) (lf 16443662547))) (node (node (lf 26939175854089) (lf 3219847) (lf 882782497342357516) (lf 26939175854089)) (node (lf 7717969971) (lf 119856431841296) (lf 9003002010946742485066) (lf 7717969971)) (node (lf 123709890977949) (lf 8855365002464456196160) (lf 123709890977949) (lf 123709890977949)) (node (lf 8255135803) (lf 1004410480183771174) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429642899) (lf 927848736091652124) (lf 81369229623316) (lf 14429642899)) (node (lf 16980123835) (lf 113259898847256) (lf 16980123835) (lf 16980123835)) (node (lf 15638241477) (lf 9298276019115222040654) (lf 15638241477) (lf 15638241477)) (node (lf 8658067521) (lf 909832140035276850) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1597575) (lf 3326257) (lf 1098989367538212938) (lf 1597575)) (node (lf 1564823) (lf 15033983072) (lf 891806189405732906) (lf 1564823)) (node (lf 1695823) (lf 1116992771199516716) (lf 1695823) (lf 1695823)) (node (lf 138554573168868) (lf 738667311078342668) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 2885787659) (lf 3539287) (lf 74772159791112) (lf 2885787659)) (node (lf 837765199679471754) (lf 819734300642869264) (lf 9002956961756329164850) (lf 837765199679471754)) (node (lf 16577650839) (lf 9150666020136072118318) (lf 16577650839) (lf 16577650839)) (node (lf 139104933028083) (lf 1062930883168165908) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 87970662170760) (lf 878287698908119056) (lf 9002902897670079692812) (lf 87970662170760)) (node (lf 7852154901) (lf 1134986279256752144) (lf 7852154901) (lf 7852154901)) (node (lf 1827031) (lf 8855446067257749012544) (lf 1827031) (lf 1827031)) (node (lf 68727329366109) (lf 882810541734133802) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 88520954912905) (lf 113262784528428) (lf 990873288056635412) (lf 88520954912905)) (node (lf 1564855) (lf 1134990677303263256) (lf 1564855) (lf 1564855)) (node (lf 16040927463) (lf 9298167937122211463254) (lf 16040927463) (lf 16040927463)) (node (lf 17248821441) (lf 107764957872184) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630683653) (lf 3522875) (lf 1062964968028889170) (lf 4630683653)) (node (lf 10805813401) (lf 1135020368882270286) (lf 1062942977796210730) (lf 10805813401)) (node (lf 53331750412305) (lf 15033172012) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040714415) (lf 891789698409218060) (lf 16040714415) (lf 16040714415))) (node (node (lf 24740957921293) (lf 3539297) (lf 9002956938666584981512) (lf 24740957921293)) (node (lf 11068532857727317475340) (lf 7895990169053459496976) (lf 129749620490296) (lf 11068532857727317475340)) (node (lf 51133398212635) (lf 136351656640566) (lf 51133398212635) (lf 51133398212635)) (node (lf 16712130743) (lf 105014366765092) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161240211) (lf 963877532305375248) (lf 7305649324896429572116) (lf 14161240211)) (node (lf 100617327796375) (lf 8855139800492854706200) (lf 100617327796375) (lf 100617327796375)) (node (lf 843843) (lf 16107044948) (lf 843843) (lf 843843)) (node (lf 16980549869) (lf 12818251824) (lf 16980549869) (lf 16980549869))) (node (node (lf 14698111123) (lf 878307492130979886) (lf 9002776810074652622884) (lf 14698111123)) (node (lf 1613893) (lf 1008892084880769052) (lf 1613893) (lf 1613893)) (node (lf 136905372803303) (lf 120959097626716) (lf 136905372803303) (lf 136905372803303)) (node (lf 3244301) (lf 891820491177246788) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617319431) (lf 3211591) (lf 1099005867393450088) (lf 2617319431)) (node (lf 1400995) (lf 1080987068958376032) (lf 134148203675696) (lf 1400995)) (node (lf 102158438020455122562727954) (lf 1080987063388209196) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 132507192107241) (lf 738671709124853780) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5301723147) (lf 3375473) (lf 738667308461096972) (lf 5301723147)) (node (lf 8781505959233624260750) (lf 102264245534736) (lf 9002956971651933814852) (lf 8781505959233624260750)) (node (lf 1810525) (lf 12482936890) (lf 1810525) (lf 1810525)) (node (lf 13872528070710259417144) (lf 990896932388569124) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 702645114753925252) (lf 927848735823216664) (lf 891794094777827348) (lf 702645114753925252)) (node (lf 8120639513) (lf 8264925054926368129048) (lf 8120639513) (lf 8120639513)) (node (lf 1990851) (lf 138554572243056) (lf 1990851) (lf 1990851)) (node (lf 2105535) (lf 122609640030256) (lf 2105535) (lf 2105535))) (node (node (lf 10537361549) (lf 1008913531129298998) (lf 891802890870915108) (lf 10537361549)) (node (lf 14430101703) (lf 10469670940) (lf 14430101703) (lf 14430101703)) (node (lf 7315742795) (lf 105012487651336) (lf 7315742795) (lf 7315742795)) (node (lf 3391773) (lf 1062972120760156228) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 155655) (lf 3309867) (lf 1098987168514957382) (lf 155655)) (node (lf 778263) (lf 13825761358) (lf 91263223595046) (lf 778263)) (node (lf 12175328519692063694914) (lf 1008901980485435436) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 110016824881924623630630956) (lf 1044940126038065160) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1188963496839159814) (lf 3162451) (lf 738665108900970504) (lf 1188963496839159814)) (node (lf 11141415048) (lf 6715317483540607893520) (lf 1062970465587003440) (lf 11141415048)) (node (lf 12544308438262509879316) (lf 123156980039726) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16846315731) (lf 909808494965243924) (lf 16846315731) (lf 16846315731))) (node (node (lf 44533509398541) (lf 3416479) (lf 1062926485121531916) (lf 44533509398541)) (node (lf 133602945163411) (lf 138548129792016) (lf 1099008059235991632) (lf 133602945163411)) (node (lf 123160135155868) (lf 981890277923520576) (lf 123160135155868) (lf 123160135155868)) (node (lf 16980599003) (lf 1004418176765280294) (lf 16980599003) (lf 16980599003))) (node (node (lf 7896026202252887867526) (lf 1008913529384468508) (lf 1062930883168108564) (lf 7896026202252887867526)) (node (lf 16913006778) (lf 123155503644696) (lf 16913006778) (lf 16913006778)) (node (lf 15906676901) (lf 1008926169741606996) (lf 15906676901) (lf 15906676901)) (node (lf 8657969249) (lf 945860937054306354) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1335443) (lf 3506485) (lf 122610311200848) (lf 1335443)) (node (lf 8191210140627507527822) (lf 16644333688) (lf 1062942977795948586) (lf 8191210140627507527822)) (node (lf 100949364644900102929465358) (lf 927847081589604396) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211023) (lf 105012756086796) (lf 7584211023) (lf 7584211023))) (node (node (lf 5033517067) (lf 3490139) (lf 882780298319167496) (lf 5033517067)) (node (lf 8633913991695749628042) (lf 927820693310373904) (lf 891820483057057848) (lf 8633913991695749628042)) (node (lf 16711950551) (lf 8855274924974350483510) (lf 16711950551) (lf 16711950551)) (node (lf 138555110105330) (lf 1098983322371915796) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 1812111379) (lf 819744752043212816) (lf 1062926485121794060) (lf 1812111379)) (node (lf 7852040213) (lf 9298140877041540218896) (lf 7852040213) (lf 7852040213)) (node (lf 53332555735073) (lf 9298239982621621616704) (lf 53332555735073) (lf 53332555735073)) (node (lf 14020102025499227553884) (lf 909832139498405930) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 720660063086346376) (lf 117660831105068) (lf 8117513229723985657876) (lf 720660063086346376)) (node (lf 11806492703664705568800) (lf 8265123213309972791320) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040911047) (lf 9298240000213807661152) (lf 16040911047) (lf 16040911047)) (node (lf 3219847) (lf 122609103093816) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074084997) (lf 3440961) (lf 1098993765584724050) (lf 11074084997)) (node (lf 10805780625) (lf 123156241842260) (lf 990889780730806320) (lf 10805780625)) (node (lf 1513262256791076880) (lf 113255335444524) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 62129856946257) (lf 945832893937762316) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9887652997285959254020) (lf 3309923) (lf 6051198665889813790732) (lf 9887652997285959254020)) (node (lf 26941189316623) (lf 9297942718657935556624) (lf 1062970465587003448) (lf 26941189316623)) (node (lf 104576584825608357357961242) (lf 1008906378532257846) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577781943) (lf 1004410480049553444) (lf 16577781943) (lf 16577781943))) (node (node (lf 1677893651) (lf 1080943082922598416) (lf 8560027921910960783380) (lf 1677893651)) (node (lf 1107989974220161190) (lf 10200907800) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 106994141370981130044981282) (lf 123159664394326) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056891) (lf 122608700391472) (lf 1056891) (lf 1056891))) (node (node (lf 15944730714125) (lf 107214061338670) (lf 891802890870849572) (lf 15944730714125)) (node (lf 11953940565910645915652) (lf 95667980976156) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1908967) (lf 860264503768612872) (lf 1908967) (lf 1908967)) (node (lf 3490065) (lf 1004413780731969604) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4765048839) (lf 3342663) (lf 5460866824533992112136) (lf 4765048839)) (node (lf 15369281669) (lf 1135039060579942512) (lf 945863679390810160) (lf 15369281669)) (node (lf 1089990970954113218) (lf 1135043453861691436) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 140753663541484) (lf 860280997248581652) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9731956871) (lf 3482023) (lf 8560027917512914272268) (lf 9731956871)) (node (lf 35737416622097) (lf 105562780467216) (lf 9003074065242245660740) (lf 35737416622097)) (node (lf 68725718605909) (lf 1080966172667183162) (lf 68725718605909) (lf 68725718605909)) (node (lf 16712130793) (lf 1044925280483532836) (lf 16712130793) (lf 16712130793))) (node (node (lf 85771907383428) (lf 1008895936929988632) (lf 990873288056373268) (lf 85771907383428)) (node (lf 67623924949035) (lf 100065759117336) (lf 67623924949035) (lf 67623924949035)) (node (lf 7315726437) (lf 1008919572671791182) (lf 7315726437) (lf 7315726437)) (node (lf 2056383) (lf 127550328922160) (lf 2056383) (lf 2056383))) (node (node (lf 10805813389) (lf 12483584058) (lf 1062939679261130788) (lf 10805813389)) (node (lf 1630405) (lf 131951865233436) (lf 1630405) (lf 1630405)) (node (lf 8255266891) (lf 74773166489608) (lf 8255266891) (lf 8255266891)) (node (lf 3522845) (lf 909835982755938374) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1106053) (lf 3522861) (lf 1004418179181199434) (lf 1106053)) (node (lf 1319055) (lf 1597524) (lf 1062940778772693030) (lf 1319055)) (node (lf 99740291233317385788735498) (lf 864791188308672556) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429788193594314358828) (lf 1062972116733624328) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 9731907717) (lf 3342675) (lf 8707601867903835865096) (lf 9731907717)) (node (lf 15570616456) (lf 7600761199080276983824) (lf 1099008059235991600) (lf 15570616456)) (node (lf 47834326425623) (lf 981880382318870574) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007157) (lf 945860935041040404) (lf 2007157) (lf 2007157))) (node (node (lf 82209907429036952849072140) (lf 3359103) (lf 882782497342423052) (lf 82209907429036952849072140)) (node (lf 1089971177395601554) (lf 8265069165716397735952) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 138553499295900) (lf 1135012667535818816) (lf 138553499295900) (lf 138553499295900)) (node (lf 16846250203) (lf 1098983323579875366) (lf 16846250203) (lf 16846250203))) (node (node (lf 10330320810210796666888) (lf 100066497314860) (lf 8117450179329202356244) (lf 10330320810210796666888)) (node (lf 16913006748) (lf 927825091759816728) (lf 16913006748) (lf 16913006748)) (node (lf 9003074085041038983332) (lf 1117015860944044116) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 17249050865) (lf 1044940128856637490) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 872488965) (lf 3424567) (lf 129749620613200) (lf 872488965)) (node (lf 4362346525) (lf 113255335444515) (lf 882798990016839722) (lf 4362346525)) (node (lf 131405532717199) (lf 1008911876090232876) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194347) (lf 801717705861644300) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624254603) (lf 3277149) (lf 7748515291257270468616) (lf 13624254603)) (node (lf 24741897609229) (lf 1080943082922672144) (lf 1044942872669356088) (lf 24741897609229)) (node (lf 2040033) (lf 8265006136212335362102) (lf 2040033) (lf 2040033)) (node (lf 2023543) (lf 1004393987374891044) (lf 2023543) (lf 2023543))) (node (node (lf 5570453523) (lf 864780748316999696) (lf 8707908114877520871436) (lf 5570453523)) (node (lf 1387172460662915092) (lf 9150666003643397701648) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 106390194929471084095471648) (lf 119860592590926) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 16980599021) (lf 1004423674591936554) (lf 16980599021) (lf 16980599021))) (node (node (lf 6107127819) (lf 123151745310764) (lf 8707908119275567382548) (lf 6107127819)) (node (lf 565315) (lf 9298239960631389061144) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 105014367084580) (lf 1908841) (lf 1908841)) (node (lf 3318163) (lf 122610311200824) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 1062970465587028060) (lf 13221601413)) (node (lf 15100813457) (lf 1008923977362178134) (lf 107756703383600) (lf 15100813457)) (node (lf 1728595) (lf 119852807913516) (lf 1728595) (lf 1728595)) (node (lf 70926084186161) (lf 1044912086343999500) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 702640716170477700) (lf 3228009) (lf 7231790286609372577804) (lf 702640716170477700)) (node (lf 96218744414351) (lf 7600878292670588829712) (lf 1099008059235991608) (lf 96218744414351)) (node (lf 138003542139035) (lf 8265123229802647207990) (lf 138003542139035) (lf 138003542139035)) (node (lf 66528440393833) (lf 909832139095752740) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1946361877) (lf 1116999919636250640) (lf 9002758786880050085908) (lf 1946361877)) (node (lf 4362543159) (lf 981868287690637336) (lf 4362543159) (lf 4362543159)) (node (lf 1876163) (lf 123159932829786) (lf 1876163) (lf 1876163)) (node (lf 1007727) (lf 111063492804656) (lf 1007727) (lf 1007727))) (node (node (lf 51129237020685) (lf 1080971124630487086) (lf 1044925280483147812) (lf 51129237020685)) (node (lf 1630279) (lf 100066027552796) (lf 1630279) (lf 1630279)) (node (lf 16712016101) (lf 666607518017028104) (lf 16712016101) (lf 16712016101)) (node (lf 3375385) (lf 1004418178778546244) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13355786375) (lf 3260747) (lf 7231754255613330292744) (lf 13355786375)) (node (lf 10847144907794593103878) (lf 6715299469142098378768) (lf 108857020432432) (lf 10847144907794593103878)) (node (lf 8929206034056095482002) (lf 8855274920576303972398) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7852679251) (lf 122605479002132) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892706443) (lf 3252619) (lf 765688905688498188) (lf 13892706443)) (node (lf 62126769446957) (lf 8043645186436697161744) (lf 8117513257211776352326) (lf 62126769446957)) (node (lf 53332555767837) (lf 117660629778496) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249018089) (lf 1062972118612672548) (lf 17249018089) (lf 17249018089))) (node (node (lf 5838675991) (lf 107212853051420) (lf 801722101290909716) (lf 5838675991)) (node (lf 11585104751532957909018) (lf 9150404799263056248856) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7852630117) (lf 8043744299713359953998) (lf 7852630117) (lf 7852630117)) (node (lf 1958111) (lf 134148203995184) (lf 1958111) (lf 1958111))) (node (node (lf 14832345237) (lf 1008908582051905594) (lf 8560172045895129923620) (lf 14832345237)) (node (lf 1630345) (lf 963856087936303132) (lf 1630345) (lf 1630345)) (node (lf 16846266603) (lf 1004410478170505224) (lf 16846266603) (lf 16846266603)) (node (lf 3490079) (lf 945864786217418822) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597573) (lf 3506479) (lf 1044957722653294666) (lf 1597573)) (node (lf 1269903) (lf 14631329882) (lf 1044926379995037734) (lf 1269903)) (node (lf 981897982089117834) (lf 963870381587218476) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1135039063399416036) (lf 860268902083624972) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10268844169) (lf 3359063) (lf 8707628889501600137224) (lf 10268844169)) (node (lf 90068884478223274941366282) (lf 8855139796094808195088) (lf 9002893911361545863218) (lf 90068884478223274941366282)) (node (lf 14430134471) (lf 8855401021365870575662) (lf 14430134471) (lf 14430134471)) (node (lf 8121131109) (lf 1004423673115541524) (lf 8121131109) (lf 8121131109))) (node (node (lf 720655664502898824) (lf 3473791) (lf 1044912086343680012) (lf 720655664502898824)) (node (lf 3825623061) (lf 981863889644453904) (lf 3825623061) (lf 3825623061)) (node (lf 778327) (lf 9298122889031309770816) (lf 778327) (lf 778327)) (node (lf 68727732084829) (lf 122606955397162) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10330428900450345582600) (lf 107215269134380) (lf 9002902902068126203924) (lf 10330428900450345582600)) (node (lf 516151) (lf 981868287690965016) (lf 516151) (lf 516151)) (node (lf 7047274567) (lf 1135043453861691476) (lf 7047274567) (lf 7047274567)) (node (lf 17249018081) (lf 1062972119552196658) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1409392645) (lf 3391803) (lf 990907373118521426) (lf 1409392645)) (node (lf 6509830169) (lf 1008919577168183374) (lf 1062942977796014122) (lf 6509830169)) (node (lf 1071978770998050958) (lf 13825065004) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040943823) (lf 882810539720867852) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624369291) (lf 3440993) (lf 1044909887320621064) (lf 13624369291)) (node (lf 59926672416805) (lf 6862972500923845558288) (lf 1098987168514752568) (lf 59926672416805)) (node (lf 51133398278219) (lf 12214501430) (lf 51133398278219) (lf 51133398278219)) (node (lf 7986667575) (lf 90166329212964) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161191059) (lf 13087408144) (lf 738671705970737172) (lf 14161191059)) (node (lf 65424633258023) (lf 6420169582758764707864) (lf 65424633258023) (lf 65424633258023)) (node (lf 843877) (lf 138552290541646) (lf 843877) (lf 843877)) (node (lf 17249050869) (lf 1062972119015325738) (lf 17249050869) (lf 17249050869))) (node (node (lf 10537361547) (lf 136350381572140) (lf 765702100364902436) (lf 10537361547)) (node (lf 1614019) (lf 10469343260) (lf 1614019) (lf 1614019)) (node (lf 1621357445551800420) (lf 107764958093380) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3227913) (lf 129757338239032) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7231862348606289805445) (lf 3260741) (lf 1062977062656868447) (lf 7231862348606289805445)) (node (lf 352291) (lf 1008926176385433690) (lf 115454224302128) (lf 352291)) (node (lf 63228026216531) (lf 138546787287084) (lf 63228026216531) (lf 63228026216531)) (node (lf 111225898279995991999184976) (lf 1098983321835044876) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 85771571798148) (lf 3195245) (lf 8707529812508821061644) (lf 85771571798148)) (node (lf 855780147877691534) (lf 8855256889685120040976) (lf 945863679390908484) (lf 855780147877691534)) (node (lf 8191345281055680184474) (lf 9298239977124063477814) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 13872528070710259515496) (lf 122606553006116) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5704491029) (lf 107212584615960) (lf 9002776801278559600660) (lf 5704491029)) (node (lf 66524816023607) (lf 1134990677302935576) (lf 66524816023607) (lf 66524816023607)) (node (lf 1892547) (lf 131956428636256) (lf 1892547) (lf 1892547)) (node (lf 2105595) (lf 6375997488) (lf 2105595) (lf 2105595))) (node (node (lf 10478164980977407000588) (lf 13087719478) (lf 7231925407792333471780) (lf 10478164980977407000588)) (node (lf 12027736550504854511682) (lf 864776895999770652) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16712081641) (lf 1004392885984198664) (lf 16712081641) (lf 16712081641)) (node (lf 3490073) (lf 1044942872669577284) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13356032135) (lf 3457359) (lf 6051198663690790535176) (lf 13356032135)) (node (lf 15503581351) (lf 7600743184681767469072) (lf 120952453726256) (lf 15503581351)) (node (lf 64327135158341) (lf 7896071250339426730030) (lf 64327135158341) (lf 64327135158341)) (node (lf 8255332403) (lf 122605479067668) (lf 8255332403) (lf 8255332403))) (node (node (lf 7600842263877932630150) (lf 3449251) (lf 8707628891700623392780) (lf 7600842263877932630150)) (node (lf 11216124835161333678124) (lf 9298023783451228373008) (lf 1062960569982255178) (lf 11216124835161333678124)) (node (lf 12839366271999406669852) (lf 136352327729216) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8389615723) (lf 860285396503117862) (lf 8389615723) (lf 8389615723))) (node (node (lf 10268893319) (lf 10469269532) (lf 9002812830075578630164) (lf 10268893319)) (node (lf 12550758555) (lf 864774696976515096) (lf 12550758555) (lf 12550758555)) (node (lf 7852564517) (lf 9150593980134220103758) (lf 7852564517) (lf 7852564517)) (node (lf 2105473) (lf 882803389875388466) (lf 2105473) (lf 2105473))) (node (node (lf 270359) (lf 13087801408) (lf 1062939679261327396) (lf 270359)) (node (lf 15637979273) (lf 9150593952646429409308) (lf 15637979273) (lf 15637979273)) (node (lf 16040943787) (lf 909801897895477256) (lf 16040943787) (lf 16040943787)) (node (lf 3227941) (lf 1004423676470984774) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 286725) (lf 3309863) (lf 1062958370959122502) (lf 286725)) (node (lf 778267) (lf 1080971125838446656) (lf 8707908128071660404772) (lf 778267)) (node (lf 50033081278475) (lf 927837185984806956) (lf 50033081278475) (lf 50033081278475)) (node (lf 1941613) (lf 1004418174752014344) (lf 1941613) (lf 1941613))) (node (node (lf 9739988966106397196292) (lf 3260753) (lf 8707529810309797806088) (lf 9739988966106397196292)) (node (lf 15637733541) (lf 9297843639466133225488) (lf 1062964968028782640) (lf 15637733541)) (node (lf 64327672045589) (lf 113261375242286) (lf 64327672045589) (lf 64327672045589)) (node (lf 16443662515) (lf 891794096455729172) (lf 16443662515) (lf 16443662515))) (node (node (lf 18143082815497) (lf 3244411) (lf 76971183046668) (lf 18143082815497)) (node (lf 7718002739) (lf 123154966773776) (lf 990907372917112912) (lf 7718002739)) (node (lf 139103053766813) (lf 9150512907644345892928) (lf 139103053766813) (lf 139103053766813)) (node (lf 114248065300118170422165562) (lf 1004411579695415334) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 12282159239) (lf 107212853379100) (lf 945837291111645204) (lf 12282159239)) (node (lf 16980074653) (lf 10201235480) (lf 16980074653) (lf 16980074653)) (node (lf 15638241445) (lf 981902372551442516) (lf 15638241445) (lf 15638241445)) (node (lf 8658034801) (lf 909824987639660594) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1204363) (lf 3375413) (lf 1099000918181838922) (lf 1204363)) (node (lf 1826967) (lf 16107462768) (lf 93463857463338) (lf 1826967)) (node (lf 44535523139655) (lf 12482723884) (lf 44535523139655) (lf 44535523139655)) (node (lf 1957999) (lf 1004392886252634124) (lf 1957999) (lf 1957999))) (node (node (lf 5033271307) (lf 3359067) (lf 1062924286098276360) (lf 5033271307)) (node (lf 1053944579064422562) (lf 837748699420786704) (lf 8707908135768241799218) (lf 1053944579064422562)) (node (lf 135804116164807) (lf 9298239972726016966702) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104933028069) (lf 1062954525352886292) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 87970662154376) (lf 89619861700624) (lf 8560199054298754662412) (lf 87970662154376)) (node (lf 3825508373) (lf 8855401004873196158992) (lf 3825508373) (lf 3825508373)) (node (lf 1827023) (lf 9150593972437638709312) (lf 1827023) (lf 1827023)) (node (lf 114852675792889672658419804) (lf 882798991828877354) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10805780629) (lf 10939433004) (lf 1044916484390387732) (lf 10805780629)) (node (lf 1564847) (lf 8043744270026546003992) (lf 1564847) (lf 1564847)) (node (lf 16577798375) (lf 9150593986731289870426) (lf 16577798375) (lf 16577798375)) (node (lf 3162371) (lf 122608700391480) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 1062972121699680338) (lf 4630814725)) (node (lf 10805813393) (lf 117660831105108) (lf 97860293378096) (lf 10805813393)) (node (lf 62127843434513) (lf 16107044908) (lf 62127843434513) (lf 62127843434513)) (node (lf 8855513644349823500462) (lf 1004411577950584844) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 80999653353768227677749252) (lf 3162467) (lf 9003001974662858768392) (lf 80999653353768227677749252)) (node (lf 11068532859376786243596) (lf 8264925050528321617936) (lf 134148203872312) (lf 11068532859376786243596)) (node (lf 67626072694859) (lf 927841584434233398) (lf 67626072694859) (lf 67626072694859)) (node (lf 16577880279) (lf 122606552809508) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161436819) (lf 981891930814890000) (lf 738671708118220820) (lf 14161436819)) (node (lf 135801968418983) (lf 783709901133545496) (lf 135801968418983) (lf 135801968418983)) (node (lf 843811) (lf 16643981396) (lf 843811) (lf 843811)) (node (lf 16980549853) (lf 14965735472) (lf 16980549853) (lf 16980549853))) (node (node (lf 14698111115) (lf 11678277678) (lf 801730896981262372) (lf 14698111115)) (node (lf 1459221260487139394) (lf 1080949679992438812) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16175145191) (lf 127558314950719) (lf 16175145191) (lf 16175145191)) (node (lf 3293453) (lf 891820484734795844) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4764803079) (lf 3227975) (lf 1099008064269221996) (lf 4764803079)) (node (lf 1466531) (lf 1117015863829921888) (lf 891820483057057840) (lf 1466531)) (node (lf 102158438020456222074355730) (lf 1117015860944044076) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1153054011731837160) (lf 1004392886789505044) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5301723143) (lf 3408241) (lf 7231862344203410636812) (lf 5301723143)) (node (lf 35737416622125) (lf 837748701165731856) (lf 9003002007648207601732) (lf 35737416622125)) (node (lf 53332555817045) (lf 123157785346106) (lf 53332555817045) (lf 53332555817045)) (node (lf 13872528070710125199416) (lf 990882084351082532) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 702645114753925252) (lf 963859940656201752) (lf 909808493555744788) (lf 702645114753925252)) (node (lf 66524816023577) (lf 8855220865286147522584) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990819) (lf 138555109113976) (lf 1990819) (lf 1990819)) (node (lf 2056439) (lf 120952655151152) (lf 2056439) (lf 2056439))) (node (node (lf 14832345243) (lf 1080963977066709046) (lf 90165322645540) (lf 14832345243)) (node (lf 13893165191) (lf 117658213859356) (lf 13893165191) (lf 13893165191)) (node (lf 7315742763) (lf 122604673695752) (lf 7315742763) (lf 7315742763)) (node (lf 3440925) (lf 1098986074036666436) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 155659) (lf 3391789) (lf 1099000917913403462) (lf 155659)) (node (lf 86441664369572614215221262) (lf 13826023502) (lf 882796790993518630) (lf 86441664369572614215221262)) (node (lf 12175256455500754599946) (lf 1080959575597105196) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13429734148749317144620) (lf 1044909887320743944) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1188963496839159812) (lf 3195219) (lf 6567779555349635563528) (lf 1188963496839159812)) (node (lf 15570616484) (lf 6862891436130552741904) (lf 1098999263142838320) (lf 15570616484)) (node (lf 12544308438262509764628) (lf 131953073193006) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16846315699) (lf 1004413777510744084) (lf 16846315699) (lf 16846315699))) (node (node (lf 44533509398537) (lf 3441021) (lf 1098955282677366796) (lf 44533509398537)) (node (lf 133603213598867) (lf 927820693713305616) (lf 9003002015344788996178) (lf 133603213598867)) (node (lf 1135030266232520860) (lf 1008911876090396736) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980598971) (lf 1004423674323501094) (lf 16980598971) (lf 16980598971))) (node (node (lf 1253401) (lf 1135014318951071772) (lf 1098959680723943444) (lf 1253401)) (node (lf 138551351525532) (lf 131951596797976) (lf 138551351525532) (lf 138551351525532)) (node (lf 16443547845) (lf 1080983764853276756) (lf 16443547845) (lf 16443547845)) (node (lf 8657969217) (lf 1004418177570586674) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1597587) (lf 3522869) (lf 127556167467088) (lf 1597587)) (node (lf 1318945) (lf 16644595832) (lf 1098971775351783466) (lf 1318945)) (node (lf 100949364644900102929432590) (lf 105558753935404) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584210991) (lf 76972189679628) (lf 7584210991) (lf 7584210991))) (node (node (lf 9597722763) (lf 3539291) (lf 74772159856648) (lf 9597722763)) (node (lf 26941055131685) (lf 79170474704912) (lf 107757508788280) (lf 26941055131685)) (node (lf 15101255833) (lf 105565330604086) (lf 15101255833) (lf 15101255833)) (node (lf 136355885498596) (lf 1098959680724262932) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 3422724115) (lf 878301992559493136) (lf 1098955282677628940) (lf 3422724115)) (node (lf 1387139474911428628) (lf 8855446040869469945872) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 12987084341976450695248) (lf 9298276011418640646208) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 14020102025498824900700) (lf 909820589593149482) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 1269787) (lf 119859854393388) (lf 8707809040083765051412) (lf 1269787)) (node (lf 11806492703664705503264) (lf 8855419023669752184856) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 16040911015) (lf 9298276029010826690656) (lf 16040911015) (lf 16040911015)) (node (lf 3227907) (lf 12818448440) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221568645) (lf 3473729) (lf 1099000918718709842) (lf 13221568645)) (node (lf 12953329817) (lf 123158389325908) (lf 1044932977064558640) (lf 12953329817)) (node (lf 1513271052884099088) (lf 1008919572671741996) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 62129856913489) (lf 1004418175020449804) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 86321394720907) (lf 3342691) (lf 6272559594774731063308) (lf 86321394720907)) (node (lf 91277957943850287122169870) (lf 6863008529720864587792) (lf 1098999263142838328) (lf 91277957943850287122169870)) (node (lf 104576584825608357357895706) (lf 1080963973643927606) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577650871) (lf 891817740586237988) (lf 16577650871) (lf 16577650871))) (node (node (lf 46730922074131) (lf 1080953530431176720) (lf 8707601874500905631764) (lf 46730922074131)) (node (lf 1107989974220161174) (lf 927825091356885016) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1892581) (lf 131955757547606) (lf 1892581) (lf 1892581)) (node (lf 1056887) (lf 108864469516336) (lf 1056887) (lf 1056887))) (node (node (lf 51129237069837) (lf 963877534318641198) (lf 909817289648767012) (lf 51129237069837)) (node (lf 11953940565910645915652) (lf 8264925057125391384604) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136905372803301) (lf 630578720997998600) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522833) (lf 107764957970500) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9597689991) (lf 3162443) (lf 6051162634893771505672) (lf 9597689991)) (node (lf 125355399856260) (lf 5756068777307456864272) (lf 990899676335603760) (lf 125355399856260)) (node (lf 981902380672499858) (lf 7084369475098456277038) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 140753663541480) (lf 1004396185324437524) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 11745239183) (lf 3506545) (lf 8707601870102859120652) (lf 11745239183)) (node (lf 62126769446959) (lf 7600923328666862616592) (lf 1044943972181082182) (lf 62126769446959)) (node (lf 51133398294557) (lf 9150666026733141884986) (lf 51133398294557) (lf 51133398294557)) (node (lf 141303956283625) (lf 1044957720103157796) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 85772108734596) (lf 1008913529116033048) (lf 1044916484390125588) (lf 85772108734596)) (node (lf 67623924949019) (lf 819738700702728216) (lf 67623924949019) (lf 67623924949019)) (node (lf 7852597349) (lf 1080977167783460942) (lf 7852597349) (lf 7852597349)) (node (lf 2023663) (lf 129755190755376) (lf 2023663) (lf 2023663))) (node (node (lf 14832378013) (lf 13087752250) (lf 1098968476816965668) (lf 14832378013)) (node (lf 15637995717) (lf 136349911810076) (lf 15637995717) (lf 15637995717)) (node (lf 8255266859) (lf 122604673761288) (lf 8255266859) (lf 8255266859)) (node (lf 3359007) (lf 1004413780866187334) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138821) (lf 3359023) (lf 990902975072010314) (lf 1138821)) (node (lf 1564833) (lf 14362632278) (lf 1098969576328527910) (lf 1564833)) (node (lf 129207314800843) (lf 12214255660) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104396091627) (lf 1098983321566609416) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10268778629) (lf 3391829) (lf 9002749773083725561864) (lf 10268778629)) (node (lf 15570600072) (lf 702640712344371216) (lf 97861904039986) (lf 15570600072)) (node (lf 12618104422856248672326) (lf 1080959575597416494) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 68727597867123) (lf 945837291984273428) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 82209907429036952849072136) (lf 3383707) (lf 891789696731381772) (lf 82209907429036952849072136)) (node (lf 1089973376418857106) (lf 8855364976076177129488) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1826911) (lf 8043744292016778559552) (lf 1826911) (lf 1826911)) (node (lf 16846250171) (lf 1098969576328912934) (lf 16846250171) (lf 16846250171))) (node (node (lf 10330428900450345598996) (lf 107214597963820) (lf 8707745989688981749780) (lf 10330428900450345598996)) (node (lf 1564735) (lf 7896134288639582126104) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 1135030259721961556) (lf 1892455) (lf 1892455)) (node (lf 17249050849) (lf 1044957721042681906) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1409359877) (lf 3506487) (lf 129757338239056) (lf 1409359877)) (node (lf 6509830173) (lf 113262784577614) (lf 93463857528874) (lf 6509830173)) (node (lf 131405532684431) (lf 1080969471201902636) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194343) (lf 1004400582834143244) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476787339) (lf 3318163) (lf 9002893888271801679880) (lf 11476787339)) (node (lf 59926403964965) (lf 1116971880478507024) (lf 1062957271447273528) (lf 59926403964965)) (node (lf 1843353) (lf 8855301946572114755638) (lf 1843353) (lf 1843353)) (node (lf 8121147507) (lf 860280998322323492) (lf 8121147507) (lf 8121147507))) (node (node (lf 10134659219) (lf 864770297789153296) (lf 9003056020057410568204) (lf 10134659219)) (node (lf 1499191) (lf 9298239956233342550032) (lf 1499191) (lf 1499191)) (node (lf 12987084341976450596896) (lf 123159127523406) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 16980599005) (lf 1044957720505810986) (lf 16980599005) (lf 16980599005))) (node (node (lf 6107389979) (lf 123158389325868) (lf 9003056024455457079316) (lf 6107389979)) (node (lf 581699) (lf 783712100156801052) (lf 581699) (lf 581699)) (node (lf 66528037642343) (lf 122606687084582) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326211) (lf 127556167467064) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074183301) (lf 3178821) (lf 1062972122370768988) (lf 11074183301)) (node (lf 15101075617) (lf 1080981571400237142) (lf 108856349229104) (lf 15101075617)) (node (lf 50033618231379) (lf 123151745450028) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129722499121) (lf 1044957718492545036) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 79174300680324) (lf 3309929) (lf 666609716033650700) (lf 79174300680324)) (node (lf 131403384971431) (lf 819734302656217104) (lf 9002902928456405270596) (lf 131403384971431)) (node (lf 138003407855819) (lf 8855446061760190873654) (lf 138003407855819) (lf 138003407855819)) (node (lf 66528440295481) (lf 909817291058266148) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 46731190542357) (lf 1135014318145765392) (lf 765693303735009300) (lf 46731190542357)) (node (lf 3825655833) (lf 1008889885857513496) (lf 3825655833) (lf 3825655833)) (node (lf 1876131) (lf 131956025983066) (lf 1876131) (lf 1876131)) (node (lf 1007711) (lf 111057050353712) (lf 1007711) (lf 1007711))) (node (node (lf 10477894764999764770828) (lf 1135014320159031342) (lf 1062939679261065252) (lf 10477894764999764770828)) (node (lf 56630687948871) (lf 8855256896282189807644) (lf 56630687948871) (lf 56630687948871)) (node (lf 16712016101) (lf 1004384089891045384) (lf 16712016101) (lf 16712016101)) (node (lf 3408153) (lf 990899676537126980) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208351879) (lf 3293515) (lf 8559919828922833928200) (lf 11208351879)) (node (lf 10847144912192639614982) (lf 6862873421732043227152) (lf 1062958370958917680) (lf 10847144912192639614982)) (node (lf 51132995625029) (lf 9150422825756193669166) (lf 51132995625029) (lf 51132995625029)) (node (lf 7852679219) (lf 860285395295158292) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745222791) (lf 3375481) (lf 765688906225369100) (lf 11745222791)) (node (lf 62125695672337) (lf 8265006115321614434320) (lf 9002956972751445442630) (lf 62125695672337)) (node (lf 68725987057693) (lf 119859653066816) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153058410315284712) (lf 1098983323445657636) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 5838659603) (lf 878297595318222876) (lf 7231925398996240449556) (lf 5838659603)) (node (lf 11585104751532957843482) (lf 102264782405656) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7315693637) (lf 8265105228598277226574) (lf 7315693637) (lf 7315693637)) (node (lf 1958079) (lf 134155384815664) (lf 1958079) (lf 1958079))) (node (node (lf 14832345229) (lf 1080971125435793466) (lf 8707745998485074772004) (lf 14832345229)) (node (lf 15637995657) (lf 981870486714220572) (lf 15637995657) (lf 15637995657)) (node (lf 15906726091) (lf 891817738707189768) (lf 15906726091) (lf 15906726091)) (node (lf 3522847) (lf 945864779774967878) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1138823) (lf 3522863) (lf 1062960575552520266) (lf 1138823)) (node (lf 1564827) (lf 15033172003) (lf 801734195516145706) (lf 1564827)) (node (lf 1053955576127045770) (lf 981884780365135916) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 131957302051044) (lf 666609717040283660) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1187977) (lf 3408215) (lf 801715503818473480) (lf 1187977)) (node (lf 90068884532266470469812234) (lf 9150287701274697891856) (lf 9002902918560800620594) (lf 90068884532266470469812234)) (node (lf 16577650899) (lf 9150548926545760272430) (lf 16577650899) (lf 16577650899)) (node (lf 8121131093) (lf 1044940126843371540) (lf 8121131093) (lf 8121131093))) (node (node (lf 720655664502898824) (lf 3506559) (lf 1062926485121597452) (lf 720655664502898824)) (node (lf 7852204083) (lf 1008885487811330064) (lf 7852204083) (lf 7852204083)) (node (lf 778319) (lf 8265123235300205346880) (lf 778319) (lf 778319)) (node (lf 68727732019293) (lf 860285396771553322) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 84122774184073) (lf 1335340) (lf 7748542319452104507412) (lf 84122774184073)) (node (lf 516143) (lf 1008889885857841176) (lf 516143) (lf 516143)) (node (lf 7047274535) (lf 8265123247394833252438) (lf 7047274535) (lf 7047274535)) (node (lf 17249018049) (lf 1098983324385181746) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 2483134469) (lf 3440955) (lf 1004423677276291154) (lf 2483134469)) (node (lf 4362346513) (lf 1008919579315667022) (lf 1098971775351849002) (lf 4362346513)) (node (lf 1071978770998018190) (lf 688172) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040943791) (lf 882782499154460684) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624500363) (lf 3473761) (lf 1062924286098538504) (lf 13624500363)) (node (lf 59926672416781) (lf 7084333429808762830864) (lf 1062960569982206008) (lf 59926672416781)) (node (lf 67626206978131) (lf 119858981978166) (lf 67626206978131) (lf 67626206978131)) (node (lf 16712130803) (lf 122606552743972) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013723795) (lf 927831143100301328) (lf 6567779561946705330196) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 7084252369413516525592) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 876645) (lf 14362001492) (lf 876645) (lf 876645)) (node (lf 17249050861) (lf 1098983323848310826) (lf 17249050861) (lf 17249050861))) (node (node (lf 12550643867) (lf 136352529055788) (lf 765702101975515172) (lf 12550643867)) (node (lf 1630403) (lf 927827290380140572) (lf 1630403) (lf 1630403)) (node (lf 1621361843598311524) (lf 122608834625599) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3260681) (lf 134153237332024) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1105927) (lf 3293509) (lf 1062977070374420584) (lf 1105927)) (node (lf 417827) (lf 1080983770423492698) (lf 120952453529648) (lf 417827)) (node (lf 50033618214931) (lf 1008923970718318636) (lf 50033618214931) (lf 50033618214931)) (node (lf 111225898279995991999184944) (lf 1098955282677751820) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 1171471) (lf 3244397) (lf 9002677717688710758412) (lf 1171471)) (node (lf 1071961176664260774) (lf 9150404794865009737744) (lf 1044942872669454404) (lf 1071961176664260774)) (node (lf 9224371956933029675162) (lf 9298276005921082507318) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 113643749955258445950943288) (lf 945860936114782244) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 83418980732527781374738436) (lf 864780748853870616) (lf 801722100888240148) (lf 83418980732527781374738436)) (node (lf 66524279136281) (lf 6862972505321892069400) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990891) (lf 136354475212896) (lf 1990891) (lf 1990891)) (node (lf 2105591) (lf 14965932080) (lf 2105591) (lf 2105591))) (node (node (lf 10478164982626875768844) (lf 927848737836482614) (lf 801730898994544676) (lf 10478164982626875768844)) (node (lf 12027664488512300269574) (lf 8265006121918684200988) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1974505) (lf 1004393985495842824) (lf 1974505) (lf 1974505)) (node (lf 3522841) (lf 1044957722250641476) (lf 3522841) (lf 3522841)))) (node (node (node (lf 7305658333200028598407) (lf 3490127) (lf 666607514862911496) (lf 7305658333200028598407)) (node (lf 12282290311) (lf 684626313834856464) (lf 127550328799280) (lf 12282290311)) (node (lf 46734814781461) (lf 8265006131814288850990) (lf 46734814781461) (lf 46734814781461)) (node (lf 7718199347) (lf 882810540257738772) (lf 7718199347) (lf 7718199347))) (node (node (lf 1187857) (lf 3506553) (lf 9002776796880513089548) (lf 1187857)) (node (lf 11216124835161333678096) (lf 113259361976336) (lf 1098989367538090058) (lf 11216124835161333678096)) (node (lf 12839492374438441861148) (lf 138551351017536) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8389615707) (lf 1004400584578973734) (lf 8389615707) (lf 8389615707))) (node (node (lf 12282175639) (lf 10940022812) (lf 882786895388934164) (lf 12282175639)) (node (lf 16845856939) (lf 8265006119719660945432) (lf 16845856939) (lf 16845856939)) (node (lf 6778560549) (lf 9298167932724164952142) (lf 6778560549) (lf 6778560549)) (node (lf 8658067577) (lf 1004410480989077554) (lf 8658067577) (lf 8658067577))) (node (node (lf 270351) (lf 1008911876090232867) (lf 1098968476817162276) (lf 270351)) (node (lf 1908873) (lf 9150666010240467468316) (lf 1908873) (lf 1908873)) (node (lf 16846250187) (lf 1004413776705437704) (lf 16846250187) (lf 16846250187)) (node (lf 3309861) (lf 1044943978019749958) (lf 3309861) (lf 3309861)))))))
set_option maxRecDepth 524288 in
private def p38177 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf4aa29c6170c3215a20e3c1c702dd51463bd82db0459513e03e85b307d5513607b80f300610f361da83cca8970e94362817f069d512628c87910a6511c61e18470a88f13d4a155445874e03bc9af5443846a06c40ec48a989024b8a44fc7890a3a47cc22b88a71152245c48688b9113e14cc0fe8498a8831e2427a9437287f08dca1ec8c503b21fb642a87eca857090ca1551f3836e1c1422b84cca3e3027412681aca29345248f8914308f647ca29bc5190a6d50ee31b86350ad150e645e88fb91fa23eaa1bc519046e13d42994d219a22346c22b8d20a5cf46cc973847f261d50d63af87670e9511c63488470a8673ac4827847f1fd550c6939917308fe4a22238c14708e150be5f784f51abd50b63ca939f283a15a2a15c5190f2214cc9d483aea853084410d81aca84f086411381aca84b016c1e95423827a11caa10c5250a4212eaa0fc5230a4a11b2a0ec5b10b5e1deaa0dc245035950661788c82a2970f0c09e8470a29350648a4847722955066242847f24014e7e3ca939ea82f0f0c23854158b3a019c2df808b2827235c3e0c8b70f8150468929129084e44ba96bd2d725b6109c970540f81c20b42a06c603017e0aaaa05c77f0d361caa171c3a705c509be130859104dd50262b885bea80f190c31f856887930ed41e4429f84ba029414f4809857220221d9c7a5076550161ac8b90a80715c41e6540184c20d3c1415073a0e642840859102a0e704340879072a7ff015c0b24d659aae35942748d5ca7fb1e0439553fb87461a0c3438380a7f301041e753f784ba02b414f53f384c24fca1e7c577079d20262bb85e7076a09740528041053e20241e7485f916e217a9fac5910d554fce029826ea7e316243a286aaa7df1d1c35653ed90c21f4e42387d2a7d705740ec53e98b0216ac9de443d8a4203c421e53e78c5e0e7c17880e1059d4f960778122a7c718bc3048660a7c31e141d653df8a321e342248534a7bb0ed42bb83caa7b7042c5835385814a4e129ecd3bd0f261dea9ebc3bf0a4e14941f553b784aa4eda9eac0ad0539049e62286091ac10486093821502414f4e078811ea7a3051c23a433f873a0cfa043c03b0796021c9e7c7bb10b14e961cc93a4a79b00ec1e553cb84ba097c91853c9816a10729e3c525030a00c40dd822ca78b11242218afea787212440bc917102d4f0610b8229023d4efe45d87e5921a1f929dec70b0e1215a29ddcbbd09d6310a9dcc253276f03bc09240dd8bf6191a06cc0d9002e03729dac0b5083d4ece1d0879f07654ec61d083b2a75f081408a4079877e094c092807901e20faa9adc52701f64d6a9d6c0b508414eae2c085f70c3d4ea642888c1918623029d3c25302494e9612183b0a7471c140db8374a7430e8c38b939f8c6a1dea9cec25707654e6e348814706294e66077825302394e5e34085690d821aba9bec54d26fa184a9cac5a300da0f8a9c9d32d272302243fd87bb920a1eea9c7c63b0cd94e363ca874aa717237c3fe5389913a245c3ea53878e4a184a9c2c0350216032a9c1c7490c414e06157932ca6ff15349bec8db1206231a9bdc5e50c1d4de61be822ca6ef0f2c9bac61326e3216c46fc8f511bd046e0f6811b01a520269b88808a6e71b3c0c5834e90df21bc9b8c90310ad09ae020825d056a15fc13541a5834a067c116536f8af6011424483cea6db1a3c38c8316a6d708dc10785330fde245c45c47d191c61f429b4c4cf041e22a448687f0a6cf1ba4377877aa6cb1f7446188fea6c7085410982e30ede0d429afc63b05c51bd61ce81730d760d043728831122e23da0b7c70d09bd05a60b7801902d11bb605980d28ce31bb437a877a8c2b0f049af46118c2a14fc308466b8cd61d8433853618bca184a9afc603017e107a9aec5410b7904e609c813704594d6e322843c85c30e9c170534d8a4e1914220533584ce4cd2004c00900064d329acc527087921ae45b886a90ef21dc4045357920621ba431c59326911ea63d48862800f001c000859f04e9202e1de880aa6ab240c404535390ca21c2449c18104591ec63d88892a6a3002400088d38b3a0f823d6c7ad11a54d3e2df85430d4521963d68864a69b1794208534b8f6a203243bc90311b5202e2c783d285bb0e9c16e47b58f6a21da402c805120a202a401c90310054d26130826ea68f167c2df47cb917e189647687ca830b06140c480308c4318942a88620a68b061c0c18030a68705f40bd8030a6831c340e084dea67f03841768116997319b42c0866e970720ec48b8908875f0e641d74b7582760c52359c0c502211ab635985530d592dae5ba8b8306ca0d645b54b8396ea32e41ab8b8296eb0d8c1aa836116e948b687e90f5058248b287ec2bd05760abc87e533da1c6475c15c91baa677098c16a82a4a41348248ec82bf21e14ce616082bd221d4cde32d865725a14cd609d868706294cce2b786db0d454c9e0df81bd264d4cc613180250aba0a0a997c48308ee4b2a996c25904d54cae131855b06160a0a994ca1d08ae28624e2d325140e24e417889c4a64b4c944ea82ed12a54c8e99189fca64f04ec0188565062d4c9617782f912554c8e4e482ef14514c863b28763263f01dc03d822ca63b0bbc17c8acaa63701541e9531980a205b298bd317263200d401c90cca6334c5c83e803f20d94c5e01b803d008641ba98ac2430759) (ReplayFast.packedGroup 6 0x22fc10286250229536e35e81790935536604d824d0239535e0bf834ea9ab43a487c82af220d534e00c8314a9a30bb407094cca99f014406a54cd875e527c08a430f8e26070c1878380a997027c9db54c98fca1fc2489c72d0fdb1fb448954c78bbe4e72a62c09f0241530e2ef866aa98303c409254bf858243e2a5ec1b70e0a0dda3f4c1db0fd20452a5dc17f06a152e6154838087ef03c421f866f07ee0492a5bd4750a694ebe9d781daa96b527c1d754b38496142429d549b83821382a45c3f50249521e11b949a923f522c33048e58e02247c317829b11ca205c41d9487059d52c60e4871909c152be1f2843aa95b055c0ec54ab86ee0a6417054a9846a5282a53d49d294b2144a51c8c10a6d52863c783aea93f1f34428484f81de0b82409c3af058e204c427549d8f220ebaa4dd3df29334efc0ed549781de51faa4ac1b103b5524e05a80daa9231c34270548f90a623c2a46c7e50fad522ea408536a9131f744285487840a0ddaa42c62328b1520e0d986ff08ae1332a40c8c111dd51fe31d82e0a8fb1914170547b8c660b423f4c6250fd151e63d8885ca8ef1bfc26654758e5a51ce47988baa8a31f2c08b43b387420ecaa16c85111825122a07c85f0fe5500e931922124aa202488153e98f6e22e29f1c3eb080101c612493b080df01bc038822c8f671ecc3f953e1849e4ec29eac20f11991f3e08a86610f9e23c29e6c6390ccd4e7e0718116a73b18e4337538788fa458a838d071214e0ae484c53858dda034c07982dca70323ac33053778c760b7a9b5c1470d220c5a9b1c015004205b29a7c26328594cfe1d39450a64f14649b55315876a4dda8f9c56f269d227e35c889e810f0ed4043492180724e4a299c7890a65247e3c093e2923b15d49c346f586be1bd248dc267264d1ace11986b29233146c8f949178076500a48ac70b273d24361cf940e9217098c9f4490587324f821e7c3b5079d240e1da93cc91fb17c49ea48f585724e12476c21726c5234e3d0939c91870edc469411b8092046a45bc57327010ec61cc83b0859f0e7c167429d84ba0a7220ac3b9082922b611f933e8a6b146429a43dd876e0f721f1c3b707c50d061ce834084ef096c13b427384b609ca13ac25b04e90b461cf82d088230ee42084343873a0d0a169c39f05a521561cc9314875b0e641d643ab87320eaa1e5c3b507950f1e1da83c688c70eec23143df876e0f7a1f0c3b707c111861dd846088cf0eec23344cf8a36133a216c51f08591fbe42a87ee90a72154429484590aa211241cc855107120be42a882e903f215440f481590aa20523efc8550fbd1f3e42a87ce841f230c107489b9186226a3f5c8c30fd521fe461887e908f230c45647cd91861f323eec8c30fb9004e4238012904b211c4124801908e20023e4c8470f911f0e42387c28f6722dc3d94889916e22223e3c8b70f8d23ae47688ea90fb23b443e481b91da206a409c8ed1025226647e8898905723f441548a191fa2282479c90d1215225e4868896907b243441e4829921a20a2407c90d101d232648b88c88f6f245c3db48a7922e229a44ec917113921e648b88789077245c41d4831922e20c2471c8e311e522d647188b48e0f23d438341b991ea06e2459c8f51165221647a888490e723d4439482391ea208a3e2c8f50f89220e48288828fef240c3fb47a792061e9a446c90311191d6e48e875a920f24843ad48cf92321d6a466c91f0eb5232e48d875a919324543ad4707920e1c1a2a6c8cb0a99231e464854c8fef231c2a647f5919e15323f9c8cd0a99083e3fa820e8fdf1fdc10747e18fe6083a3dbc7ef041d06e63f081b880271edc00947b38f66004a3d7c7af00251eae3d580128f4f1e9c009547180b20f4a1b9c39b06e50dd61cd837486ef0e6c1bb44cd8a36133224bc51d092d126628e84988937147424d44318a3e10c2217c51f085d103e1dc840e88270ee4209440d87721032232c3bb08c951be28c85328a5f146429745318a3214c2a2ac3bd28a9071e29181c6a893090ca24416f8a4605ba1d9c25707654c6e1de931aa84b0ef4a1254238786508a9efc24127bd4e963c893a4a7ef17c49fb546d84a64f929e4c3c127914f4634893d0a75b0f049d6536f876a4dba9b6c26726d94e8e1cd93a2a76b0f049da5395876e4e529afc3a726bd4d06283934085bf0e9c16f42e5874e0b92220c52708810a9613282a48553099415442a784ca0a9aa35c3c12635136e29184da87a70ef41e944238782108a20ec3c10839106e1e0841a96eb099c5ba443b8a4e10ea21cc527087110fe293843e869b0e941a64351874a0d421a9c3a506a511b61e1846c87030e8c1c0428384c60a0a155c26505554cee05b933a8623099c188431584ce0c5223ac3c308e911be1e1846e89531494254434b874a0d2a1a7c3a5069d0c6613383188627099c189431784ce0c5a156c26505590fae1df83ea883f0f0420f442187821082239c3c308e5138e29184e289bf148c26f44dd8a461372270c52309c114ee290853aa89f0efca27541f8786507aa06c26528194e6e133939aa6e70e949b9546980b2202aa33c63b0cdd51960cb9463917a1f6647e87d88fe31fc4107546189e650aaa2fc1e30459517602283cca8b74fb41e648a39186228a41ac8fd1069516631d8668a8af093409245b18b6216ac37b54558b16)) (q (ReplayFast.packedGroup 6 0x7c406a56278ff21ffc3fe93570f8e237c20880cb088e183aa96d52d03b1589605387ff0f8e0332b11c59d07b9588626893ac8c1b194c306561f8b1e4c6ab0ec8372c371f740cb5619874a0e9c1d08c6f06be2d82b0bc3a3074a051c3488318ac2b34ac1af8cb6903f207c483561387460e9cb005611874a0e8478acc3906b63092780c3a3074e542a77ec6530c1d3ace0f8838a9cd33acc7348f0107460e9418e832b1e2a3bf4b07c687062557ce2c693f29d673acc1d183a107153aceb0783a32be63acc02b876d0eca0e849a4858d03ea1d2c1c6560fabe63accb06c05704dd582e05280ccac1315dc98a55f3abe63bf418d8f00ac0f1a14b02c5830d5d580e0f99318ac0302cc15255ff8b3a57f603383e2abf71674a0455f9893a452aafbc13d02d557d62c7804eabe70e8c1d283132ae61a1c734832d1e29013e02783d2abe31d141c655ef87361c0446455ed90622122af5c04729df0f1ca77932cabd3099413182deabcf090c1208aeeabcb1e8c9f055e38f361a3e2ee86688d171a3c345472d8e021cb2af0d2c7065a479aaefc7a12bbb095429d55db8ebe1dbc33455d98d7205d424d556f89d21bfc3c182372ade5442abcc24101c655e429b43c980ca00ec04593cf0791575e35c81750f1208f40cb87d50fba227447f849b0dca0f542da8400abab072438c84deaae31e0cab855d381d603b4018549fa93e0ec2ae8c1b10e020dd2ab1c2572ac5573e3c184e90a69573635e81790681572e12993b2ab930e0ca7955c78536543aae2c1750d721262ae1d4730e5d244e27b86091225570629b95bb10722312adfc0b301b5526611b81b309d65264a3755bd86be0512addc35f02e61aec1a055b9ab720b0415f91d4ab73442c15e90ecab6f56dc88182bd21c956de16082bf239156d688f82bb23d956ce9039291057644d2093c1271ab956c6304872eab5f062c25455ad847a066aad5c6b90dc156a60b98175183905160b995a4828305140a0822ca40b0afc90255a7972613dc5a055a58f1253e611e94f8ab47005400f80daab4308ec3c283610759567e1d181bf045954c6282853aa93b03e431c95309ae335c42228b229a0f2bec2228d06868b4cac1a24ce9a96652746af8ce91b03110c69d4ce999d2358a58ccb191b562cd42228d8096332c6422484471af92c6659884431631567632280fb087d566e15a8ebaaacf05e4ab354bd853652f2acbc1eb02714d7e059935eaa9f553c1e5549d99d252ccaca824729bd4d7e2fc82a899d31e54a6395970712091c3ca935f29660e1c6748d5f1a76324467e8c49048618cc074829b05ce52749e182ceab33090ca4e5597a9661e546af8b0b088a531c69d55959616357c2248d62ab270d5456f55918d0e1aba9d7c1b309de4faa3e5c2330f9a1fac9d7411581c608cc22295110f960452ac7c1790d7a083c41b833ea9db0904a768116a7d314640ba93e90a6d04160d8839b046604140eb810302121f843ec8192820b1f9c3f187d90f6e04140c9557faafe07141885585ab0a358aac6c5890d55562e0328276aad31914ab4558985ba088c1a9557fa73655fc18955878c020aaaac2c71b0c42312417b86090d5a351c3509294ab0707641018192ab03055411881d8aabf1c040d883752abe0762abfc68f09bd4db63b3936d069d55f616e82a1268955ee184944caaf310b443ec87d117d55de18193a2aaeb13cc11e9570aae704ec1885571a8de55bea39872aaadb038c0708c92a96f1e0ca5b556ba89a0b8a26ec3c307821372ab4c0fb05c5559e35e833eaacb4d6ca06947ca91b52340eb47cf8f0208cc30480c50f9d558e3d2853aaac34ec43af87612aad557e3f58842aabb18bc138890c922706c4380891303b553263ec87e0a8eb53240ec53818c120bdc224878327be51d445f87552701556e2b883ca8fdb1fb439544cd83661332aaac27905be0b743b79554aab310bc216859d2a2b5454209555784f20b8caaac22306a151f607d947caaa7032caa8c7c910c1553e2df954d8f5a2162aa5c08104e255262da8294aa8f027c092550d84965432a2ac05528a95516025806f0061550e1f28438aa8351cca37553f843a0492a9ec7d92a7721341d855398aa2157c3575537809a54d62c69348aa67228445e553187ce10faa97c3af03b654b63f58850a9671e5ca59552b8f425382a94c0810801549e44e88b90a6d4f1e06893c6837706ec0de8030868b0d1418a55258a6e518c0ce551b8b1e1aba9f3c62f01c222e445f88170c4a23ac9f3951b0229548e30988e18f922382a90c5df0cd1547e363877aaa3b18cc216468b8d161deaa8dc2b90cc1546602b9348aa2f1eb43fd55158f6a1fcaa89c0570359544627b87830a69543e0d8870106ed54363d0853aaa1717e4153535f8c7603bc337935f024943e615d90f89127149444955098f4619baa83c8f3109554160b1816100614d7e144935eaa0709e41a8822326bd540614d8376a9ff21fc46654fd9196228424d54fb8f4a4f82a55c0df040a52aaa7cc53728c6066aa3ac78d28ea4f7aa7bc08129eb09c414854f385ba0b8c31f82aaa9e31f9445d8530a9df200443054ed8f9614daa75c09b049a5364a74c2230359539e1d694890335521e27b9486a9cb1c6427154e38c7653862ef866ea9bf027ca6054dd813e4ee2a43c23708920bdc06293df290e) (q (ReplayFast.packedGroup 6 0xa0c2cb8dd32a261b4caa74307860e235a6e9cfa91e8a38e40338ef0844b0a146f582250b224d2414280571ba63cfc18e8de8844b0a146f582250eca085c1d2877307421bdc70b8f811fb658cc1428df72812235c42f83cd0912402ab19c28500660114805cdd32692154c805831f1bd158b63e188d9050a58b4019803b1bee09bc7c09408aa27089410b83a507424d247edd51316d53e3614180152691383682d82851fb6383401d8f8d2c5b1f0c7ffc86107953e36b188fff050a3834033803b0eca1dccb16859101161bdc0c78f8cac5b58c47ff82851c1a019c01d8fb701160644a8c8e9ea7971564311506787460e941d382a72c5a0a9282dd0671fb615dc82d857b1d0a4182833c56b0ae215bc825cfa526923a4402b831d1cfd0c163fa8305209615cc2b88ec8a0973f6c2bf8eea860b1fd41828e68a05f20d43f050298eee1d943374edb8b123b6a80fc55f0c35402e1d183a502760c62802c1752b563fd69b281969fe30be41788c7a9f9f19242de43978b121d0c3544305872e0c127ddc7450d593e361d283a116d63eda7c5c06701153e0670b86db1bd53bc608480889db7186c700c55f0d550e5e1d183a11e7e0e5c70095f11fcd0e5e79f83971d823b141d183a1063e57c477b439787460e841cb8edb063657c47df4edb9e7e3e7c742c3a3074257c21cbc0471e7e58c41918f811f2a3d0c1cb87ff0ff6217c3d683cd0d3e57ea1cbc8b71e023c7a182c3051e7e38041cb8eeb19570c8c7ca43979e7e58c47428ecf1de23b0433b8cab072e3762742cf3f2c620c8c0238f811f323e2c99682bd1e8538067648db586463dea1cbc03b1b6a167412f83b5072e380476a8edb1d6e179c3fb885727b932ae34a87770eca1dcc1d383a10cd23aec76286f70ca61b6c6528d2b013e0bb459a4305860a3a146554f8580ce06440454e85ac620e8c1d38e851d223cfc7608f99008e3e142ac8f8b265a0adc7c64f8b8b3a1fec3d685bd0ca63d0a7c2c04707460e941d38283003e01cc6f48f39265a0adcb1a4f3f87460e941d383130622156c01082829d230e8c1d28fe72c1e3dea742c3a3074a3e04b07900a99570e8c1d290612c1e3e52182c3051fb632ac7754de181660ab2655c04720b63dac15e8f308cf3029406543058cf23a14182831b1f490c16182831b1f750c161828de1008e37dc6558e909e5b215c1e54de19db6011c7968de1056e3cc2796c047074a0e9c03982830ab23cb4798d32d060e1ffa182c047076a37dc12f85e5060a0c1c3f94df7ac620e941d385970b3a0a0c0398df699571db41d18777074a0e9c79685590c0a0a0c00f82a4860f217c1e5430587460e94183830519553cb61d183a7057a0adc1538f1a9d0b58c43bb8765074e0e847678ef10b3a19a475d86530b7a235446f8e851daa179467d8c8f05ce183a742cedb1d6e179c159860e8cf358c41d183a10cf23f147679005008e0f2c4308801265a0c841608e851d66390a33cc3971e5a3b246da8ef11c0219e476a4e018076167403383b704be17941e5885710c221643d487f70f86380233cc03b1b6a167403383b704be0e5c76d8eb70bce3cc446b87f30b7a16fc33f867d0cf21e1c32588cd11460f2c42b88610f521f0c1f195c501153ce63ff8f3190be240a796c59d00ce00e47968fe11e621fe43ff87fb0f521f043d688c3011216f42238fce9e630e8c1d0932d064239fc1c582c103e238f2796c90300721674033886110b21f0c40087ad01124cb42de831b05ee3d1276dc3a3074e180c05f82ac9d234cb43fd8f550f5a3a2e32985bc9c031eb446183e30cfe19f433c808b0b7a16fc31695c50f0e379645188cc8feb39a4b1883a3074a0e9c3fa854f0ad615442a985930b0a163c2c5828300be007c0108073055a0c646f28e01201641847cf8ef720ce3cfc1db859d04be00e42f382b7265a1fe43d487f707c619fc2489417209538061d183a506320e9c1568e011f023b047ca8f1f1f320edc2ce82590072179c15b932d0ff21ea43fb83e30cea3e12700ce8b1c020c8c7754e01876e19dc12f83a3074e0ab42ce8e910f521fdc70088c31e7210942f2841f1e593a4646885bd06463bc43288eda9c0316741db8e009d170c8c7674e018f521fdc46185f10bce109420f901e9bcb385c6ec83231bd137362f387f68feb0fe43fa83fb1c1a38043bb876507a601549e08dcd1bca19bc32d810d16112c0e00c83d28feb39a4b18877704520e941d3843f0fea0f4c00a80170506156420f47f59cd258c41148777087e0fe4581849101021db41d1821f074a0e9ca1283d3002a005c00c803300b2015414193c10ab2156c2cb82ad0632505cb1984e31d16029c1dc8ff100ce58fc74893cb205e40a476d8f311f1604c400985730be219fc3fa4ff19fe23fd40858b0108ae2c12a51d4a3106d2c0e0408e692c620e8c3bb8229074a0e9ca1283d3002a006402c805507f20a0c21f93c10ab60c64b198b03095658f2b1fc10b084e2bfab1ec7770eca0e9c1d0866f2c7a2b045838b09278a2bb41778f5a96072c0cb1ec10902163d6ab1dc7b110d14e4e08482bb272558e628f80e9041d58de53a835d14f158d61528f1e9f1b0a9c78f4f858922505c7c64e8b9d163b541908f84ac67387471983211c4558c61d283a72c5f16cc03e8282ac5b1564b15c01f05054eb62fb93acac53) (ReplayFast.packedGroup 6 0x7d428653eda7da057a699cd332cff1dd43b1866eacfb1dd43b18668acf751a47ef567988364072b39d4390a5d34ce29085251a9a59cc29285272062110c6995677891211fc8329665208559d63e287bcace714946a753df8f1a11249ef94810cc559c604e811eacdf157c311566d8a4a148c33986751c9e59ae09e8474aca7594c72b56698e86142ab33c5250a46598a9ffc13b27fd5996342941eacc704f4237566187864f42b2ec1f50a1d594eb2e8571079621643d696532cc2388471d86d30db639849f88687063a38dab30d65d0ae20f2c42c87ad2ca6148429286d310c21f0cb3084baacbf597c72356618a4a149c0c781a91ba23e2c0458e4700ca597ea278e28acbb011c0228e271c42596e2c69518acb3148c29396578bee106ab2ac5210a461d2428556538ae2149429395fb1c8e513c9a38e288e5f1e0c3974e958bca15dc74a565184c60984147564f8a3213cc34c853328721b82847d54d0b7942060368274a097029c825507da1020c8c192907ca1034204196908eac4f029c2f29626ac9b0de4a06564b88c600341f1537fa6fe56bab24c7f92659590622a84e52c81591e1bc82aaac8b12d46a356438e1a136ab20c4db2c7f12f46a0563d8bf2188ab1ac5f90c3d58ce3658568ac6315cc996562d8bee107ab14c603084158662b68fa92a2e4cb2b08c50b03821452af8c50b0a2a57ae0e084e2ab5f1944307558b8b3e019413a552f86f20c5aa89c0a70bca10429b0c59d00ce0f8283ac4652c76230a7cfc5e705720a7a7ccc59f2b153e462ce85be9e3f1b3cad74ee5807e00e483a4e3980a205b401380da9c6738cc18d8e389dab51e41e64ead89a2508a73fc78b1c3b0eb472e86e08ef31de41568e1d1ef60c8473f4e6d804e035a70ec779055a39b471983211c3939b67368ead1cee12142448f911daa3e7a756c321063639ea753c2352a5d39b6b098ea71e3e0c847364ea79d4e3ab473b832d1f3d3ab6753832306423ab2753c57f008e0e8c1d08ee5079a21844009361056e0e343a28ea69dcb3b9419083a3074257c47cc4ec5826a3b129b0c57f008e4cb2772c2b71dbf15fcaf54ed587460e840fb8747071d3b1633f84649d8358e44664eb78b121ac2759d6131e49398e3c586e10762397642989009c031e2c1d84779855a1de47624de18aa23802675c4bd08c91de671187791cc632561d183a11d651de618e8ec0855b378472e8e232c2e0e8c1d283a707420c44ab98313004e157c34382ad1d6e0e3476f8ec91cc611fc3b683a30ef21d941d383a1071607dc9a08ee50e964eb476a84bd19d6325414d8c549cbb0e8c1d293930626154c9b093f31cb94d861d183a50626154c9c5936106564fcc70e536187460e94189855327e638e2748c80304e937861808de10afe15f47484de1a7164d846f0951327263972a89d361271637841968e1c9bc3544c6f054ef804e035274ac3cd26e2183a6f0c3a3074a0c4cb0b8e9527263ab423e8e710abe37847368047055e53baa89c327271639ec1d183a5065a583c7df539387460e94b07408580ca0644042538b87460e94ab94de187460e9c6f0536186020e8c1d295731d224d4e1968e7ea0b70b04996491d8bce2472825c4bd08253f162ce80670b7a022422383e08633009c18c4fafa716183a7d4c59d1e7f19442de4ef7819a13c49b04ef1a82616f2767c7ef114a5712734c65b0b790026213800926a64d42640c2e905e63202721c59d0b79385e33781230cb6043458b4dd9a6a61042406c80d0f8e582a3fac685282d0c161ad8c00844b39a43fa8225050e0a241828e171c863b3c778804700763762778c3a5074e16ac1418021002a0a241438f3f1dee0e9499a8ec11bb20e8c114821702da07c408e8ef115ca0c0c5694f3f874a0e9c2d582830042017c00a82890afe0c6c79f8de91e8605b40f893931c653e060f880da9d9f390c70b8305074a0a1c7648fe7266a0c6c7bd4e43860a390c193831b1e7e39da721c2871cc60c7479f8ec09c2f0c1414482872c62385c721857b06523b3c6ec8e63007606442448f8b1e434f3c1e64e17860a0a1c70b8e4386523b2270bc3a5074e16ac141801f00be005414482871c2e390c24183291dc9390e2bd8e431c1a03fcb1483291de33aec0848e229c870ca46ec4e17874a0e9c2d58283004200546f54e0d80760f349e780889bd707d40b643059f4a0e941d38f45051237ac1438ec5008e16ac141805f0afe383499683050ffd383615790671e410c163e08089021e3eba112c7f51cd208941824df790d61fca6e9c03b10c221643e187ad01160d7ca0442259c1a416c142963120ce08947d28fc51be2019c6e988d70f8237dc01980570116064473f4df79e4a3d247d287770eca1dcc1378fe70dee1b6c9a4858d1fc219a432982b318d5374eb188fc50b3a3e9482d85bf0db63f9c2c8904a844b58c41d283a72c5a089401d8df71c2e3ea46e98067011203fc06b801f0506153c9a44e17ac6258b41128df700760e941d38ef11f02385c045808f00be04241418e432017153c9f94e178eca0e943b983a11c2d3e063b2877300ce3e2c0448f8104de1bda7c0c18f074a0e847c096111fb70d7c1b38c149f030e9c1d082f305d258646414ef180761d941d2877307423d3c7c58e17831e09bc37b8b6a9bef00ecb188285074a0e9c00a805304da)))) (q (q (ReplayFast.packedGroup 6 0x59d404440a981523f7c83284cf28d23a8a295c7470a15133e0548fdf20ca1934afa8e1103223ee2054d0652cca410c2908523015259dc23b8ea320a61d1cb2e40a9a0ca133c0548045008e5a6c75144cfa0ca15ac2bb905f07b71d14b3786b0836b1d1435840a9a0ca5994821864d031e0f344308801015204a409881351d463e5c343831702d6014402b8e571dde09acb5440a9ad9a0f3442b8a4b198e400c83296652086148429180a9036a13042649053203a5ab49ba41b58c9a292c2908525031e12ec7dc81b5084e40c20dac64d047a22343d490652cca410c1dd8dc70a2e4074b5d8f3704ba039c0da84630a8619cc33f83e31f2e0f6c33d806b26d10f6e832852509ca13a42758d8b17ea1a9c1c3831702765a0a0dac3bb08ba5b3a054c3cd10ae292c66390030c9a4194292885b11be4d5c3d488612cca410c1dd85230a4e35a451a8175092640c41ed87a707c2028c2a085a10152107480e40a9836a193411e90652cca410c1dd8dc70a2e131c25e80a920a61fbcb34890720be1e343c1860a87b74194b3290430a4e14946b4849308ba19340ba8a35047a0eec6e3851700d20f6c3fb85e32cf21fbc10788c5115e133c25e85e520a651bc82f87830e8635ca267c7031b8e145c80e84cf2d7614ac79b85eb119959e62918527099259e2b65c06d0b460f82663d0650a4a19347dc82270ee2149ca2783f51e220d447089031032201947068ea3088a4cd4b658cc69497419429085250c9a3ee4b3290430776089c3b885230a4e36346c48d6d1496117c22e96cf2006513c1a8835719995b3e291852707b20f5c3d387f70146101c2f1842320395a9e292852308de507c010967b8ab64f5a57fc10b15fd2c4629285230a4e2c4422b8b12a7db50e437240a9815201a4208854b00254f7e45087e0a0cb19340c787630ee21bdca104d91a8ca51ba326d3ed203a5b3c2f28d911fbe193482993df208612f423b96a72cf6419433a8465001e0014209886f079d59ee9ef90430c9a59eab53c5e511221ec4439885d0826000c1e756a58d0e59c609d952ea7bf193482996cf1b223f7c292852307864f447cb96671d460114242812f079e21843e9815f03aa0c941908e5720ca5a547774d3380ea4f5a326c4e52d9e181c3ba87630a4a148c81886672ce25b4432696a52d9e36447ef96a71a66117c22e93df1c225b5c42b83cf008a06a475156d7ad9e36447ef857727da40742f283b90a4a149c9ab8411084e400ca2780751e224f5c12d85970fed4f7eb678d911fbe15dc9f6901d0bca0ee429285270076240c42b93570822109c801944f1e22096c03287a68c9b59c4b678d911fbe15dc9f6901d2d4e1484293800b080e35b46b7864d0cae4f7c5878087013a3842b38d6cf1b223f7c2bb93ed203a1794b538d332cee3a8cb33904308ae06a4708803b1206215c43093570f86104c005808a9b233644b3896d58a42148c0fb850cace31dd4b6786070ec6199c81896d5208634ccb6b845727da407411585210432149cb388d6d1b26109c22390032db22c7ab38c7752d9e181c3b1866720625b548218d332dae115c9f6901d2d4e08ac10c9671084e110c222900316425b661f8811eace308ac10c85271ade1124b388b0eadaf4fb480e85230a4e0fb480190312da7109c69a56d18a4e148c6b585211b1a1dd43b190310cce5b426c8d6d520865b4c83296cf0c0e4fb480e876b0ec6148c829874b08f212f43928d90adab148c292846f283e154c58156d38b1e5a9c0279469284d4f2e2a793caad9f149429196cf2d4b410c1e193d12cce5994b5256cfa0be5b3cb2a9052ad9f5b3c83293ed203a12f423c96ccada3110c6c756cfa0be59a4b3dd67b20a559a629085232cd159ee9f6901d097a5b3423d84772cf63a8ab66c5231a815b2e19c8f96ad93042c2138b12ad8f030c10c82210a46052c0ea81f9097a11ec5fb56c38b1651c2b60c71b2cb95afe3b59640a7db4fb4b5c9042923b0ae448e56b98a4a148c293841d0836009c2af8474a7db148c29393ed2792395a9f6d6bb1e6e4fb4751965920be5ae415c96bf20a65b04b6156c5803e5002b61d60d20ca1c9423c8c5cad834fb475196592d7e5ae43b587632d115afe9f696811d455ae6777803f2cb2417c16085792d763cdcb5c96bd8f8e1ffc99656bb8a46149c05f860308455ae601f93ed1d46596482f82c10cf25ae4708810b20615ae60d496a6ad6b1a1c18b53eda7da596482f53edad6a4fb4b518fdea7db00f409883bb08fe4fb49fc56b78e8e1442b5ac1d520a6072cb59c5210a461432b58c71b0a215abeb578bac9733148c2938b9908ae2e52b57c443175d5ab638d850aad5704c4a2dd45b02bd5aa61bc8f36ad4f34cc292852317162e1c22b9043283e11c4b3386852d4b3e5c751832520c95a8e2918527083a106c00b855107a55a862218b8ead3f14842938b9f172a110c5d040e781ca039c3d3569d91f61b92b4dd60d1ddd5a6610c82212d2f596caf981f8ad2b16449f9569386f20e32b48c6d328415a3e29285232cc15a361bc838aad17596cb44d60d0e955a1e02c816aad0b13a45c956838432088475181f927e65a0a9bac5230a4e4f2420d8615083a596472b85e30ab23cdc00f905f27ae0ae480183b70aee4dd49fc5683864e3bba5d4c5210a4a149c5cb8ba908862eaab40c5230a42) (q (ReplayFast.packedGroup 6 0x28c2072c5250a4e167c2ce8f09289e3fba034c041015215c41da96670a4a145c29380a70266370c82780690906245c072885710c221643d4880326ae1f0c3e487ad082610440e984c302ee3fe4a278f0d0b3e01947cc8275079216fc2de86bb0c5e05cc36c8f9682ef1674033842b02ee0f8a099c04108ee412c43783cc80d302a42b89667209e381c24183f5079a3fe442b935708621042007cdc717ea004402080a90ae2599c29085170a46149c2a08549001e370c80a904f014e17a42f68483079a215c42e88e30266381c0d483f51ff2124c034806b2056109c69a8d37170a1314274852d0f6e4ccc3ea819a8927599c1fa8ff90f5240544618431884e40aa099d667026604247b241778b7e022c36a86d91bca5712099c48301ca01042b883cd10c21f240e988590f5a370c28b80c9039e502470686d50db2018c9ea40e58ae2018424a400f8a9215046e38bf50022010405485710a4a145c2938477079a215c44681771b82409c2498dff01ca3b142308465001e0034099854308623c24260d44f080112560808e0c83a701040e98107019110c642b880300823e6413a859b1ba603a4ac740e59b8201042b88477079a21643d6885710061ea42a085250a2e149c38184c101ca4d847f7944f1e1201947cc8275079216fc70685bd0d7618bc0b986d90202041c9ea40e59b8211dc28b88750c62130438180410ae211dc1e6885d11c621843e48857111a1ea42a484e90d461b5436c88c9119a22e443f80e50862152c24a882c81cb07fc07285990a6d152e43f820f0a5a10b2249cbf502ee409c6e08dc700220104054857108ee0f3442e88e310ae22343d4854b0a9215041da85170e421c0c26083f51fde1d6c318882d08be124c24a80e710ea13a435186d9119a083c296901090eb14846a1482d8a921504b254599808213ac2cc475b87ea3fbc0d480811b82148428b852707ba0f8424a8069202234dc5c2852d29920652390c0410ae211dc1e688610f92215c44685230a4e119400781291a6a06a402585210a4640440b28d550396166622280c882ef371c5fa8011008202a42b88477079a215c44693570a92150405384bd081e1184232800d02ee166470d83f5201e109c81d459990b21eb443087c3008215c4a0485bd0b36022c3c38365200905de2a48bf51b8e004423b8041015215c41e68857111a12f4232846102ee04a40069357014e103c42c87ad10ba22d447188610f9215042cc87210eb650223dac01705551d6e2b883cd10c21f0c36d875b031e022c6f7475b8db614842918d552bae2e2a390c0a70a42148c040804b03521c8436a86db1aaa2e2cad28199084e1f5444e849a8e431a8c39081650396033406484fd0576111407194ec8b332fd46e3801108ee01040548571079a21643d685410b3216fa38ed61b105916662f280a90db63ef4b2d8ec68023599c0548fcd1fd63f542b78675097a11e42cc875b1b7600442f2871d2005004625e83b9209621d43da87b10fe600442324dbb8a4a149c2cf859d112b3c14a278fc88eb73f34291852707ea3f24b698fd08e3b145c6dd85e901521b5436c85ed0eb623ac2f28541007e11e425e86750ade029c38e8895111e224440087ad10e622cc99685bd081e1a6c15d84fb0886198238ec5e90a2e17b446688a3097a1184232817709360f54200459b83a6041c26780c88b333facb338fd50152166476683291f4d1666053856f08f212f433a83b91b76145c818846108ca00440bb901d209621d43da88e30fe61a8c2cc859b0b3a1c7439094fca06322444398413203b1794b2d8fe4a0073f94b2d8ecc9f2f131426193d49e5b14942938f19289e403a751d667207d371e5fa8dc7008200d401f8fd91c163ba42c9804e9b8f4164b33903f0cea02a42b79019014e3cb46e396c31fb211f429285230a4e34fc6a08d31079a117c2028ea310ad3cb6b33903f01521dd43b185250a46415c81686670ca2355c6a784571a89371e12c965b1dd1362e29285270b3e16745fbcf0f289e3ff25fac0a917ee51a46e38bf51b163f62751d35707723a8c2084d8b808202a42b89665207e029c1dc85250a46149c6c58d3f1a8234c450883cd08ba117c20288571d471e9c3fb805f07b23a8a777d3571e59362eb32903f1b1614942918c4308ae31026c5d60d1dd20b0415a9057198e3cd25facdc7014e59943b590030ae2010480e8eef0796218442d87c91b16411c2c48f37019a583477182b517ea3cca79bc5210a4613bc79b4eefacca3bbc7cb9046a03b11dcb205003acca1dac29085231faa12f4b208d5509e6356c3a28fe5188658341608ecc9fff010406687c91ffd3f7e2fc861c9f7352043304dc7acca405480c8fcd08ee371c8118f978a42148c6a08d4309d21d146a44dc7acca405480c8fcd08ee371c61f4d8b90e61f146c54bf7acca030c11582190442148c74e8e8f03f23a6425e8f9717ee11dc74195f51bae3a4c08f810b15313e5e7478e9d2cca3a6425e876b2c8214842918f3789ea355277bc4bd1d893bbe02083cd10ae218442d93570f92362e46f8d8a9d47165c9eb8ffc9caf1a1c708c13b062d371e160960d1db1362e05385e52096104c6c582c12c1a3b8a6c5c0a71ded331e2c48bf58e8a58f2525c5910c9b01349a445eb8572582caa883ce8b43148c29393c88a87148c2938d34899f) (ReplayFast.packedGroup 6 0x46007965b2be63882007c00f2cb2003c054845b019a031cb5d8e6f0ada5a8c74180410021031e066800f2d7639bc22d8e9d018e3ac43188548818f02a422d80cd001e5aec73780c71cce3a742a18549ad463a0a2a1c5910bce0ae4099856d00821a5c98a86730e361ac2066c45b018e003c2a180a92d763ae42a48ee9019a5a8c76640cd8bce0ae4052856d076a01043188efb2cce3b8c23b93f91012215c430885b06d222343e488df1cae03343098ec309e23b122a4d6bb1d725a8c2cd8ecc8a8702a422d800f2d46150cb3396bb0a92192c351859b1e651a8eb5d86750862166c7a0464bacce3f5433a84311fd51526b33856d2d7615247948dbb1faa097415c85e707764dfc7e845498ada5aec020859b0a921b4ca10818f03520f2c6f18f2310c21b6c3e18f411f16022c2c886af1e56017cb3d459b808215b4008c3cb0bce0ae40528041002115262b6854908623d022ccd54d28111526b338f33076a1484291847d27f2217447196c10d45150eb5180a90ada5aec2a485431e6a3ca41da96671e6611dc9fc885d10b2238c3d6859b0cea16622cdc0a90d6e50222ccc7250d45150e15c825d2d4602a42b696bb2cce166435b864b1faa0eec2cd88db0a863d32325c0a92d46599c2cc86b70ada192c34b86732c1a413c23b867f10123e8c1b48e108d6f02a42cf859d2c1a3cb234bc041076a179c15c825d0a9a1fdc9be87c510ae582c27c93f88c97583482c45998bce09742b68599076a18c46c5903f08fa19d4a0793f88b33179c15c825d0ada3f546dd85991fb11526b5180a90ada5aecb33960d0a923ca47ea8dbb1fb23fac12e82b90bce16661dd87250cea4df22a4d6bb080615247a086db1e45152602082b90d2e16642f382b9014a01042b685210a2e148c29393150a920f2c391871f0d6e215c430885b26aa1f2446f8f9f053a582c33c95af0c1e0e6c27884f701c2192c6bd94ff2a3916662cc90588d2f0ae402096670c6240fc33a85488c630ed4241891d26e24fe22ccc5e70da615b498a85490e3619cc9fa45498bce09742b683b50796215c42d87f711be16dc307445f8d3e366a22dc00f1d56031c77a85230a4e106c2a89518818f003c05485490b32031c755845b08be5ae4823445b8a4a149c2cf859d08b5117e31896bb0a9615cc12c85230a4e117c2f1841a8c635aec2a5803f0ae65922306c02702c9117e1dd93550fee0a7c33f867506d23e7472b906a818f16642f380a5001e5aec2a4854b018e00fc054857304b2148c29396b9083a106c7b2801f0ab24f5c7a9859d077614942918527188630f4620845f07b211743d945e990c21f2433c459b8bce4d543fb8f9f0cfe19d41b48f7f1cae3faa2ccc00f2d76031c78e454b85820ad479e4549acb2003a063c00f2cb202a429587fb0f5a15cc00780c702663a2c75540c78152031cb33852b0ffa237c3ff885f057600fc2b985230a4e5a8c20d85e31dfa415c8238fe508ee0f322a1cfe51e52179c77e40c7815214ac3fe88df0ffe1f1c15d803f0ae614842918527083a1434285841b0146072c38d85e3018e043430690368a5b04ec0b2452b807e15cc15d932c898b164ca1244938a4a148c2494497884e5b2a24acf59018608ac29282190a464044091810d09250046290852310c2216c3e48494801f0044b40800e892b237c066861303965ac2249cb211656115c593445ba012513c789443183ea148429196b6882717e415543e18b3e167412fceb5289e3b4a0e9c2430f2250b41d840119d1e004474984271d26030c054877504561d8c10c85271c2e39d20bbc2bf1ce901ae29085230a550046744801107da3a0a008c00f1d1e004429385251d12513c735825b077202a4099857100820f2c42f96551d5617940bb87f30e3619cca0f8e9908b601aa0bbc85b11be15c42f2806980d2182a035ce8f0152149c2928e89289e39ac12d8133008215c41e6885f07721fcc339885b11be21643d680690c163a542dd869705821b4c75893f51ccd01a63298e7480233a242938525289e39ac12d80a7077202a409985210a465a9c74c850b2caa1d1c7558eb10ada179433a9514801f02a45fa800f1d3a3a3c0088eb11d3a3a0c0618219044207e40348eb11d3a3a0c24196cc80d304cc241856f00820f3442e88e310ae1ea41dc8db30a4a145c29184bd09863a641e193d11cf2097c33b80690daa1b643fb85e9080a23344518177092e126403583e082ef148429285271aee13ac5f941338a4a149c2cf859d1cd6513c74440698cee148410c86a30e3613a42788bfd27660e52008c0a900223a6425e8e93018608ac10c85230a4e0fb41fd8e891bae047cb644011877a029c1dc85250a464f4473c941f08de097c2ad85530252008402793d71bae3a247498035084e019c3d5886526c1003e5fa80c30456148410c85230a4e371c007966700220fb41fd811f00d240ac7fc8e07084e042c5878b1509ce2c4a034cbf51b8e003c008806908f240ec061822b04320fb41fd900f023e386c072c42702162c42034cbf51b8e5afc008c0a9204e01a400886db1f5901a63b187710ded00468139667202a11e4061822b0a42149410c85270976365480881a9023e35c2007cdc717ea02a43b587632cce00441da85710082003c0349015204e11dc33a83cd10ae03943fb82591db2596c3a590230e4a))) (q (ReplayFast.packedGroup 6 0x34ce3dc87a926c2109cb5190149a430f8429085231dd240fc705902d0ae6019c44a87b90f861ea446c936107c616f422b84431aa92ea65d49059090240fa5d4c48708f6413a5cac3bd0a4a148c9e89665172a121c5cecefb17330c847d14b959dd241641918f92912b3ed47058597806e3e122a2c7630a4214943b894270dee12ea12fcb9d04be15142b8889500b615ac1e945458b6a2e7412f85450b2e2e54008814b1b161d8c29085250ee2148c7f9967f1a42509c0c884bb17521bdcb328dc108ae5abc5cc4b95973a097c2628895076a15146c5891710b21eb41f085210a4a2e5469984ba972b15142da8b9d04be00440a594268b2f16d45ce825f002215146c596a71b820eec2cb8f2d0b222e546c7801500b64f5c44a855b122e21643d68db70d5d363e5ce825f0b6a00442cb8f2d0b222e54b538dc1077615146c5803707a6225448b886110b21f0c3d68db72842063c357855b1b1d36de1f08d338da650225cad6a71b8211fc6dd4597ad4e37042da8b9d04be004424096a71b820efc69985b5173a097c00885970a8a362c01b8db70a2e0eec6e386d30daa50840c783ed112a2e5448b4dc78a8a362c1f085bf11ae217c48b8dbb87da225212fc5250a4e097a5fec8d9100258c25cec5b51b76003c0998bfd173a348244ac5250a4e22525cec05106362e746e1c1f11b7f04ec0b64597826204bc6df8dc10d222e722a2c3f50b6a3c1c2cb8545050a3b4c6e1813305024cd4690831b1739370e1fa8f07050a36ec7694dbf8a4a148c094813108ea37026d9c1f1299d165e1fa85969a67149429186750cee37049e88b9c8b2f165c7698f2d065234822cbc2851e0d15166998f070a8a0a1476945458a8a2e742da8dbb001e36cc09945459a663c1c690828506363b4a1f0c5970b3e16742a28d8b1a660f846e38d2087c3167c2ce85451b163c1c6dd828507c136ee1938d20973b14942938dc2972b215c430888d0fa61f0c231846502be06cc047808b0466018c03093df093515162ce859f044e14943b885270b6a34846df8f2d0a8a004409983e10636371ca2783510a8f4cd477f45458b3a167c69080810296509c0c8859d0b3e36fc7968dcd1b7600ec6db853d0a8a151c29085230a4e5994a108dc10da611fc09883cd173e2e545ce885710c2216407387d30f861eb40af808b0b8606cc27580630f1a4c9a6e6c59d0b3e0fb46908dbf1e5a163c6e38327284a0f826e3c59d0b3e16d4007801102662ff41f0831b11b63e0a6dfc5b506520cac6e34db78a4a149c6df944f1b6d371e00883e09b873e0ca278efe9b8314942938f0d289e3fe26d9c8db17f9363e9eb805f0115362e29285271bf6513c6ef4d218a4a149c7d5944f1e052ff629285272cbd2fd602881f102c92c4e2af85530c452c46059964687c3149429383e0937302cc154491dacce3ecc18d8f8f11b704ec43ac1f1263120b61dc8133001e1a8c7dd84b90f5707c40b447238f8621b2390c4b91c7605ac18d813b1c6d1c7e23b963e8d47594c72043b9a8d204ce008800f01523884733871f1d5604cc2b994551d06011c1e588590f5a218440085890f5639bc45b8e7482673ac43518523001e388438f8eab275a3a3c1dc80a90022399c2b9825902663a4c3908e830b161c8c46387ad1cea1f1e2b98e688f5715cc09985f91f9e187a391c71f1d561dd43b185e30cde187a390c6a30a464eb474783b90ae6096409980470796215c3fb85e30be239bc05982ab06460de473c471f801e388429185270e46004473382590e3e02a42b9800f1c421c84749475b808e0f2a390c75b02663ac435183b90a9a237c328860b0e4a5b5474e471f8152004473385730e42163c38f8e828eb717942f38e8f2d7639ba390c0111cce003c71080a90e424c6c7414723a7923a3a390c5730e3f011c1e5886110024cb4066c2bd1ce9004606696d500211a8e29285230cea19dc74c96611cf11a5e00880cd03e65aca066c011001e388405482270ec61dc471d869706a238a421886f71cc2033436d86a31c8d1c0e71596bb1c951a8e2188e612cce393c02b86a319a20ce471b86d9827637aa351c47d07da3902066c3d51c7602a434b8e290b3e096c0668e5b0ada599c72783bb0ec61dc437b8e610db659b4a10818f03521a8c2df96a311a2392c35bc5e50fed1a5e2938525289e391c0668e5b01521dd43b18219276219a41428e310ca616742b696671c9e0eec11585250432148c6e8811d00ce3a2c46887a907c61a5c0348e2b1a42124cb5d82f31c9617944dc87f68d2f599c727852308ba11646c740cdaca65b0c720406984ba15b46e640118ed61d8c00880692d1201a4008800f019a583434b46a39cb639046e88e470ada00eca0a46978d2e1d8c10c8e6103e24ec41ca46978ec608649d886a30e4a1a5c72d46a39ca61a5e0f883948c970c541c040cd80d20044066459b86c215260cb8543a9120eb222dd68f1ec903363ba87630cd2015c054877104de1bdc0668f771e8e1b6c6b340cd84321d8c9d880cd0ca641ac7de86db18da0bd469740cd819a14842918d64819b415c7b490591f6a194c36d8db0818f408c25e904680d3004400780a90ed61d8c29285230a4e38840998eab1d3a15b40638eb10e961c949e48e8f077217945188a331ab612f474c93d11cf219dc2a688df00d1031e00796951c41) (q (ReplayFast.packedGroup 6 0x1f4e07184470c5a10ba3e8c0b305551efe3b087690e951c863cf93e08a8f09540914545848a53ac04d80d1019e12569a181ac892708dc0ec448b84821114ae7445d846e076a204c23529290ee617a82f9156509663c495aa82bf109c69c41518f1208f4a9395c4823f0cb41928ec2808704c467540098b6a054408f80091fca20b408f815102be3b341938fa68013054408f8fd102a2057c08f8ecd04be148c29385b50086003c0998e411f4e096400493c91f990966b0c82b706363ca4b528f7e808705440af811f1d9a097c0219619057a3d3208fc3b904b2163cafa815f2cca047c76e83271f61047e072825f0456086498d811f0812109cb5187750ec614842da8e4b202a042c58f84430cde1252204c3e10a42149c9b08d6d161e1ea4085844911a2389c2b985bc877316d41dc43e389721aba12cc5b507725994afa8e070b1e0f4c02a8dd100d65a8c70596c71bfd057eb32822b0a42086429385b50022052c072815f2bea509cb3f942104b20f8c7038e031bce049432d84931ade11146c943e38b6a00440c88fb31f6208ac10c8f47024a196c087849284b308ac10c8ba12d3e4ecc0928f5f16fa0be453f415f8b6a0044072859102a25994009825f1faa04c41428df5006e3e9c0c88f850f7e1f440af93f31c82075412c8fd882a310240a885b50a8a22542a387210a8a10241f181510ae20f84072804502620f3443088590fa61eb419385bf08ba122a390c5210a4a003c0998e27009606a439084ba912b15c42da803b112a003c099882d1c4e396c79c932d06360adc71b96a51c55225601d825f0ae203947908f848a8f16d46e88ddd064e003a2a2c40907c6054412f857100260f842da8011050a03940228131079a218442c87d30f861eb47c285bf1ba21b4c9f7889503aa122e1b2815e88bb148429181cb2d6e389c0ea8ee888b30de41a7440982a215c42da8409008e38ec00780e5079a2184400852b1e8d10260a88e3b002616d400780e51d8e10241428dee88130f842b885b5001e00f41e688590f5a16fc369814b0102509ca1043e382a2097c2b896650d2a004c1f085b51c9e003c01e80e5079a215c43088590f521f0c40087ad081216fc2de878708b23b8c1428e0700ce3e2c1f195c52b56227447b44598a563d92204c5b5001e00f412f857101ca0f3443087c3002600f47c28e07064e0a14771415184be054420480450ae203941e688590f5a599400983e108b2117470382851dc61f1c815445d8ae20f3442c87ad10c21f0c42b87a91f8a40aa22cd6651ec910262da80110266599c48e8ee282a316d40a8840908b204cc4168ef51f7a0c6c46d8f9c88b310240a880450ae203941e688590f5a0f842df85bd0da619242118ef5064e3ef2211c58927e21d1480f440982a2097c2b880130b6a00440728045079a21843e182852be638547c28fbc878b1e24a4c415184be15c41f085b502a200440728045079a21643d685bd1f52194c7af415184be15c41f085b502a20f140998045079a21643d685bd0ca63afc1938f46878b15c41e283c710b21eb47d48edc878b15c41f08047079a218442c87c310021eb499685bf057a1b4ca10818f03523e2c6f341518b6a039423b813300a205442188fb50636370c7c9415188623ba2009c5b5002600440998eb502a23c641948f0282a3089c3b88f0306a20c6c2a3401388463c641e2867300261b4c35785911d6a0c9c781401380263c142b880e504be16d40a883cd10b21eb4afd43c581ca004c78285b502a215c41e68857111a0f142048f0d08ca21843e985210a46122c0af81cb08b211742878f0e8917039412f80131e0a16d40a88571079a21643d6818f28421b4cafd445d81ca004c78285b502a215c41e68857111a0f142048f0d08ca108c78c84590e8e3c3a22cc0e50a4213ac6a1442386563c0a009c4091e1a0f14072825f0a46149c21195f51bbe3c2c01b96a31e12109c0098d6b0ada12f478996551e1d004e03383b707c214942918527084e28d46b48d6b26c2117443688650026102c463442388123c34072825f076e0f842938f190ade19d478596a31e12109c51a83fb1bbe108c9b085e31bed108e01b825f00ce102478686750ade0f1407283b707c2148c2938a3526c235ac43688650026231c051840b08463c22204c5250a460f0c9e88eff2cca0c9478c43c58a4a148c098812f1e1a598477f4151808a011c0088eb481cb03940a883c5064e3e9cb32847f1f650f160a880e5078a0cb47f543c582a203940a585250a461224a1983c327a22e620a8c0e50b6a05441e28ecd09123bea1e2c14b08120f1478244098296122478c83c5850a15120a8c3c501ca097cb328fd51dc63c342b88045050a3ecc0a58e07284e05421e2c0e504be11fc23d84811d9a3c147f58fd9050a096612c856d2cd23f9212ccdf5006e052ca138fa702a350840c886d32829039612f81510b26154ca0f858f17525b541fd80e482a3013c12f85250a4650945ca931b01ca2c0c23740e581ca381c240806b1c3503960a593172d460f14115821902a2389c76c8ee3023e039476e415180ce13941db83e104b215cc0ad8f8b282a1ee43e186d30f5223649b083e30b7a1ae43c3832d064e054437087a711fe226c24584590fee10249f79026972b2e54690847b1dc6381c815803900ce34cc04581911f65) (ReplayFast.packedGroup 6 0x36a9f3c5d91e554f7e53882f1168d47ee60082f115493cae8fd8f2b240d47ee32b865323f54f5e0848aaaa7a33f1404d8b4b05de2d1a22ec1b108b94f0e615938585de30129bfd5bb2bda0eb29becc3905de0d6c608827918494dd61ae8b48a6d3400c04d8b5aa6831f7443f842f03fe065a7e8c2550aa2153c9db8fd0a64f0df405d94f29f470df415546558caa311a788c3ad2d3a21325bac23b206d19567888b750b0e16443b0876f0cae1bdc99383b327624074109824f049209b432a934114e20bc45a392c306b23e8c5a446558caa195c55b85ed18ce2d6c5e4815526d20d5c7d18c24a6d3462c7e7911d02123b72993cb750cae3c442c3932720124b0a9a0c36525854cfe615933385de3022993c5870b221dbc3b086f718914c5e1ac836318294c56051841ea61b07d40b452fd81660b72953c4b7186945e612382551789423e0aa9065a8ca14da82fcb4b05f229c282dc53702b65192815c385062d407e0cb820303ad403e2cf85bc9f63090c81b4f1196ea194c6234b758b0e16443b0876f1e221bdc9688b7518d60d8c1b28c3727c22d625bac58725a21644989855504da2dd418f832b254e46d409d95d310ea53640b2824702452dd62c3859126261dbc3b086f725a2154c7d89135203e4ec49f0821316ea0d44142900f219204241b28a7096eb0c7c19592a716ea46d280fd00320130d8c6154fb18ede1d8437b8ff31f613f2612480d89f634c4c801869f1f572abc17c8c2e9e231d847888fab203a30dc2c885870ede1d8437b900918d53eae2c885870ede1d8437b8c6b156a3eac040804d050a3ec47e48c3707664ec49f08c6504262d641a883651846447c08695bc9f932ad41b1911f021a3f227d8c7611f6230dc804c36320564b527d5cab50b0e16443b787610dee31ac2a9826d1b6e407c80486db1f55407e55a8761203e3ec69d893e103da2d647e78fb1178d407e61b901f1e713c4e789905384460472821d3b91fa140eea2493a910a940de3c894a510a940c6a098088a0571a7c62c5023a76a4bf2788cf11013e3c44090876f0b0e16443b086f71e22407432d855300a636dc7e49022a03f1da43b0901ea0471da43b08c3905de304480fc27905ae1c1c3a581f70716192e32580daa03b094c9d84f118b0e16443b787610dee196432d8f7f07664ec49f0821304923c44040828506a23f245e48c6716b630940aa83571db93c463b085910b0e3c447bf93e10ede1bdc32d8db71f92403a808c0671ea5403e55b85ed16b609e46128357201342c4084911ea00730e47fcc2f9156d3ec61b2815523193c462c385910ede1d8437b80531e220a147f98fb09f934b1436d930c9f631da43b08fc51f621d2c0fb93849f63196c7d88fc926193c463b0859100a6154c6db8f111fe74ec40f680d89e231da43b08fc504f20b5c383874b03ee034c1c5864b804e02c4325470785ae1da43ba87610ede0e341ca81bf03da3c4499f45ed956e0bc4608454d8bda1c1c2a64fefa25a042485f4fe598260bc455c4fd1a982191a7e7c1f129de05927e6c2f915553f267e4869b156d3f2634d95849e233c441c04fc59f8a0bc41778aa89f8b300c17c8aa29f7707dc06c4fb198760be455c4faba27204248654fa983163e8e13c83509f33028414b4f9784f252ea7c2c15b17813c4e2a8854f0eee3c4c08e8b9901de191a7bfcf7f15553e0e35d86e49ea700ec7a94f7f85f230aa7afc44518a13d4e0448f4da79e240a474d4390a6d197632e86e511f623a27a0c0ef05b923ae45f88eb0cb93cfe1b18361166a026c5d94f3d956a3ce61768c0e9e673cb469582e719493cb617a82eb19053cae32d91fc9e530b5c3234f2181de091c0924f1d8166035a77fc8311dfd3c4e108821d02393c4609f83149e1f012406b4f0d8b3e3c2e2de88d111ae200c42f800707953c2684783ca9e0f091c08e4f0591923bfe47b86e09dfb007c1544ee585ae0a9a76ec23d2a493b4e11e93e89d8b0bdc9f34ebf847e533275ac5fb084133ae11f8cea9c670ab47194e958ada3cfa745c77f2c9d3a262b68e8a9ceb1114abc434580f60d12737d5b92b6539a63c095b09cc31e0caba4e47847e53424b4c23712d1390601f905a808711ec0214e378ae25172718c041079938ae2b68fa89c530e7cb1c4e2189de520a299c5190a65385e3c486f48eb715fc3ad4dd38572374a690c7a32761061e0c38d209c2b00e4b184e078c7210fa701c0471dc937fe12595309bf708dca884df7876a4fe248bc3b5122d23f612e88fc91a70e8446948558f22215234bc14b0d2d37ae29193408027004c7884de7842208740914de5871a378e1ca81bf0701377e2b889029bbb0154a494dd78b264fca6e9c0a50bce0a726e8c4d10841373602b8dea9b8f04e40b64dc3809606a40b54dc18b4a169c3bd4dbb8d760cfa6dbc28d0b0e0a526c7c5052a19362e05980af05c135ae0e084de9a67086c10981f89a4309fc1a84ceb85da0eac9e1890c97bb167c13a4ba997520c8419692a2975346ac191917897431a2c18b4b998a4e03c41164b958476065a5bec263077e16cc9de496989d651ba4b3c96712d215a2459c235047e08ec537489191662242581cb0302ba05545be4b03967e056c5ee4a35847208f4598491d88ae13bc8d648db86060cca44dc66f052218dc14148958c7a15a2416c2f52951))))) (q (q (q (ReplayFast.packedGroup 6 0x1ff49aa88231efe43ec2f391269fdf15442a7864705920ea42b5907927f24cb43fe88231fde0bea7bfc2c905ae0bec6e98109213539be1348f7f057a0aec2ec93151cdd56e60868aaaa26b44d498ac65b22593a4674887f8a0ef4cb4720803920ed449e6e988fd053a4c548935079807200fc83c5023985a0be45564ff3a0461d847f955b38bb256c61348296a0470b6c3b09023057a0abc3f386452b6256e402480d901ae02ccad955b9ab62408c3f3864505b60abc15e85d904d21d8414882d701b256ce7dd81ed248a14eca9355b1a046560e17b92fb85ea2bb2811d023188e3f1405080490bb2035c97e941525853cc60238f30a0470b6c62382690bb20a447e282c90c8a0b5c97d93f9204649129fcc65b27f2432297dc5510ad6195c32990bd248600e499687f926aa23f49da92faa047154485f930b007222dc3fc935511fa408a840c5a32101553660a82f915490dee0a1837aa9fb214c42a5481828211ca83ec03f2d7a19e23edc26920fa422419090aa83bb53f4270419d83ba07ec0ef411384660e740b981930faa1f6c3ec88310f6e189445e834102261d3c0e78534833306740fe8198a8e70574a2053bf846613dc6fd8655117a22ec08487d90fca560a993c20303b1364e180833296072424394470789ee37eca398e688cab13dc6fd93bf03bd0b6e3b0865505b61c1c9d882131b262c0c8709327285b15442a7876f00e60b5c772845988b20a0a786d4092a9a0f1a6c9c7612762085410993e1203a1dbc2c985910b0e0a1437b835116062f846c985510a9e4b0cad98f0d0c8e0aa405f94809e1b15ac1648b09021a447488a8f0d21e52f8653a82f715912c0e3b08b028e0f0b6c04f86550e0e0b6c5f090e10fce0b5c993c5d9051d2f8604f85870ede1d842c886f7050a01343f3812d17c24c9cadc4be18aaa154c3b788ed06a22f84a16834ca64f56c499355b98ede1d8437b8fc9258655f434f8b0905e63442ad9d119057e4b12ad8c2f505ee3cac7e8c35915a11c1e16d809f0caa0b6c7e885d90e0d55ee17a82f715e13cae17a82f715f51c1e3f3828f05ae55ec13c85531e5602841fd85950e0e1a9c564557ba3da539e15991bc9fa3027c14287e7009255ec0248f1d05b93cb641895cc9e271e2ca7342db8caa15442a787610ede0b6c78993b1203a084c1278db71e5a161c87082d71dca0aa41bc801f069e0a0a796cdb70ec21dbc14b85910dee3cb46c98fd1159209e4a77836529ff32941748b349fa30bdc1758a7504f22b2c1b28a7294eb3f441b2835914e93f4656f835715093cb62a8854f0eee1dbc16b95b11dc93c4e2ec8db70aa2153c3bb87610ede0a5c2c886f71fa23c4c109824d048e0e2ca7f8f2d1b2656c61bc96c5055153fe13c82d716d6364a7e8c7e704f20b5c7e88d93264f4c9c179835515b94c9e6958359196d364e6c9911f056248f27e8c2f505ee2b4457d83591f921a7c5784fc9a2420afc96a4d93857e0acc87b42db8ec20b6c581d3b1203a3f22545ca8b02aa29ca564cac906ca0d645b94ac999b60d5c5d942db8caa176414b85931b6e100416d84b3289e191421b94570fcf2b2417a82f705d62afa16dc2970b2636dc200807d0ede1d842c886f70186154c2a8854f0eee1da4ad882db0c8e3cb456484371fa20494581822f0426091ca00839506021f9c3a542db87aa030c3b487610c4e191413c82d705b61c1ca278b6b0e9612ac27281f7037253fc1c595b3024a08bc108838106021f9c66b8d93264e36aaad9caf920762cba796d5b305ea0bac79655b3ab660b9c1b18ca4ab672e041b28d2aab630bd417592c316d609e4796cf2d06ca2d82961d337258a194c96150ef9a8a0bd467950e1a1c243baa73c23b29cd56be67d82e7191d563e65382e9166d02ae0558b34a08702c48215585816a035aabecb3505e634aaabdc0f301ad55e68fe82bf21d155d617a82eb18f123c66a286091a91205640a88f0aaa307241c053cfa79e023a8e1c0651ea543be8e182b121dd54c60878b08a5fb03cc97e508b8566422a870c2bf0566438284bd07d212d4dfe3c5823b26fd549e584952585e6547668284451a4954568fe82b3237d544611d8f10a9ff2e0481d8bb08e3b52540ad871ca64f52540ad81730e39117e34d845e8f5f0afc86f41b985e634946828d2b0482038c2228789085e21f429b412d843a4c9c16e40abab0a36c2041c69b0efe038c28f82390dc223fc47b87dd10fe083caf788c9032e066c216812d01561bfc0aa8159010606e43d754fd839207041c954ef95060ba45b3437b86f60c5a5f0cbe1044655f25f0c7770eea1dbc116957b06a52c0e69282e719411f9e272903b17c22c0c0ef832f10561f9a640c23d29dd2b266408af905ce2b22a77c6bb02e61e24a77482f8dc220bc48054ef8a6e22f4a76c7d9106a23ec6dd8197064a1b82a68c7b9011153360d99440a93305a48d3d499234d53061818dbaa933196c32b91b4a34f46a432991a6a92b056c34f8334a9071dfc34d86e0a9030fd421d545d8d7605cc9ea54498f1250ce11e85368cab1954623542d83060c5aa12c5ed283f0d949ef5317a62e30941aa8c38a82b3f1482f827928270d5c1b08c14a7f3043c55553e783e20362821c1e501a53f3e0288fce900b15442a7904284eb201413a486b900e21ac9ca46558caa4f9a9f4c0b103ca) (ReplayFast.packedGroup 6 0x4e0c08149b58e92558a4d8c1551f0902ae633835f1841020ea0f81030b0216248e280832b8216042c680ab188e0dbe58482e9191d02ae8fd85ed21020d5c6408f3f0cb60204a7a8e168107020c6ae81030b021624ae081030a86507c8e286450106063c564836f19b605cc4d88389015526c658c8b350a322ffc0aa8105277e1f5e67783851b610dbe584860713620e0c1c4836f021e11146658d8302e61f5cad6436f8f1208f46408537195a33741b788ba9363197433ec4451a7119763c48c8102262f5a2dbc08105211536313838307122ba459987012bde1a6c58140838c8a150c3b0808327610dbe479869b0e021ca2089c23d0a6e22ec3f2815520ca3b74101810903ad020e08185890b02150cae091c5283e181c2b5822f0492044c04182f7160d020e3138c67184226d44d88c4f15662f140aa80e3088e147c35d8173073a0d943c381970cba020c3ea85b7106221e43db88c91b7610b41b781b30cfa1532089c543049208bc08185890b0257048e2941f031e181c08982f717c24f1416dc78d0c4e0b6c54f923b15bd4ad6a1f853485b71e346408a8d15aa14dc16d8155117222ec8328edd10f21f94104820302ea10bc0eb80350e45044ea0f8113212f112484b41138a32150c12481030b121604ae091c5283e163414b828f01024ad41388c25156e2f24629835701c60554089523b82e6423a8e2d41f0a86040c2c685810b121d84ae091c5052e0a3c9d88213049250b491d95e12bf753fc63555e18b1a0d9462380d92bad573eae78c64a56b0d94040858d0b121e24af0523b8bda42043c380810b1616342c085890ad60d94af0865b256a48ec8f582af1e615786af08edca38b040c2c0858d291943c68e282b121e1477e7af8ab4a12f110c556480584a6027c4024ba9975247fc8a3832523bd1c8e03395ff0e4602223edc7db212d530656e8aeb02e653023ebc69b0efe1f5c3ee88f311fe57b639487530dc1575eaeb90e5055e43daaebc2bb056246f2ae7cb2f05d232825e8ca9d05d22f4243ec87d0fa557260aa8196ab831d843b786f68bdb17b4adcc2eb05ee2b2a9c1d3832ac547ee8fd95b385d60bdc55d5081a1020bdc1788c0ca1032b1c1758ab290d721ac84050798d3e4b9a79fc1730f0e56f4ad6865b0fba23fc7c14e6f871218822a1ce6f20f2150c04f80a11e7e4b7e54182f317013cfe08185810b121d843b786f70a8641e404f87e70c8a39bc04081030ede55f4ad982f31e7e4b7c2558f1302ea2c9a96fc2f3013e0204adc817525be2c9aadcc2f3165e1e2ca9394f8a5bf0fd404f8b2f0132024c040858d0b122c8496f8add2a4e56f296fc7e70aae155413c818b06a63c7c0a3936b02b61a7c0188dc305424b7aad9ce6f19f5314622b8498981f0d9c1ad8cda8a8739bc83c81030b02162461b809f156a0bb4607809f156a02845ac808118a23194adc8bc70a8612d463545438f160d9c2a14c518c8a31443b0876f088a505437b8c6aa7134e240cd541586ce2dd216dc23d05b539bead982f905ea507c73790790102040c050905f282a56e4544878f0a8556e6a598620ab67507c61582f715d950562c68581282a0a3aa51c7e71f8939be83c81030b1a16042c487610ede39bca0f94a30dee3caaa51c2f705ea2bdc3f3864515de0204a5180a114f1528e22187e705ee0bd4ade948d15a139be83c81030b1a16042c487610ede507c7e286452046528c1dc86f71cdd53260ad8edc9cdf110c050905f1cde2dd2a51c0a120be02043b0876f186a528c37b9002a9472aa42248fc52b7a5534a46c279051d507e04f90789cdf39bc14753f982e636ea0e2c4e109b60714a0b53d195ba0bcc65b537d8f124d92977c15525dd4da6a448b94a6cb08f4ae053158f1a14da985c23d16f54bc63c6852ea5df08c4a468196a5bf457415791508cbb1e1c32e5243896e417a90ec50309c144d6a5195cca25720d41a05127986a2d2c11e8b4b186a30546168c390f1a110cae0509b8fce3f1455a8f399e7230da83cc1030b1a160414b507796962d1c1778b5896c341dc17582f516c141de5c082e716cd40d6096822ca067572406d5031a062390a475c6bb06be1b9216dc78d11d614da081c55702060b6c134809f0bb20a5a77fc69f1dfd3fce1f286469fdf53240cb4543847605542a181989eff050c1164e6f9cde4f449b4827926e912562ab8555092939be1b3937c91fb00e470a80672721040e16d82690ec23fcc2ec810321fa0a5c147942d05ae084c9d887e69047066c9b286e082070b6c7f98103188d19660c583508207040c15e82bb0bb244d22dfc1550ca9040e3b08e6f27c209a42ec81032b660a3c9d88213285a16fc32986570ad644ac9218e410ff24d546e985ef85e22aaa2dfc645226a15ac01f932d0ff61eb4adc92c32616507c2df859d07ea4bc2081c5d90aa215ac2a7864705923dfc08186570ca617bc16b912b1c821fe49aa8dd3248517be2b5912b007e39043fc87ff1006217c2b5921d21024bbc1f883cb25bd040e2a8854f0c8e0b242ec87611cde0ea4134856b0c4e0a3c1d993b105ae08bc89a803f265a1fe43fe87fb26aa208c3d682fb021a040c98592c3206a40cc9228659014a23f414e85410bde16fc36b88cd118221fc29b842d189d3dfe2a8854f0c8e0b242ec8e6f075209a42b5829105ae3fbc32990770ff2)) (q (ReplayFast.packedGroup 6 0x23b2055c4b101561dbc7d486450a5e1d849f08b5b18ce30943c6817306ae316c3e9c23d20b502ae322852f0da602aa297c52f189e111ca6e8ab28a5f110c22494dd155902ae3c3876f1f521d849f086450c4e3bfc2978b57189e308405581730d76315c34f815b0dc24d0447f452f9dfe1dbc7d486450fa614bc12980ef291514be3b093e10f0e4d945a78b5114e221f429753658f0e08f429b88bd117223ec43c956720670d7c9b295bd2a963e0a3e9ceff0f0e1d849f0864520662d3c5a8852f117221e43e9901d14e140cea6e8787047a14dc45c8879117a23ec77f808320661dbc7d48645299a09c4ab395bd01020d7caa48f82aacf2a943e98c189dff1e1c3b78fa909221d849f082c910d6559c5ab8c2101561aecadd8eff18ad559e24882c910d6020c81983d5299b1e1c3b78fa90ec24f849d8822f0426092429b84a9117611a43f294cd16a22cec9d78b54a99b4d9460d8bb9183e055ca6650338ede3ea4248876127c218fc32186450592189c4d989a30f1a26dc4ad84432ace08f4138886b247622e443c87d3085e044c06f8f850ad200747a0809f273202cc819495b92b625742b449b7937a26fc2b449a3934626942b449b3936626dc2b45567aace501c4ca936512b5559e4ae9365132d54564d389a90ad11b9e35e81790ed21dbc45088350dcd51961b1903aa83f08f40ab9465286d4a9e0ba81512b5612048324f8584ca098c7a04c13847a48ec45e88a10fb21ae40ba849b2b4a065c1ec80370111249e4d88b5102ba2cea3a7c4690a191b9e24c956708aa0c0434946e38d0a1aba297d31525e250dc11e84f316760e245ae42d38dce1d3c37141139252249c2b440838106304c041863b0a5e3e1417981132c7e0b4c25b941e9f0b020c7c28c138c72304c0894f8585a658fc08980830c7612dc5644c11956e0bb46084ac995922aca297c113010618e4609852e9a0f5784a8a452f810618ecb1f82d30a5e341c25b81129a0f507c1748c7e8a5f58fc08992a705a7044c04186390c760b4cb2782d30a5e58fc08980830c721d843b785d30cd616247c286f71a0d0b4eb29852f0226020c31d82d305ce59a42e9809b2cbe3242b34d65305a60b9c179852f0226020c31d8acb0ba659a2169c113010618e460996530a5e58fc08980830c7218ec3b086270ede174cb3682e915f62bbc07486f70d2a1644353828f15fa2bc4138878309e60b4ab36cc832cd30284b2f56538226020c31c8c132ca5597e3b0876f0dee164414b5653aca614bc08980830c76597c17684b9156d597e25c8c10aca714bcb1f8113097230e2b27d64f05e60b9c6098ac0ac9f304c9c1564b8d321caa297c113010618e4609852eac9304ec6e64f858ba6026c413c58d052d14be41396491f090b4e29788b91176205c47982d305661cbab24d63f238b0ba41738aec9f0b209cb1f8c2b05da2aaa413c113010618e44138c138a9e17448e2809d0966162ca2b840101da0faa413c0832c7e209c31d8ac118170bcc63c4827ac7e044c041863b1806174c7c283631826215434d884d11f609642598c0a8e9b0d8c7d8433186061aec198874d104e080cb23474d8662209c414883b11f20dd43a686deac8f20c46dd5641813a0482b1fc1132bca020aa05c8bd117623ec47986e10ea71d4ca055383a7062aaab1cc45509c5586e05b82a8ac331a7c6b355ed89c6086c25455e1857a578264cc69b0d423262af0d245055e47f23f8c83d0fe155065b182e716f5226e090889b2a82005400f95c3848e036a260c09f096213041485541824a03b444d54f591f623cc34d95eca9e70d8c1b28b4a8227044c04185d1238a53c62c6943f813e0a5a8e2c5d10cd543f60ad8198a13b0abc84e50e1a1fa4382730c23d1d161a643a98e608227471408980830c762aaca16caed05ce2b02a0fcaf705ce2b1a8e2c113010618ec8e292fd85e60ba463c51c58226020c31d8c869a73141ca4d4c8798560bb46024c07985a0bb46034c0d98260bb461d4bcf968e0bb45a54ac9986a0bb460641138106174c089866b0c0e186497e88d315912b662558ad895932c2c3b08071160e29ec5498b0d0d362b2232acff50dc1044e32a82e9010618e431d811311a632342228c868227195417480830c762d8c3b080710226195417480830c7603645e780c517992f3e041863b1a72234c5e74d3982aa4712089c65505d2020c089941f1a7250b2a0fc63b04924ecc6484d3984720ba42e9863b018a16fca0f8d39192150b631d92fd17a5507e31d92fd1951044e32a80830c764efc1748112a77f1d84038411382262f3291dc7890a6d195604186390caa48ec9c1c44518792c0e62d8c2909ea2c0a32ac655169903f6013802101f919563b080710caa2ef297ec5d32b82162433546558106195491dc8d3188947160b490d69f0b18643354edd988a12ac62046558106174c32a8113189634e4624411386ca1e24089465582aa08e432a8cad821232b269cc6a72b8133be0c58352995b05546fd84f7117a22ec3ec87e5032a080c2494b03836253c42494ac984621dfc27b8805aa821cba2a1c7890d362b22041c7610a864f840418b8f0a8620145814bd782f21262581cb0305ee150c3b093e1010629ea581c7610a864f840418b4c959313dcae18dfa953f4bf4a7947078d361c1a081c15502b62fea041c5430106) (q (ReplayFast.packedGroup 6 0x18e49c191848bdb30842f684e509d631644d489a718aa50ec234816e98c34fcca8c94ea98bf06c49f54c5d847a056c2798d90989b08f4745419581564f0c3b0901d032930ce2f9861c96bb05cc5ae4bcb986631742f68bca986708f47308c19178130c61318267069930b62fe89b8984b1d8480e4c21846251bc45e88bb0fb21f9460ed327032d306627b869b281651ba5dcd5ef0e022ede484872a954f574c1164a8980724e4470a48958be6187a2f6c23d02aa507c27a9437040650f2249c35f1901077e3208894832b02ac3b0864929464f849ef876f183217b49d98ab1045e084c12490810f1a2a2427a8157286e22f445d87d90fca124c0ef81b1176e080ca0f819502122a9c1ab91fb06160d3a5dbc0ab0c92528c2f693b304922a24558908118321d849f093df0f1a30745dc91fb2b520d5ca0f4a89976e0bc45444bb9810602ac32494a30bda4ecc109876f069e099c3b087770eea1da41a8941d177217cc12493e127be17844d89498983f4d2414b4c1d896217b25dcc1130ad20bc44c945ed81561924a5183b3015617b460c87610c92528c9f0876f210230742ad855f0c8e2ee48fd8c1f09752ee632494a327c24f7c11e87871771307e0c5834f0d220f9478f4c1d81561d8432494a327c24f7c25d80ab0bda30648408787047a30745dc91fa983b02ac3b0864929464f84041876f03160d3c9d88249284a17b460c8649294639847f2902b02761abc4d8869f231d306660482f1155d2efe1af889c977305cc1af8b5d8d762272435c77f0d321b821a0c8ff11ee21fc418842f10d60d02055c63b0156311a5a9c4f502ae14c4a31819485f7062c17d8f1e9693007401580da87730d842a440ab815612d41dc4ab184ae4eca1dcc0ab299602ac1dc83b324850ee65a483a905f2400c1dc8ab116a63eaa2a4c23b0a912d4e35c817506ce08ec3c7889c96930ee45a4900318621ae40ba8aa904721e1c0c794f3113a3eaa5a4c3b301551b9e47d86e70d2a56aa44ec15b0d3e19521dcc4ab01550bee348835280ff09ec03f41af82e608f41ab908e815702ac04181af186a0ee404f82fb0bc212e460c8b5706c22274610454982aa152244ec1730476190c31f89b30962317c44e819702b6315a44ec6bd02e61da43b787d50fb220c444e884d067e1264ad0830108aa31a4352869285f706bc0558c350772027c07782fb28ae2d5a4cecf2d11ed0bee17d818f0975132e13c83531e820c2c3e842fb835e315c633876f0106190c31f89b3015630d41dc82fb184205cc1b3823b013e03bc3c7812522f2055c2a442fb813e09e40c58f4106a60c2c3e88120835f02ac04182fb035e2d745dc899d177e12e431f864312b62d4c2f0809f18322d241aa8243262a22f4462885309961b9a60cc27905292efe25c8b4a977312e482f4b5d896206ba265c6a5120a2d720d7c2fb01562ee40d784cb133b03bc3228443013e515c5a744cb9856132c3a6c3551f61132e61584cb0e9a3092265c76f1f2e2d6ca798fb0835f18fc321864501061dbc801902320be26747cb954d0d76110c3c681af05f2090c1ae8ab1262a22f447d86e70d2a1b820d7c39d08861e3428c87690c4e2aa4618824101c639d40bc9315080622f445c88a111921edc24c81af099611542718c3297730bec3228bb9088612cc5a74bb981560bec3b784b316962d6c7d8835d1f522d2217dc0ab05f62ee460f95a90f1a191463080ef183a110c04f8c2d183204941ad8247177e507c6264c1d8f1a504cad4823d183931865dc95a92a9a0d5c11e86452046110c3c68c1da0ca3ec460e499d82260be44cdc99b133a15a260fc4b105f530760ad8c2e9773020c13c852f8bc20a54326828e85f71e3405586450a5e23b417d865b088630b46298c191f062086a7e890085f714bc05588ed104208f498a88bd11f614bc05588ed0c8a0b2417d88ed190255325bac081052923b67ed8f1490433ec461c42fb81fe2dd40c7878d05f6305489388211e7e3e0c401958a8a5f09e405580830ede555432c88ed05b214bc04f828d27e60472297d003031e53cc2974995813e3c82297c6452006408c2218fb1047a4c5445e88fb0f1a30c49538faa89934fcc09041d984ce0f0c348856881571d849f0863b0c7e190c32280830a5e02ac0ec93b3049213245ab89b3178a1784ae08c570d4a05a40ab861d234d13269d982490422572c3b093e10c7e190c32280830ed2189c3c68995169e256c5388b3b0bc2570434a86a50d0a2d7473a956f080613224caceff2b524ecc1248211045e18fc3218645010614dc45d87e5132a0d5c9d98249045e26c48324995ab961da43138995132e30645528bb90bc215a473a95c108061a1460d84e3275e307a0eccc45015619142978eff0ec24f8431385190f1a07646308b5b18a630940ba823d073a1af429b88bd11722284464849908aa307480e8ab6983b14643b4862701c639d43db8403099606bc2718c6283b31d8480e878d015619142978eff0ec24f840ec85190ed2189c5a78b4914e22d4c1ce81790d76090407185371cea22f445c8403114223243db8499099606bc22a84c989c62d520ecc78d015619142978eff0ec208f429b88bd11f64ec41088249206608f429b88bb0fca1da43138c19183a2a945dc81511cea115420184e3183e12f4264815503b13bfeab0887d84f2) (ReplayFast.packedGroup 6 0x2e049d8821104922d1406289931cea0f1445e8403175e2284271845508d22f5c5d5411383720b6c294863b0c8a02ac08993d106be549c640419986be08f43c483d90331044e11e81b90f120b6c31d80ab0ec24ec41248113153a0d4e56e835f02aa102c2644113847a1e2431d864517c2044c35d81731902111444e8d6e8227332c222811283730b6c185863b015606e454182f31dfe2e020dcceff04f20d940dc42db8a5218ec32280ab05ee0b6c7958b191dfe2a1456f8a7507ad0b6e05582f705ea19143b082db14f229f49d88443049229bc3838a87070a29dc0d8947314fd0b6e1a980ab05ee0bd432282db15de2b44221849285b70d4c055863b17c20d4c16d80aa86a702ac17b82f506a63bfc53c435381560c2c32286270ede3bfc13c836506a5102e56e81730d362cdc1c48385153a53040aa961c87b305cc35d94ec822719741c48cdd0226333a1ebc173047a1e34832815b16450d0647f88c10a6e07fc0fe834085b708f43c682f70c8a0b6c2218b0f16ba2b5216dc23d05ee191491d8c81117a2b5c47d869f02260b4c570865307120b6a0dcc63b015614a432281b915f20beea938fb0837308f43c485290c76191405586270ede0bcc0dc952507aa48ec45e88fb05f6346c9538d1086a71e2433982f505ee29e44998aef126e08f4221923b117a22e4450882b11f621e41a98af30d7205d40a88c13254e0f5a1a9c18b15e20d4c34f815b1b250f5e24d95ab2b4a419409887b907ae0f6434e8037111a039c3fb87a708ca102c216430b8616027c0418f85280e00ac00e80ef024a570c090430da4761ae49f6430b8c7602ac0418761061614bca0385ed061a1cbc17b89e906be25ca397c92f06be248a186c0ab0c76191418645ed94d60bdc4aa430d861a27a44a98973134e290a186c2f7125e250418689228a5f099413182dd042a4ec4260c4c1129e0bcc50244c185ea0bdc49a430d88863202185c63b0ede3bfc0b89407032b065450382f312a5065617a82f7127105c6132826304ce5622089c23d0f0613cca3788bb11e622f4415815b0d421cbc15e8334815702ac25c81708157020c0b88195061a0c2c04180ab02e2065408984b515910c2e0418171032a0c2c186c6390bba027c335812128aa4fcc260430b810602ac0b88195022617743b0876f14e22ae411e830b0dee1a944d5878309e651bc46288532b4230aa185c1950c6e18d404185ed1335044e2ee86370c7218d49d982130ede5704b28830b069e09241178ab12b9612c41869515022626ca186d3b304920844ae086a50a5e0e4c1418efd27f5044eb28895b0226268c2b495a9088a25d49988b7516a50c2e34386b10ad200bc8154199909a21520b8c199096e05c20ccc1950332246c6338c5b015605c404186350c6e26dc5e3830b179230e44df89bd061a4c5c6048ce91f610c2e3b78c390f22090c27a9437117640ec3f2931718be535c1858c289363098c130828c923726c4622469388d21a4a186c09b048a1ddc3ba876f02fe0d3ca0d8187061a058c48d8aa6936306648048199136230aa552cc0105da2a92604c63501062d3a4d8c19502e2020c4d88bc5813631845e1c5df052d26c61218639270640da4c9c241088a14da0ccc1952bca05c65a68c4902e206644c98195010618d4aef85090c4626c25e0c2cb1809264e05589931777321c55549b183ee19ac1ff8120932706640ca80830c6a0e245a749918ab6157c3234899846222641d645ed8c6e18d40558083022617b417689908bdb18dc31a80ab0106044ca1d854985da264a0ccc1710bda53cc4d8819917762f043c5823b0d3e40142558bc2833305c42f68bc529e606540cc82311362577c2728503181230ac3c58548981330bc62a878b036654b41d64199846226c4615878b075a213442887d90fd6065c0cc820327ae075a5e2c5ed07292ae66178c0905da2aba4d5cc0d1571152611d8549075a080c42887eb27d5226e0ab823b09f2241444cc84d10a21f643f58c1c8bdb0ecc0b844c982e61aec32a4171969a312462285ed032a05c405580830ec2177c04f84c9113505c662e8195113217b462e8171178a53cc6158195010626ac2b38565048e1da43b7903b09ca177c04f87bf0242049406894552ba6100418684bb093a1a4a4d5c6370c6a1e2411e87770ed21dd43b795150d3e056c8028c6328764d3c1338cef1355318e1e183bf1e3e26b20cac195188d2a262348dea82e32f14a798c2b0bda26c411e80ff10aa213442887d9105623ec3f581970332080c0b880810242030c0eb8bc10d3e525454482d298bb06540418c4718a718d45a74c07a6e612ea5e7c78318b92f2e1118124978b30942f64b4f8c46530a2f6c195015617b45648bc714e22f1405585ed178e02ac5a78a71979e29c25e3cc1118712f1655a8aa90c724e0ca0a4b4f81562b240ca8f390c72301c222941518552c0e0b986bb1d81269e2228c808bdb1d8403881950ec24ec411785ed18d62adc5ad8c5b18ce2f2431c84f502ae314c2228531160622ec1c287e518da32b40ce45ed832a17b46328b5718ae2f140ab83650d3e05a48c786ad11331d14a6145ed8ec24ec41088789032a020c3b486270bda2d645388b51167618e40ae84f50d3e50dca208b4f117a06cc73a889916aa100cb1c848c8bdb05a43c489b106ca2f2c25d85ed178e)))) (q (q (ReplayFast.packedGroup 6 0x3e5c6958d2527a22be41ac86bb0f1219146828993117a23ec370869f1a211cbea0e828286a70414397835301560bd4173812d191d0d4e1a981050e5f03bc04d945686a71cbc1a981048b4b16942d782948e5f041409680ab05d61d849f08cfa858b1ae45dc412d820a04b431d80ab058a1cbc1798ac08e5f18ec1a9c76127c231e2162c76127c20d4a096c10501062f12082c105025a0b14aa080aa8e5b05745a145bf842254fa0dcc5fb276904b62df80ab03720b9c0968cfb058b1d8480e82c48e3b04f40b2430f805e00b4187943a8e0f18d4311467380a2183406d45bf81060b142a6809f178515369a493f3012a048222ec749298506e60968105191e0b146128105192230241628105037215345e6845d1919153663c81b90c6a18e43b48bcd19120d9c81d84e71916027c38e8d3888bb1424aef41b998f206e43c58367191a577c272889902ae32220dcc78b06ce06e4644442f86ce16fa166c36711350b1616280ab059a0ba453d433589ee571c3398843057e1fac22e42cd820a2d8c162c2cd020a10bc16280ab066a1532339d5c717061cb22a6c105059a10bc1628105192110be05587e70c6a020c5a787e6859b041405582cd085e302c2178105158110be05582cd23890d4e8e280aa859b04b408280ab0c4e1dbc1c482c52bf618e41668a3506a62f4c5658c93194603140aa956d0a3e11146908213070a31dc1cd81b103ae1f8c43c87b7085e05d40b983d5193e31cc9b9936b09510d4e16280ab066b0ba458542cd820a04b416295fb136a530a162c3b3184a15343398105058a0e2405582e915360d940aa8385067e2ba414d80ab010645647e795192bad0b16166854d071202ac33982e9066a2a4c1b282e9058a2b4a19ac6370c6a0e2405582e901061d843b793b10422084c1a781d915260d943c4876902aa308427284eb09be2c12166c54d015619cc174812d020a1d8480e8352858b08f43c483d9117a51bc272881102e61aec28c839f02aa0cd40cb86950faa1efc41886072b764fe416582cd06461f840e782c486a7573c3c48389153a08c43b0876f06ca055461084e509d60d4c59593b10422084c1c2816f26d60d3a2a6c6730a9a3094383433582aa08c4370865511fe23e410187eb1052075c15d83348e3b4ed4090470781560ba4583454d8a9a19cc096808318a61d8480e80ab05d21d840388a9c8a9b19cc3b0901d06ca02ac174854d0f1208f460c8b248ce704146468673071204145e68365020a1534644469da2760acc8a74673820a04b46048c8e8a9b1e240dc412d81560414aba8105184a04b219fc5fd054d04b6055811385ee0bac5604105815618ec0898105067e04b45c08bb105e6532c541433f8a9a532c0968113067d15360968105022618ec055957d0a9a132a32ec8a310a116fe0ab84ef11311536055863b0a9a0bcc11d878b164212ac2058b268a9b18ec67d44cb9a4a0bcc597440b82ea1ae41b2889c83bb3fd4372412d825a02ac089810505ea532c67c412d8156560c082cc25020a044c31d812d07662ec2096c105022602ac17b83b31501041608285bf29ba02ac17b810502260ecc5984105a77e0414a6581130c7604b46ae4105825a18ec32280ab01060d9477f81dd070a040c0b4889501b2330c0b983d7020a2a745fd82390e3904161b282310e3a04121ebc2bd05764372082cb2119da35bc28f810483bb04b431d8083186602ac081816908be1ab40ee91b927e61eba19fc63b1ab907760b486ad22a20af48dc412da9ba18ec0558eff17c20bdc08986450106189c0968389070630cc0ee82f7067e1aec17b86ad161a1e1c304869b20d21b8447b95ef15c90cfe3c38ae1159e182434d87010e52243c47d95ab15b107761c48787162a2b6c599851f0d7618242a6412d8c7602ac77f8be102260f5c31d8eff01562f8420586bb0f0e0bdc31f86450ed2189c265812d070a2a5c547869f02b620bc46d412d952a147c0b986bb073a1e1c1c98aa10d361b8447b88f91062232447995bb067e1bfc734827106022a64272812d0702077405f841e89971e1c05582f709960e1411881730d76055444e819715ce1f541819646899708c40b986bb0f0e02ac17b8155113a132434d8b2488171e1c05582f7151a08c40aa8ad70d3e401456c43d78f0e02ac17b8adb153608c40aa81730d76065c26487d50d3620c4599833f070a0c0c574430b86be0d9c65b42db80a61bb2089c40b022618ec5c741138816044c077830b0c7618fc3b784cb05b634ac3c8809f07ae336c6078173024a091c5ff941f1b310b6e089809f05b517b6adb95b485b7102c089830b0c7618fc041876f05b604849f98297051a16d41388e17198516fe31d8d62835f1e340d7440b81560bd4265840b19f914be15e82af22b5102e05582f50816132c5bd440b88161e3405582f5022603bc32284cb0a5e196c2218cb1013e0d7c7c1812511fe091c4608bdb286e3402297c4cb08162dac05582f50816132c29741b9a83e080c0dc452f990232ba265d4dd0225102e089830b0c7e1dbc1ebc09f05b703bc09281210426132a0dcc1572881044e294863b0c8a02ac3b082db022655f458c93b11dfe09245ff8b35018a2ecc66d8173048255f428c8be102aa16fc08287d682270b6c185863b0c8a02ac3b487610c4e1e240dc811315062dcc5cd82f30d76) (q (ReplayFast.packedGroup 6 0x18e43ca824707ed023604780010119151e077854695872b245614a8d86b22a320dec16302c20e9ca26822d037a5412172c26305c901fe048807e9b2708fc1d7481f89da115c98742d18a3e0e7c319881f05a136060bf81ac9adf08fc5934111847e52d40884d398d0a11b259ad26b24fa12148b44aaf955e34e417c82f318b12abe5578af096432cd41798c6a955f2c8417a8aae9a7330bcabd8d109a5b30e47958d2a99233244937928f091245b2692c48524d93416276869925cd33be937928508fe45b2676c5f50c392ebe3b4875d0b8e19a22e9c243175d173e2e785c52779171e2e385d32779002600480a899bb177466dc79b0cdd335e03386530ada40c2667c78d0f0634b2665d10b056a48aa042c03701090d1609f834491cb0bac472489f89ce227a639d0e118e516be2fe85ae98cf15fc6334c2183e630824dec78913792a4611c8a9092671e1c4994cbb8e1a4872658c35f27f132b62fe8ee4994f15e47204ca58e1a34e232cc6cf0cb1328602494b301b5327e16091bc8bd317a41e54c8b87fe19aa639d33d18e648b415a910c98f331e4645912d056a47f264ecc3d188a110c6234c9b94ae297c22b8a50992f160430f4c93833652241d54c538ed21dbc254821b09bd30666299150977330645dc9430992332448b9848322c53246243848524e5323e44188dd0c21322e63c9244990f20bc1a84c818f0e401263ec0ef02392e6e5cd8bc88a631e3429845af8b5e3ca263ccc79056e52fa63cd0e9057246fa63bd1ed223e0ad491e4c73a67a0adc9164c6f893a05225cdd48f17351986a50948f0cc1071e0e3962c8f6701b43d94c6d9a8a350c2218d3098d345fc8c7847d230d319e2bb8571240d31862b985790afe4ba262ecc5d091211fc9654c5da57212049584c5598aa420c842847d2111315662a848908fe431262ad0b7090242d2629c47f240530a615b91569843014438e4c19983250c260ed16722da458c38f916a98331204244926c882321bc2084c13a14e423415b9098981f4a0415b9226832b0b5c0ca4c0d920600ec9e74abb80ce019490846918d222aea605c5e705720294a9180ca981355e415e912d057655e25ffd1d10582441a5fdd223056e472a5a1d1cd056e48923ebcb430fad2f7e1b38b8c91db23b45a54bdb89d635025ebc8ed26ea2d6a43dc35f09911f5e43d87d6964f1e2c59383b088df05042374bd38eee1dd4a404bcba35a11f48ca4bc98f1e0ec25e3c57f1e612f1688586db221d19863c7866097734e1c8b54bafa94a4e9248fc78d123d14c67dc85309757090c5d2c791294d2e6e3c7865e96bb1e3c32f948f29412d3e15a907c968721ec11d823516852c566c08d6295971a6c34f8d1505da326a2d6c5ad1fe5241e8598109224123a658a890484b31e244748258908b028414a483987361aec1ac8303120e20e442283759b76080c1ba4aa195960be45504b2f8d3213ccab84b279cba0b4a58ace5d29052c3e88c8109215d2c162228b8495d34dac78f4ae580da09da570c4f929592a3e1f284a8951b2a3c5464adf8a0a526a4dec78b13792b6e42688510fb21fac5434ad98d361dfc11f8363120a2b5672e95aa8ea71d4ca414ac99fe22b246884a91847608c45484acf91ee520a565caa105da329a564c2ed192d2b0e5788b2105de2b0a563c35919752a6e120923a94fb29f457e4a8f95360be45474ac5852e0a3c0488282861b1e241864ac187fe0a3255dc14708e52ac667b845719e92a6e54d8cb6954f2a9c7e88afa954f0d8cac94aa19a5a0bc4642492f8d760d744974a9d889233ea546cad1151a2b72542ca852c6e0d9c1af8ad0950b2bec542835b15bd2a6e1788c6e95331a6c34f8b24952b084429d4a8f85da31c2546c2ef15752a1e1188155203d29f656682ef166d29de53e8a87158929c653b8a7094fb2a3417882ed1a3529de53e82f914ed2a3663e82f9193929c65388b2e950f2bcc1778b2694fb34941768ca094d729ac53e8d2b05da329253ed31d283129ae5358b3494ef0bc463f4a71958e0bbc57b4a6ba63a2bea51ad3b104260d42503c65b1c2d28163b4876f2bd926f63bf8d28936f162430d43ad8f1e0eb24d5c28506a1269e3c583ac9347162c200499b8b5a0faa4aac9550cb6194c85f4955a17a195c86449398d0e0c5249bc0f1087524ce3c4878b1a4924be3c58f109237019c49048db96e60d745c048cb981e58520afc65702bd22763c5951090f7090c43d48999a4a4dfc66b487b846e08f459f4855804e0c5a417c21320a5191e2a7864690571a7c34d8ba4902320a442547e184262f2a3ebcb7f04622f7a3d7ccfb19f2110c678472f82764c62323c5510c8d1b9e2bb8f5289871ddc3b487750ec21cba260c5fb083d0d4e34393f4816302c4057822c86831ddc3ba82d705b240d217dc7770eea0cfcb0d937883ff427484a41958bfa0aa2096c0bb0459041608284b7015604b43b0810527c20d4c3f3876f1f2e19140ca82f305ea2cd456e835d05ea0bec2654195810602ac0968761020a4f841a984c10fce0654a03876f1f2e191416487af05ee3cac5778ad115ee0d6435d839d0886147c3c482f70ed2189c1a086e710f622f4465931525e207fc11b84e5085a2a4420184c329362bd21a0c3590d76110c3c4862706821b8434f957a8f5f02ac0968761020a4f841a987e70ede) (ReplayFast.packedGroup 6 0xf2c3288003081e421272ac5530a3e146472a844b0ca2411475495f9200d39562a985510ad6147c28d888111064d5c42c8ddf0796000c2078fe91caa404cafc8fec9cab1544b108ff707ea3812717c5530ad6147c28c8e250b1a3964328844b1102220c3d488591b933f049b783c708fa3e8238ec05f0b6a19fc13485950e3a3be472f80ff0c92196c3108dc901b238ba6e4c51b0a32141ca598d548e3b15ac02390810aa60f2c77c8857021a4d5c1e78f57065a3d8c7568e72879f147c28d8fb880bf19fc2a9805f0e3a16042c38eed10ae39549ab8dc91c26376c7578047079e37f470284d128460cb46ea4dc990b2220c42b93570aa215ac28f8519007642046e48eaf089a042c7978e251dc2588476b4f2f81fe215c9ab8eaf0ad600ec84085530aa23cc415b832d1e5e393480d8e1e9e5f3cbc7f4ce8d2c423a5a797cfe9016a02cc797501b9d5a39227f4c1f3299d3e867268e1f2bf23912776c56b1206384c6ed804727b9395642e88b51caa384c704848300e9395642b87a90aa615ac28f851d0076420472a8483091240f474d95f91f423fea72ac85d116a15ac6e4807520fa043c7b34dc99dda3be40878f708e3b15ac707871d20a2120c83e810f1ed91c762b5803b210241042a984fd28463a84244826a89fb147c28d851909a2406c481885710b24d5c4418eaf081e1134225905d014e03fc3248e5501b2141c310405f8cfe15ac02f86070bb2165402684fd091211f47509041035257da27ec51f0a320f1c42c88830896195c7b6426b8a36147428c8d870956363203ac51b0a323fa202fc56b1dda011c840875b10ae21849ab88010f5213f42c0904500be01d41968ea880eb155c2aa851f0a36012c09e80310146103c81080b5017e39641358f3a80bf147c28e805f00ea0f7c80344fd9dda1d6c42b87a90a3e14741968ea109fa017c03a83df200113f62b580472102410409e804b1b921d6c42e88b510ae4d5c2ab85550a3e146c28b8519211e00c482880a3081e406c05e80b9090613f40d281cb0e39423e2ab85550aa6147c28d804b027a508c01884d10146103c80d508188fa423a776d08120ba1634776508f879a51e48415085a0aa396481096212089420e28d851d0cea1182840c5810b0e3bca83ec51f0a3211347a083c6a0eb0cb474050638cea36f42ab85550a361474233812902623a0402881f3006203540b3817d034e2e62826c10d1e95224628d851d0cea11e4826889108c1413628d85190e4a11e427d500d816a00c278bc6571e950f3e28d851d08fa19d478b83ce9fd31c9427d4f758352308278bd47908c1386608590748cff19fc70c4eaf8a3e146c2f2840c9c33386475790628cff386483188810f523f04806867f07da3fa270ccf171c32147c28c8f7510ce221483e844c9eeb3c5c70c867f1fd2147c28e8f749e2f19fc7f48f1707fa418a78bcf1711021ea433f8fe91f820fc48064fc18a3e1474b114f179d5e0ffc8314eaf8a32147c78b467f9f8219fc75780450a3e146484090630ae24132840c67f1d5e147c28e83f307fe403470c806707be41a643687c30b2d41361e5885911063c5a7dcc0a7081d3dd61f78fb89e2f112c32d8f748cff19fc7f480590a3e146478b906907a616148318651089622043d4851d07f60fb470c95ff2019409609e80308cab0d9c32a4fb9a01a3e8603383de9e2f19fcb618fe89df3147c28c875b1e82113233fcf750cfe3be42bf851f0a321d6c72f88591106113417b8f308ffb114444287fc9cbf147c28c8fb88cff147c28d851d0a32098402b90811cbe420c83185711e2e38647ba865b0896220444187a926ae223442c83cb000600149a8840f201a40941df8075016a00c409e813b209a3e8433f8466a1070a2c78b8e18a1033c5c70c80410a3e14647ba810d089a220c14588592ab6418a78bc03b0a3e146483e90810112019478b844d110621646ef828720c5420628f85190f7a2214226507d821e3dd283ac0350111126e98a95330935417e12994dea0b71a9435381de99730e94362877a994318ec66e45478f42525c2a3938f19724edc6c58ca12c79414e05f9628a06f1b0c37b50358f4218e429d8215087d40ce0418cb8a06343c415d82af21fd39b600c8e6ca047006c01480d6a03f4c7c1415003a0060cb41919176a00b0dfcac35003a2860c948ee4ff58d160c4a344c68d0d121dea7f9c48308fa48027f8cd490d36351a7f2d62d0c2a03cc1704fdb8f46538a7e8d1292266448c38f91309f731d6c7a0844a9f574664190929c9f531dfc380950f17061caa7a0c88510b51a0634186810ef52b5611f878b15aa0ec279fc5910d613ce638783809e5b1bfc27687268dcb08fc17983ae8cf703a4a3d44bf8f22090c1d8884d11f61ae43728851118214dc72e81751e5a0d9c35c8791048614641cc84430cb6193c0e983b1109a21243ec88a111922e54aec95c50cf612fc098806720e93cb61b3879104865694ad6865b2a793ca636086bf0ad13c563c88241032e41943ec810f2a753c462ef95089dfb1e6ca2986bf0d4a1bda772c23f293e045a760c2f917913a2e31c8e698f4219ba72ec1750d721e2c1d8884d0fb2228447d8b952b8a120437045d5a9122f222e4c5c90ba9385e3c68e168bab17549de4e4187ca567270bc241089214da564c36727490fde3a481f8811f))) (q (ReplayFast.packedGroup 6 0x68470980b101aa03fc606426b8ade13942418e55078d023e0208eef079d000e02f867f0a3e147428c84d304d6000c226844b01fe192430f88950bc6157c2fb840d01b2023c0628be32a862f9a206c51b0a3252cc6528d54811f15bc28f851b1c921034438935710ca215c6e440038ade147c28d888111061ea49ab88591f820f2c481936f078e00cc0018041090611f420784150c3e10f42289493016a4ed404780d688a339141fa8dce887b392480b90131bfa3dd474644158abe17dc8098fed2bf23a32135c67f0ade017c28f851b0a32188c31085e30abe17dc324844b1102220c3d4935710b23f04206936f078e3fb4746847d2bf2404a03ac05f0cfe3f8c03a8e3f1e9611841358ecb110e22d426982b11e4e58f438d851b0a32596c3a48e811fae121c27d426b8a3e146432d810d08a101d62da805f0cfe09ac03a861f0c461e5420a939d0a3e146c28c93b5194a35ea20ac6490b6a147c28c80d901fe1144440935728ce4d7c79384151f96524c029805120ea3b2a20ac51f0a3602b42f8841480eb147c28d85190bc617dc2fc8fcb1e4e02b420a887110ca220c7e08fc7087a036407f8074887b1c74652843c8e3b147c28d851d0a32367c1f28d7a887b147c28c86210c92112a135c05f0cfe147c28d851d0e3a178c2ac85f50be617dc2fc8fcb1e4e02b420a887110ca3f047e3843d29662b7c13584ab096a368c34c8da0887b0364ad1843d0e5f12ac1f5471d8a3e146c28e861f0c4652cc06c95df0956140c6ba93ad0c7210f22c2c61f0c4618e43ca870d0ef61b1cb1944ff8ab2187a02fc05f0b2619fc2c2871d0ffa3af42b5859309fe1c743fe888b0ca22244191832d0e5e07dc6ee472f9f0e3a340fb872e9117222c7b348898ca2147c28c844b1106222446e88d70b8616f434d85410c15224628f85191d5e112c44188709117194428f85190e4a112c441888911ba235c30585411d291ff6328851f0a320fec3fe8ddb021e222c22847fd8ca20af43fe83291bd91ff628f8519021e1ff470a471d89fe162c2c985510a3e14647798f710cb60fec709810f0ffa00e419188b71f362c4479d4611827605aa2ddc51d07f60fb4709900700721c8a27fc58b09fe194432d8f7089ff18442c585930ad6147c28c844b11021ea47e084ff07da401a27fc51f0a32112c44087a91f82221c45a81cb0b7613fc44845bb991e16ec38e4c8f9c4a0cb40fa8e1e89ff146c28c85bb09fe3942448c51b0a323bcc77384ff8e4a13fa308c58b0b26147c28c86111de61944225888b91021ea47e0871d87da3b42308c61107a20cb470f832302da04ec71a46118b1615ac2308f710b77147c28c86510582112c441888911ba235c30786110a821a6c2dd458580be16142c5905d0cd63db428c86570a3a353c2558d5c88c3147c28c865b0a5604343fe4129821e3d2a03ac89108a1017e03a805f0cfe118409444d38a3a146476e44618e92163476585811fba147c28c84d31f961884324844b1102222c446880108c238fc2958f4a88c3154405a93ad2c4211849da44d38b1a3b2c2c0871d1fb904a603a805f0cfe147c28c8fe30252134c4408f170895134e2a89357111a3abc7e580b52c424ed421084619fa6134c831412980be38fc02f8fe30cfe154c28f851908c2113444587c90252161c76582c1007e0cb433c83231d023c9cb388f7c8253017c7f1867f0a32147c230844d11024d5c7578fcb11161f2444687a900ea154428d851d1fba16547e08fc707ea37cc47a8f27017e37447e986752106119c24081291b9a3a02230c05f209901d602f867f00ea3f742c08fe30b0e3b2c7eb87251e96147c28c8657057a323c225407580be19fc7eb851f0a36147428c80751fa619d423c8461111e220c22588918cb63d2a03ac07510e7146473284ab1a851c767a5851f0a36146432d844b110222249ab88d7081a15043e340758aa63f5c03a8fe30b1a3b2c2438e812bf23f1c2ce8fc10f5223443e38f4a80eb147c28c86511122112c7e98881110e1ea445a8fc100ea3f1c24395f91d01017e33f856b00be1c744398e5f008a38bc24183c710ae395444690829c5f154c2b590551d3638bc44088830f5221647e083c71ff611f4afc903c9cbf21cc2b590810796395642b88590f52220c7e08e2f20aa41148038483093a3992717c51f0a32194422548738b1a15ac71788570f523f044394e2f8eb60f1c2418ee690e716344398ed11cbe196c7a848738ad6163472a88731ce63fcc7178ee09ce7011c72f90810cb63d8a439c4550ad616342a9851f0a3221cc24e890310b2220c22680ff1ce639b4a0b4e739c4a0cb47d04e658a3a34fa72ac56b0a3e1464020908107962164441844d021604347b18873893a14741fa8d3f0906382238ec05f0cfe154c2b5851f0a321c74439804121020f2c42b88590f524d5c4418fc1079e112c3288e650b1a3b847688e551dad3996822900720423956268849d08d921ce33f856b10e611f4717d0830f6221741e348738cfe017c38e8e2f0aa615442b5851f0a3639542c68ee12c423b5c7328ed11f82219c3d4887310ae103c00183ca9ccb1474afc849d1cca122469f4e558cfe017c38e8e2f09ca147c28e85191ce63f0472a848926de2164441844b0ca24114803849d1a7d39ce2a8856b0a3e146c28c88670f52221443988570896) (q (ReplayFast.packedGroup 6 0x119a230c185081e14ec128846088cf146c28e8d1706ce2e9a230d563041a1d4428e8cf507722e22228c7472ac5113628e8be6887b1a0c3428d6a879f0f3c21bc6d30d5a000a207c185081d0f3e28e83cf0a3206146a643cf830a147425a8d50830b06141e784ab0a3614642588da6879f14643a8820d0402146c3ac8003030a12ac1f283dd0966000c3ac851b040208343a88519175a0f3c36986e31e3d0f7634a858f0b061004259808108a22eb21cbc5890b06199a0c2c4ab07ba10dc226849f086e0f7422681850872105c1e086cb0d861b3c3b382290a2e000c34080f1043a146426f8397096610f45108568887b000c34a8759040208343a885190b1e160c33384012b2a0204660843d171906163b384a70309113611482230a2e1dec1f284a909ae10e221bc76f07ba088c21b84a908d6000c34283c301f203d4255863d0c82000c28c83e9944215a4018858f0b06026420043dd80061a543ac8757040208343a8851907d20f7425584b309620f9421d843f0782105c5108b8d1abe113434285690b1e160c200808108a30d94411444d9e3e314c66084e506be1324370815711f22fac4798deb0e563582225c4b10d5910f61af8822886713e43f68ae0882b055c32a43dda95e105400186950eb2146c100820d0ea214641e084ab096612c41f283dd14b6369c5d6843f0d22077c2c78583080202040f9882287d319041f4843e882b000c3ac851b040208343a885190d0a0f7625584b309620f945d68da71e3e0f3e5df8cd4809f0f042c4804e830b087421984e280eb091c9e940038cfe146c28e851900ea06140018d9f09620f3a02fc43908761dbc002c2230951000e00280030cfe0f7402f8415087210ec3b4821d09c5017e1ee8005087a10e41ee83c300ea017c28c840f08d228840ef443d830a000c33f83f307da0fd47ee8e0f0af6120c27e9050881f147428c8d4c87bf0724a7243dd80ea19fc0c2851d0a32147c6bb84b10d3e35f20c2c075000a017c732851f0a3614646b68a4d1b1a293c1f28185140a11a40ef4075896a12ac33f851b0a3a0f746d0869f00e90f7625580050cfe14741ef879707b90f7e6a88d530d3234fa1eec503152a32ea0c2c43926b212741f4821d09c604d638887150ad1023e31c9358800b04d42558005000619fc28c808f20a206147ee84831a8506160028003011e414402f867f0a32350c1e9848700b23a82047c3f900be0f0409a8519000a19fc1ee808f07be147c28c8d370a36355420c8a21026a00141e0805f0cfe145c24e846b09b211a46a181df030a120c21f8e9b1b8a394410a80f127b65514704408f8a3e146469b851b1aaa2884207849d08d611a46a1808f030a120c0288e9a881f14641efcd4308fa120c81e43dd8cfe0f0400281350a3e146469b851b1aaa105c7eb83dd1fc61c946b0870d0e961e5478b8d5c87bb36f428f85191a6e146c6aa8a2100be145c2c241358a3a14646a680052ac6000c33f851d096a12dc67a8e651aa22e241b38135090e06141fc905083bb147428c851f096a35da0c2c489090e3f5a09ac759040208343a881dc825303c421f40058006017c33f813509a206142ef867f00be000c09a84d1030a0ffc1fc84150a3e14740028fd31c0a3fdc01d806707be1ea442b93dd27564112002c67f000604d4268841500be06141ff83f90a36147433a840f07ba21b443487c30f62420c233847d000a00346f981290111103e7e3840f1bf10f7628f851d07ba0f7c29e800100ce42046f94185882a147c28e9001208206141fd8fdd0af611f48409083000210f20c2d041082a400428f851d0802383c0c28067210610f6b1d83de882b0fb41fa83f31c1e3f74820840f807615ec8404135826a19fc28d851d0a32367c03a84b50d3e368209ac67f026a146c28c84ab096236341e7c69f1b4d09ae05e842083e70d7c9b98cd4826b12ac1e7867f00be000c135813509a21034244847d1d2e41040f98e4d07821464510840f087a0f941ff8414887b14649ed83ff1c0907ce0f984b302d1103628c8d42878f005c30641358cfe0f1c33f805f00061344206818504d60f0420c8134830b51c41fc904109023a8209ac3e50006017c33f851f0a3614747ee8fd31f8e0ffc33a84811be63a0403383df10da21a43e187b108ce04d47be8267081e12a40c280511c3238fa20ac82f0951103626884ab0819103e2d386c70ad11036258851f0a3235b4001867f040208343a88d9509660f945cf8f1f199a23ac1af88ff11ee1f744188197064a36ea135c26b082e0f3e33f83c78a3e146469b8503095a34c469e86991a7509ae255851b0a323552001c0030cfe15bc44440758a3614746c3403380a6034a001c003006601d2047c1df087210fc05a80f90061013e2fb8568806719fc26294552d8600cc0478e1e80670fb402f804f098a147c28c80331bb63b440858fc1089a22144334033ad86017c02783d300660fb4135832d0cfd09ae28e8dd51d0e042c391408f865a389203ac00300be131498d804f1de616ec72c810b1c25000e33f856f0a36147403a8003078e0104047908107964084822885704d61ea482a8fc109a2401c24e8d4a878f01d4001867f0ade0f1c23e9081210600ec4478e1310ca3f041fa9006878f39646e5856f0a2e4114135905510e61224754805103e630840c781a9034e) (ReplayFast.packedGroup 6 0x45ca2ccc5991bbd13ee27d91f890471344348480d901a3e7a40ac3e50251201694a910f057248ba400c24f1b01186e96a861b22411ff638b838088d700d423547f984f20b8a3f6c6c529751ece0b9902f19611ec657493728f4f15442af86b08f3b120c71847598a4a547a3abc16919211d462c4861e8e7704e40b5816d0342517a391c8cb17651c7602590248e2b0e740b987ee8e232e34341d6a11709123ea37848f112e22ea33fc32523b11956733811f1df50b0e16188150cbd0b3e3138105059d19062a7855b0d61186e15c923e825b0a9405b812c8c271e3470b84491d89183662e8c688bc73fc435096188b7727f44fd80308b43258c4b080308b0b0d8c1b08b90884317dc210453f8476397227ece331c450ff61fe88ec89f709a48018faa89b315dc2b8857b262510462138410899f15842aa861a85cb09941724407874a060c7bf83f78d8a0d3a1d1d43b0cd10c662bc8faf194d09d613a8fe11e920c6415f82b31d6638f218ccfa504ea1ddc18c84072bc60fda18ccf4904ea3e9418c83a3044a08a41d283a718020ce41ad8f7b168e0ab406194d8880f3d2413a8fa506320e8c11483a5080e0bbcb098c2329b2129e1ad8b5887471ddc1d383a11f8a129caf18f3c863308941d183a5074e0e846018c15080e0ce415382a51ef6157c18c44a7874a0e9c608835d15490fde1d283a1262d09d67a48f011e4a09d415783f71d9109d67a48225099e37c40328f01080e3c947428fe707ee3b2401c84a704ea1de21fbc3a3042e087c1d0965b071a0e2caf983f6899f54dc7648e851fce4d4c253c3a3074a55cc6da4407844a0b2c79243fd87522f5a0afc23b047e2a02097c5e70c2504365f28d4909ee350a000c12f1c160434054902d00023ba43ba822b0ec6148410c85271ed219bc32d8285013e0b8c9d887e723be29c2097c0011dd204340088037094e020409780a907c240b43ba822b0ec6086429185271ed219bc092865b021e2c5c4a6895101122cac3dc87c30f4e23642038e89099e4062086cf69045640b41fe82190246394c086815f1fb2000477482270ec61dc4143828b06a23ed49d88e0b094e3d4c2bd90590de62a9a1fec0011dd20ff4af9905687fb40b47b4815f1fb20ffc705810f094e1b9a0afd02d0eea08ac3b1821902be1684b2c8e5320ae3da4091866d021a195c584415fa0320ff482b83ef1ffa40b43ba87630a4e3da4336815e87fb51541f78ffd205a109c11582190a4e394c09183fd15fe382a269c25d014a1e9a264c25b0f6511ae0848cd6800311ac0548573000240b432d8f6888d7134c1fc8fd8800313242698fd90b42406423583e10b7a234446c87a910024cb470a80011c160fc47fe88c3084e40b2269c57f08d63cc2264ce530992382c2698fd909b257d4196905889b30ff400744d38992382c729803f08d615fc99687ff10be38c426990592cca40fc23f83ff001d134e244847d1d463a72267d65920ad1336aa989028993394c01f846b1ed204242649019014e032c25384ce8993148c29396bb1e6a2d3c2bc965720ad129e292852700ca019c5fb446b88d6132466384a709933cd41578f68882310443ad44a7a0b20cb474e8f690576394c05980511f0111ae82b82bd1ed104be098812f1f265a3c81f44678f0a0d8c482884d29ea212a230c7831009113633a8464886f10dc8be847d22f510de244847f254909d605284370a7e14f413a829c886f4cb421b87f90a824d5414e44379d224cb21bac35906061aec3808acf106220ec1ba441789ee08dcab844159c2e4ea4760420d89da2462103c4ef0999080610993b0832f056c11e819683bb0e9c321877a830b50ec337400584a6551a001c51f0006001428d81850a3a12ac6ba400383ba0614001820129661ab2100c43703ba0614ab1800500061a543ac851f040208343a882070f2e14ec1288be3170a34c467884151a75081e0c2800500061a543ab851f040e08043a8851d082d07760c28005095a077221bc185000a000c34a87570a3e081c10087510a3a14142818417895612dc6bc8bf31ad210cc5cb440d8a0605ba1f4c04920190f763a28622830b001428f85191a6d001600181850de2113435781850ec2147428c84611a9a0f7424e843f01f2001421c8419082e11ac0018a25089a153c1f443dd8a32118400181850ebe1d84378851d1a9a12cc0f943b18b0619aa0f9c40d097500160c280050f4a0ec423384ab094d00160c284670762146c28c851d1b3e1d843af83e5096600145d6869103e50ec623386d3089a06143b080030d2a1d6428d8201041a1d4428e8519086e367c1f284b3087e2eb407886e110462ca41ee8901021e1aa442983b10f32347a21bc467030a1e5c21b4467830a119c28d851d0a32367c3ce8da088cf12ac0c280030a3614643788da6889b06143b0875f00061a543438685089a13243ce87a5081a1d7c3ac851b04021d4428e8d171b42387428e851b1a2e119c1ae94d719a5132628c844d0a3606143af876100061a1428e840d1b3d113623081850eba1d840018685089a137c10e843f0a3a14641f28d4c88c30614001879d0f2e1ab2226c18500061cec37886ac875f541c1d7440d87ca0016002843e879f05545fc4185879e0614206440f894610fa1e7c4ab1cca06160c2840f079e52cc22683cf00061d1c23044a7896e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28546b694b3130635b450e8a2f081203543c384e5036e1c1428d839b005e0094015801d077e0f041e18ae9139231bc4238919040e28646018f1f00be16844ee8a0f04622c0a637c787077e0f0c57488cd18231ae435d8c111431102651787871ada28740db8705081208d4272802f004a00ac00e893d05f2364c637885102ae211c2d08c03040d10261d4864909ca35b450e81b70e0a28bc01780250056007412a8409018635dca5488510fd6211ca21820702ae300c2d04d77a7ca4c8a204c23507521e1c324802f004a00ac00e84091d4e1f94991884b276e269c04d83670b4135b650e8a2f0aca00bc2aa83bd003a0f0c5128d751ada122c50a83890a1a1abc0b690789adb35d451783bf0786285444f8a191e3e35b44ee4d7589ce28526b6c35d207535ae1de83bf0a1135a635d89dc9aa70f041e184e32c22136a6a7d1ab08fa46426a5c3bf07820f0c8cf91a3084e466a696c79927c1345e11e906488830efc1e0844092d31e244b44cd786ce3c4a4e1c39b073e270a4fcc7992039248e4fc892299a7575c6694cd5a442472415b92628c2709043094cd3a442472415a9102999b03bc3fc4cc784e219ea65dc51d0a36294a4efc3bf0786277c78f8a3893f3265c4b2495987be27e2456c3bf078605d40b988ac882f105cab8823d12b1323e8e48bc724a9110607884408a6b1e34221862d119a230429a4c6faa5a364a634c02f004a00ac00e85a098cf47bc91f82b52241318637f87850e55317617980c51d4d314e023857f1daa3bda612c0d5139921be21388b510de544a601c4cf095e4ca25fbc2ed28552d261ef8512938b2f5c4e24ae98c5e18b44e48bd7141d2b967a6808a93fb168c572411784821e444fe8537117e189408b48ad93d63c7c52c411793fa09041df83bd0bbe100404088ad0b76045c44382e7273e272a08bca451382038c179811693fb11142dd8a0e932f0efc1e089368b770efc1e08bbe891700bc012802b003a16ea06ac48b01aa265c4fe45478c76151a534c97b131e0dd44bc49bf86f2297a4cccbf714d2263a4cbcb4928d9142604f8400899f140c5fc448b81aa27f4015856107060aac0edcc25109d03564fe80d503b6265c7ed89830492122c1c493b3138226fc1ba83831331122e2aa801d2692122c5eb802b0ac2133c1c382ab0c3e035c57444cf891624f42728a29144a4e04519448b927a14244d084cf1452122c17b8bd7141e111c940499783b627f44cb80d4980308546014ae998f228949e28a2895030c5c52f4997932e3bfc1c48978932f155400e93491dfe25e44cb8555005615840fb83830556188c63947e984924eca0edc9fd01aa1fa40ed4a5f849e05fc540834e948705fc9b641db9342076c3d185550ac2177ca4241db927a03140e5802b003a034c2728bd70aaa158430e8eff03b60bdc886848b8c1228ca0edc0c503960f041e18a4314da27a40ed8a5f07be0e4a0edc39d01c6147c11981b303b61f8c3f287b7117605cc245897329f629923f4c9fd01aa072c600802b003a034c3f4893d17ae1e642b28555005615842ae801d07820f0c9d88211049e0e143a4873709c60aac9a48c73134a26ec4d789b312b6111c3c681b302aa2ba2600c02b0ac230024f2c3bf078605cc0ba89e51e3e295238aca190e2a304678f89dc8fd324f45eb8fdb134228a406285030466139417b8a1d141e06cc07184470fd1035606a893c8f9f13d427389250a92251a06ac9fd01aa15241248389276615942aa86a9005615841de801d07820f0c06b8623142a28745198a2f134213b434c93111fa20afc94740d593fa00ac00e80d50f9d29a66088a68984311142248a42982313ac5304c0385560b825fcc3c10786590a48fc62d123d1f3e3e78bf90aaa00ac2b0861f0c4630061c282ab28fe08546904bf994521e8c9c747cf9dfe1f3c2b2802f0aaa00744d08a3313060bdc3cc80c526920c549f0910121c60c840b290d08f9f2f5c4d08a0f13060bdc07184470c5a1f3a5fbcbf709e213dc52e4bf7931a13a44c54bf397e613e427b8a4e97e7261c279898c97bb44cc8638109251d1416282854897af19141df83c101f611025dfc639087115260e084dc85cf152449482e7125515261798548976f0efc1e080e101c628dc9a689cc97675ad49b5814302dd2eb6362834f04264eca5d3c6ff1c421dfc34c88a7176d1a36346846c972f0914acf4b7389f22faa5a3c77b09ae2c82595c58914b5113e7a0844e96431a242394b178e6a4f2a588c75f20392bfe0d281f895d308dc27592b495c30c4c6374acf89ee08dca5b44fba00613ea552c5f30bea1dea54ac17306be56b2443c63b110d2a063af93b094b7501c2b485f905c12936081815d168928162f985f9109d258e55a8f5f18c92376ab484c10c2a0b7a45bc8b706ae23724a8c68508e525366308c6723ee15b48fa49058d4a1a9c2b448ed842a0b82475d1e7057a4b1246ec3551701230e6968b211e563fe245bcb7306c232da14ec2b3053922d602083ca8a571f1ca8b852a853b0b2c2f38bdd00160a72448c79b030921ce2fc8872911f362c06b488b81e203ac20f48898ae2167c78448878f2a19ba442cd8b01b5013e342804e91031d7c3b7866e90e7104c15380b705c521c60ba93892bb121b631c899a90d303bc1714535846e13ac29a48678bf21f42432d2530642) (ReplayFast.packedGroup 6 0x27044ab839f01c203143db87e303ad0b164e88947135e0ba406290d0843f08c40d984f12b021f8c10f81751431087e1628943043e1eda208c78328dd0b3eae5805e840f0d5c4f04087805e063c00e8167041a03541e183c107be15942aa83bf0d62021c78f815b040e263c4c589890d42115c8d84207805e00740b385650aaa1ac4015856107860aa49a4820714c22964289891c840f0ef41df83c107861a848cc91a1236246748ae8c191a9e17c40568410810f0d5c2b2802f062a08342aa86b1031e00740b389eb12f21a840ab917d06364d248a8405f810e017c4c14087840e27bc0178087031e00740e58167085e08f45178789059e0ef41df83c107860f7c50a850d02ae13d48d69195097611f478f887b13b910be1678a2488571a7c1b18ad4843f037c5db421b80762b92043c2cf145e00bc012802b003a2854512842f0b4235d42598a19043e1ae4043893d048214cc45e88a100be12644c182030435021e043805f840e27bc1c3805e810f009400e802f0056168404e80ff145e12cc50c86b9043e0b3c512842f1aea1e241e183c1040e27bc1ef83bd077e260c286896925ea4b8c86188bd00ce021c47d857b0ae21b72167c4ab00be52cc10f82cf141e12dc4c18a15005e0094015801d0b42059c0ab8d4a859f017c21794b3130606cc10f8a19099e32ec517802f004a00ac00e83bf07822f5c49b843b139224f406f839f046612dc2d081751d9d087e1678a1480bf28cc02f8a1509da10ba02fc4f90aca1554354821f142a28bc34c90390866017c282842b0efe147c1df83c30e56242460888c88a0b0efc97944f98dfe10ba26ac6fd0df6231a220c6bb06b221aa217c20707820f0c4f783df143910a622b8499040651da02fc3bf07820f0c214805f141d10a650a8a2f0a0a285410f85650aaa1aa41e19309059f13e499442c587320e7c612421f942a10a42208a2f0a0a10a426a85650aaa1aa410f82cf07860b1498742cf840e0f041e1899917e62562162c4d508520b3c2b285550d521464213821f040e28bc1e083c308ee0b144f883df085d0b161df83c108720414162421f8aca1554354802f077a00741e185390a8e11dc10f92e68a8f00bc00e83c3261e121410f91b08a7300bc00e83c3090611f4244821f235914661df83c30a32120c23e92f48a330efc1e185468853135416785650aaa1aa41df83c1078610a428c8539049614ec3b08439141e109c2a3d2f708ee4be229cca25085228cc28c8549059e15942aa86a9145e0efc1e083c309e64be49878427085e16ec49b805f193612be224893c885f10bc22b8a3a885313e4214442f948a28fc4ef8a39085e12cc4b24429859e000c2b285550d5228bc1df83c1078628cc2858a1d0efe1a6437f853908ae286478f805f095e27745078c69073a1aec1af84291e0914e60018a2f077e0f041e192f72092109c50785bb00be12dc5148a1918d231bc45195c489ab081c1e083c309aa28bc28285650aaa1aa41de83bf07820f0c96b92e5143a115c507805f1431110610383c107862d244f742cf8aca15543548a2f077a0f04167850525b50b3e10383c1078613542b285550d520f0c1e085192606110450e8457059d11062b285550d520f0428c83c3260611dc2858440885f1aec2174519945e141634c8a3289f3081c1e083c309ab0f7c4f74441877a0f041e192d9260211f4982443387824bfa20bc6bb06ba1b82162c3bd07864a3c942847d24dd087e25b8166843751cc517420d870a122a103ca2f058a1dfc38085650aaa081c354839b077e0f0c10f821b0a0a285450e86990a3613b426a8f1f14321ae440f820d1156229c423853911f6242463788cd0dba1c9c51486270b6a181c333421b8436260a10fc2c50e02086c1038369145e15940178433131a261c5f98699043e122c18b8a6914be105a219ca25086615241628a2f077e0f0c50a8a1d113e286478f844088670b141038a2f077e0f041e18a15144a142caf5876709f23c7c6b4843289f30f041e182070a1657ac01784d5148612ea26aca2f058a11061ba89dc886700bc012802b003a0efc1e18f1f095227740c085a1085f0d7c626421f8e02090c597421b839615942aa82070d5228bc01783bd003a0f0c10f821b0a260b143808a1d142a10bc6828ba702ce12bc50c42c5840e28ca10dc20704361c04519421f946613e450a421b8a32072c015801d07820f0c162821b0ece138c10f80db1bcd0b161e083c30eba14e426d421b8a32081c1cd8a2f077e0f041e1821b09ba138c2728769043e11045198a15141e1dfc34c851f1f521cac14c88f3109e272431982c5119e3c7c6b4421f8362081c517802f004a00ac00e8a33142a24f43bf8699046610cc25b85a084370efc1e1821b0952087c291854709ca13543bd8627058b081c5178a33142a28643bf86990a3a0b122a3c2110a7614661038d530df2081c217ca2f144a285411b8b2f1465081e10383c31bd6260c1038bf909ca133c5178a15144a1e2411b943711761f9462f44098a320efc1e18ed30e290b3e2558a18840f28746b687972966081cab1853b09160944517878b005e0094015801d142a260c21785a0840f35b450e81b70e0a1e5c51784e5040e28a42dd8a0f08122724074874913420a6c1bb884110360b3c3364409a966260c06a85470f1624f462e89a0840f)) (q (ReplayFast.packedGroup 6 0xcec50093e1276625b453382390f0e20e4181923106e21eca19dc39d04ce098c13282f90f1e08fc925922724260dac1b6833b067a4f521dfc26304ca4dda172cf39071503ee3c286e4805b038c77240298036271c011802d00522522016c01b138e008c2248447147900a6221893e804703ec32282e48037271c133802d004600a4131826500363e14af4956926ee0b743b786270ed2037c10e817107020efc1e08adf096e12d450689ed1276289c4ed8a1b0b4228b428f839b0e0a06dc11c878728b90f06131802911b90efe4e38263005223744e395e904c6099416e82150ec214ec4e38f852bd2098cab4826505ba037c3b78171043a1da4272826704ca0e04506897f13da24ec4ed851f036208cc1df84ab142d0efe1338265070227b41cd8a130ace00b42488179282e1fbc27188af1232286a1dec5630aae187c1308265204631ca1c7c79101c63afa1a5c7e510960eaa173c5db279908061a6834b0ebe0802162cd310886351210fc3090701083632284c084172c546af42098dd61bc43bd4167808a516a08dc4491555035602296aa80bf168c264402f8bb618e466d402b847617545ca40258af60f3200ec05f097231a4162801d004a00bc06a848b02ce08f498a88c50f1a00ac104820304161022015c025003a08f498a802b00be41940ad95cb003a046c01289431d8a27320b3c2c5005e035408d802513a60bac173402f803a0094015878f1f6208ec4f2859b02b6293a00ec05f0972017c25a802f003a046c012894b05ee0b9a017c01d004a11242678943043e0e3a00ec025058a00bc221801d12dd00be16283bf078224dc51f84cf071e28dc27284e7041a28ea00ec025005600bc00e83bf088605ac527815b02ce109c8c0411b80be00bc00e84cf0236139425a84b902d610bc1de8a55148e0e3c0ad8456877b10bc00e805f023612e4017816b096a0f0c01583bd02ea0f7c527815b08ae1834012802b00be15942aa86f30d621d0c8c586512319115e015918487bf10bc02f84cf023612e42728025071e0f7ca3192f0885f017c25c85650aaa15842ae895a87bf00ac1de83bf2b5a1414a94438f804a0efc1e084430892248c1ef838f128624dc51b43df9472265c4a2438f804a1e34015823d02ea056c6c8411b899e046c106c3c3078213741088bf90a920f7c02f93b3071d046e02f8565005e15542b0855d003a146425a84b902d6083408d8a55148e259c52984e702b64692106c025095e289208dc01d005e017c25c816b096a00ac08d8a4f149235d4960411b804a00ac106845714ba25ac3c6811a841b0ef41e192dd260e12148d1416780560f048c1411b82ea1f4a08bc5dd051d009608d805f097212d4267811700561594017801d062a05ac01289e914ae2944532897302f2056c0b38bcf14da08348ba830313ed009608b80250aba10bc141805f0bc2155400e9349051d0b9e00e802f02d600ac173442f9942017a173c96f149e056c8b0411b80be10bc65084f9085e046c17344f980be10bc2f08117004a157400e80d505060a3c66e826f2b8110be02f84b9096a294453289730a32254c21780d513aa0ba44dd442f92a6045c4f484cf14ae05e401593250f222f5c61087d2843f13943e7419b8f22174a0b3c02b00be12d45288a6502b64da49d2411782ce13e40cd81170237087c02f411780be1b14a8182e7022e046c25a894a823700ac0e984e50f9e250a08bc05f0d8a540c289823f05ce00ac02f8081096a045c4b789e51925045e2dd823f00561e4408b811b03a613cc51b419b8a1a059c27c805f077e0f0c78f802b12e6295c11d8175085e020404f819b12a61f6417984b5109a4e9453245198a32017a286c05f0a1a14662f08d6a8a1b13e42868973077e0f0c78f8a5702ea059c11d83a900be00ac4a9842f0102066c25a87d914ca21343c894f9274a2714610450d82ce13e4286451380be17741de83bf0801136e9b684da8a1b017c36295030bba155400e8c63183e25740ba823b005602040cd87d9109a027c015805f0aca15542b0855d05ce4e9425a89b282cf059c282c5e100bd059e245805f02ce1e7c362801d0dee09bc14b416780be122c3cf86c50aca00bc1ff86f702ce15942aa820d0d61021e22b8f648057021c02f802f004a00ac00e84b90b4113e625c805e840f1e6c2ee86f6810f021c02f95cb040d133e258805e8867178414a420786c2122a0b3c3171759046e071844528a2264a043c08706c20352043c05f085e0204043802b077e0f041b0848b0f3e4ec41d9822f042a092408d81670962081c21d84ce840f270c040805f077e0f04258843b09f210cc49889451296249410381b10a3a05d427a815728e910ce17489d3139e25dc21989ca89f32734174894282cf020401585610556063c02f802f003a0efc1e084b102ce10ec267850509f227344a189f3018a0a6c87a450592ee25ec49289850536489c222898c89f30efc1e0815722ca459c8689169084e03144a044cf8aca15542b0855d125226b44d989a912ea2694219c175088a2d4a217c05f0aaa00742f08c1e810f0d8404342cf85da19ea162c4b500bd087e2ee8d6a840f24ac074894082cb1b141a8408789160e0c4c183c307820f7c1df80d5091608341c18087040e3c7c65d801d0056063c01781650462055416780d3058a06cc10f88ad13ae) (q (ReplayFast.packedGroup 6 0x1c1411d83990a4a35340ba87750a2e2e547f785cf0fa911d62928521007235340ba85231aaa31140d984eb25de0d8423a8cf889d708ac2908219018603140918b06807300e43e740cd873603a43f89500807300e40438523019a166427582190a460d8469087ec8b33033401c83890b3216162c28cfd06ca2dea2ccc039010e1dd42cc95e2819b0b141c480cd0072021c3ba87630a46166432a8fb10d1e33a232accf709ce33ca2ccc08709ca148c2939657108e5a643a28599284207c42ee86a28b33149429187f8819b5a4401cc18f010e192427285230f9e210438f80a10bbe02a433383e10b32206c06685730b7a235c3e0885f0eb637d401c8f8b0116097e032825e819b13943e7967d0d4657cc32a80cc90371dac3b185230a4e596420d95390e95195629285232cce5a3c69c86548ff31fe440f96611035207e29285230ff259840668839065a207a351c219044207e4351814b001d207e40f90268ccf1dd43b18667108f086411094552d8607e22ccc6d30bba02a47d38def07c216623f6ccf709d233fa38fc71f07120b1238fc0870ee21fb42738cf306c60d546a3871f19791fb63b8852319ee0d8c1aa8d59197e1c7e10387ed0bba09c400442c58a42148c4208d551ac213b46a140cd8a463b8c766871f1db1021e0668475010e149c4238c3f1a8a0b1444b8cf2908f148c29384e71aae34d46218cf705ea110c5d540878a42357467c8521188a0bd42918d550a4a3534b3380871a85210642084f309ce356a420c8991a9113c60ba8d1689d75a145c544758ec608649d840cd89ca088410c80cd03f21f3a0bbc5210a4605dc6b08d5509e22faa0bbc4eb17e213a45f4412782ee3aaa066c4e50ed61d8c290884108ea3aac093874b2d2a399c42380cd1889211e23a8841024e1dac3b184e50e965a547338eab0a46033462184e7187d049e42084751d56148429185271aca049c43786091a7a110c74944759082139429088472d1e224423a81271f3a227c19096951de911d62728841108e2244b3285210a46359444e85271a7a110cb4787630a4a047c9f985530b0e11d40548e6d113e194c5d5901d19fd227e7ce832520d5227629184f3113313a46a0489785ea2eaa275c4eb09ee356a448c76b0ec659943a5487ba7763112437cc4309d2312a423c8410a46211c40f904710de411c272876b0ec61d2c8278725090e3522437c523103e5a54771886f090a587c7ea486f987e0af47b248478f9e148c29393c90a42405423d8d41187e350c6a284e91a920e2467982f51eb121062918527279214943e995f30ff25984a2a881b1072207c813832d1db120e6827832d1dc5207e25e847b1a81206e2918e8f1d321c7c74147f9823e3ac473383231cf1047e08f8b9c8f9f148c3e787ef8fde13d45ed47ef97d2139c5f247e38abe154c30f47d38e8a18823e7c52117d6148479b8d428b6f08ec19e892f02e609c42da85b719ad1ede28195dc88532444423890f114210a23d9cc4919fa0bd46b1479d83da1bb23a6c5932a311d0e09d8bf488c704c423f84628dfb18bc5ae43bd8dfa0ef2395c32d22e91c769259283064647422abc5570ac6187a38ad26523920c8c92343bd877a267a37ec5df2ca11b968b9915f064644f2354c2491a4106d62c481b48cff160c358466185ea1982336c0c505e63afa2eac1bb03f1174e05f86030551173e41d94aa81f303e40184465826211922e1ccc9125e35f22e0c7630ec209c4112822d264205fc2648d8b0505104637f84e9119222e4208453d8b8614f42e0448d85a6123444b88f88b930d8c474401d803a22422e3c01d14b516ee00e8b2a8b47007448245a1803a55aa2cdc01d0e390fa600e83e8826b007409a43a3803a0e8a0c2c01d030915a600e8bae8acb00749e341bb803a06ea2b0c01d0b91157600e85ce8aab007477e4549803a3ca20dec01d0379151e00e905a8a8b00742e341df803a077a29cc01d0a8914de00e95d28a3f0074a82451d803a501a28cc01d28a5144e00e943a8a1b00744854505803a4f6227cc01d272d137600e93bc899f00749a244c9803a4d0a018c01d006112be00e8568891756e4a7f445788ae0abc87c4457a37e0ac4874442fa4120aec15e9138882b19fc8e342e78f360b9a1a0c47718a50bee2bb886e81ef090c20a407f81ee01fa10fc34105f5070e0e1821e881318ec3fc43df8af61e720afc24302bd0f663c88cce878702cc802400380063d721e0c01d0592006ca26430b861622621cec23725690dc61ac83d886630d6419842fb8bfa0bea1b6c36711390cd63c1833486d708d49d7433d86b64dfa19dcc0f23a10a4e895884c84c703c49ac425184a214ea0b8c09f052500a63c18536804708549d8401b938e006c0b88f850052008c22283bf129d05c600d89c70676098c1328f852bd20b743b78761042a05c49d889350e9a24b219dc9c7067657a43b7817104ca098c16e82150ec20cf49d889d8867b271c00d833b067a098c130828d2ca20284040895f2b7a1784504433dabd2099413182dd042a1d849d8433b803609044e3833b077e098413195e90ede05c44f38fb106b60a3405089708047008c131826526ee290219dc2f91749006e00d89c7004628f41df8a630c5a147c133826304ca3e14af482dd129200a43b787610ed2037c10e821502e20e044f189f5073a) (ReplayFast.packedGroup 6 0x434043438002407a165c00119710b160008dc6834b00040d2425f80023702116c0010d1508ae0009596844f0004acf414180020502037c00100dd0886000891484330004a0e4207800214120fec00126cd06de00093a08273000409c417780021dea08fc001045903963bf964a815308d41a5836a80d7000406880cf099209141d380ef045a2e5c0dd827b153d01a61b384be80731a1ca9740139a762c2c2228d5e80231fec3d68e42801f26e42a893f280130b045e34001801201ac7e180131ef200e4000800f1d8e0cb473e813b03ea00447d3805902d9004600480691f7a1d8c10c93b100223c8c01c800100d63f0c0078ec7065a39f40fa85230a4a004c7bc96611f6611f40548e3b10120da41c540a98012003c76380131ef201ac7e1832d1cfa04ec01c9603000101a601c965500010046004806b1f86003c763832d1cfa004c7bc8379007200040fa876304324ec41c5400f801e00240098f790eea08ac2c3801106f24d24143801705c60a92008c009001e161c9f98f23001238ec1458def0eea08ac10c82871e060b8c7a3811d05960ac40848aa2801f003c291803900021484285400f801201ac7e180131ef200e400080111d8e0cb473e800f0276580c71d40118012148c29280131ef259847d9806b1f8603947d3847d007200043a48fbd002202a41f0867507764fcc71d8df710ae01a479183792692005c00c82ab0abe0c5a072c009002201ac7e180e5065a131476340e5a8e239f2008c06b0ee21d8c37b80091f86004c7bc8039000203943a480111d8e165419683d10db239f2008c03900021d247de871b0aa202a42b783e10a461494b308fb30cea0eec008859309023e9c08f8481026215bc1f08675077636e429085170a46149c20d8fad0bca4dbc42b885b111a1fdc46f844d141625f45158a1f0c16131c36a8534823f00e400087491f7a148c29381f71c76106c6fb8fad14221adc42b40e58aa201ac0048fc30a4614940098f792cc23ecc01c800101ca00442c685930902047c0fb80091c763e9c7de806b1f8602a42b783e10ee21d8c37b85230a4a004c7bc96611f6619d41dd852708363eb471885e510be1fcc518869b1455047e29180390002148428840e5801201ac7e18039000214842918ec7065a597473e401380260024192806b1f85004e0048e7d0012004c0bb8ec6802700e4000843100120c8c7e14009823e002414380130432047c004828b01ca089c0d6876327621dc41a886f316d5039610380138ee2089c009827106a2047c004858705161d8c10c9519035a4ec42f08b6a8027047c00485872a320a1c78c832b1cd5002608f80a90d2e004419582210012004c07284c51fd638dc43087c3050a06dc0fe8e1a8443047c008832b00d61dc43b186f7044e09c41a886970eea08ac10c93b11eee0b8c5b5942723e2013484d93490b1a19a2035c03900d60002099c04b014214b208fc11f0442097a08fc1330012081c08f4133844e1dc41388351044200e4000825f0e8e5994290852327de1bcc2878133039607dc193831d1c4e3b8c761803d0d0e1ac475b83130b1e3bd41bc8ecd1d7211fc2f5425f84be3bec1958e6684bf0c9c1948eb0844300e4b408000840f00e4218800083fb00dc045859704bd06de7e18eb10322386a0d9c2b7025d05662d483ea829b042c2664127888a340208fc22704321bcca1083ff0359045e12180cd8d721722063cb1d09e62cb2043cd3d088a2c3201cc5210a4600e46aa8c4509ca1494293808702b259840d980c72c1a5a5413780cd002e2fac20e8117024d031e291852502b259840438521007235546228527029a4f24063811f057a116c25e8f588367021c272876b0ec606ca0acc08709ca1dac3b1815903671d2c1624177aa32161c34b41598a46149469c84e50f9e033404385210a4600e46aa8c4502b205360a681772d76152c77a82b91d7105de06382c1023d056627287cf019a148429180391aaa149c9e4811f02b212f47c781f106423a620accf8903e20c84747414d9cb6389c72782b7097a1c0a093ce4b097a393a08bc1d5024d033610c82212c1a5a540fc40878072021c27280cd0b1205640a696990366045c2af83dc822f14840bb8117198106ce3b58221070e58f41c04177844e1dc41a741178a42339c2918d550a4a353435e81792aee0c0c41f883527e20d0c138811682b3033434381b4829b03343a28176823f3b6425e8ee2819b0b142908039010e0864066811f1a4233e208fc5210ee20d8c08f40cd8a4200e42918d5503663114043822b02b207f40668389070e33e4673814d0e0a212441d94bd06ee323414c947e819b148401c85251a9a05640bc8cc1019a2e3404386190c2e288411582270ee2579420494bb030e0a041c5834f265612ba0acc5210072148c6aa8159036706cc0db8beb070e339a0acc0390a4203345c68087045608641038cf902b208fc58380a10249081eaf2808682b30e6429085271a6e14946a6822b0a2e05344268851106a38a41078c8d01c62c1ca2282712b9a1024660414d8a421dc44d3811f840e357a066c4e50e36148429180391aaa288c50f85271a6e31142928d4d0a2e05d423a8beb2d320e241c38cf919ce0e6411d83610e0a06dc0668c8d09d605640a6811f02b60c0428093a31162210c073820e89d714842918d55036e)))) (q (q (ReplayFast.packedGroup 6 0x236e46381cf00d60a1416b888505b63bfc17f88cb27c21e641c9845f06f24484466d113063a437a465cbe1020622c2463c1cf00d60b541d38057118d1e769f0824f0f3a1e641c948c782d2093c1624885a732014c44246938212023209ac1350d2522ee86d82bf236922de1ac83631131149e164801b26921544041852705550a861508fc880d701ac2f942a191620c9494c82bf222101ae0e780ef107e01ac15083871e0e228e45193f28543073c077883f0542014c09042a1839e03bc41f93490242020c442406b839e03bc41f82c900360e5403582a0907f0134142883f26910a860778395048e0e3415081cf0592006c1d38f0700a61dd4434827b0062050445b460d897e31540c8860c916f073c1ca80ef1e0e5a540fb84c503e243bc25f8c550c1a06443b148af8282505a2ddc7f911861fcc17985bb1131229e62a860d0322229c15f9197235e11f48dc48a7a1aa437c23e90d88f671d040bb45238ec61ecc29188a7195e124c67c45238a4622ba458d0d3057e4632457c35f195d16eeadd88370fba132c2dd8a94912322442428487257122469598489259d206e241918885ff22440e7858d0592006c9a480171036188439f82ff11da4ec240dc81b070a104a158d115056248d2456d2390562446a44bd0d305624562448c1cf2a6e073c448965b0b1a0b2400d83a705fe0a5413c93490032225c170821d042a22b40fc87490c3a0e34676855f062a378a456c38b072a1cfc2928f38912f1634b1a46cd8d9a1b242574891abe6073a3cec2c900360e9c150837d0992047a0e7c297112e50fc0e780a10f3a22443f483d69123073c3ce85ed052e028444b8eff287e2f823cec2970142026444b943f039e22449d987e90f3a05a4081852e835706ac16f469d8d5a117c21743d7820605a41eb44a38946513a297c52f0d3917fe2ff8176912f50fc2f9483186961aba370c8990d761b8447b88312b9a346c17b8af28b7756ec41888f71266132c7c185bb26f9132e26582f5112d22ae95d82bd23c9025604a80da914f0bd47d8830a914715443e843d787ae433415f914e86172ec41858daa88b7091422d489d8da205da0e7c1cf111f0fec14b487390e60b7a0e7c2970592006c04f80a1111e227414782ff04fa09e439d87fb27661fa410a82e10bf2073c1fa810302d2228c15d832921bd228e8a3914d228a43344559142913b223c14b80a1013e0204164801b020a0a3c13e8279113a2f8466985f905aa073c45388a28e770fd445682bb222a447488c9117008e1cea456d1e321ca47ac8f391e51157010439dc65b0e75229e22f8389020605a48a082bb21a5228e89082bb23dd227e8e082b121d9227613888c30ff21fcc17988992b7620dc3ee90fd155d226656882f7196d225e17b8af6911f0a5c04f80990592006c17f888e912304144474883a3ce0abc91b486fa3de0abc91f433d8d3e2aba179c2f305ea0cf2432cedb2062117e423845f16460bdc6cc48478d421a7c59c82f71b61117e54c82f708bd210e1be811e8d13281c9be41038d120bdc0818a4d170d210639a873f02ed20fe04182e2842f085c11481248e13188c38484ae9077152437b48398342069c08f481fa692163433546438802127425d45f38be60bcc17b8cfa85ff190c17f481b8b1a3f7a3fdc8b70ff20bd417b835715a11fe63fc82f525bd1fe653c82f717011fce2d482f715091fc61388225045a0d1c22684ae8fab4bf4a1647cf86ce1eba34bc36506c21a5a3bdc271044a047c26783428eeb020c9f9477192aa06448d3476ba5aa4b34243918c8ec72dec17a8b8e8e471d9c3ae86f68be74bec58445bb8cb6043c57c4453893a513a17fc76f0ec2020c08285f31866168c37b41cf874e16242dd87230c3901862b880350212196c45a8c0d1ea6218442c800b00c601843e488250f5a220c06482ff0a7a114c11a8367134e40ec42881cf041d0cf619e8adc8e77167436a47398a92081a391c73906951c7e502861e8e0b55d4ad747038bbe426a36cc09f0fcd1b562b88f0887d712c41f546bd8b0258d20d5c0491e39068e0d181ab023d1ade10c82828d4702c406b469799060bac695468f802a01446c082828d1706ec08f4599827600c220ac59908291a26344815b02ba29ba344ca7f02aa2a5a340c4dd0e9519c6193832b23b1199e19391d08b87170c681465586b232d2305d1d926724a522e7cc0917fe4a022e4d0eb240a474a2d4c8cb11b61c8a2ccc32d10c9165e5a192768b2b474c91482b72519152e2f6854a8b27497c0ea91028a9756dc9314535ac4e329a293c0270b410cee683833a88af5354061845723a20ad49134525845a0c52270c13509c1148e1ad8367198901ae12380ef00d60472290c21529d1145e1d2817f023d14463cd85dd28b1143e80e828d1b6e1d7c9f98c868a1b51249d48ac88a0b091c113450186f24daa03dc07b00ee047a231c67508c5053601d814c89d715bc9a344c7804e05aa0f0c1e1023d12fe25f84c72362120c8c944c788ee11e48cc44bf979646ca25ec0bb023d11d636286f6841316042868cec80030004104446f80023fd222dc00115fd11360008aa4886300045a3441d80022c82204c0010e75101e0008670825b000409641dd800207721f0c001080d0f46000846e877700045d041bd800206f2058c00101610dde00086888697) (q (ReplayFast.packedGroup 6 0x1e404c80a103f60d1401986d90ed61834245869b06ca0dbc2a58a4b1f910dbe18182b12d2a0cbe197923d055e47b2197c2bd29cd0c0e37680b307060a9215dc34501b107ee38387450e7e01e4019809303f60aec23a95370dee0a3c360828285770d1401987d483f701e404987070e6a1d1439f8345077a00cc082880107420e241c281772a6e542c147821905061b2406c85190576122a0c9c079010200cc306848b0a1e044c0b982e9060632c441b88330fba20a441e8193065e07ec1b74801820a1c1c39f8345006619bc3f347078c4220043cd870690030d140198621020a54243ea4345813e01e206dc0b101b501e61a2866b00f10aee81882bb0db6334a1a2c079110a1e8c1d08847077a00cc40087450e6a186430b883b020a05dc3668344900301e44008884910f0dfc153437786ee505a15dc89f055e0aec87d488580661f54423c079108e19aa437c69b1a4d211e3b88120907f1a6c43747078e0e19ba400c7a32a121c1e81987068ee357cc14b42f786ea0ba617b8aeb05d231d217bc2f705d62af229cc36511610dce15282a7002e15449a4436f855e0dca089d5b30a7101e6019807906de00cc03c81128ed7563c17b82eb159901e603c81208c1b53bc17b82eb14e5143e287860c868b0a5410c83448c1b53bc0aa8bd08a732b741748c708a1f0bdc1758a8a868b0a5c14a858d1f1901e63b583a100f20d1414b83b300a65a5423a80d901ae09240f880b11002062c25d44758f3e11d21a2c0790ed60e840198253052e098402996951bae4fccaf9901d0a1e0a042a8875f0eba1e6413f89b9068a0e0c06781f703e214e4267940126d61dc45c7860d1a891dc601982eb0ee22d8a1a2d3e901b60e4c0588345070101e603c87fb9bae0a5a03cc7fb00a601e482180330ed60e8406c824927e6153c1a1829480f31dac3fd805327d2094c13083a10fc2100409280b10a6e036c1c181f127e6153c2a98ae100f1207e1a586af0a9e1b423fdc033052258bc20047718ee24b0a3dac219068508b63a4822c83ff07fc15e908a8f671cdc3d9473ba0ce085439d4775838a11b23b5c0330e091ceeb0d855906851c5e6d988648d97185c3ca86190e6a195636681768c370e0c06c458ba3de476c1929140839f1004258899a806700cc31d9509039e00cc443838c89f7121425f433d897e1224973422d842a0874b4b41cf8066073c9bb827d28fe087431d82c900360e9c19e87951e7251641168518867b00cc335858b014200cc0e7937704f2162c19e947f01e6525c04c80d719a632845b5443789f6452425f8321086d162e14b8033039e4ddc13c827d28fe0874164801b0b1a162c1c09349003259bc18a458b8bea1c4c25741cf839e221c01942db8eb21b2c25741cf806618eca8482db0066073c026881e8a4b195469344e98abe0aaa0e7c0330cd60b6c04c809f039e3c741478279006602846508b6b0e7512562228cf085b700cc44382da860f13b468f42ff86fe0e3216dc0330cd60ace14b858d2c7908ae5928b2315ae0dd457341cf8b1658f2063c4e709e6348a041c0c709ce13a45924061847a29e2019c1cf05fe018419e80330a4a020c77f87e904920e2414a810504f60b8410e82b305b607e49f7810505c2148411542db820a0b8407982c90036583428f845f17c2186a159c10505c203cc029969527e607c424a8be108be0ac691f82b325a9020e0e78061067a00cc29282ff0592006caaa829504fa09ec18382b105c21da404195c10a3a0b6c3438de485631c5c15885210ff21fec458815b155d0ac607984c50592006c02b960d03ea147c1e08aaf0ff604f4158932f11591c5e079821500a65a549f981f703e212543fc87fb155e056c3b5852785664562183c10505c2087410a80f30a4e0c1cb0693ef03f1149e02980d68a4b0cf4077884f0eea3c1a19ec04d050a0b7c04193488067018417f81cf0592006c19e8eff052a09f401993b30422085417080832b82147416d93fb072500ce0ed810505c2087410a80f3276200cc3ae879907260e04292852100ae36fa292d3ff11950cf60e784c500c20bfc1d3838b072a1c3caaa829504fa0b6c42782e1043a03cc1c0939b00660cf418387930a4a04ec29087f9114e2aba19ed3fb29a609ba183c8c3116e0cf47e442db8592006c082863f0207168cae0406b8e2e12ba030c1cf00d601841c18103009a0a142934103839e01ac03087e907060e2415f88a304923bfc17f9399052a0b5408142bf8b2237843da9348820713141d381030456063c0d6817b0622117c16d82bf25da432c26c810918190b6e4668fc884572f8422f8fc88207015c0f1811f034208ac0b5406180d63bfc17f81cf059213140308295009a20fc9a48527042a03bc2b58591070a4ecc16d829501422f847e4884702060afc90d92b725a2167c02083cd10b21eb496185bc820743cc88a911d223e167c3298f0a80c30b5c0e7828500d63bfc17f83a7110a0b6c030960d0b224d2400b90050002232c9f087990d5901860e7806b050a0b5c44282db098a0bfc1648307057e231c46d8721020622ec84391971d4a3aa403091a891b70afc0e782db00d63bfc17f88cb27c21e641c9845f06f23f24955831d23710c1e0e7806b050a0b5c44282db098a0bfc46d86d30e42040c0b490df21b6437483690d50aea194c01d83070a79) (ReplayFast.packedGroup 6 0xa1cb2d94bb035a50a4089817b08be0c54198838105d1059610981650066178408282bd05c208549d8879908ea18840994165813604cc019858108ea0afc2f0848b0c1a084c0b282af06ca575a157c09b026600cc2c08475057e122c3068fcf06ca0abc28783891db620fc3b542afa2b20abc8a042bf857e3f7a109c0330bc204140b28475013616d43f387f911860af417082df042a09c4109827905e61fcc44c8cd31f761bd43be853a857f542c1c2909a82cb11d4099809b00660a1cb2d82bd0bc2041416f870302ca170c44b8e6f0a1d0af6099803308ea1af2158c5f726b10a8636694d68403160431140bb81763e8a099c0330bc204ca0fdc3a705c60b7c20380f32009076e2c3828b050e546429082e2826704cc23a809b076617ca0d5c3790626157c3e84133840206ac1508475013604cc9f087990d3904ce10081ab026617b41508eff08ea026c5f041ab8356028415081ab27c21e64127809b020a04cc6c58db31dfe08041d383bd00660a342909429035a16ac2e082e1112605ec02a86ad03b61f441c983110abe07dca0b87db175210dc087822a83b7026c30d82a083570414099809b0066076c14481aa83b7026c09982a11dfe080423a803317c207ec1f983f911d622ac0ed810f00ce00ec04487c310c24f743ad91ec85430ac40508201054217b404d8475118604cc1468279116d0ac623a8201026600cc1098ac085430a8405082a108ea026c09988c31266132c10080330b6a0a341388279116e12cc557869f05a6208437042a18402041409984750136084c0d5828c8427026c13882790b750806082813308ea026c019858705160a1ca8c82e305be085429082011dfe4ec43cc820904260e0c46542138066161c9a4801901362f84a8c82bf06220a82100c475013617ca0b2c09b09160d94306413382660ffc0194133813611d484d83a100660804390860d056205948708133080e0dbc19f4165856211d404d909b04021c8430693b3042600cc2eb87e9050e54640b281130a1e0d5c45842b188ea026c84d82010e42183401985d70b964fcc14682b10616149a158c7211b661d0c00f8bad0505080615e809b08ea426c1d080330402093c158828d21c20bac0d0812d137e0df417a42eba852360417a42b188ea026c84d820127c21e643b5875d0ebe0af424580330b0e0a1ca8c94bb2852044c158838305ed0ac6019858701361dac245934907261a6c1ac80171f920d4c6f094b884030af404d84750916183410083650bd9080623a809b0c1a0af4245909b0066161c143951905d60e241c1876b06e60ba434d836506ea0ac4089835304010bae04d860d0a1e14e215ec09b08ea426c1de8033057a093c9f082090b561a3c82185c1015e36cc29042bd813611d4019860d04120a1c15e93e70a4d0af604d860d0916426c18189b92c0201442a8855f07060e14287876b0d561a6c1b2918e84130a340ffcdb727e507ee84882bd2161076e95b82bd23c5047617a828c813700cc10495cb020a026c0ff81fb04a60e8469089f9023a0e0c2d4809f105e18840ed411d841240743af89f904a6348401995cb020a026c0ff81fb0b9a027c417811d0c4203b42d4839321c2116414641db825a438204dc1fb041200cc02881f10b620bac04d89b1051a0cbc077879d03b50cbe12983a128ae16fc29b82f50276297a175c7ab03f707eca6241ffa7320a2443441fb8a4607ea035c3810e2601aa0fdc03303f60824ae5810510d20a249dc41fb813e08241d989f904a6348401989b10b860a342d581fb019e07941c180d10c4258043bd852701e21c4468341fb8b86082480e877d076627e41298d21018607fcb0081fb0c42149a0ffc20913f2094c69086210412170c14682531a4240743af83b304a60e8401985bf0fc22e6417a834f06f20cbc0ff852f1a0e064438841fb83f618041758b6516d22d7c11b89128c0307ec1758b3c8b53161ca8c420984125904104809b006616a42d8828d04e208940f88051049a036e0d080da8b530824291c09b06db1484a2b42f58b560d0a104c09f0411085e0aa91888413048417a80330b0211d438f809f0a4600cc17a858108ea085c14682710412089444a8406842f148c23a8b6105ea4d7c01985810b6a041479983f3042e04a4310861f0e7e1d24aee844d0d6a0db43d786971105148e17a80330b024fca17ac09f05e90c2eb0986c885eb00cc2f08601299600cc300810510d209e41438271109e11d479087d707e6567430a8763006616d429188eb11561ebc18582f5162a1e4437a8cc28a4716a417a87af0a451b261e18c2d080d180623a87048b8700cc2d8c58727e5159616b828c8a4f07fc19781910a5d0c2e18585c30cae109c95f44758bbe00ca1ebc84302590d163a28589089a187219ac5b10dee1b1414142bb819e15920fdcb4516f22d9c5d88335176904ce300888680f31c64aa8403383f619ac03c80a1026607ec1a280330db218343f493b30426143c15d8475057601e401986d902661fa405081fb068a0f5a23ac28502ca044c1ab816911610dbe87085ed06f20d5c5d68112857701e409980330db21fa415d4133820a07ec1b7813303271e54334413386de01e404c80a103f60d1401986d90c1a122c1c483850a1e0d940c984751162152c0998285040111d67e783030a4e46321b7c1fb0cd6))) (q (ReplayFast.packedGroup 6 0x23b605c962c8887110c2248aee91d7111c68144fb89f61a6c58c40f981ea03e2474c43f01ea10820e3c1c72cad0b46236941705a20712263c017098d237667c84e719ed1a36386868c91b711246d44307860e34a2135c5f704d523362248d9a91974db4af548c78a3e506a423c1e90d45183e423860e917731241b28b4c915b22b41b1835519a122de5638d2e91632b646c448ad99660d6468948ab960e03145f548a98b762dcc6b048a795ee0d8c59848a3a4c649548e480092205227e05b88388a4b14941aa836319b1226e333925a91331324a0d44bd816e12f244bd0091891138e63c84e287af586c1eb42cd98562d345de8c4b187e0b34624489199a20d6c689435f86be0d9c659488780662eea2a2c5452719127e92a91c905d22f1a218c49f0861172e5d585ca910b1ccc000488385da2eaa42ac03310a90f165ab8b5b16760f145aa48718bbe0a52432d0d1021645a242ad17122ae0ae4868481b912245fc40d918e908f4dc41e548438172047a41fccf917be357a41ed383188920ee2a99348906f11140cd414382864952419c10b224120be5c78a7b088e2e12414cbe5018a2c02411d40516d91bbe37792969043099433f480da0e62c3c92d453d8ca214f2366c6cd06a120162bb91c290031b341a647f984762f22377d2c70646479a374c1df04c519fe37786e9040e0d2c33f47f386521fbe18f91c6827f04fc18b47e783be10e22e1c5c31719049e57881271a1d13ee27d87e71666111c6bf47e78886112458d47dd82ba056c5a045a18e2633cc2d08d428fb74d6ca2747d78ca245c23eac1ed03ca047a27dcb371b5a11146c141439dbe472209fc13f028512fe04d8620867b0cf425f848709f51bde3b987650ded1ede8b1847722d519c68b787b725251876338861c8f6f0c9492747a7a2c2499419292468bd717ac910479f86f231ca3cec7930ded1ac634386b086631944198460ba392182c8b0471793220d2a2ffc5fb0bfd19f633e87168efb32442688bb8807b00f4022804121a11dee9708bc723fd19f69e2867d161119c6338913d065245ca333c66722d11dc6941832b22d11dae3a48c908ec71e9c4db475b8f3e1b1451a4759a2d20cb494146e594f62e3c2248b8c882b105437247198e32174a39dc793107519561d286548dc3011c370471f89764dcc4118f1e8e33567430a4717960e34dc2238d5c8237311c08d8c448e2731245a68c2b0a1a3112383d26522c2122492a4705a4aa458423f925c8deb350c58084491a8902b678d8f4f015a3d52376c2af108100f6882803d22c51b8602090e28bd301042f446df97da2f8c2218bea886f33cc6a38b87086e34fa36cc515192113fe2a784fe8c170c84923442f885e182a2cac0330b29165e0198596885313b421440d588fe03522e3c6ab0b8d06f612281bc8d930b5439d45a180662eaa0d9c5790365105e3c584168ad357a42d043bf877e15a22f5c0410bd51b0e01994468d6700cc35942c780660b1a17ec03305f91af63cb87b682fb1e24a1b407f82fa01fa355cf8507791a761bc85530aa2215415546978132024c04f83bd006108661388218858700cc16144cd80761332347c2b910190c6616083188c3b45848e4832d24c902ae01980aa892b2bb424a8cf88c37472c93882c122091836019913d22e20b0486846019a8634c42228b008be733fc27b8bd88bdb26f43c18d2e899f0d3c61884ce89f711ec27d92e48bbb0d9468945d786c60d845d142bd857a2e422e5c36106aa2dc20a1c143023d170e6b08beb1136350a2e0c77f0d361b7a19ed2e7067a22a425f45bb8a5216ea20ec141083916ee08684f309ea2fc228cd4f316b60d8461c44dd8c321e5428c84dd0eb114fe2ee87950cde14e633587452b8114be2898176830b2c4c0c2452796260072291c28f2a6e0a5216dc2db02ed143e1218466882b052c20a40cf819e034401845058fc20e54282838c89df0d2cb0244e3988a2eac61542e585ca0e52265d5d508e201e210cc2250431125e5a68c2b1882312411d887089171c6422742d1804e58b2074c0e905a100763cd8881003a162437b447599e62eac6a1445f8fde35546a184ef17d511661b3853e889f505c271443782ea335a1a0d25524b2497c923925d068247221c0d10f056b476415a922e86fb4a0c8b4832524950dbe8e5927306464922198c44f27b902b62f880ad084e376424b42eb80660baa02fc3b700bd0cbe0198e2d1ede0b0475d430b98ee0c2c15c8c9e8617439415b90f685d70bac93843038066304a17bc5a70da10bd69b98b6a85e74a2c92f86db251d0abe78082ae831b1b0c0c642eb80662fea174c03319a90afe3ca861903090af65c98b7706ea2db2157c0331e36566c716424f84e208941418b170d6d084e9119105057249c20edcef1011906b62b8856d24e105ee019907082cb00cc40241338066044e91092630572440a04dd4c52986027c2ef8770806700cc1ff8475006604cc2c0809b02ca044c0bd93e10e421d843cc81db1fbe0b8407987170a4105ee01985e102260af4aaa816508ea026c01981051186076c17080f30a4236cc45b95d68227059423a80330266160404d909b057e0e849f0824f0e421e64089828d05d6068443280b11b65044e09980330b0211d404d909b02ca4f843cc861d0abe1c84245875d0ebe093c15f85b504d2) (q (ReplayFast.packedGroup 6 0x262c8d04273a2e602ac019828522aa09cc8ae82fd85be2f02139c3ff236e0a148aa859f231e45cc01980a1131a54dc8dc856d0ca6403c5ac88d111b22354401882511be4dec8d085d3059209cc1ad82fc931b54dc645498b809256124c4c31b000d261eb1a915c930b00cc8b946c7851e086456241358d8e04d24c1ce7108fe3d823f8d3730fe219624bdc79b066924b64bd892d259d25ee4bd92c908fa4aca4bdd32f08f24ac24bcc8e51911150601d85408ecf1d7c3b3876f0bb9172601985c922120b049464977851642842c3857b2a3245842448287241a019470693f31019246e1438f5300ca4832485c7a128cd23a69249163064a49ca44fc79f023510e621c82d9087520062bb8e0c8f8b32543bc47bdabe618723cec7ab0c391ba604d86e88e131d1c3ce46c589562faa349c4b7168119e635a8e628c57162417180008b7b23a4b2b42e38bea1c2214eca8d14d507ee0198bfd0f8d0216019810f1241001e00391e124a602149548573006607ec798929c83f707ec92992a3021e0b8a0fdd2530066001c8f081fb053a0b8e1fd90aa853b001c8f09253010a4aa401988fd0c5507ee5e3929c810b494c1ff90ab010a001c8f080330afe0fcc951929f021e246a06dc1a701b5032e362879c810b0fe494e4007898a4a7404291132be616c495584d92552032c855828524a6486401986530b3e22242de88d111aa4d5440188df000e0a749bd82c9113d032e262929d010a444caf992ab0b6225dc9544085898a4a7494d826100821a4c14585870b520a1c855934922fa486400b9253006602ac08480850f7a1f140658679014e48cc9508603055220040fd82e310d2148453a4693898a4a74020929b255225e4855890b1bbe45f443081910f861a4c9294979a552131494e80412a6e0a1492992ab2432194c444490b898a4a74b2d890b2555183e2bb860e92ef00ec485c54124a5238626890528c570fb494f45418ca615b4019862b0a82183a44fd2a10ba648ca409c5e70bca49022eec177000254e427c45d7970e175c2ee47f7884233e23e8c6a5074517561de8019004239b42ea46819cda0c5a2f7cc050bde311a2acc5590aa254e434046298fa218a23a5c191170d15863a58561085918a605d81f888ef242c23b88128bd7498c88185eb24a9119628c8972885b1c8c3a54405807e589444f4131ac16238409740e7826200dc2ce87a9111a18a43fb936108ca1014073842c92eb1e8ca2c4751a7365754abf418d8596063228dc6c52aad065e45e87d902e60d5c0cb44e98d5a1ccc28d44a78bee1d42182c3110626009c27442b7a19e437415b90cc84770c1467c823b17190c16121930a85df129c1778304894f027404d84a7184525ce92a91c924be49942418ede8e2f0e945b58f448c8f191c38b426b887210fc111826a92e30a1c1458870913f00fc996426582c6058413280310376227a1bacc171892312c1ba8c2692df02743d5496d8d363652374c61f0bee1ba24b5cd670c12358a2ffc09b0bfd25a604d80ab10d225924b3c033013a026c83b4965806630ac9c28c4692c715d42b6929284ef167c13b488b8066258a2ffc033015630bc62c886926650db62ff888a849b30aca328c48813b590404e824d03e20db2126c09d0499047608e8296849b048412681251c72148206dc05101b5258e99f8c5890770c4418980191075146e28d817692bf13642b6857525d502f605e841e92bb09c41128d8128520d0a4adc58d0c3d256626c895925d615d497449598ada15bc976415f85d2050a030c15f00c125560af895504722bda4abc223029203e2408c811075525560af806116fd05166328c6b16b205146114953999647524a7cc49188a2d342498c16929709e4ab448eb8156426c1d381768887110ca8e844911d50186120806092931e54a704947a42e454c192920a928325045a6450b8a165844af8849d089d25167f285f72c56107a4a1c0331571211e06c8051108d25066248c1726fa311223bc48308ee4a22459c7e31c2121b6436866e815b08940568f5a8a9322cc59f401180224cb20eec5a30a920772049c297051e024c49fc219050524f625c86ac9277173413e828e91bb22e440b82ce91b74dcc15084ba8b8716ec2e18cf8903f042486b4813a50a11f494744e789ce13cc46d46c9a3d22f1c959461b8066186a197c6f32c090abe157832e8bfb087436442d98bfa0b622ccc2670b31146e3af881e8823146c208401d803a19aa3f8c2670fe1122e01988128393072424542bf857e19aa36ac8dd19e518ae01d86d48c5318a431587f689c313842a9914a923f3404688891f1a1d24d64b190971566111c6274931818a440a497c3f507e60a5a496d32f2571210e6158fcd188d108654e8aec85b30b64b0d426b84d6210c21044eb8db613aa495cac1051d24a61fc888e858b015c162429187f60a42270d66303821382276c4f3091d020e04184ec924b4a0c93e847924f501be0f581e300dd248e2cf85711e19247648e916924f611fc935491da4d63b7c8e8444388862be248cc7972bb924565508a7c9227042c5a7444388862bda276c4ed163d24462798bdc89db2ccc2768b28921f09c4344490ba4da49cc23c926e8fb71f6c200447b99de11ec69247178e2e1aba270d14b2cc6156c2704905893a11c247cd1d1178e49aa47bc2790521) (ReplayFast.packedGroup 6 0x874a8c81f103fe153c1728b1128010a069b993e282b303bc019815900a60a44143969505b2375c075c11908020a0407680f101d6026ca279373093a16643978bb918da0c0e3b8925a85df49fc2ce927485b3089410a821d20160d0a161c0670dcd0ab64bb9254853b0a741af835916dd0a764488ba2852305640ffc11903fd056608c828d053a0a4411185fd01e2046416c82ad07ee03b49b98159069e1d7c01980ff05860894850926324ae019c37387150a124952161c291044617f4156834f0ebe0fdc10a93b1055f02742c242ad81de0a44075837905490a4608c830301fe0a7415682eb00660a4403383f30b2d0ab61fc829d82320a5a148c6e71ea615fc8eb4275aa361002112c2ad04ea0894138829d05210a6e14d8a910a910ab62628274853b0fe413ac2ad1e8a09d471684fd192a39c419596951ee509d615782ad04ea3dccb0682ad1e8a09d47b993931e860c74738427584ea01041568f45053a15c4112831f09d63d0c46b96172716217c4c183cc855f09d402080c3053a0ab475d82af2c621ffc42f8540855b0ab404f832d053a16d481442ad853a16d4112827105290a762b383fd053a0e9c1d082ad0ef2030c1618702855b159c14e82ad05860e9c1d0897121350ab614e856707fa09d43b687650ee60e840619695055a0a2c4b888eb074a39ec1778e76874b0e841d387650ee61db44758967074a06441778de8874b0e841d38fbf0912222a177c3a1074e259c0198225074a0ce41778c148acf0ff4738856727263dcc1958f448acf3d0c738831d1e890ff62b38c95055e0a741fe8ebb178e09d22b3c5a905390ff62ef8c9505860cb63b687650ee60e84475429d84ea3dac019832d053a58345e38eea853b0cb47b587770eca0ff4775965b0cd20e941d383a11f6e1bdc14e809d16d50ff6830832d271632aa196c3fd1dd63a7c196906127260c847ca432d87fa3bac1968e9e87fb3dac019822504e20e941d08fb7052a292c37b80a107f9158e2b8954e8a8315c445a44fd8f8a13f2269c5890a260002266c49d0fe9118e36d8f90841f03e421d41d18be24fdc9a5904a839b0734886810b25010736084810f2259053602995be82571244231410199ca35246a28979187d018e0528577029a0ed42f381d1039a00d4b04860f120613343c0885702024d546e9862f0cc623bc107812b00c6134a297cc9d013620f2295c5070d210db62428e3681b7325406d422984520db209ac567026907a631d952a83c3181c4af406192aa14a4030409581360252069c09b077a09c411287950a5d014602880d303d232540f044318b0619fa1bbc43106ed14262c788308577091c15d44118dda31ca183c7830821031e0638306826b156c09a44a58b0620821f8c5810bee177c30f429b846208cc11a8a78812b0a6c2fc94c5016657cc04a82f1992e0a5a163d28323a20ca492d42c3813e4f0214dc62105360e1ca85429b8c420a6c1c388668537091c9f240ad8bf23c041eb40238b02177c44a963507e202b40198aab188e0bc417c8c0518560b843cc8022815b0fc43a2874907f202b425b85e107661c5c2ef8c970bea158c2c088952c6a4eac27f87e30b6a181c1f9829909561f9caaa82d108ee1422056c5810bc21d143a4873f07e20a6c2ef8c970bea158c44a963527561f8c16383f3125602b413882c310810b1e1fc85df27c216041f984b30fce0b4433e847708e90b0e30e8225192e158c2c088952c6a4eac27f87e307e612ec25287e70fe2211c33e845712810a6e3a487450b02177c44a96350b6a181c1348287098a596c16f8c911a8a30fc6448d470c5e1e1c161865f0536239c672880f070e20a4163450992ca33cc6a28c89160208fc37e43f18bc2177c64b80ff013e28144fc896507e2131428490a124aa246c2bd842324c9142604e85e10b090fc604f809d13f217842ef8c97140a25943f181212c0a1e7217ec7cf04150a663cb84ab113909ce3c981dd0e7507ee2db8c22802319743fc400b8022002c1f991b68017002c8dc83f1233200441fa8299211100468ce800b23720fc48cc91ab03f60ffc13991b722a2194400841fb85fa002c8dc91ab03f642248b986572a610bf68ce80ff05fa0fc428442fd801646e41f891990aee0ffc8089088853315048b9400b801645448b9803307e22f1c8cc400b801616340fd8287130e45548b980ab00660a6417e400ba36e09cc844917300660fc48cc95f321be04242b8800a87e30fe41f883fb21110fc68b983f1021e46aa1f8d1b707e2437c02a803307da467447e886322a10fc68db80c3021200cc04081fb2356048432d8ab483f714ac335852b237245cc01983f121be07ec844810907f246642bb800b9ea6002c26643f1a2e600cc0fd908901360fc48d091ab021e15cc8ce8bbf084e2ab22b9c57307de14ac8dc83f1234217948b9803303f6422432491990076183a1f8c3f122a2014c04d95848ae719ac295c5df03f60a5c29595f321bd14ae0fd90890bbe45cc084918f22e602ac019809b19b6542455b836315510fc60fd85df2b6100468b980470ae600cc00843198ae619449ae831883f745cc3e388d10f520ffc8db88d523320fc48ce859d2356027c13991510a5607ec86f9351084e20923e3c3ff236e23548cc83f1233a16748d5827322a21f1c8b948d5930a09cc5e39150904b))))) (q (q (q (ReplayFast.packedGroup 6 0x12ac2658390859b026c6248c4b187a2aac3bf8e75188a558c6c784b70599071e04d83bd0c6e1da42fb8639083602f426f804f0cca570209ac5f701360ef430c87490e8a0fc405586390c6e1994289841b098202f447681c703b204d400b801f10da14e41e984010102068c25d95631b1e10dc0b4877c87e30fc4337426b84d6595a1eec58907b90b8e171879b0d4e026c1de87d085c7026c1de82e306da1a94226c73109a50db617185890f361bac226862285c70b8cae08cda85c719941b6809b077a17142c082e28937160c1a584ae879f395c6df8611070e24f21afc1a902d1000e0d78002858701049ee40858a962034042926321424724451857907de24840339256810b0fe41af83f3010a478c8f282c323d902165e392b7255a4abc2bc806701090d7e8568bc721210d16122809d02c21752048c09d077a025c04883d6861b176ca8442dd879e2e7a11ec35f1a7d05360ac812481df08f400d8c89029a03bc01980ab109e02541d485ff04f2306c04e849b04e22d4404d8c592996315c3448c5b0bc24cdc7d8415f86423072077c09f09e203bc07f90a102be0b74186920d012a13140329263100249520afc09f09e2026c27e82870bc20fe42c186ad2a72581427c873d068a0d2c2b2815e89fb0a5cb4a812089e3027c27884fd18f913c627882792d2a0c32278c09d09e113f604e887d09e10536a62823d1912265404e94cb01360534138827909fa00cc0558c5916a2315c24d8c1b109e1a2404a8c5b0bc24b0a27ec995013a19cc04e94cb132a053413c8439013613f4636947d06f2559227ec09d132a053413c84f10f4d10e621c925a829b03bc16e814d061913c61b0835516dd126e60d835b16a110e61b085cb00662d42081c10309f90c861d08be4861b03bc434843905b908f664494dd19e5054601986090a61039e11e81750d721e1c98a849b29f222f445c806711f621e40ba86b9047a126c0a887872b560c3427894f90cea16e401b80e729a10ade15b82b9058244ea11ac58b046a002c1908006846b0c8c39541d1a2b246248c390d303a2460a119cbbd046a08cc55445dd80161b6c8b7429995262f8c2238bec844b089414c44d3844a134a2e0c2250ecd01be112806e897b089425e44e9844a13a22dbc2250bb9165e112862a84d70894135457f844a191a132c22504c90b1611282c4823b089408e4573844a1b2a1bbc22506ed159e112888489df08942774431844a10c209fc225027d129611284a48a9308944574543844a1f521a2c22506891076112841c89bb089426e4541844a210216dc22505b514de11287b28a37089441c41a3844a068a284c2250f6913f6112873880f7089403d4001844a0002237c22508dd116e112845a889b08942264409844a1022096c22502590f4611283d0877708941dd40b1844a02c21a5c22506950d0e1128342892f08945cc4407844a224a0d2c2250349050611281408443089411043b5844a5002103c225040d07f611281fc8273089409c4177844a05da08fc225023d0be617c844917550086112831312721c3c01081770a3a1ada1d6cc7312390e9e28e884e86eb429c0c8917086db089420342bb847a08c45f541e9818a2a1a0d7c0ab06da07a428d81e906da32840198375169a305c0b981e901560db415d81af188e2ef4ae58869046230ac138878f06b60eb442688352b9a31042568c45283e30fa0f4c37501560db40f481af10d209e41d341e980660db42ef81e9182e09e4a81948d052a54dcaed41e9806631241ba8b4d076a30ac1b3809b15560db40f48c45092614bc087947d052239041ea849689d713943a94439813e15920f4c1e906d90ff6119823507732dec04e8aec874f532c1d342bb835e0dd41dc87e907fa10e4112823b048e0db407786ab0066311c5a68c4512d230ac60b878d04e209ec1ad809f29be31f429782bb226a310221cc1af29960db21fec7e906da09e44b443b986da06bca6581af06ea0db40558ccd074f0db401980ab188e2d3460b8c451892243c43441af86ea0db401983a71dfe0ecc0d787e90236253a0d7c3a707660db477f83750066311c5a6811b182e31140d78bbc86eb0dd41dc80a117850f5e11282450d150ee6050836d06ea177c14a82790cd657cc1ba836d1942579404e803315564c5c4064375813a0dd41d3c03310850dd69f0879929f61c841b68eff013a00cc1ba83831892311c08d8c45182e312c5de85430d760d646fd8653287217021bad3e10f321c841b68eff00660dd21b6c36d074e0ed63d180ab29c10e9e1d380330bdd0e9e1b683a713f20274ae583a4874f0db40198bbd0712572c04e8033169a312c61f8c4911760ecc7308c44874b072c0b483a10bc61ab400543a1839605543ee8b8687331e54a90436d92ca026c443435f82ea1e441dc432d80320c24267425f844a097c10c829484b72564930920d24ca4954881924724c6488412d859f076a01041e586770bce503a18cc4b308e10b6611286a2852356742e9843885030c64a8b8ca683ff08941eb411987320e7c63d40ed905230fa021c36d28f2010a075c2252d2a0a4413080530a6e0564076811901e203bc10a821d013616c46eb93f303fe153c1a180eb0502051c18482d913f20ecc1c981f70a5e0cf408042d981de026c4b24291844a03bc007826100a614dc09d80ed0446) (ReplayFast.packedGroup 6 0x13c05b80d1071200cc84d853f12864c5c40d4043816e03441de8389008613141c3807b213602ac2b9407b809e3244021858d016e03441de83892be654d40488d33002a006439f80c1062e157c3668287066a175c03d40c199220fdc2eb87a680f70244a59925524be499488191610f4e0f7c9b5885724ba223409584ba8087013c05b80d1077a0e24a1a87bf05a213141c383c706e6426c648807b27e616c402985530182495492f926522c24984192924726d64974ac2867500864962060c0c129ae175a060c3170306175c4d5941a80f732440e5809100df175c2f5404f816e03441de8389009e01eca1a82d103e20e1c03784c52a3209b41b985531c2203040c3813529ae131a060d5190a9e161c0f581e321360d0c6db80a116d6096a037c06f00f607c406883bd05a202dc1c4804f213652cc33e925b0b9e225a037c06f018201ec0f880d1077a0b4405b8389009e426c1fd81a9040101be03d80c100de02040f1838703e203441de82d1286a02dc1c4804f2136072c26281f9044603d42cd851f08ee2a3c21b41f9834a161418840c180f607ac0f1838703e203441de82d1286a02dc1c4804f2136072c0fc80f5043a1314a8c83730a9e154c6db80c11c220d0c20c94d726e659ac2c284770bd5087607a811d0a2e131a100c5850a9625ca0fcc07b03d6078c1c39435016e07e402b8201023907e60f581e3043a54640fc8135023908762a785531b6e38442678342840302dc03d943503f20e1c0f880d1077a0b443df8389009e426c152851f026a104402c8464826b1664267407b816e013c09a873f03c607ac39a965b00460a3c28480cb040201ec06883bd29661b3c1a4811f01ea147c25d41f983d6078c0378187023904d61c394b3009e034405b8389213619f43f1965b0269013e4a481f9070e14fc05b80d1071252cc0e581050f7e013c19f86392cb607c4166839083f3177c3ca81f90ed25a2c7cc41f98f2a19a4b2d81ab83520a5a079d65b052d02de1e88387045a0c0c06883bd016e1efc0d582df05c209ec11180f30142231a0d5c303070e08b4122940d194a07e4314855f03560d1423941ab81a208b41de8303070e02dc168940d03f2024412286290aa20a8c18981ab043a4fcc1c4833d069908761de8055014222620fcc1e302c2058c1e0851a816f02dc16c822d0c7e07e4b2d81e302c2058c1e081a505e107e6181822d077e024612281f91a6608740489428877f02ac3de42d9845a091418180d1077a21cc170827b043a088c07981bd118e07e404b82d8816f08b412283030bf2219c05b80bb03f20694b2d82f0869b2abc4568340862708b4122830302fe55547cb84bd286a0e1c209422d860608b43b787bf0c7618fc1c383132aaa21f413c862911660d32189c22d0156191431d80d1071252cc1898b6b0cfa496a189c5e12b8108b61818313045a0fc41df938c87e30c4c11683870a7e03441de94b310e609f426e84ba86270c0caab8279286a0e1c43942d18f261582116c303045a0b443c985e108590b461168387060603441c494b303962dac16881f12ae60c44262854b02361bba188c1af24be499492a88a3090654642f58551098e0aaa168c38916d60e1c18180d105a20c4418980270baa157c60042d1835e1e9a116c38707121cfc2a0887308de09f41688b6b0fc60fc4116858d0b8d0fc63f186d101a252cc720867d0ddd0b462a087350e7e181c1c3830301a20e24a5985e1206e1afcab2867d05a20fc40d7892487e301845578439123d0f463ca94e286071d043a481f5070e0344a59938f2aca19f40d7830284031cd406883890e7e23ac10043c78a6e15140c9413f827e32421ddc16307ad0e4622b928323a2441c93c857d080902de05b84128703046c091437d82fe0f5a15ac47b0f6e33ba091c1af169a3114615836103350346a62812301a206bc15a81f122d209bc17ad1d1064e496a15ac2b103e245a2158d28304d70cac92d4123848e537ca598247298a027c29781250066048c0ac413f8a562ee2091d4b3048e531404e809b070e1d143a481230fc61eaca2a8415192204fc0788c6c8247091caf9822d024508063a2873f070e1f8c10081352cb61634a9a837d112a00641dd4201a96619f4100858d045a2254158861e84030e1ca59867d2aca542c08d87e30e8a187470881f10e2a1fcc10041358e3a47447088758809f1d8409a804e840300cc1c041f382d252cc1c482f509750606122941b0a4206041e841c783e6026c0e3898b0bee080402783bd07ea16f413581c1056a527420c843f042a07e42cd95d52a120e3215ac04f038e0fd42de826b038217dc04d81f3056a1c644c586230b1a08041ee841f11da007c22d950928fe0e444bd82cd08ae06bc38942cd8a5e0b3466943918bee188c2c6892a859b20fc24a801306ce2c1453d42b58e3240d415a426b8bee0804027826a856b0e4420d41f38bee080402781f304d754241ca41f3838e0fd42fb86230b1a08049e5804f03de09ac6c784d11102336c1fa80a1125607cc38f8944838f17dc3118201104d02f63f68cf8809f17dc31c8665098202f4476804f07ba188c2c688270156068c30e81f5078d013e0e3809b077a18dc3b485f70c72106c05e84df009e4ed430a86650c4e100c31180ab0b1a0b34669845712a60e4400986db056a2f121c8d5631b1e)) (q (ReplayFast.packedGroup 6 0x2de39e8733009e000420784e8815f583c1c2837900c61cf43998267035e138c44f8639072e16da04bc687012e02bc18b4097812e02be00c880a812f13141bc836900c6007c38d8097015631cc05784b92d0e249c8b890d1227a455c2f3829f10ee06ca057c6872a35025e34383150b1e1d1c39e873304ce0b2c2ac865481230e141bc80630e7a1ccc343826704e208641a384af009e06dc31380ab0a3a077c6398c2b155630146238c3d19d6111c333408596320d8c2214063803e0362021c09b077a144a00dc2c90036147200fc0430e8a007a001c00300c501ee00195ee80c3000c467405580062322027c73d0e6605da024c5190285007e02a839900aa0124021869501a20e24a59801f009e01ec042873d09de05dc14b86b50102024428c8061155e230c4998e7f186a2aa461b8b4b08925322042c733008501ee04b8042809f015402180d1077a013a00fc055008603441de801f009f164439e87330b6d007e019808500f60154024804307120e1c05b8027003e02cca068ca50e7a1ccc4a8834b009e0004a9c86af054e163ca4682b5053a228a00fc027003e005c019804301a20e24a598c7303da02d4057873d0e6602c44058ca5083a05dc15a818d0dea168205bc0550086034405b8c730e7a1ccc0278f0f052d02de1c3805500860aac38580012a710216021960d1256010cb0680d1009201541c480c1016e426c49d84c7077a52cc13c8387010a0a5c06b86a70b82081a06bc081213654e428c82ab28fa24d49618144810b010cb0680d1077a0e2414484310a323f3c04240c18092131c021960d00aa0e1c39e873303e207ac0278c73052e0a3c99d81390d2d02de1c4804900865834048809780aa159a048c5191252323a037d25b22d20bbc852927520d257f202ac09700f601540488049008603441c494b3016e02ac2c1806f0bbe19f42e7960d0c9a45a459a90a50e96496a05bc3f90121025e021807b00aa024404b85832635025e0f880c30156010c0688389296639b40dc8ca512a20ad43008d3119e6350c1c78b0080df14bc091405580861d1c02180d1077a02442c181df0d0e1a14024806f03e20794060805528d60fbc4ab843a80df191402180d1077a02442c181df070e0cfc342854700920e24a5981cb012e31ccb0684c500dd025e31c83808123012402180d1071252cc05b86390c8a18f406b80912c1a131c1548c730701024606b80b70092024402180d1077a1a140ef85910c8a0e1c19f8c730c720e24a5983808123010c06b80d1077a02dc2a3864500920e240e58387067e03d404880d7012d02460558c730a32024207ac4c5111d01be19f80ab056a01ba06bc0b70092010c06b85530b1e03d408e81f1018104760f681e501a20ef402196950c8a04ac2a18bd302821524652818b03120fa408e412b8086034421a8ca51cda254207ac38701a21a02060c0d1077a010cb4a854701560e240fb82b50181035e06883bd00865a542a380ab0712077c34281f703e2035cb0f82b481af1a1c05580c18bae182a05bc043016e5a5414b83fb01820124055838901ae146464740d7818202dc024876f071203d4110863b1372035a07ac28f00920e242d780d78b0a0ba2060c0d1051e02ac02194b305c616bc060867d0675030649a88f8816f02ac02480d1071252cc38d81cb012e0a3c14b8387195a31cc1fd894d016e146429f8935024502de639925524c6488488186e10261025e03d80430b22583405587690ec21dbc02480d1077a0e240e583871a66292c13784c504be0a5400a801700320654b5a834f076a18fc139851d16d61a14048c7050bd5012604881e503e2010c399873d2d2a091406883bd016e05dc04b85430a2e101c02480b3016a362c30286c70b4e126a024c7330e7a05dc1a584c90092159c17b8296816f02440f880d1016e025e0578521012e035a05bc0ab0122079402183872d2a091406883bd071252cc28b80b7153e18ec13e86450c7e32b433e85a324b60cec98b40b78a2e068c08e409180f6010c05b960d012102de03d809100860e1c122873d0e66078c05b8c730182013c19f821f033e1592060c28f052e4cec0d240b780861ccc39e80b70ede013c0d540b783c6010c399873d02c60f3c12280d1077a0e24a6b817703520a5c08e85830c7e077498b808480f71d1c021404f83fa13ba021c04303ea010c3a480d1016e0e24027909b0086141c1c3874103ce07bc30e84c5018201ec36987092b82032c81b86c10d7e11bc1a1846d11d219c44a38bb9124501ee06080b7070e03441c4804f213618741b98043098a07bc0f387370e8207dc0e5807b014203d409f806e81eb16143d3407b816e0e24a5981cb052a097c4ae807b0a1204fc60340c1816e0e1c0688389009e426c30e8373008607bc0fb828b0bc2187426285070712072c03d813f17721e9c0c0858480f717ac4568d810bad013e22e8043816e03441de804f0086030403d87950a7e177c147829700e6093c2b981050c3901ee021804f01a202dc1c4807a818350d4021804f01a202dc1c483bd0f7e0f1c03dd09b0c39010e02780b701a20ef41c4804300f650d43df82d1070e0f1c41d909b0f4e2dac0488b6b27e607b40f2854f068602846db407b898a02dc027838700860e2403d873f0e6a57cca9a95371076024400a825f0f4e0a0c2198b6a80f7) (q (ReplayFast.packedGroup 6 0x530a048ce69097501de0ba8c5080d312d45c8406384620d94ae44029815202445f38029035e018c5ec80af17d602c45f680f700d201dc54940b180c62f64014809117ce06bc04d8a9308562f92057c06317b21a4c014809117ce06bc22c8be480c700a40318b41015e2a4c11c809117ce02dc5f68787016102de469802900c62d040578a93047202445f38beb0f1202c62058be4815f02445f3802900c62d04054897d130203fc04d8bed0f0e0ecc5f582bb0816039c82f86de815302a45ec80af00c62d02057c365005102a61b18028812300a40d78091152612ac5f580a917b212cc5a083670a1a03dc0e9844517da2f8c1f28bbf016202bc5ea40b187ca18e43678f1f08be170c26b879502ed02be0488a9309562fac0548bd9005206bc2598b411592213447d87d906ce074c54a8173082e3c542438be4815300a42558beb0f12024454980af0f46018c5a094c717c611144c988b9102e02a40d78eff0cb2331c5e640af815e12cc5a040af97da00a42558beb01222a4c22494491172205c05481af1dfe1964aae8bcc81230244014809b17da1e1c04e8b41013e1b4c0d784ab17d60aec36f83e520be2f641b381d3159221341b88bd51e3e2f9422f81690d3e056c234800b2c0a09d2048c4ab17d6024404e8b41005206bc286901d17b102a62498bd4812302745a08029035e12ac5f5850d17b2024404d8bed0f0e027c36987610f3220545f88be30c5a198c2da849306ca1a6c5ea829726e60d4c9324091813a2d0401488ef118251243624077813a2d02014c0a917de572c5498be500ee00a45f68449015e2f540488b410f1a065ca1940af815201dc0148bed17de06bcae58eff15262f3470b862f1172205c48682710eb502a60488bd917de2d040148bed09622f945f3817506c206bc0ad802a812312e45f7402997de02440148be30c720c32014c09101362a4c03b8bef035e111405480810a7e34842ef8029052a085445c8271102e19ec5e68511056651fa054c09b152601dc2228241035e4e7c31288bf005301dc04d8a9304822fbc29f802917e102460488be317b201dc5f7897f035e176c17380970b7650aa04bc5550c2e18642ad844d0e75024604d8a9300ee11145ec81af175501de5f584b517dd018e0318bbd0a52579404e8a9300ee34b45f8407797da2fac38d85bb2701018ea7d8bea80bb11c432c939a80a3015c79f801f02d90126432810f103d00e60d081a701620ef406d805100ee147a010c02100925a5401c804f068e24aa01cc73d0e8e00e4aee874500420124b4a961f013a026c04f805d0aa2160c3538401097623dc2d6405d8d0e099c0ef809f0fc21dbc04e809b203a0d442d782970de604142c2849e809300e402495f5024101260d78039013a03440b480ff0d0e0dec3a387450e360174024816f056a414c190803d22e2455c86891630aee302a024c05d0072034404e80210d0e0dec39e87450e661a540a3936b282e128481583770d9e17ec114811f045e01242c8864d04be076202ec68706f61d1ca4886910d0e0dec3a39491007202740688169056a057a024c79f009230ac1b08b4c80930c043cf804880731a1c02e859107c61a541808745003e018c343805d0b224d2400c902b01220a6c024803902650246343805d0b224d2400c902b002a19343a2809700421cf439982670122161416586f30a8e073a048c68707c5017600f80210e7a01741c5809127c21d1400f838b0d0e0c5c0138063015202bc63988ba815f1d1cab1936b1cae1d1404b8063035e1cf4399868704ce1a9c165853f03be19f41d640918e8e1d1400f805d07161a1c18b80271766395c03180210e7a4f8404880a99dfe0a92048c38b2ac60c2c5de8b4d10f6085a02ec745012e018c3a3801f0e7a0c041bc838500ba0244128830b177a311436484f5187d024634a80a880bb024400b802106120e141bc8745012e018c00f80b702d21a5c02e4091870a0de43a28063015e024405bc4b918e6225a048c0af070a1d1400f80210a5a161435386f301220a3a057c38506f21d143a38063003e1cf41808695015e12e405440af870a0de40d780af04a2138c185823318563124297811b164e16d49e640af870a0de418080a9853631cc024c1af177a2d34615815510220cca010c7450d0e0c5400c826f009202a434383150032583c137838506f20e1c3a387510e7a1d14aee8021061602bc43d824d188902beb07809d0d0e0c5400c826f01521d141bc80210616009c1c383690e8e1d449cd93350e6600044938eb503a10086b078385013a1cf43438315003209bc1338b6b0d4e1bac379802102e102a634383150032583c137838506f20e1c3a38751266a1cf43a2873304ce030c031809d2bba02a45b586a70de60e9c04940a9813a0ba40548001124e02ac8b040a985d22ef404e809b078a05548c29161231a195c63581fb186d012634380630e8e0124b07838506f21d4439e8733003e099c05785b70002153c1cb80a918f2089433e40af8d0e0c54b078379015e0ec418740af8d0e018c3a380492c1e0e141bc8751266a1cf4399801f04ce02bc28e86a7015231e433e829904a20e845b582b7231902a60d79317177a30ac62180a9187d02be2bf86f301250126057960f070a4e6c99a809700c61d1c39e82670a76094410a81af016e151c3cf82b50091) (ReplayFast.packedGroup 6 0x18240a88755159d05360a28b8d00de537c3414145896a03ee0168029019a0e92072c0cd1dfe4ecc1c182bc81c32394070402d805a2dec3d28b87019a2e4c25a9563095637fc5c884e517122e2c35c86ff08520392016c06f171e03345c9878107522d34304814d14f608fc07d884d109623ec47984ab096a2e245c88b870d7221ac34c81450e5200b43aa8660829b03345a6806f0c42092c04f8141829a0482070c38316ed03365a6806f171e03845bd8173296600a441688510fd6033435e8b8b06d62e1a066cb4d01c22dec0378b8f02e652cc014882d10a21fac42688fb11420ff40668b9102821e3c0d78a7b01b203142558b89170e1ae40bc802d0dba05f462e819d0406120424c417d890e11e40eb8203093105e606287eb0cda1f2c8978205090e075a0a0c0e116f601bc5c781af02e652cc01494a910a21fac1fe869512c22e1c9d78b8b0e8e00841c594b100f2174c05f8603041a05040278b910b0a19e20b9c0cd035e03845bd8b8d2b3221444608b91170e05f40544115805204460b4817281c327e43cc80e104ae4ec2070ca7b019a06bc5c6801f005203845b18eff10462d3406c893081c329ec0378b8f0c262d32066c01f019a2ddc1c28b7b096a2e340148b4d0d862e1a066c4b5003e2e340148237036201bc5c7878d035e2e1c27a83a118be0e743f286e50e22212c04f80f12b324e9c5bd406f80de03341c48029013629ec5a680c501b20e140d780e10bbe14fc5c880e30e8a31cc0c98975067d038e5e2910281c301bc06683890052026c53d8b4d018a03640d780e1221e14fc5c8869f170d038604d806f019a0e2406c802914f62d3406281af098a44143a3960d221243442428b86819b01bc06688d3171903365c9806f01c209241c18b77019a1c0404d8a7b048201bcab8869b27662e42070cb9300522d3404d8a7b00de1e8c0d780c5022a531c5c2406f80de2e345bd81af170e0384a308b9281c301bc5c38b8d16f606bc00f9447005103362798b8680df177c0378e8b170901be0b8809b14f6038c2128b7b096a2e443c585df035e2d340378029018a044404084010956513c438406f813629ec11f81af1b1e52cca868b8717162e4c272869900dd01a60628028805b03fc32486e500d22d345bd878f019a00a411f8651018a122c134882d1092205c42887cd0c9e19242da81af005a038448694f70d65033607f86490dca12ac5c48b7b047e12d4a598b91019a2e4a016c0ff0dca20bc2558b8916c6252c35c8b7b047e1b4c0d78b6b16da00b4700817904e20a4a016cb630b6a1b4c5b5818301fe2dec3c581af2ad220bc5c28b750059060e0d78b7b047e380442888c10f1655a45c2890b13262e320c0c1df02510436454810c82ef2b4c6608449198505ce1d080b682e31314494416f835e31246208c3f185611645a6416b871a057e00f838a828f1d2448c414586ce20ac36e4009a3b24a549398009221d034638a80d10fde47620a0c7930e661a9c0ee413f926e0ef41074047808e380c849803521cd0406080877b0d42312a09ec6850ee904d604f867c826306bc850402b82ea00aa07ec253277253143f085bf203a08243af834f0685039e31d863901f902a600f802880df1e141d78c6080a306bc012c06f00a200941fc926b0152496a012c05100de00940d5930c80a30144037c89b028245a4073925b026a11c424e9275092242940c88037027e1ee403787a9050e4e549094025827a131409e802522d2039c852926b166a04c493f82872426496c0c883c8827b226c012c0e7004a0a5c028c14100a24a0c09e8471028e492a09ec14100ae12ccafb4051827a0142012c141027a49f40a28287004a4a0c028c68500a1009690983f924d616d407390a5090600920a2c5e10282581c163402582be00920a0c141058e0504941927b01ce42940a2916900ae05ac935847d026249fc0a3924b0c220a1c0c783c9242505ae0a2874d22d105161588141828245a4a34814524b60cbc343924b063658348e84145a4d6039c0a2927e8283050437996050d0e492c18e925a8283039c93f814124d6051609881448283131417a413f827e4292073c3fb028245a493580e7028905061fd926b02824a0cb0681448283496c18f81412495051692d889b015347445e3831b0652492c941813b0d0e21d40da85ce8077007c0548620804b019493f925b00760094941933524960ce40a288070f82022c0c786f303e61ab2012c06524b600ec012885710c2200c3e1808b06ae051493f415fa42649ac852803b066e009442b8803028b27f41f99274826304c42da840124d605148b4960d250611f493d890524964a0c0a3c31f24b505162da840124d6122423f928324f6133492d8147026904c692d813122d204d419592830d0e008479f4131a4b64294935891710b21eb442e88e302625834941414382da05ac00f893c8263015c36d91f3063e04c4925964924f9050613591690276370a09fcf8b24e904d618e924a81cf496c026826f01cd04c63929535250104ae20087db2c5d048e04f86e907ca268a08ec2ed1b25043e699941a81ef0fec1fc87fa81cf0cac94140db81d6049206bd0bb084e42e2068c329131103066ec9360816f06bc8b04047808200ec023906e81634a5436d9290815f1e8404d83bd030a19aa054c0a90d521612054c01f06da)))) (q (q (ReplayFast.packedGroup 6 0x12dc00f81a9022e00e404380350202068403f84b300aa0184356808506c6020c03c869f153235cc565883680f30d8c07992d480c31ab46948d971666037c6d2869f120e2b5202ac245013a12dc00f8117006a00e408081a100fe021c25986ad0d36018402a836308ce4b5411f965b015a319c5594055811612dc00f8087137a04040d0807f006a045c138816102c602741de8c7f1a321ae4060827f06fa06ec28f826501f202e4681863300aa24247968d1f11964db422784710abe154c150405598fe0e7c02a807b0dfe338c68f807926560722060c6b90a4a32d44ce886a80c3021c34d809d096e007c08b8271006a04040d0807f096626f428780c709e6035c57986b900c22b44553899d0881018604e8abf073e05840b183bd04fe0df40dd851f04ca03e405c8aef0c66030439388f300c1030637c86ff0e022bd40608ae281af00d404384b30a1e031c279869b04821182063c4b7003e021c4de8101034201fc08b803903521ab40b08163013a0ef406b81191912342c57888ad0d72090413f837d0376147c13280f90172049c6808a9b0c6622e402a830700f61be46868ce10183113c9958078814720cc859408782c2058c25b8245013a0ef420480f9002606bc6af8bab19f900d604380a3022e04040d4801f0d5a021401c80350182022e25b809d1b2a343c58f84b3116100d608b8039010e028c08081a9003e1ab4042818f018e035c01a8725207500d695e90b325a64484033803508d6022c0cd87c311b238aa06bc09d15e2344c120869b096642cc8908d0b02160962063c039010a030635092bd21664b4c890846b24c9021e05181170352007c35684b7013a03040438d1515fa34a4259869f048234748598259007220ca043c0c10146045c0d4801f0d5a12dc04e80871b2e2ccc259869f1b4a10ac01c8906810f007c0518083013a021c7d840838202068403f8117003e05840b184b7048a02741de80f90a360f5c11381c104fe381c48a8083033623341154083922a074c0cd84e70105030600f8d668147045c08081a9003e1ab4042816102c612dc04e83bd025a09e413f80390a3e09941be80a301f202e406b80e901be05f406380c11b0a2ce46978ca9088a391a060c69f0181037e69483631b5d031e06b809d077a05840b1812d022e09fc1be80f904f209c400f84b702fa031c6c28b391a5e32a446e8992818f027400f8117025a0ef40b0816304fe0df406b84b702fa03a428f80b90146099401c817f0d5a02140a581cb06c61a7c57e81090966090406f848f09ca031c27084da81d336741b18d1481af02741de8117025a09fc28f816306fa02e40b080f9014606a4132803904f209c4080801f0d5a02140a584b70396050c06b817d01d2047408480df030a13b40c18d12830b090c1208afa81bf181c06f418399122c8c6b88882823b1a843928c9916462fdc68940e986c61a6c13f8265007202741de827f0a3e028c042814b039603a4679818f09e6123c12083b88213181c0b240e98c0e13640b28ffe81bf13647ff40d7896e060c04e88a7003e06a4080811704e204b413c803904fe09941de851f014605840b1837d01f202e40a180df0d5a021425980d71afa349c65182cf0f0a205c424811c81af26f41b18a0313fe31fc6818d190d72035c2b583d303c1035e40980e901ae4302074c6330212042c48680e91032207437f86fb11f621fcaac86dc83071a8443783631b29050e3568085096e050c06086a112d9050e3568085029612dc04e818f02fa060c0c286a10286449489b907b21fe090caf383b70b3a15b4046825d15f62afc0ed87bb0dae194c26a80e8830b2c8c1b18af083071ab40a5824102863224060872528de2314429811d0d36344a060c813224a44dc83d9129282203020a1c6a109e6449489b907b091e019c2b6821a825b045c0d4801f0d5a12dc04e8aa7115a14940a1803903ea04b20a1c8b706aa0d8c66f412d8d422442080c4b3022e06840b08163013a0ef403e8101289d045e0d480850529040607c83ba810b17842ef85b502c2058c25b809d034212cc1f9807f003e050c080812d010a24545618a7114d629dc35084f307b2045c35c86dd088659ca042c025010a13ec932412d82c2058c122809d077a03e4204410182c605840a1801f03420fcc03f83f90bb2177c25b8245013a0ef4a8c840901f207c41c1812d0c4219f463c810080ff02741de807f037905f63c885ec82f300c413d856882e7458c1959272828b154c0a24039813a00e209cc56f08c504de11883fc81cf009c1964091835e1682039c1af08e900761af81a907fe131c0d4804b0a4601cc1fa8139077a00c409b95f7003e0ef43108b131102007407384a9012104e61de8031027207ac0b440ef867a03ba0a8c31f065644fa0a6c00b000e0c7411a41458abe1a1c15040e58ec6026c1de85892796188c2cb8de081c303145848609161903364b58c4880df06bc0668145171a03845bd806f2b4e50aa037c14500de0394123814d035e03845bd814517562e32072ca7b171e03845bd82f9171903865a68145171a03345c9806f171e054453d9487005203845b1824901c903865a68145171a03345c9806f171e054453d948700521b940704151819a2e4c0378b8f169a05145c682532b9605340a8802907062ddc15e88e51dfe2d8a0a8c23709ee) (q (ReplayFast.packedGroup 6 0x16fc039812101d61f8408f825500a65a5406d801f00a2027407f826101464fcc6eb820902d6032c2a8827904fe1c3c4dc82e503861d0c01880b500fe109413181050b0a01bc01480b701be49849318153066101fe028809d0136035c36f807f0e21039ea49812a81cb03fc40240df835e495206dc09f024201cc07580db013e141206dc073013e094c06d94c481af014404e809b05fa1c42067c09f013a12c432140af8ca22222055c09b028e1882051c5870a9902860b3800d0435025e34e9348811f0594195885480fb00cc92891010572487a03cc0330425016600894c28077016403c401d8c4200460b880110136025c03e85d10b1a100401d801d0156187203ec08f003e2c4c02185df0077014403e81af012e05c40478011013639a42008601003a028401d8706812f023c00f8b130b12010c072408f8136004404786650c6a02ac04b8171080200741ee80a3015e163430e40a38ed6001204bc171011e199404b801108020284051409781360ef404b85268147026c0288011011e1994200801d0ec2028c05584bb019e2c4c3a28bb90e9e3242067c09b00a200440478665080200743b080a301560ef415f958d0db1023e02894e10f2a026c03e8cdd2a56004c2ef81af01ca145408682f280fb004431c8bbf0bbe19bc3ca81c6802b00d4087401181ae023c03e892f0b1a1934a9a84c52cb621c400a8017003216cc229872f019e2c4cb16850b0021035e03e80d396263ada047c3f501ae034c3cd87a107ca0fcc03e88270c4617dc04785210975035e1f980f281a70fcc9ce407d8f2a531c03e83f510e101f61f686170f2a186404d83bd0b6601f42518b7d01a6513c22983eb0e5e0b6c259863b003e130c46d874902d21a1c00840cf8ed21d74a7040c7835e04d4012408381060b72061d17123ae0c9c93140c1a2e241fc3739162817b01bc0aa802880c3018430840b9813e0a32056c7a701230cac042c31f22bd020e0ad872c80f730a489e402b87fe1bcc2c185cd00f600ac157959101f900ae03d809d00de177c0d786f30d2a16d404184ab000a0214356891929661af42728029026e055c0158b2715621232042c9f90d59020e03d809100a20ffc041825320be0504297408380f602742ef805107e61bcc2c186950b6a08ec0418cfd19f21ebc4fd82d3030223fc4608533010a12ec36a8a89022902162728cf90be610f405e408380f6027411d85df00a206bc1f986f30d2a16d45938d63041604a43138b9b019a33a408a407b8bbe01440d786f30d2a16d403d8083010a02b4aca82d31202214c3fb8d6f274a2c1a056c1af095612dca5980fb000a00a414d815700562c9c67d8c8119e900ae0d78d631aa200ac67e40858de61ab2041c6f30d5a01ec1c480291a5a044203fc155016d01ee1de85df00a21bcc2c1808500fe1144aca808300f60d640bb40838de6177c041407f810a0ecc49e806f0de6177c03f8050810b1bcc2c283bd00a21bcc2c184b700f6021201fc03f0a69026604d83bd0aba07f203ac547009d018601a8dbe805f167c2b14011867a001603a80611a8606bc0088d4500a2001430086391e2233ccacc884d106a00bc0508245006a12e443884b31b0209c469f8cbd115a5732017c0111a8a05c4028800500c2180431c8f1119e6350c2ef8a1300de00bc6a384bb03320f9465e8e0708021ec436780e7013203e2017c0111a8a01440028061005e180203ac0111a8a014400280610c0218e4788839500a201840088d450f2a028a030d645002235144698cf3096e01bc1b08c3f035e001458082390756212c479884d11f6018401494b32a1a13ac6a4406186c208e41d588510fd621343ec81e88023001402886490dea004406c80ed035e12dc0b4832121a1004600280510c921bd40d784b52966018431086ad0bc64a52002cc3f013602740398d4500de00446a38075005253140618159000a33cc1b38adb105901d6039809f187e091c0a040118136014425a8c6d015a027c03a824701e2572c67985e1013a01bc04d8d45142606bc0b8840109620f541f38d3f019e0f8465e835b0022536a056d5cb19e612d46a1809d00de00a4258823c8147026ca638600812b19f402840918bbe1784211408b8b221ac2043c4b700dd00b625b802c810b14942ef84212b2a0d740bb408380de01fe1b2959480e7026c3e9807f0136155c04187230fc618843a48793206e02142fb87750aa21ba448c809f13f20a5cb2d84c5067a31b403940858136155c041809b09fe01fc310855729e2040a041c09b0c4227e43f187491232027425d807f0246027c2c281710c8624b4636809080ff531425f8085070a1d243a2807f0106027c04a809b27565154a5885bf1e721a4419e80ef0592222c30e4085897e057c4fc84be810757cca62407f92de531203dc14507c501e609d9687006a05b2031c235029a0ca40a8406191e230fa02ac8a50fbe018a01cd0d1221e1224882403582c2058c12280350782102201ac03902c200d41c18085035654642a98a80807309140f181a9010a0154a8c854f0071015604281aa80730d0c14a4035897212dc00f8087137a04040d0807f022e00e413881a90d5a05840b1809d077a12cc02a8061006a345457e8c851a3a1a7c03c8ac704fe0df407c8d09132618cc45c8817121a00cc61d40798482028c12c4035813a) (ReplayFast.packedGroup 6 0x32445dc804300722384022806e808f1834244861a808b00cc007803d02b6458c8b38903014e21843e48049019100b6019802d221d00ee98695f708ed00b6019801b001e01bc014926506ca0d8401d87e90059010600d801c80430154099401b8036007c05e401b808200cc05b802100360084019969521a2004405b801f00e601ba010c0b70066187400380ad0042018c02a88548083007c0b44021803e00cc029879d0f56006e010801a807f0164055403b80b20332007c059001d00de02c85ae8007001c2da828b006e0c040188055050e0104001802f01060ecc143828b086612dc2eb82ac800700f40038607007e0e6c001832b22c641fc42a90d10076455a001c1330005010602e8bb8800704c405b9255220648840018096807f500c195916321a220248ab403b8586216c46f88610f92215c9aa85750c6217a47cf960b025e041caaf4037815a001e0038063005d001e0038301007e187401b927300764a4c2b8800b006248bc2f3860724e60114887816500820294b04860f1ffe1c040ea95d117064ff2003c007001501069398045221e20240ae868e807f18740058055000f001c18e92648077187414590a9006e49cc005828724ca485c0c8806500c600bc2bb821a806f131430e40238b5206bc06c8023005e00941f983f90012011c84691cb21c64f7443087c911ea46ec01290e3239600bc8e682fb0e32473a011c02300390026004832922060024191802f007e00dc01d8067249d00fe1fc8037801200dc1948695005e15e41348025194e00fc3ff885f0262244c45a922306de59349344009805e09a402d804100120fe4949806785020092020c2690081016e134910f008300ac14b403784d200bc1608037085e019c881831b220100de01782c10652440a017c02f23ae00dc02d90a70096498c18d806124a100be02d90a7050a016c85383fb006e036488692710082498c90a83ff252200bcb0680b080b700dc02d806d00fe4942036c06d252a0c7c931406d80b6583401b405b8102016c14b40678f3e395a02dc3f90b6a0fcc0339276806f030c8b8806d214e498c0c8803700ea21843e1808d06564a54b4a81cc806f00dc1fc9290806f016c8b8806d214e064401b83ed24ee3e2c3e188d90272202c94a406d87f6030c938917107fe4a440d6828524c648541fa927700da201c42f807480db167c022806d13fa494419b939b250e11fc1e688590f5a0d64a044075a4e245c4022936f252a00ac94881ad0795019e948806724e2020401592950af6086c7a9926306ea03640e6407386ca027a01fc579007d01561bc830506e63bfc0b5402d80e600b4a59802900ea33d403c8cfd010e05d402a807919fa01d467a808700e600b435c95c508aa02542068cf700ee001204ac005042201d467a808700f233f4039802d0f2e1ae403b8cf70a0614ea043c08700e500b604e8073012a00a4016823900f201d467e8cff0efe33d42058004812b01e403984b7074901e625a807280eb12ac039ccf900a20164067404f80b2035a021c07910aa12240b240118056004200dd13d0636457a008c01100860a5a008c4c50d4e1a9400f879300421ccc008816926c62114a2580e1127d004635387330022010c3a380050d4a1bac02780750036169406e81af012a0ad425687748087010c00095f50e8e001400f84b109721a340b481af0569010e35386a5016a010c25a80c680231a943538043013200440394063803a004404194b3136a1e5c0318749071616344ad80a30a7658d410887fc80c71d2404194b30f2e09440b480a900c6028e04180a9096a1e5c12889b502e212ac2388585014502ae1b280aa815316241ed40a3925a001204fc0291892031404f4083803a039c00f81af01361d2404180a9000a13d43619109018a05c404e879927c20392041c749003e026c00887e301ce06bc065910908be1c3404184b90966071425393ab01c6028a041c749003e026c0d7874502e21d5c0b4808301b64342073c01101ae0142072c01f0e8a1d5a06fd1a701be45ba070c01b0001037e3eb8024814750bc6ca407380e6028a03ac07300e9003e00780e081b7003c07640d9801e4f9a06bc00f0235033e00784208197003c455406b80e601aa009c00f002502e60079584816b01cc0ef40b3801e3eea055c00f1505027e0078b0a813b003c5764095801e025204dc00f01b101ce1de800f80e602740078585013e02d2039c0ab00a2027c12989f9003a1f842df8141092e14ba007c00f098a027c14b83f9001f01cc007809b050e037c0d7809f241a498c07290a081375314007809b02b200cc04f809d0fc202e40a082e91362150c2d58253016606543ce83952d1a12943a3873d0936581c30183408137026c623805101be2f1c8f68657191d003e04f800e816b1784007c00f052d02aea62809f015609540928159096a0ecc04e84ab02dd028e3cd83a2812f1c1c2f5408f84de023c089407f80ae0182036c33900da09da029c00f01b100c600780d9001e5a549f384c5035e07dc6488004801f027c06d80310242007c029800f014613140738208801f027c09080db003e0274339809f0242036c4fc801f071608249f984c5014601cc07585bf0fc2047c12a80530062098403f800f012e02cc0ca8179019e052203fc70f0aa6007c04f864b024100c606d89f9013e))) (q (ReplayFast.packedGroup 5 0x440058003000a001c009842f02e2011a009c4b90d5a001c00180110056002c30680050e8e1724242861b2bea0a5a008c00501ee002c019809b0166007c49e8c90801f000c019807a801706a401181ab0007000c06c800b001e004400981a1034e04cca8c8551108a02ec014851a8027000c06c960d001e00cc005802f098a0024002401180060364005814b0025003e2d480028017596c001c00b003600740198031001e000c05b926502660c9402a9246801f002c00d80d30016006cb4a800d80021ab2005c4c50016000c003818f0b225a545258001006600bc05b9255026215dc10d93ef001a00442c98166801713140198007005e063c00180b724ca49542ba8325248e0c6492e80d50396014c0104007896e020a001c003010612dc02040038062001c1fc8007005600cc0014007801e004c0058006801f0a2c0074013800a00cc0098015050e161ca8c907f22a6019483f804907f2030200ac013002a58340054015802600cc01780f500120054a8c807f0342069c01a85511b6e0b140148165063e01f200ac033005e03d4004818f12c6004c8b1907f00923032009c001006600bc14583fb14960fd40048025035212dc42a85dd0025001e019814b0656001a005c001006616449f784c52b2200440059163063a4922008c6e30569002e019802f0aee00049f7801121a2002c83f818f002a01a46064011806600049f7802f0aee1644ac880170322004200bc31d2202427c92681d501410046019800f02f6015418e909e801f00cc0b8803d005e01345258285011e009402a817301224a4c0579216801700cc42a8055002241fc525800f00150046019802f02e2458c01e82c310c221643e187ad002245bc01280df009200fc29e4011850e0fcc0248abb01110006016802b00221bc401393b100e208440008a4b04de005c01c8392800331cc01680270de201c4008802b051e0e4c1bc837f175a000416b8092804f00b4008802b007631cc17f8001052e0a3c0ca8037002e009c05f83f5027d00ee01686f1002200ac525826f071a005c1ca81bf00730a542c8808b0c823cfc0358195069500b601684b9003500b60b8802d0e4200cc01c802e805b00cc017802d098a12e401cc0050bc20022016cc7300665a4c06840138522004a014c2d503fd0026016803312c6181c0148009007a32445dc80430072238403780470a02003c244814f21464924934828507ea19dc2f280a7241e017c933400f810a02da004c02d003600cc0078009009601840684029805a011400d80810012003e01980570075002630380330c36002424190e30b92003c0fa8028808b00cc4b186070036) (q (ReplayFast.packedGroup 2 0xcc0178003001e165424282ea8013001c00080050f5600cc15a8c910786002409e87f5003202e2004c0050066001c00087ab1922006c2254001800a002c000800702e200cc01783ff0011002e003801b001900060008003000e006c002800b0006001c0b88033005e1a5402380230011002e356842e800f) (ReplayFast.packedGroup 1 0x18001096a12ac25b83b302dd000e028804f0003001c00d801d000203dc00080b30012001c00080050f56)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38177 : (runProg 6 (evenMask 217) (s38177,get4 s38177 0) p38177).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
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
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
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
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h84 h86 h88 h90 h92 h94 h100 h102 h104 h106 h108
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38177 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3496,Z6591,(R u1 Z3 1)⟩,⟨(R u15 Z730 15),Z4538,Z7279,(R u15 Z730 15)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5314 u86 86),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u113 Z2744 113),(R Z6002 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z141,Z3689,Z6735,Z141⟩,⟨(R u84 Z952 84),Z4747,(R (R Z7550 u88 88) u104 104),(R u84 Z952 84)⟩,⟨Z2146,Z5461,Z2146,Z2146⟩,⟨(R u113 Z2940 113),Z6131,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z354,Z3864,(R Z6946 u88 88),Z354⟩,⟨Z1235,(R (R (R Z4869 u38 38) u102 102) u106 106),Z7804,Z1235⟩,⟨(R Z2374 u38 38),(R Z5725 u106 106),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u63 Z3128 63),(R Z6246 u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4155 u38 38) u102 102),(R Z7109 u92 92),(R u79 Z545 79)⟩,⟨Z1499,Z5009,Z1499,Z1499⟩,⟨(R u113 Z2568 113),Z5835,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3266 63),Z6414,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3545,Z6623,(R u65 Z25 65)⟩,⟨(R u79 Z750 79),(R (R Z4606 u38 38) u102 102),(R (R Z7399 u88 88) u92 92),(R u79 Z750 79)⟩,⟨(R Z1922 u102 102),(R Z5348 u86 86),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6032,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3719,(R (R Z6794 u88 88) u92 92),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1063,Z4767,Z7611,Z1063⟩,⟨(R u108 Z2219 108),Z5503,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u26 Z2984 26),Z6159,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3886,(R Z6981 u92 92),(R (R Z402 u88 88) u104 104)⟩,⟨(R u26 Z1296 26),(R Z4886 u106 106),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5744,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3189,(R Z6302 u92 92),Z3189,Z3189⟩⟩,⟨⟨(R u108 Z595 108),(R (R (R Z4280 u38 38) u86 86) u102 102),Z7151,(R u108 Z595 108)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5039 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2606 49),Z5855,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨(R u127 Z3298 127),Z6447,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3594,Z6663,(R u1 Z42 1)⟩,⟨(R u15 Z767 15),Z4638,Z7467,(R u15 Z767 15)⟩,⟨Z2029,(R (R (R Z5384 u38 38) u86 86) u102 102),Z2029,Z2029⟩,⟨(R u127 Z2849 127),Z6064,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z244,Z3762,(R Z6868 u104 104),Z244⟩,⟨Z1095,(R (R Z4804 u38 38) u102 102),(R (R Z7669 u92 92) u104 104),Z1095⟩,⟨Z2302,(R (R Z5621 u38 38) u102 102),Z2302,Z2302⟩,⟨(R u127 Z3049 127),Z6182,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4020,(R Z7041 u92 92),(R u65 Z447 65)⟩,⟨Z1366,(R (R Z4912 u38 38) u102 102),Z1366,Z1366⟩,⟨(R u49 Z2514 49),(R (R (R Z5797 u38 38) u102 102) u106 106),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u94 Z3219 94),Z6348,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4312 u86 86),Z7199,(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5081 u86 86) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2672 u20 20) u36 36),Z5922,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3357,(R Z6491 u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3641,Z6706,(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4708,(R (R Z7509 u88 88) u92 92),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2104,(R Z5406 u86 86),Z2104,Z2104⟩,⟨Z2883,Z6100,Z2883,Z2883⟩⟩,⟨⟨(R u15 Z308 15),Z3817,Z6902,(R u15 Z308 15)⟩,⟨(R Z1179 u88 88),Z4837,(R Z7753 u104 104),(R Z1179 u88 88)⟩,⟨Z2345,(R Z5656 u106 106),Z2345,Z2345⟩,⟨(R Z3094 u44 44),Z6211,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z486,(R (R Z4086 u38 38) u102 102),(R (R Z7083 u88 88) u92 92),Z486⟩,⟨(R u26 Z1406 26),Z4955,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u113 Z2535 113),(R (R Z5813 u38 38) u102 102),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3250 127),(R Z6378 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z702,(R Z4444 u106 106),Z7226,Z702⟩,⟨(R Z1788 u36 36),Z5145,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 (R u84 Z2693 84) 100),Z5970,(R u100 (R u84 Z2693 84) 100),(R u100 (R u84 Z2693 84) 100)⟩,⟨Z3445,Z6562,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3517,Z6596,(R u1 Z7 1)⟩,⟨(R u15 Z735 15),Z4546,Z7292,(R u15 Z735 15)⟩,⟨Z1887,(R (R Z5320 u86 86) u106 106),Z1887,Z1887⟩,⟨Z2768,Z6015,Z2768,Z2768⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z3694,Z6747,(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z1006 84),(R Z4752 u86 86),(R Z7556 u88 88),(R u84 Z1006 84)⟩,⟨Z2156,(R (R (R Z5474 u38 38) u102 102) u106 106),Z2156,Z2156⟩,⟨(R u113 Z2952 113),Z6136,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z365,Z3873,(R Z6955 u88 88),Z365⟩,⟨Z1273,(R (R Z4873 u38 38) u102 102),(R Z7822 u104 104),Z1273⟩,⟨Z2390,Z5731,Z2390,Z2390⟩,⟨(R u127 Z3151 127),Z6264,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4168,(R Z7114 u92 92),(R u79 Z556 79)⟩,⟨(R u94 Z1542 94),(R (R Z5023 u38 38) u102 102),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2572 113),(R Z5839 u106 106),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3270 63),Z6420,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3564,(R Z6630 u104 104),(R u65 Z29 65)⟩,⟨(R u79 Z754 79),(R (R Z4612 u38 38) u102 102),(R Z7407 u88 88),(R u79 Z754 79)⟩,⟨Z1980,(R Z5361 u86 86),Z1980,Z1980⟩,⟨(R u63 Z2808 63),Z6040,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z207 1),Z3735,(R Z6805 u88 88),(R u1 Z207 1)⟩,⟨(R Z1072 u86 86),(R Z4788 u86 86),Z7631,(R Z1072 u86 86)⟩,⟨Z2241,Z5508,Z2241,Z2241⟩,⟨(R Z3012 u106 106),Z6163,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z406,(R Z3988 u86 86),Z7015,Z406⟩,⟨(R u26 Z1303 26),Z4894,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2454,Z5749,Z2454,Z2454⟩,⟨(R Z3199 u30 30),Z6312,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4288 u86 86) u106 106),(R Z7156 u104 104),(R u108 Z606 108)⟩,⟨Z1606,Z5043,Z1606,Z1606⟩,⟨(R u113 Z2623 113),Z5867,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3318,(R Z6458 u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3614,Z6669,(R u65 Z62 65)⟩,⟨(R u79 Z787 79),(R Z4656 u106 106),(R Z7491 u88 88),(R u79 Z787 79)⟩,⟨Z2050,(R (R (R Z5388 u38 38) u86 86) u102 102),Z2050,Z2050⟩,⟨Z2859,Z6071,Z2859,Z2859⟩⟩,⟨⟨(R Z269 u38 38),Z3767,Z6881,(R Z269 u38 38)⟩,⟨Z1129,Z4810,(R Z7674 u92 92),Z1129⟩,⟨Z2313,Z5628,Z2313,Z2313⟩,⟨(R u127 Z3057 127),Z6194,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z455,Z4034,Z7047,Z455⟩,⟨Z1387,(R Z4939 u86 86),Z1387,Z1387⟩,⟨(R u49 Z2518 49),(R (R (R Z5801 u38 38) u102 102) u106 106),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u94 Z3223 94),(R Z6362 u88 88),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4336 u38 38) u102 102),(R (R Z7203 u88 88) u92 92),(R u79 Z660 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5086 u86 86),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u100 Z2681 100),Z5943,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3380,Z6536,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3647,Z6711,(R u1 Z101 1)⟩,⟨Z864,Z4720,(R Z7523 u88 88),Z864⟩,⟨Z2121,(R Z5414 u86 86),Z2121,Z2121⟩,⟨(R Z2907 u88 88),Z6106,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u15 Z320 15),Z3828,(R Z6910 u104 104),(R u15 Z320 15)⟩,⟨Z1185,Z4845,Z7766,Z1185⟩,⟨Z2351,(R (R Z5678 u38 38) u102 102),Z2351,Z2351⟩,⟨Z3099,Z6220,Z3099,Z3099⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4100,(R (R Z7088 u88 88) u104 104),(R (R Z508 u90 90) u106 106)⟩,⟨Z1447,Z4965,Z1447,Z1447⟩,⟨(R u113 Z2540 113),(R Z5817 u106 106),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3254 127),(R Z6388 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z708,Z4460,(R Z7234 u92 92),Z708⟩,⟨Z1808,(R (R Z5160 u38 38) u102 102),Z1808,Z1808⟩,⟨(R u49 Z2712 49),Z5978,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3455,Z6567,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3530,(R Z6604 u104 104),(R u1 Z15 1)⟩,⟨(R u79 Z742 79),(R (R (R Z4593 u38 38) u102 102) u106 106),(R Z7311 u88 88),(R u79 Z742 79)⟩,⟨(R Z1894 u38 38),(R Z5325 u86 86),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2777 u38 38),Z6020,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u84 Z175 84),Z3701,(R Z6752 u92 92),(R u84 Z175 84)⟩,⟨(R (R u84 Z1019 84) u88 88),Z4757,(R Z7564 u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨Z2189,(R (R Z5479 u38 38) u102 102),Z2189,Z2189⟩,⟨(R u113 Z2958 113),(R Z6142 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z374,Z3878,(R Z6959 u92 92),Z374⟩,⟨(R Z1282 u90 90),Z4877,Z7851,(R Z1282 u90 90)⟩,⟨(R Z2398 u102 102),(R Z5735 u106 106),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3162 127),Z6284,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z579,(R Z4254 u86 86),(R Z7130 u104 104),Z579⟩,⟨(R u94 (R Z1550 u86 86) 94),(R (R Z5027 u38 38) u102 102),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u113 Z2576 113),(R Z5846 u106 106),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u63 Z3274 63),Z6434,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3572,(R Z6644 u104 104),(R u65 Z34 65)⟩,⟨(R u15 Z759 15),(R (R Z4617 u38 38) u102 102),(R Z7416 u104 104),(R u15 Z759 15)⟩,⟨Z2003,(R Z5367 u86 86),Z2003,Z2003⟩,⟨(R u63 Z2820 63),(R Z6048 u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3742,(R Z6827 u92 92),(R u65 Z225 65)⟩,⟨Z1079,(R Z4793 u86 86),(R Z7646 u92 92),Z1079⟩,⟨(R u108 (R u100 Z2276 100) 108),Z5600,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R (R Z3016 u90 90) u106 106),Z6168,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z415 1),Z4004,Z7026,(R u1 Z415 1)⟩,⟨(R (R u26 Z1310 26) u30 30),Z4899,(R (R u26 Z1310 26) u30 30),(R (R u26 Z1310 26) u30 30)⟩,⟨(R Z2476 u44 44),(R (R (R Z5789 u38 38) u102 102) u106 106),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3208,(R Z6322 u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z621 15),(R Z4297 u86 86),Z7162,(R u15 Z621 15)⟩,⟨Z1631,Z5051,Z1631,Z1631⟩,⟨(R u113 Z2635 113),Z5872,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3324,(R (R Z6468 u92 92) u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3618,Z6691,(R u65 Z66 65)⟩,⟨(R u79 Z791 79),(R Z4664 u106 106),(R Z7499 u88 88),(R u79 Z791 79)⟩,⟨(R Z2055 u36 36),(R Z5394 u86 86),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2871,Z6087,Z2871,Z2871⟩⟩,⟨⟨Z284,Z3793,(R Z6887 u88 88),Z284⟩,⟨Z1154,Z4827,(R Z7685 u92 92),Z1154⟩,⟨Z2326,(R Z5636 u106 106),Z2326,Z2326⟩,⟨Z3068,Z6199,Z3068,Z3068⟩⟩,⟨⟨(R u26 Z469 26),Z4039,Z7052,(R u26 Z469 26)⟩,⟨(R Z1392 u92 92),(R (R Z4945 u86 86) u106 106),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u113 Z2526 113),(R (R Z5805 u38 38) u102 102),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3235 63),(R Z6367 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z682,Z4352,(R (R Z7208 u88 88) u104 104),Z682⟩,⟨(R u100 Z1754 100),Z5099,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u100 Z2685 100),Z5956,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3417,(R Z6544 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3663,(R Z6717 u88 88),(R u65 Z116 65)⟩,⟨Z917,(R Z4735 u86 86),(R Z7529 u88 88),Z917⟩,⟨(R Z2133 u106 106),Z5440,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z6114 u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z335 79),Z3832,Z6916,(R u79 Z335 79)⟩,⟨Z1192,(R Z4852 u106 106),(R Z7780 u104 104),Z1192⟩,⟨Z2358,(R (R Z5717 u38 38) u102 102),Z2358,Z2358⟩,⟨(R u108 Z3109 108),Z6226,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z517 15),Z4110,(R Z7093 u88 88),(R u15 Z517 15)⟩,⟨Z1467,Z4987,Z1467,Z1467⟩,⟨(R u49 Z2544 49),(R Z5821 u106 106),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3258 127),(R Z6395 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u94 Z714 94),Z4484,Z7251,(R u94 Z714 94)⟩,⟨(R u100 Z1848 100),(R (R Z5164 u38 38) u102 102),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2719 49),Z5990,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3462,(R Z6574 u104 104),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3539,Z6616,(R u65 Z21 65)⟩,⟨(R u79 Z746 79),(R (R Z4600 u38 38) u102 102),Z7331,(R u79 Z746 79)⟩,⟨Z1912,(R Z5344 u86 86),Z1912,Z1912⟩,⟨Z2790,Z6027,Z2790,Z2790⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z3710,(R Z6779 u88 88),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1023,Z4763,(R Z7576 u92 92),Z1023⟩,⟨(R Z2212 u44 44),(R Z5492 u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2977,Z6148,Z2977,Z2977⟩⟩,⟨⟨Z380,Z3882,(R (R Z6975 u92 92) u104 104),Z380⟩,⟨Z1287,Z4881,Z1287,Z1287⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5739,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3166 127),Z6292,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4268 u86 86),Z7136,(R Z589 u44 44)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5031,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2595 49),(R Z5850 u106 106),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3294 127),Z6442,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3579,(R Z6649 u104 104),(R u1 Z38 1)⟩,⟨(R u15 Z763 15),Z4628,(R Z7430 u92 92),(R u15 Z763 15)⟩,⟨(R Z2024 u104 104),(R Z5371 u86 86),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2840 127),(R Z6054 u92 92),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3758,Z6855,(R u65 Z233 65)⟩,⟨Z1086,(R Z4798 u86 86),(R Z7651 u92 92),Z1086⟩,⟨(R u108 (R u100 Z2288 100) 108),Z5606,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u63 Z3024 63),Z6176,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4008,Z7036,(R u65 Z437 65)⟩,⟨Z1343,Z4903,Z1343,Z1343⟩,⟨(R u108 Z2492 108),(R (R Z5793 u38 38) u102 102),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3214,Z6342,Z3214,Z3214⟩⟩,⟨⟨Z643,(R Z4301 u86 86),Z7172,Z643⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5075 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2658,(R Z5906 u92 92),Z2658,Z2658⟩,⟨Z3351,(R Z6484 u92 92),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3633,Z6700,(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4692,(R (R Z7504 u88 88) u92 92),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2086,(R (R Z5400 u86 86) u106 106),Z2086,Z2086⟩,⟨Z2877,Z6095,Z2877,Z2877⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3800,Z6895,(R (R Z297 u86 86) u102 102)⟩,⟨Z1171,Z4832,Z7744,Z1171⟩,⟨Z2339,Z5648,Z2339,Z2339⟩,⟨Z3082,Z6204,Z3082,Z3082⟩⟩,⟨⟨(R u26 Z473 26),Z4052,(R Z7070 u92 92),(R u26 Z473 26)⟩,⟨(R u26 Z1398 26),(R Z4949 u86 86),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u113 Z2530 113),(R (R Z5809 u38 38) u102 102),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3242 63),(R Z6372 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z694 u30 30),Z4426,(R Z7214 u88 88),(R Z694 u30 30)⟩,⟨Z1783,(R (R Z5139 u38 38) u102 102),Z1783,Z1783⟩,⟨(R u100 (R u84 Z2689 84) 100),Z5962,(R u100 (R u84 Z2689 84) 100),(R u100 (R u84 Z2689 84) 100)⟩,⟨Z3434,Z6556,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3680,Z6729,(R u65 Z127 65)⟩,⟨(R u84 Z948 84),Z4740,(R (R Z7539 u88 88) u104 104),(R u84 Z948 84)⟩,⟨Z2142,(R (R Z5455 u38 38) u102 102),Z2142,Z2142⟩,⟨(R u49 Z2927 49),Z6120,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3859,(R Z6939 u104 104),(R u79 Z344 79)⟩,⟨Z1202,Z4856,Z7793,Z1202⟩,⟨Z2367,(R (R Z5721 u38 38) u102 102),Z2367,Z2367⟩,⟨Z3124,Z6231,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z531 15),Z4140,(R Z7100 u104 104),(R u15 Z531 15)⟩,⟨(R u94 Z1478 94),Z4999,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2548 49),Z5827,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3262 127),(R Z6404 u92 92),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z719,Z4512,Z7256,Z719⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5174 u106 106),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u113 Z2733 113),Z5995,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3488,Z6580,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3498,Z6592,(R u1 Z4 1)⟩,⟨(R u15 Z731 15),Z4539,Z7282,(R u15 Z731 15)⟩,⟨Z1871,(R Z5316 u86 86),Z1871,Z1871⟩,⟨(R u113 Z2745 113),(R Z6004 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z146,Z3690,Z6738,Z146⟩,⟨Z969,Z4748,(R (R Z7551 u88 88) u104 104),Z969⟩,⟨Z2153,Z5462,Z2153,Z2153⟩,⟨(R u113 Z2943 113),Z6132,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z356,Z3866,(R (R Z6947 u88 88) u92 92),Z356⟩,⟨(R u26 Z1236 26),(R (R Z4870 u38 38) u102 102),Z7807,(R u26 Z1236 26)⟩,⟨Z2377,Z5728,Z2377,Z2377⟩,⟨(R u63 Z3138 63),(R Z6248 u92 92),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4156 u38 38) u102 102),(R Z7110 u92 92),(R u79 Z550 79)⟩,⟨(R u94 Z1529 94),Z5010,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2569 113),Z5836,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3267 63),Z6416,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3547,Z6624,(R u65 Z26 65)⟩,⟨(R u79 Z751 79),(R (R Z4607 u38 38) u102 102),(R Z7401 u88 88),(R u79 Z751 79)⟩,⟨Z1923,(R Z5349 u86 86),Z1923,Z1923⟩,⟨(R (R Z2804 u86 86) u102 102),Z6034,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z194,Z3722,(R Z6796 u88 88),Z194⟩,⟨Z1065,(R Z4784 u86 86),(R Z7617 u104 104),Z1065⟩,⟨(R u108 Z2223 108),Z5504,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2986,Z6160,Z2986,Z2986⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3976,Z7000,(R (R Z403 u88 88) u104 104)⟩,⟨(R u26 Z1297 26),(R Z4887 u106 106),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5746,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3191,(R Z6304 u92 92),Z3191,Z3191⟩⟩,⟨⟨(R u108 Z600 108),(R Z4282 u86 86),(R Z7152 u104 104),(R u108 Z600 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5040 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2610 49),Z5856,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3299 127),Z6448,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3595,Z6664,(R u1 Z43 1)⟩,⟨(R u15 Z768 15),Z4640,(R Z7471 u104 104),(R u15 Z768 15)⟩,⟨Z2038,(R (R (R Z5385 u38 38) u86 86) u102 102),Z2038,Z2038⟩,⟨(R u127 Z2850 127),Z6066,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z247,Z3763,Z6870,Z247⟩,⟨(R Z1098 u30 30),(R Z4806 u106 106),(R (R Z7670 u92 92) u104 104),(R Z1098 u30 30)⟩,⟨Z2303,(R (R Z5622 u38 38) u102 102),Z2303,Z2303⟩,⟨(R u127 Z3050 127),Z6184,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4024 u106 106),Z7043,(R u65 Z449 65)⟩,⟨Z1367,Z4917,Z1367,Z1367⟩,⟨(R u49 Z2515 49),(R (R (R Z5798 u38 38) u102 102) u106 106),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3220,(R Z6350 u88 88),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z656 79),Z4324,Z7200,(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5082 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2673 u20 20) u36 36),Z5930,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3359,(R Z6492 u92 92),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3642,Z6707,(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4710,(R (R Z7510 u88 88) u92 92),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2107,(R Z5410 u86 86),Z2107,Z2107⟩,⟨Z2884,Z6102,Z2884,Z2884⟩⟩,⟨⟨(R u15 Z309 15),Z3823,(R Z6903 u88 88),(R u15 Z309 15)⟩,⟨(R Z1180 u88 88),Z4838,Z7755,(R Z1180 u88 88)⟩,⟨Z2347,Z5659,Z2347,Z2347⟩,⟨(R Z3095 u44 44),Z6212,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z496,(R (R Z4088 u38 38) u102 102),(R Z7085 u88 88),Z496⟩,⟨(R u26 Z1407 26),(R (R Z4957 u38 38) u102 102),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u113 Z2536 113),(R (R Z5814 u38 38) u102 102),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3251 127),(R Z6379 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u94 Z703 94),Z4454,(R Z7228 u92 92),(R u94 Z703 94)⟩,⟨(R Z1789 u36 36),(R (R Z5157 u38 38) u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2700,Z5972,Z2700,Z2700⟩,⟨Z3451,Z6563,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3519,Z6598,(R u1 Z8 1)⟩,⟨(R u15 Z736 15),(R (R Z4589 u38 38) u102 102),(R Z7307 u88 88),(R u15 Z736 15)⟩,⟨Z1891,(R Z5321 u86 86),Z1891,Z1891⟩,⟨(R Z2774 u38 38),Z6016,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3696,Z6749,(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z1012 84),Z4753,(R Z7561 u88 88),(R u84 Z1012 84)⟩,⟨(R Z2157 u44 44),(R (R Z5476 u38 38) u102 102),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u113 Z2953 113),Z6138,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z366,Z3874,(R Z6956 u88 88),Z366⟩,⟨Z1274,(R (R Z4874 u38 38) u102 102),(R Z7830 u104 104),Z1274⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z5732 u106 106),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3152 127),(R Z6268 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4172,(R Z7115 u92 92),(R u79 Z557 79)⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),(R (R Z5024 u38 38) u102 102),(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨(R u113 Z2573 113),(R Z5842 u106 106),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3271 63),(R Z6422 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3566,(R Z6632 u104 104),(R u65 Z30 65)⟩,⟨(R u79 Z755 79),(R (R Z4613 u38 38) u102 102),(R Z7408 u88 88),(R u79 Z755 79)⟩,⟨Z1989,(R (R (R Z5364 u38 38) u86 86) u102 102),Z1989,Z1989⟩,⟨(R u63 Z2811 63),Z6044,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z212 1),Z3737,Z6817,(R u1 Z212 1)⟩,⟨(R Z1074 u86 86),(R (R (R Z4790 u38 38) u86 86) u102 102),Z7632,(R Z1074 u86 86)⟩,⟨(R u108 (R u100 Z2273 100) 108),(R (R Z5589 u38 38) u102 102),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R Z3013 u90 90),Z6164,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u1 Z408 1),Z3992,(R Z7019 u104 104),(R u1 Z408 1)⟩,⟨(R u26 Z1304 26),Z4895,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2468,Z5750,Z2468,Z2468⟩,⟨(R Z3200 u30 30),Z6316,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4290 u86 86),(R Z7157 u104 104),(R u108 Z609 108)⟩,⟨(R Z1627 u30 30),Z5044,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u113 Z2624 113),Z5869,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3319,(R Z6460 u92 92),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3615,Z6670,(R u65 Z63 65)⟩,⟨(R u79 Z788 79),(R Z4657 u106 106),(R (R Z7494 u88 88) u104 104),(R u79 Z788 79)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R (R Z5389 u38 38) u86 86) u102 102),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2860,Z6072,Z2860,Z2860⟩⟩,⟨⟨(R Z270 u38 38),Z3769,Z6883,(R Z270 u38 38)⟩,⟨Z1130,Z4811,(R Z7677 u92 92),Z1130⟩,⟨Z2315,Z5629,Z2315,Z2315⟩,⟨(R u127 Z3061 127),Z6195,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z459,Z4036,Z7049,Z459⟩,⟨(R Z1388 u92 92),(R Z4941 u86 86),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u49 Z2520 49),(R (R Z5802 u38 38) u102 102),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3224,(R Z6363 u88 88),Z3224,Z3224⟩⟩,⟨⟨Z671,Z4340,(R Z7205 u88 88),Z671⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5087 u86 86),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u84 Z2682 84),Z5947,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3395,Z6539,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3649,Z6712,(R u1 Z103 1)⟩,⟨(R Z887 u20 20),Z4724,(R (R Z7524 u88 88) u104 104),(R Z887 u20 20)⟩,⟨Z2122,(R Z5415 u86 86),Z2122,Z2122⟩,⟨(R (R Z2908 u88 88) u104 104),Z6108,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z328 79),Z3829,Z6913,(R u79 Z328 79)⟩,⟨Z1186,Z4846,Z7767,Z1186⟩,⟨Z2352,(R Z5688 u106 106),Z2352,Z2352⟩,⟨(R u108 Z3100 108),Z6222,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4104,(R Z7089 u88 88),(R (R Z509 u90 90) u106 106)⟩,⟨Z1464,Z4980,Z1464,Z1464⟩,⟨Z2541,(R Z5818 u106 106),Z2541,Z2541⟩,⟨(R u127 Z3255 127),(R Z6390 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u94 Z709 94),Z4468,(R Z7235 u92 92),(R u94 Z709 94)⟩,⟨Z1817,(R (R Z5161 u38 38) u102 102),Z1817,Z1817⟩,⟨(R u49 Z2713 49),(R Z5982 u92 92),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3456,Z6568,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3531,Z6607,(R u1 Z18 1)⟩,⟨(R u79 Z743 79),(R (R (R Z4594 u38 38) u102 102) u106 106),(R (R Z7313 u88 88) u104 104),(R u79 Z743 79)⟩,⟨(R Z1896 u38 38),(R Z5326 u86 86),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2778 u38 38),Z6023,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z3703,Z6754,(R u100 (R u84 Z177 84) 100)⟩,⟨(R (R u84 Z1020 84) u92 92),(R (R Z4759 u38 38) u102 102),(R Z7565 u88 88),(R (R u84 Z1020 84) u92 92)⟩,⟨Z2203,Z5486,Z2203,Z2203⟩,⟨Z2961,(R Z6144 u104 104),Z2961,Z2961⟩⟩,⟨⟨Z375,Z3879,Z6970,Z375⟩,⟨(R Z1283 u90 90),Z4878,Z7852,(R Z1283 u90 90)⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z5736 u106 106),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3163 127),Z6288,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z586,(R Z4256 u86 86),Z7131,Z586⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),(R (R Z5028 u38 38) u102 102),(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u113 Z2577 113),(R Z5847 u106 106),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u127 Z3291 127),Z6436,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z35,Z3574,(R Z6645 u104 104),Z35⟩,⟨(R u15 Z760 15),(R (R Z4620 u38 38) u102 102),Z7422,(R u15 Z760 15)⟩,⟨Z2016,(R Z5368 u86 86),Z2016,Z2016⟩,⟨(R u63 Z2826 63),Z6050,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3745,(R Z6828 u92 92),(R u65 Z226 65)⟩,⟨Z1080,(R Z4795 u86 86),(R Z7648 u92 92),Z1080⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z5601 u106 106),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R (R Z3017 u90 90) u106 106),Z6170,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z424 1),Z4005,Z7033,(R u1 Z424 1)⟩,⟨(R (R u26 Z1311 26) u30 30),Z4900,(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨(R Z2477 u44 44),(R (R Z5790 u38 38) u102 102),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u94 Z3210 94),Z6328,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4298 u86 86),Z7169,(R u15 Z622 15)⟩,⟨(R (R Z1657 u88 88) u92 92),Z5054,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2636 113),Z5882,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3325,(R Z6472 u92 92),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3619,Z6692,(R u65 Z67 65)⟩,⟨(R u79 Z792 79),Z4676,(R Z7500 u88 88),(R u79 Z792 79)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z5395 u86 86),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2872,Z6088,Z2872,Z2872⟩⟩,⟨⟨(R Z294 u86 86),Z3794,(R Z6889 u92 92),(R Z294 u86 86)⟩,⟨Z1155,(R (R Z4829 u38 38) u102 102),(R Z7686 u92 92),Z1155⟩,⟨Z2330,Z5638,Z2330,Z2330⟩,⟨Z3071,Z6200,Z3071,Z3071⟩⟩,⟨⟨Z470,Z4040,(R Z7054 u88 88),Z470⟩,⟨Z1393,(R Z4946 u86 86),Z1393,Z1393⟩,⟨(R u113 Z2527 113),(R (R Z5806 u38 38) u102 102),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3237 63),(R Z6368 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z686,Z4356,(R Z7211 u88 88),Z686⟩,⟨(R (R Z1763 u102 102) u106 106),Z5100,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u84 Z2686 84),Z5958,(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3420,Z6547,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3665,(R Z6719 u92 92),(R u65 Z117 65)⟩,⟨(R Z939 u20 20),Z4736,(R Z7530 u88 88),(R Z939 u20 20)⟩,⟨(R Z2134 u106 106),Z5441,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2912,(R Z6115 u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z340 79),Z3847,(R Z6920 u92 92),(R u79 Z340 79)⟩,⟨Z1196,Z4853,(R Z7781 u104 104),Z1196⟩,⟨Z2360,(R (R (R Z5718 u38 38) u102 102) u106 106),Z2360,Z2360⟩,⟨(R u108 Z3111 108),Z6227,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z518 15),Z4112,(R Z7094 u88 88),(R u15 Z518 15)⟩,⟨(R Z1468 u30 30),Z4988,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2545 49),(R Z5822 u106 106),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3259 127),(R Z6398 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z715,(R Z4488 u106 106),Z7253,Z715⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5166,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u113 Z2727 113),Z5991,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3463,(R Z6576 u104 104),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3540,Z6619,(R u65 Z22 65)⟩,⟨(R u79 Z747 79),(R (R Z4602 u38 38) u102 102),(R Z7341 u92 92),(R u79 Z747 79)⟩,⟨(R Z1918 u102 102),(R (R Z5345 u86 86) u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2800 u102 102),Z6028,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u84 Z184 84),Z3713,Z6790,(R u84 Z184 84)⟩,⟨Z1025,Z4764,(R Z7577 u92 92),Z1025⟩,⟨(R Z2214 u44 44),(R Z5493 u106 106),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u26 Z2978 26),Z6155,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z390,Z3883,(R Z6978 u92 92),Z390⟩,⟨(R u26 Z1290 26),Z4882,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5740,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3177,(R Z6294 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R Z590 u44 44),(R Z4270 u86 86),Z7139,(R Z590 u44 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5033,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2596 49),(R Z5851 u106 106),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3295 127),Z6443,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3589,(R Z6652 u104 104),(R u1 Z39 1)⟩,⟨(R u15 Z764 15),Z4632,(R Z7431 u92 92),(R u15 Z764 15)⟩,⟨(R Z2025 u104 104),(R Z5372 u86 86),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2841 127),(R Z6056 u92 92),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3759,Z6862,(R u65 Z237 65)⟩,⟨Z1088,Z4800,(R Z7658 u92 92),Z1088⟩,⟨(R u108 (R Z2291 u106 106) 108),Z5607,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R u63 Z3025 63),(R Z6178 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4014 u38 38) u102 102),Z7038,(R u65 Z440 65)⟩,⟨Z1355,(R Z4905 u86 86),Z1355,Z1355⟩,⟨(R Z2504 u104 104),(R (R Z5794 u38 38) u102 102),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3215,Z6343,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z645 79),(R Z4304 u86 86),(R Z7188 u88 88),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5077 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2668 u36 36),Z5914,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3352,(R Z6486 u92 92),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3635,Z6702,(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4694,(R (R (R Z7505 u88 88) u92 92) u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2089,(R (R Z5401 u86 86) u106 106),Z2089,Z2089⟩,⟨Z2878,Z6096,Z2878,Z2878⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3810,Z6898,(R (R Z298 u86 86) u102 102)⟩,⟨Z1174,Z4834,Z7747,Z1174⟩,⟨Z2342,Z5650,Z2342,Z2342⟩,⟨Z3086,(R Z6206 u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u26 Z475 26),(R Z4058 u86 86),Z7080,(R u26 Z475 26)⟩,⟨Z1400,(R Z4950 u86 86),Z1400,Z1400⟩,⟨(R u113 Z2531 113),(R (R Z5810 u38 38) u102 102),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3247 63),(R (R Z6374 u88 88) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z4434 u38 38) u102 102),(R Z7215 u92 92),(R Z695 u30 30)⟩,⟨Z1785,Z5140,Z1785,Z1785⟩,⟨(R u100 Z2690 100),Z5963,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3436,Z6558,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3683,Z6730,(R u65 Z128 65)⟩,⟨(R u84 Z949 84),(R (R Z4742 u38 38) u102 102),(R (R Z7546 u88 88) u104 104),(R u84 Z949 84)⟩,⟨Z2143,(R Z5457 u106 106),Z2143,Z2143⟩,⟨(R u49 Z2929 49),(R Z6122 u92 92),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3860,Z6943,(R u79 Z346 79)⟩,⟨(R Z1203 u20 20),Z4857,(R Z7800 u104 104),(R Z1203 u20 20)⟩,⟨(R Z2369 u38 38),(R (R Z5722 u38 38) u102 102),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3125 63),Z6232,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4144,Z7101,(R u79 Z539 79)⟩,⟨(R u94 Z1479 94),(R (R Z5003 u38 38) u102 102),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2549 49),Z5828,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3263 127),Z6410,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4518 u38 38) u102 102),(R Z7275 u104 104),(R u15 Z726 15)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5175 u106 106),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u113 Z2738 113),Z5996,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3489,Z6587,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3500,Z6594,(R u1 Z5 1)⟩,⟨(R u15 Z732 15),Z4542,Z7288,(R u15 Z732 15)⟩,⟨Z1885,(R (R (R Z5318 u38 38) u86 86) u102 102),Z1885,Z1885⟩,⟨Z2750,Z6007,Z2750,Z2750⟩⟩,⟨⟨(R Z162 u20 20),Z3691,Z6742,(R Z162 u20 20)⟩,⟨(R u84 Z999 84),Z4749,(R Z7553 u88 88),(R u84 Z999 84)⟩,⟨Z2154,Z5463,Z2154,Z2154⟩,⟨(R u113 Z2946 113),Z6134,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z359,Z3868,(R Z6949 u88 88),Z359⟩,⟨(R u26 Z1239 26),(R (R Z4871 u38 38) u102 102),Z7814,(R u26 Z1239 26)⟩,⟨Z2378,Z5729,Z2378,Z2378⟩,⟨(R u63 Z3140 63),Z6256,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4160,(R (R Z7111 u92 92) u104 104),(R u79 Z551 79)⟩,⟨(R u94 Z1530 94),(R (R Z5021 u38 38) u102 102),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2570 113),Z5837,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3268 63),Z6418,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3551,Z6627,(R u65 Z27 65)⟩,⟨(R u79 Z752 79),(R (R Z4608 u38 38) u102 102),(R Z7402 u88 88),(R u79 Z752 79)⟩,⟨Z1977,(R Z5350 u86 86),Z1977,Z1977⟩,⟨(R (R Z2805 u86 86) u102 102),Z6035,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z200 1),Z3724,(R (R Z6799 u88 88) u104 104),(R u1 Z200 1)⟩,⟨(R Z1070 u86 86),(R Z4786 u86 86),Z7622,(R Z1070 u86 86)⟩,⟨(R u108 Z2225 108),Z5506,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z2992,Z6161,Z2992,Z2992⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3980,Z7008,(R (R Z404 u88 88) u104 104)⟩,⟨(R u26 Z1298 26),(R Z4888 u106 106),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5747,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3194,Z6310,Z3194,Z3194⟩⟩,⟨⟨Z602,(R Z4284 u86 86),(R Z7154 u104 104),Z602⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5041 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2621 113),Z5859,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3300 127),(R Z6454 u92 92),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3596,Z6667,(R u1 Z44 1)⟩,⟨(R u79 Z785 79),Z4648,(R Z7472 u104 104),(R u79 Z785 79)⟩,⟨Z2039,(R (R (R Z5386 u38 38) u86 86) u102 102),Z2039,Z2039⟩,⟨(R u127 Z2852 127),Z6067,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z261,Z3764,Z6873,Z261⟩,⟨(R Z1101 u30 30),Z4807,(R (R Z7671 u92 92) u104 104),(R Z1101 u30 30)⟩,⟨Z2304,(R (R Z5623 u38 38) u102 102),Z2304,Z2304⟩,⟨(R u127 Z3051 127),(R Z6186 u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4028,Z7044,(R u65 Z450 65)⟩,⟨Z1381,Z4918,Z1381,Z1381⟩,⟨(R u49 Z2516 49),(R (R (R Z5799 u38 38) u102 102) u106 106),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u94 Z3221 94),(R (R Z6354 u88 88) u92 92),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u79 Z657 79),Z4328,Z7201,(R u79 Z657 79)⟩,⟨Z1712,(R Z5084 u86 86),Z1712,Z1712⟩,⟨Z2678,Z5939,Z2678,Z2678⟩,⟨Z3375,Z6534,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3644,Z6708,(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4712,(R (R Z7511 u88 88) u92 92),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2108,(R Z5412 u86 86),Z2108,Z2108⟩,⟨Z2886,Z6103,Z2886,Z2886⟩⟩,⟨⟨(R u15 Z315 15),Z3826,(R Z6905 u92 92),(R u15 Z315 15)⟩,⟨Z1181,(R (R Z4840 u38 38) u102 102),Z7758,Z1181⟩,⟨Z2348,(R (R (R Z5673 u38 38) u102 102) u106 106),Z2348,Z2348⟩,⟨(R Z3096 u44 44),Z6218,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z506 u90 90),Z4092,(R Z7086 u88 88),(R Z506 u90 90)⟩,⟨(R u26 Z1410 26),Z4962,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2537 113),(R (R Z5815 u38 38) u102 102),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3252 127),(R Z6380 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u94 Z705 94),Z4456,(R Z7229 u92 92),(R u94 Z705 94)⟩,⟨(R u100 Z1796 100),(R (R (R Z5158 u38 38) u102 102) u106 106),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2706 49),(R Z5974 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3452,Z6564,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3524,Z6599,(R u1 Z9 1)⟩,⟨(R u15 Z737 15),(R (R Z4590 u38 38) u102 102),(R (R Z7308 u88 88) u92 92),(R u15 Z737 15)⟩,⟨(R Z1892 u38 38),(R Z5323 u86 86),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2775,Z6018,Z2775,Z2775⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3697,(R Z6750 u88 88),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R (R u84 Z1017 84) u88 88) u92 92),Z4755,(R Z7562 u88 88),(R (R (R u84 Z1017 84) u88 88) u92 92)⟩,⟨(R Z2159 u44 44),(R (R Z5477 u38 38) u102 102),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u113 Z2955 113),Z6139,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z369,Z3875,(R Z6957 u88 88),Z369⟩,⟨Z1277,(R (R Z4875 u38 38) u102 102),(R Z7832 u104 104),Z1277⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z5733 u106 106),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3153 127),Z6272,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z562,Z4176,(R Z7116 u92 92),Z562⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),(R (R Z5025 u38 38) u102 102),(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R u113 Z2574 113),(R Z5843 u106 106),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u63 Z3272 63),Z6426,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3569,(R Z6640 u104 104),(R u65 Z31 65)⟩,⟨(R u79 Z757 79),(R (R Z4614 u38 38) u102 102),(R Z7409 u88 88),(R u79 Z757 79)⟩,⟨Z2001,(R Z5365 u86 86),Z2001,Z2001⟩,⟨(R u63 Z2814 63),(R Z6046 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3739,(R Z6819 u92 92),(R u1 Z213 1)⟩,⟨Z1075,(R Z4791 u86 86),(R Z7643 u92 92),Z1075⟩,⟨(R u108 Z2274 108),Z5595,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R (R Z3014 u90 90) u106 106),Z6166,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z411 1),Z3998,(R Z7020 u104 104),(R u1 Z411 1)⟩,⟨(R u26 Z1308 26),Z4897,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2469,Z5751,Z2469,Z2469⟩,⟨(R Z3201 u30 30),Z6318,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R Z612 u92 92),(R Z4292 u86 86),Z7159,(R Z612 u92 92)⟩,⟨(R Z1629 u30 30),Z5047,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2632 113),Z5870,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3320,(R Z6464 u92 92),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3616,Z6671,(R u65 Z64 65)⟩,⟨(R u79 Z789 79),(R Z4658 u106 106),(R Z7497 u88 88),(R u79 Z789 79)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5390 u86 86) u106 106),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2862,Z6079,Z2862,Z2862⟩⟩,⟨⟨(R Z272 u38 38),Z3773,Z6884,(R Z272 u38 38)⟩,⟨Z1135,Z4812,(R Z7683 u92 92),Z1135⟩,⟨Z2318,(R Z5634 u106 106),Z2318,Z2318⟩,⟨(R u127 Z3062 127),Z6196,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u26 Z462 26),Z4037,Z7050,(R u26 Z462 26)⟩,⟨(R Z1389 u92 92),(R (R (R Z4943 u38 38) u86 86) u102 102),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u49 Z2524 49),(R (R Z5803 u38 38) u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3232 63),(R Z6364 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z676,(R Z4344 u106 106),(R Z7206 u88 88),Z676⟩,⟨(R Z1736 u36 36),(R (R Z5093 u38 38) u102 102),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u100 (R u84 Z2683 84) 100),Z5954,(R u100 (R u84 Z2683 84) 100),(R u100 (R u84 Z2683 84) 100)⟩,⟨Z3397,Z6540,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3651,Z6713,(R u1 Z104 1)⟩,⟨(R u84 Z906 84),Z4728,(R Z7525 u88 88),(R u84 Z906 84)⟩,⟨(R Z2130 u106 106),(R Z5417 u86 86),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R Z2909 u88 88) u104 104),Z6110,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z331 79),Z3830,Z6914,(R u79 Z331 79)⟩,⟨Z1190,(R (R Z4850 u38 38) u102 102),Z7768,Z1190⟩,⟨Z2354,(R Z5690 u106 106),Z2354,Z2354⟩,⟨(R u108 Z3105 108),Z6223,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4106,(R Z7091 u88 88),(R (R Z510 u90 90) u106 106)⟩,⟨Z1465,(R (R Z4982 u38 38) u102 102),Z1465,Z1465⟩,⟨(R u49 Z2542 49),(R Z5819 u106 106),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3256 127),(R Z6391 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u94 Z711 94),(R (R Z4478 u38 38) u102 102),(R Z7236 u92 92),(R u94 Z711 94)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R (R Z5162 u38 38) u102 102),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u49 Z2717 49),(R Z5983 u92 92),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3458,Z6571,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3534,Z6608,(R u65 Z19 65)⟩,⟨(R u79 Z744 79),(R (R (R Z4596 u38 38) u102 102) u106 106),(R Z7318 u88 88),(R u79 Z744 79)⟩,⟨Z1897,(R Z5341 u86 86),Z1897,Z1897⟩,⟨(R Z2779 u38 38),Z6024,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u84 Z179 84),Z3706,Z6762,(R u84 Z179 84)⟩,⟨(R (R (R u84 Z1021 84) u88 88) u92 92),Z4760,(R Z7566 u88 88),(R (R (R u84 Z1021 84) u88 88) u92 92)⟩,⟨Z2204,(R Z5489 u106 106),Z2204,Z2204⟩,⟨Z2965,Z6146,Z2965,Z2965⟩⟩,⟨⟨Z377,Z3880,(R Z6972 u92 92),Z377⟩,⟨(R Z1285 u90 90),Z4879,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z5737 u106 106),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3164 127),Z6290,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4262 u86 86),Z7133,(R Z587 u44 44)⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),(R Z5029 u106 106),(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,⟨Z2593,(R Z5848 u106 106),Z2593,Z2593⟩,⟨(R u127 Z3292 127),Z6438,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3575,(R Z6647 u104 104),(R u1 Z36 1)⟩,⟨(R u15 Z761 15),(R Z4621 u106 106),(R Z7424 u92 92),(R u15 Z761 15)⟩,⟨Z2019,(R Z5369 u86 86),Z2019,Z2019⟩,⟨(R u127 Z2834 127),Z6051,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3746,Z6842,(R u65 Z227 65)⟩,⟨Z1082,(R Z4796 u86 86),(R Z7649 u92 92),Z1082⟩,⟨(R u108 (R u100 Z2285 100) 108),Z5604,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3018,Z6172,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z426 1),Z4006,Z7034,(R u1 Z426 1)⟩,⟨(R (R u26 Z1314 26) u30 30),Z4901,(R (R u26 Z1314 26) u30 30),(R (R u26 Z1314 26) u30 30)⟩,⟨Z2478,(R (R Z5791 u38 38) u102 102),Z2478,Z2478⟩,⟨(R u94 Z3212 94),Z6336,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4299 u86 86),Z7170,(R u15 Z633 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5055,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2647,Z5887,Z2647,Z2647⟩,⟨Z3326,(R Z6480 u92 92),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,Z6695,(R u65 Z68 65)⟩,⟨(R u79 Z793 79),Z4680,(R (R Z7502 u88 88) u92 92),(R u79 Z793 79)⟩,⟨Z2083,(R (R Z5398 u86 86) u106 106),Z2083,Z2083⟩,⟨Z2874,Z6091,Z2874,Z2874⟩⟩,⟨⟨(R Z295 u102 102),Z3795,Z6891,(R Z295 u102 102)⟩,⟨Z1167,Z4830,(R Z7687 u92 92),Z1167⟩,⟨Z2331,Z5643,Z2331,Z2331⟩,⟨Z3073,Z6202,Z3073,Z3073⟩⟩,⟨⟨(R u26 Z471 26),Z4044,Z7067,(R u26 Z471 26)⟩,⟨(R u26 Z1395 26),(R Z4947 u86 86),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u113 Z2528 113),(R (R Z5807 u38 38) u102 102),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3238 63),(R Z6370 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z689,Z4360,(R Z7212 u88 88),Z689⟩,⟨Z1765,(R (R Z5118 u38 38) u102 102),Z1765,Z1765⟩,⟨(R u100 Z2687 100),Z5959,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3432,Z6548,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3666,Z6721,(R u65 Z118 65)⟩,⟨(R Z940 u20 20),Z4738,(R (R Z7532 u88 88) u104 104),(R Z940 u20 20)⟩,⟨Z2135,Z5451,Z2135,Z2135⟩,⟨(R u49 Z2920 49),(R Z6116 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3854,(R Z6932 u88 88),(R u79 Z341 79)⟩,⟨Z1197,Z4854,Z7783,Z1197⟩,⟨Z2361,(R (R Z5719 u38 38) u102 102),Z2361,Z2361⟩,⟨(R u108 Z3114 108),Z6228,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4128 u86 86),(R Z7095 u92 92),(R u15 Z519 15)⟩,⟨(R Z1470 u30 30),Z4989,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2546 49),Z5823,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3260 127),(R Z6399 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u94 Z716 94),Z4498,Z7254,(R u94 Z716 94)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5172 u106 106),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u113 Z2731 113),Z5992,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3465,Z6578,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3542,Z6620,(R u65 Z23 65)⟩,⟨(R u79 Z748 79),(R (R Z4604 u38 38) u102 102),(R Z7380 u104 104),(R u79 Z748 79)⟩,⟨(R Z1919 u102 102),(R Z5346 u86 86),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2801 u86 86),Z6030,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u100 Z185 100),Z3716,Z6791,(R u100 Z185 100)⟩,⟨Z1046,Z4765,Z7596,Z1046⟩,⟨(R u108 Z2217 108),Z5496,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u26 Z2980 26),Z6156,(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R Z400 u88 88),Z3884,(R Z6979 u92 92),(R Z400 u88 88)⟩,⟨(R u26 Z1291 26),(R Z4884 u106 106),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5742,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3183,(R Z6296 u88 88),Z3183,Z3183⟩⟩,⟨⟨(R Z591 u44 44),(R Z4272 u86 86),Z7144,(R Z591 u44 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5037 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2597 49),(R Z5852 u106 106),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3296 127),Z6444,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3591,Z6659,(R u1 Z40 1)⟩,⟨(R u15 Z765 15),Z4634,(R Z7432 u92 92),(R u15 Z765 15)⟩,⟨(R Z2027 u104 104),(R (R (R Z5382 u38 38) u86 86) u102 102),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2846 127),Z6062,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3760,(R Z6866 u104 104),(R u65 Z238 65)⟩,⟨Z1089,Z4801,(R Z7659 u92 92),Z1089⟩,⟨Z2300,(R (R (R Z5618 u38 38) u102 102) u106 106),Z2300,Z2300⟩,⟨(R u63 Z3037 63),(R Z6179 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4016 u38 38) u102 102),(R Z7039 u88 88),(R u65 Z441 65)⟩,⟨Z1356,Z4906,Z1356,Z1356⟩,⟨(R u49 Z2509 49),(R (R Z5795 u38 38) u102 102),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u94 Z3216 94),Z6344,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4306 u86 86),(R Z7190 u92 92),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5079 u38 38) u86 86) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2670 u20 20) u36 36),Z5915,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3353,(R Z6488 u92 92),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z87,Z3637,Z6703,Z87⟩,⟨(R u49 (R u1 Z830 1) 49),Z4696,(R (R Z7506 u88 88) u92 92),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2095,(R (R Z5402 u86 86) u106 106),Z2095,Z2095⟩,⟨Z2880,Z6098,Z2880,Z2880⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3811,Z6899,(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1176 u88 88),Z4835,(R Z7748 u104 104),(R Z1176 u88 88)⟩,⟨Z2343,Z5651,Z2343,Z2343⟩,⟨(R Z3092 u44 44),(R Z6208 u104 104),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4060 u86 86),Z7081,(R u26 Z478 26)⟩,⟨Z1401,(R Z4951 u86 86),Z1401,Z1401⟩,⟨(R u113 Z2532 113),(R (R Z5811 u38 38) u102 102),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3248 127),(R (R Z6375 u88 88) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4436 u38 38) u102 102),Z7217,(R Z696 u30 30)⟩,⟨(R Z1786 u36 36),(R Z5141 u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u84 Z2691 84),Z5964,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3437,Z6559,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3684,Z6731,(R u65 Z130 65)⟩,⟨(R u84 Z950 84),Z4743,(R (R Z7548 u88 88) u104 104),(R u84 Z950 84)⟩,⟨Z2144,Z5458,Z2144,Z2144⟩,⟨(R u49 Z2930 49),(R Z6124 u92 92),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z349,Z3861,Z6944,Z349⟩,⟨(R Z1204 u20 20),Z4858,(R Z7801 u104 104),(R Z1204 u20 20)⟩,⟨(R Z2370 u38 38),(R (R Z5723 u38 38) u102 102),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3126 63),Z6242,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4153 u38 38) u102 102),Z7106,(R u79 Z543 79)⟩,⟨(R u94 Z1481 94),(R Z5005 u106 106),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2550 49),Z5833,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3264,Z6411,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4520 u38 38) u102 102),(R Z7276 u104 104),(R u15 Z727 15)⟩,⟨(R u100 Z1860 100),Z5188,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2739 113),Z5999,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3491,Z6588,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3505,Z6595,(R u1 Z6 1)⟩,⟨(R u15 Z734 15),Z4544,Z7290,(R u15 Z734 15)⟩,⟨Z1886,(R Z5319 u86 86),Z1886,Z1886⟩,⟨Z2753,Z6008,Z2753,Z2753⟩⟩,⟨⟨(R Z163 u36 36),Z3692,Z6746,(R Z163 u36 36)⟩,⟨(R u84 Z1000 84),Z4750,(R Z7555 u88 88),(R u84 Z1000 84)⟩,⟨Z2155,(R (R Z5473 u38 38) u102 102),Z2155,Z2155⟩,⟨(R u113 Z2947 113),Z6135,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z364,Z3869,(R (R Z6952 u88 88) u104 104),Z364⟩,⟨(R u26 Z1242 26),(R (R Z4872 u38 38) u102 102),(R Z7819 u104 104),(R u26 Z1242 26)⟩,⟨Z2384,Z5730,Z2384,Z2384⟩,⟨Z3149,Z6260,Z3149,Z3149⟩⟩,⟨⟨(R u79 Z555 79),(R Z4164 u106 106),(R Z7112 u92 92),(R u79 Z555 79)⟩,⟨(R u94 Z1536 94),(R (R (R Z5022 u38 38) u102 102) u106 106),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2571 113),(R Z5838 u106 106),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u63 Z3269 63),Z6419,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3563,Z6628,(R u65 Z28 65)⟩,⟨(R u79 Z753 79),(R (R Z4610 u38 38) u102 102),(R (R Z7404 u88 88) u104 104),(R u79 Z753 79)⟩,⟨Z1978,(R (R (R Z5354 u38 38) u86 86) u102 102),Z1978,Z1978⟩,⟨Z2806,Z6036,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z201 1),Z3733,(R Z6804 u88 88),(R u1 Z201 1)⟩,⟨(R Z1071 u86 86),(R Z4787 u86 86),Z7630,(R Z1071 u86 86)⟩,⟨Z2229,Z5507,Z2229,Z2229⟩,⟨Z3002,Z6162,Z3002,Z3002⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z3986 u86 86),Z7013,(R (R Z405 u88 88) u104 104)⟩,⟨(R u26 Z1302 26),Z4891,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5748,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3198,Z6311,Z3198,Z3198⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4286 u86 86) u106 106),(R Z7155 u104 104),(R u108 Z604 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5042,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2622 113),Z5864,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3317,(R Z6456 u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3613,Z6668,(R u1 Z45 1)⟩,⟨(R u79 Z786 79),(R Z4652 u106 106),(R (R Z7489 u88 88) u92 92),(R u79 Z786 79)⟩,⟨Z2040,(R (R (R Z5387 u38 38) u86 86) u102 102),Z2040,Z2040⟩,⟨Z2855,Z6068,Z2855,Z2855⟩⟩,⟨⟨Z268,Z3765,Z6880,Z268⟩,⟨(R Z1102 u30 30),Z4809,(R (R Z7672 u92 92) u104 104),(R Z1102 u30 30)⟩,⟨Z2312,(R Z5625 u106 106),Z2312,Z2312⟩,⟨(R u127 Z3056 127),(R Z6188 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4032,(R Z7046 u104 104),(R u65 Z452 65)⟩,⟨Z1382,(R Z4937 u86 86),Z1382,Z1382⟩,⟨(R u49 Z2517 49),(R (R (R Z5800 u38 38) u102 102) u106 106),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u94 Z3222 94),(R (R Z6356 u88 88) u92 92),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4334 u38 38) u102 102),(R Z7202 u88 88),(R u79 Z659 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5085 u86 86),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u84 Z2680 84),Z5942,(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3378,Z6535,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3645,Z6710,(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4714,(R Z7522 u88 88),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2109,(R Z5413 u86 86),Z2109,Z2109⟩,⟨(R Z2906 u104 104),Z6104,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u15 Z318 15),Z3827,Z6907,(R u15 Z318 15)⟩,⟨Z1184,(R Z4842 u106 106),Z7765,Z1184⟩,⟨Z2349,(R (R Z5676 u38 38) u102 102),Z2349,Z2349⟩,⟨(R Z3097 u44 44),Z6219,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z507 u106 106),Z4098,(R Z7087 u88 88),(R Z507 u106 106)⟩,⟨Z1413,Z4963,Z1413,Z1413⟩,⟨(R u113 Z2538 113),(R (R Z5816 u38 38) u102 102),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3253 127),(R Z6387 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u94 Z707 94),Z4458,(R (R Z7231 u92 92) u104 104),(R u94 Z707 94)⟩,⟨(R u100 Z1798 100),(R (R Z5159 u38 38) u102 102),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2707 49),(R Z5976 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3454,Z6566,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3528,Z6600,(R u1 Z12 1)⟩,⟨(R u15 Z741 15),(R (R Z4592 u38 38) u102 102),(R Z7310 u88 88),(R u15 Z741 15)⟩,⟨(R Z1893 u38 38),(R Z5324 u86 86),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2776 u38 38),Z6019,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3699,Z6751,(R (R Z167 u20 20) u36 36)⟩,⟨(R (R (R u84 Z1018 84) u88 88) u92 92),Z4756,(R Z7563 u88 88),(R (R (R u84 Z1018 84) u88 88) u92 92)⟩,⟨(R Z2162 u44 44),(R (R Z5478 u38 38) u102 102),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u113 Z2956 113),Z6140,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z372,Z3876,(R Z6958 u88 88),Z372⟩,⟨Z1280,(R Z4876 u106 106),Z7839,Z1280⟩,⟨(R Z2397 u106 106),(R Z5734 u106 106),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3154 127),Z6280,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z565,Z4188,(R Z7117 u92 92),Z565⟩,⟨(R u94 (R Z1549 u90 90) 94),(R (R Z5026 u38 38) u102 102),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u113 Z2575 113),(R Z5844 u106 106),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3273 63),Z6428,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3570,(R Z6642 u104 104),(R u65 Z32 65)⟩,⟨Z758,(R (R Z4616 u38 38) u102 102),(R Z7410 u88 88),Z758⟩,⟨Z2002,(R (R Z5366 u86 86) u106 106),Z2002,Z2002⟩,⟨(R u63 Z2815 63),(R Z6047 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3741,(R (R Z6822 u92 92) u104 104),(R u65 Z221 65)⟩,⟨Z1077,(R (R Z4792 u86 86) u106 106),(R (R Z7645 u92 92) u104 104),Z1077⟩,⟨(R u108 Z2275 108),(R (R Z5599 u38 38) u102 102),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R (R Z3015 u90 90) u106 106),Z6167,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z414 1),Z4000,(R Z7021 u104 104),(R u1 Z414 1)⟩,⟨(R (R u26 Z1309 26) u30 30),Z4898,(R (R u26 Z1309 26) u30 30),(R (R u26 Z1309 26) u30 30)⟩,⟨(R Z2475 u44 44),Z5752,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R Z3203 u30 30),Z6319,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z618,(R Z4296 u86 86),Z7161,Z618⟩,⟨(R Z1630 u30 30),Z5048,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u113 Z2633 113),Z5871,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3321,(R (R Z6466 u92 92) u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3617,Z6672,(R u65 Z65 65)⟩,⟨(R u79 Z790 79),(R Z4660 u106 106),(R Z7498 u88 88),(R u79 Z790 79)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5393 u86 86),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2865,Z6080,Z2865,Z2865⟩⟩,⟨⟨Z275,Z3774,Z6886,Z275⟩,⟨Z1153,Z4826,(R Z7684 u92 92),Z1153⟩,⟨Z2319,(R Z5635 u106 106),Z2319,Z2319⟩,⟨(R u127 Z3063 127),Z6198,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z463,Z4038,Z7051,Z463⟩,⟨(R Z1390 u92 92),(R Z4944 u86 86),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u113 Z2525 113),(R (R Z5804 u38 38) u102 102),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3233 63),(R Z6366 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z680,Z4348,(R Z7207 u88 88),Z680⟩,⟨(R Z1737 u38 38),Z5098,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2684,Z5955,Z2684,Z2684⟩,⟨Z3399,(R Z6542 u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3661,Z6714,(R u65 Z115 65)⟩,⟨(R (R Z915 u86 86) u90 90),Z4733,(R Z7527 u88 88),(R (R Z915 u86 86) u90 90)⟩,⟨(R Z2131 u106 106),Z5432,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z2910 u88 88) u104 104),Z6112,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z334 79),Z3831,Z6915,(R u79 Z334 79)⟩,⟨Z1191,Z4851,(R Z7779 u104 104),Z1191⟩,⟨Z2355,Z5705,Z2355,Z2355⟩,⟨Z3108,Z6224,Z3108,Z3108⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4108,(R Z7092 u88 88),(R (R Z511 u90 90) u106 106)⟩,⟨Z1466,(R Z4984 u106 106),Z1466,Z1466⟩,⟨(R u49 Z2543 49),(R Z5820 u106 106),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3257 127),(R Z6394 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u94 Z713 94),(R (R Z4480 u38 38) u102 102),(R Z7237 u92 92),(R u94 Z713 94)⟩,⟨(R u100 Z1847 100),(R (R Z5163 u38 38) u102 102),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2718 49),(R Z5984 u92 92),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3460,Z6572,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3536,Z6615,(R u65 Z20 65)⟩,⟨(R u79 Z745 79),(R (R Z4598 u38 38) u102 102),(R Z7319 u88 88),(R u79 Z745 79)⟩,⟨Z1911,(R (R (R Z5343 u38 38) u86 86) u102 102),Z1911,Z1911⟩,⟨Z2781,Z6026,Z2781,Z2781⟩⟩,⟨⟨(R u84 Z181 84),Z3708,Z6763,(R u84 Z181 84)⟩,⟨(R (R (R u84 Z1022 84) u88 88) u92 92),(R Z4761 u106 106),(R (R Z7571 u92 92) u104 104),(R (R (R u84 Z1022 84) u88 88) u92 92)⟩,⟨(R Z2210 u44 44),(R Z5491 u106 106),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2966,Z6147,Z2966,Z2966⟩⟩,⟨⟨Z378,Z3881,(R Z6973 u92 92),Z378⟩,⟨(R Z1286 u90 90),Z4880,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2401,Z5738,Z2401,Z2401⟩,⟨(R u127 Z3165 127),Z6291,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4264 u86 86),Z7135,(R Z588 u44 44)⟩,⟨Z1553,Z5030,Z1553,Z1553⟩,⟨Z2594,(R Z5849 u106 106),Z2594,Z2594⟩,⟨(R u127 Z3293 127),Z6440,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3578,(R Z6648 u104 104),(R u1 Z37 1)⟩,⟨(R u15 Z762 15),(R Z4624 u106 106),(R (R Z7427 u92 92) u104 104),(R u15 Z762 15)⟩,⟨Z2022,(R Z5370 u86 86),Z2022,Z2022⟩,⟨(R u127 Z2837 127),Z6052,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3756,Z6847,(R u65 Z232 65)⟩,⟨Z1083,(R Z4797 u86 86),(R Z7650 u92 92),Z1083⟩,⟨(R u108 (R u100 Z2286 100) 108),Z5605,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u63 Z3019 63),Z6174,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4007,Z7035,(R u65 Z434 65)⟩,⟨Z1341,Z4902,Z1341,Z1341⟩,⟨(R Z2479 u44 44),(R (R Z5792 u38 38) u102 102),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u94 Z3213 94),Z6340,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4300 u86 86),Z7171,(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5073 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2652,Z5890,Z2652,Z2652⟩,⟨Z3327,(R Z6482 u92 92),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3632,Z6696,(R u65 Z69 65)⟩,⟨(R u79 Z794 79),Z4684,(R (R Z7503 u88 88) u92 92),(R u79 Z794 79)⟩,⟨Z2084,(R (R Z5399 u86 86) u106 106),Z2084,Z2084⟩,⟨Z2875,Z6092,Z2875,Z2875⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3799,(R Z6894 u104 104),(R (R Z296 u86 86) u102 102)⟩,⟨Z1168,(R Z4831 u106 106),Z7740,Z1168⟩,⟨Z2338,Z5647,Z2338,Z2338⟩,⟨Z3080,Z6203,Z3080,Z3080⟩⟩,⟨⟨Z472,Z4048,(R Z7068 u88 88),Z472⟩,⟨(R u26 Z1397 26),(R Z4948 u86 86),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u113 Z2529 113),(R (R Z5808 u38 38) u102 102),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3239 63),(R Z6371 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z692 u30 30),Z4368,(R Z7213 u88 88),(R Z692 u30 30)⟩,⟨Z1782,Z5124,Z1782,Z1782⟩,⟨(R u84 Z2688 84),Z5960,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3433,Z6555,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3668,Z6728,(R u65 Z126 65)⟩,⟨(R Z941 u20 20),Z4739,(R Z7537 u88 88),(R Z941 u20 20)⟩,⟨Z2141,Z5452,Z2141,Z2141⟩,⟨(R u49 Z2921 49),Z6118,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3858,(R Z6934 u92 92),(R u79 Z343 79)⟩,⟨Z1198,Z4855,Z7786,Z1198⟩,⟨Z2364,(R (R Z5720 u38 38) u102 102),Z2364,Z2364⟩,⟨(R Z3119 u92 92),Z6230,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u15 Z525 15),Z4132,Z7097,(R u15 Z525 15)⟩,⟨(R Z1471 u30 30),(R (R Z4993 u38 38) u102 102),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2547 49),Z5824,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3261 127),(R Z6400 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u94 Z717 94),Z4504,Z7255,(R u94 Z717 94)⟩,⟨(R u100 Z1854 100),(R Z5173 u106 106),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2732 113),Z5994,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3467,Z6579,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3543,Z6622,(R u65 Z24 65)⟩,⟨(R u79 Z749 79),(R (R Z4605 u38 38) u102 102),(R Z7398 u88 88),(R u79 Z749 79)⟩,⟨(R Z1920 u102 102),(R Z5347 u86 86),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6031,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z3718,(R Z6793 u88 88),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1048,Z4766,Z7604,Z1048⟩,⟨(R u108 Z2218 108),Z5497,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u26 Z2981 26),Z6158,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R Z401 u104 104),Z3885,(R Z6980 u92 92),(R Z401 u104 104)⟩,⟨(R u26 Z1292 26),(R Z4885 u106 106),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5743,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3185,Z6298,Z3185,Z3185⟩⟩,⟨⟨Z593,(R (R (R Z4278 u38 38) u86 86) u102 102),Z7146,Z593⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5038 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2598 49),Z5853,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3297 127),Z6446,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3593,Z6660,(R u1 Z41 1)⟩,⟨(R u15 Z766 15),Z4636,(R Z7433 u92 92),(R u15 Z766 15)⟩,⟨(R Z2028 u104 104),(R (R (R (R Z5383 u38 38) u86 86) u102 102) u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2847 127),Z6063,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3761,(R Z6867 u104 104),(R u65 Z239 65)⟩,⟨Z1092,Z4802,(R Z7665 u92 92),Z1092⟩,⟨Z2301,(R (R Z5620 u38 38) u102 102),Z2301,Z2301⟩,⟨(R u127 Z3045 127),(R Z6180 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4018,Z7040,(R u65 Z446 65)⟩,⟨Z1364,Z4910,Z1364,Z1364⟩,⟨(R u49 Z2510 49),(R (R (R Z5796 u38 38) u102 102) u106 106),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u94 Z3218 94),Z6346,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4308 u86 86),(R Z7195 u104 104),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5080 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2671 u20 20) u36 36),Z5918,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3355,(R Z6490 u92 92),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z88,Z3639,Z6704,Z88⟩,⟨(R u49 (R u1 Z831 1) 49),Z4700,(R (R Z7508 u88 88) u92 92),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2096,(R Z5404 u86 86),Z2096,Z2096⟩,⟨Z2881,Z6099,Z2881,Z2881⟩⟩,⟨⟨Z300,Z3813,Z6900,Z300⟩,⟨(R Z1177 u88 88),Z4836,(R Z7751 u104 104),(R Z1177 u88 88)⟩,⟨Z2344,Z5652,Z2344,Z2344⟩,⟨Z3093,Z6210,Z3093,Z3093⟩⟩,⟨⟨Z481,Z4078,(R Z7082 u88 88),Z481⟩,⟨Z1404,Z4954,Z1404,Z1404⟩,⟨(R u113 Z2534 113),(R (R Z5812 u38 38) u102 102),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3249 127),(R (R Z6376 u88 88) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z697 u30 30),Z4440,(R Z7220 u104 104),(R Z697 u30 30)⟩,⟨(R Z1787 u36 36),Z5144,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u100 (R u84 Z2692 84) 100),Z5968,(R u100 (R u84 Z2692 84) 100),(R u100 (R u84 Z2692 84) 100)⟩,⟨Z3439,Z6560,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z139,Z3686,(R Z6734 u88 88),Z139⟩,⟨(R u84 Z951 84),(R Z4744 u106 106),(R (R Z7549 u88 88) u104 104),(R u84 Z951 84)⟩,⟨Z2145,Z5460,Z2145,Z2145⟩,⟨(R u49 Z2932 49),Z6130,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z353,Z3863,Z6945,Z353⟩,⟨(R Z1207 u20 20),(R (R Z4868 u38 38) u102 102),(R Z7802 u104 104),(R Z1207 u20 20)⟩,⟨(R Z2372 u38 38),(R (R Z5724 u38 38) u102 102),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3127 63),Z6244,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4154 u38 38) u102 102),(R Z7108 u92 92),(R u79 Z544 79)⟩,⟨(R u94 Z1482 94),Z5008,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2551 49),Z5834,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3265 63),Z6412,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4537,(R Z7277 u104 104),(R u15 Z728 15)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5190,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u113 Z2743 113),Z6000,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3495,Z6590,Z3495,Z3495⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38177 ok38177)
