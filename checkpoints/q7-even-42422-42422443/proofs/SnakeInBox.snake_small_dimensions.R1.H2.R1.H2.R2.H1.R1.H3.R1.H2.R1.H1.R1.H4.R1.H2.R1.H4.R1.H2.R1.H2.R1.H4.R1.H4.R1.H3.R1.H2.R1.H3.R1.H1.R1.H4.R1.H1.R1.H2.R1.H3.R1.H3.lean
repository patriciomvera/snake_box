import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s24115 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008908582051905594) (lf 57349) (lf 57349)) (node (lf 4362543157) (lf 1080962874132299828) (lf 4362543157) (lf 4362543157)) (node (lf 1843423) (lf 76971719983116) (lf 1843423) (lf 1843423)) (node (lf 2105473) (lf 8707773038774536716358) (lf 2105473) (lf 2105473))) (node (node (lf 5301723147) (lf 1117015865977405536) (lf 5301723147) (lf 5301723147)) (node (lf 98530627489893313900199942) (lf 9150503900445091135552) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1908841) (lf 945863679390810148) (lf 1908841) (lf 1908841)) (lf 3522871)) (node (node (lf 270363) (lf 6862999529118679597084) (lf 270363) (lf 270363)) (node (lf 1062970472097464516) (lf 1008926169741606996) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040714415) (lf 1044926379995103270) (lf 16040714415) (lf 16040714415)) (lf 3539297)) (node (node (lf 1433647) (lf 7527136368864564609070) (lf 1433647) (lf 1433647)) (node (lf 53332287348809) (lf 122608700391484) (lf 53332287348809) (lf 53332287348809)) (node (lf 2039929) (lf 1044956066809086008) (lf 2039929) (lf 2039929)) (lf 864780749122306076))) (node (node (node (lf 1597587) (lf 1008911876090232867) (lf 1597587) (lf 1597587)) (node (lf 35738222026805) (lf 8265006136212335362102) (lf 35738222026805) (lf 35738222026805)) (node (lf 942181) (lf 108861046964236) (lf 942181) (lf 942181)) (node (lf 17248821441) (lf 129756465823826) (lf 17248821441) (lf 17248821441))) (node (node (lf 149535729000460) (lf 7527055287578597376016) (lf 149535729000460) (lf 149535729000460)) (node (lf 57729259987013) (lf 8265123235300205346880) (lf 57729259987013) (lf 57729259987013)) (node (lf 1080992019110461640) (lf 120952453791780) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3293509)) (node (node (lf 6509830173) (lf 7379535384781250838556) (lf 6509830173) (lf 6509830173)) (node (lf 8781650092016033906830) (lf 122606686879780) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 1098976173398360114) (lf 1990771) (lf 1990771)) (lf 3482023)) (node (node (lf 1974465) (lf 963865983540953134) (lf 1974465) (lf 1974465)) (node (lf 104576584825608357357895706) (lf 14966898758) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905708437736) (lf 13556596796) (lf 136905708437736) (lf 136905708437736)) (lf 819750800632234030))) (node (node (node (lf 2885787659) (lf 112155823800387) (lf 2885787659) (lf 2885787659)) (node (lf 1564855) (lf 1008906378532257846) (lf 1564855) (lf 1564855)) (node (lf 1990851) (lf 91263491948580) (lf 1990851) (lf 1990851)) (node (lf 3408145) (lf 1044956066809086040) (lf 3408145) (lf 3408145))) (node (node (lf 12080873618) (lf 7084387473004291375120) (lf 12080873618) (lf 12080873618)) (node (lf 99740291233316286277107722) (lf 1117002666804412488) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846250155) (lf 7453286337776762372134) (lf 16846250155) (lf 16846250155)) (lf 3359055)) (node (node (lf 3691307015) (lf 900805693018800156) (lf 3691307015) (lf 3691307015)) (node (lf 1089990970752647314) (lf 122606687027238) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528306159701) (lf 115454224334904) (lf 66528306159701) (lf 66528306159701)) (lf 3375485)) (node (node (lf 133602945163411) (lf 7896044232040197341236) (lf 133602945163411) (lf 133602945163411)) (node (lf 53332555816989) (lf 15571083368) (lf 53332555816989) (lf 53332555816989)) (node (lf 7852630077) (lf 1098999263142838332) (lf 7852630077) (lf 7852630077)) (lf 819754099167117364))) (node (node (node (lf 9887580933094851559428) (lf 131948912214051) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1663171) (lf 1008908577555513402) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 458788) (lf 16443613413) (lf 16443613413)) (lf 3375401)) (node (node (lf 14698111115) (lf 8265060158517142978576) (lf 14698111115) (lf 14698111115)) (node (lf 51132458688525) (lf 1117004865827668044) (lf 51132458688525) (lf 51132458688525)) (node (lf 15906676941) (lf 1062940778772791334) (lf 15906676941) (lf 15906676941)) (lf 3277145)) (node (node (lf 1400875) (lf 981870486714220572) (lf 1400875) (lf 1400875)) (node (lf 65426915254343) (lf 107764957872184) (lf 65426915254343) (lf 65426915254343)) (node (lf 136355885383860) (lf 13556596792) (lf 136355885383860) (lf 136355885383860)) (lf 837759150552727568)) (node (node (lf 64325524299813) (lf 8855337974269622157364) (lf 64325524299813) (lf 64325524299813)) (node (lf 6241755165) (lf 747674506507878412) (lf 6241755165) (lf 6241755165)) (node (lf 909407) (lf 129755526299716) (lf 909407) (lf 909407)) (lf 878307492667850806)))) (node (node (node (node (lf 90119) (lf 900827140743299136) (lf 90119) (lf 90119)) (node (lf 1531963) (lf 8855401024664405458996) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 9395732492) (lf 1843297) (lf 1843297)) (node (lf 1056833) (lf 134153707094086) (lf 1056833) (lf 1056833))) (node (node (lf 13892722831) (lf 6715317483540607893520) (lf 13892722831) (lf 13892722831)) (node (lf 118211393167559) (lf 8265069192104676802624) (lf 118211393167559) (lf 118211393167559)) (node (lf 8121098345) (lf 13288128548) (lf 8121098345) (lf 8121098345)) (lf 3350935)) (node (node (lf 221207) (lf 7600869292068403839004) (lf 221207) (lf 221207)) (node (lf 8707854107422429315212) (lf 1117015860944044116) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13577380161132323242088) (lf 9003056034351061729318) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3309923)) (node (node (lf 11142328850567594819598) (lf 8043645202929371578414) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 66526963769429) (lf 134155384815676) (lf 66526963769429) (lf 66526963769429)) (node (lf 66527500640313) (lf 1099005860212703288) (lf 66527500640313) (lf 66527500640313)) (lf 918841536836894748))) (node (node (node (lf 4630814725) (lf 1080971125838446656) (lf 4630814725) (lf 4630814725)) (node (lf 4094124085) (lf 900819986669961270) (lf 4094124085) (lf 4094124085)) (node (lf 1892581) (lf 8117477196528920117260) (lf 1892581) (lf 1892581)) (node (lf 3227907) (lf 16375513176) (lf 3227907) (lf 3227907))) (node (node (lf 5570224147) (lf 9150368766067990708240) (lf 5570224147) (lf 5570224147)) (node (lf 1477237858288345158) (lf 9150593972437638709312) (lf 1477237858288345158) (lf 1477237858288345158)) (node (lf 1925227) (lf 1062977062656868388) (lf 1925227) (lf 1925227)) (lf 3227975)) (node (node (lf 1335331) (lf 8855274910680699322396) (lf 1335331) (lf 1335331)) (node (lf 50033483997203) (lf 14965735460) (lf 50033483997203) (lf 50033483997203)) (node (lf 7718199347) (lf 1098976173398392882) (lf 7718199347) (lf 7718199347)) (lf 3277173)) (node (node (lf 32439284441139) (lf 1116988373153251374) (lf 32439284441139) (lf 32439284441139)) (node (lf 121510733439131) (lf 1004418179181199434) (lf 121510733439131) (lf 121510733439131)) (node (lf 1007731) (lf 720956) (lf 1007731) (lf 1007731)) (lf 918829992434565166))) (node (node (node (lf 10403029131) (lf 1008918479804039244) (lf 10403029131) (lf 10403029131)) (node (lf 11806492703664705601592) (lf 9150593966940080570422) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315726437) (lf 91265370996772) (lf 7315726437) (lf 7315726437)) (node (lf 3522833) (lf 9003056064037875679324) (lf 3522833) (lf 3522833))) (node (node (lf 1269787) (lf 864770298930003984) (lf 1269787) (lf 1269787)) (node (lf 120410282221707) (lf 8855419050058031251528) (lf 120410282221707) (lf 120410282221707)) (node (lf 7584194667) (lf 91263492096038) (lf 7584194667) (lf 7584194667)) (lf 3539279)) (node (node (lf 127005338427527) (lf 9150485866255372320796) (lf 127005338427527) (lf 127005338427527)) (node (lf 64327403610195) (lf 105014769418282) (lf 64327403610195) (lf 64327403610195)) (node (lf 8121131061) (lf 129749620326456) (lf 8121131061) (lf 8121131061)) (lf 3539325)) (node (node (lf 8929061900174174208146) (lf 7379562419573154644020) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 6241869901) (lf 16376389748) (lf 6241869901) (lf 6241869901)) (node (lf 14020102023849557459004) (lf 108864805060676) (lf 14020102023849557459004) (lf 14020102023849557459004)) (lf 918833285130780707))) (node (node (node (lf 10537246859) (lf 136352529055828) (lf 10537246859) (lf 10537246859)) (node (lf 97926681115943860034904130) (lf 7527172407557188288576) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047274567) (lf 127550328602660) (lf 7047274567) (lf 7047274567)) (lf 3162411)) (node (node (lf 51131384602653) (lf 981863889644453904) (lf 51131384602653) (lf 51131384602653)) (node (lf 59928551661581) (lf 8265123241897275113548) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584211047) (lf 8560172046994641551398) (lf 7584211047) (lf 7584211047)) (lf 3440987)) (node (node (lf 11745452171) (lf 8265123215508996046876) (lf 11745452171) (lf 11745452171)) (node (lf 103366625961301253300994070) (lf 1564728) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8121147479) (lf 720952) (lf 8121147479) (lf 8121147479)) (lf 878307490117713936)) (node (node (lf 93696104730989123407855638) (lf 7896125296833490157620) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733389981) (lf 1044912086343516172) (lf 121510733389981) (lf 121510733389981)) (node (lf 2105583) (lf 8707809066472044118084) (lf 2105583) (lf 2105583)) (lf 1008906383028650038)))) (node (node (node (node (lf 1138823) (lf 927848738507571264) (lf 1138823) (lf 1138823)) (node (lf 94905178124557991190806554) (lf 8855446060660679245876) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 106390194929471084095537184) (lf 7453367388276404027404) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8657969249) (lf 129755928952906) (lf 8657969249) (lf 8657969249))) (node (node (lf 13892706439) (lf 7600761199080276983824) (lf 13892706439) (lf 13892706439)) (node (lf 118210990497927) (lf 981890277923520576) (lf 118210990497927) (lf 118210990497927)) (node (lf 136905372803303) (lf 14093533220) (lf 136905372803303) (lf 136905372803303)) (lf 3473729)) (node (node (lf 86441664369572614215221262) (lf 8264952078723155656732) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12322848423038629232654) (lf 122604942032908) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1657395039200706664) (lf 8560172049193664806954) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3178861)) (node (node (lf 16040452263) (lf 900815588623450158) (lf 16040452263) (lf 16040452263)) (node (lf 12691900407449987498068) (lf 13154115652) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 113643491687329514818043960) (lf 13153894460) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 963877533110681628))) (node (node (node (lf 11208351879) (lf 109964249694280) (lf 11208351879) (lf 11208351879)) (node (lf 4362575901) (lf 9150485880549023481910) (lf 4362575901) (lf 4362575901)) (node (lf 1876131) (lf 120955675049996) (lf 1876131) (lf 1876131)) (node (lf 3326211) (lf 129757942218856) (lf 3326211) (lf 3326211))) (node (node (lf 1466515) (lf 810727103401459728) (lf 1466515) (lf 1466515)) (node (lf 15638012101) (lf 7896125307828606435400) (lf 15638012101) (lf 15638012101)) (node (lf 7181262891) (lf 7231889380094826070054) (lf 7181262891) (lf 7181262891)) (lf 3424585)) (node (node (lf 417827) (lf 7600923335263932383260) (lf 417827) (lf 417827)) (node (lf 102158438002440724053245970) (lf 122608834625572) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662515) (lf 111062620389426) (lf 16443662515) (lf 16443662515)) (lf 3375481)) (node (node (lf 92487031301390908245950482) (lf 9150666020136072118318) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8191345281055680184474) (lf 14093639762) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255135803) (lf 16375513148) (lf 8255135803) (lf 8255135803)) (lf 95668451049518))) (node (node (node (lf 11476885643) (lf 963883583041880142) (lf 11476885643) (lf 11476885643)) (node (lf 17181450430) (lf 864793388674187322) (lf 17181450430) (lf 17181450430)) (node (lf 7315693637) (lf 93464394285092) (lf 7315693637) (lf 7315693637)) (lf 3522845)) (node (node (lf 6107389979) (lf 8855301925681393827856) (lf 6107389979) (lf 6107389979)) (node (lf 8634004080183119200394) (lf 927853679062138956) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584194637) (lf 990883183661088806) (lf 7584194637) (lf 7584194637)) (lf 3277139)) (node (node (lf 1035927981061849222) (lf 8043699236229295472668) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 51133264076869) (lf 105015306289202) (lf 51133264076869) (lf 51133264076869)) (node (lf 112434528969722038816768052) (lf 945863679390810168) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3441023)) (node (node (lf 31339638579237) (lf 7896071253637961613364) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510321749) (lf 1099000918718709842) (lf 6510321749) (lf 6510321749)) (node (lf 14020102020550485573692) (lf 7748542345840383574084) (lf 14020102020550485573692) (lf 14020102020550485573692)) (lf 963877534721294388))) (node (node (node (lf 13758505101) (lf 1080981571400237142) (lf 13758505101) (lf 13758505101)) (node (lf 125907840344261) (lf 8265042170506912530496) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577798375) (lf 491556) (lf 16577798375) (lf 16577798375)) (lf 3359023)) (node (node (lf 10478164998020239958042) (lf 9150593946049359642640) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 112713566560397) (lf 981897974504915022) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449731119) (lf 7748542329347709157414) (lf 7449731119) (lf 7449731119)) (lf 3277149)) (node (node (lf 15771984011) (lf 7527082325669036064814) (lf 15771984011) (lf 15771984011)) (node (lf 135804116164807) (lf 115455096930360) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130791) (lf 16375513144) (lf 16712130791) (lf 16712130791)) (lf 963877532305375248)) (node (node (lf 135252682399922) (lf 927840484922605620) (lf 135252682399922) (lf 135252682399922)) (node (lf 123160135155868) (lf 7453232280287582666764) (lf 123160135155868) (lf 123160135155868)) (node (lf 2056431) (lf 1062957271447437380) (lf 2056431) (lf 2056431)) (lf 878307492936286266)))) (node (node (node (node (lf 1204363) (lf 107215269298240) (lf 1204363) (lf 1204363)) (node (lf 1126004372998078634) (lf 7527136373262611120182) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 140752589668572) (lf 8560172032700990390284) (lf 140752589668572) (lf 140752589668572)) (node (lf 17249018081) (lf 9002956974950468698186) (lf 17249018081) (lf 17249018081))) (node (node (lf 1224996691971784716) (lf 8855139796094808195088) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 8486466154191170060422) (lf 8043744292016778559552) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835899593) (lf 15838576676) (lf 136904835899593) (lf 136904835899593)) (lf 3178821)) (node (node (lf 1564815) (lf 7379517370382741323804) (lf 1564815) (lf 1564815)) (node (lf 1071978770998051014) (lf 9396019212) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175177961) (lf 891810587452309554) (lf 16175177961) (lf 16175177961)) (lf 3375473)) (node (node (lf 1433745) (lf 8855355985369596788782) (lf 1433745) (lf 1433745)) (node (lf 51133398278219) (lf 1062972120760156228) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956283625) (lf 1044942872669356092) (lf 141303956283625) (lf 141303956283625)) (lf 1080953531236483100))) (node (node (node (lf 1646727) (lf 1008916280780783688) (lf 1646727) (lf 1646727)) (node (lf 516151) (lf 8265060179407863906358) (lf 516151) (lf 516151)) (node (lf 1892515) (lf 8707809035685718540300) (lf 1892515) (lf 1892515)) (node (lf 3244301) (lf 1062964968028831826) (lf 3244301) (lf 3244301))) (node (node (lf 14161436819) (lf 7084369458605781860368) (lf 14161436819) (lf 14161436819)) (node (lf 58829174317131) (lf 8855365006862502707272) (lf 58829174317131) (lf 58829174317131)) (node (lf 15906726059) (lf 8707628905994274553894) (lf 15906726059) (lf 15906726059)) (lf 3195211)) (node (node (lf 3557072901) (lf 8265006121918684200988) (lf 3557072901) (lf 3557072901)) (node (lf 133605361344659) (lf 1826852) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846315699) (lf 127555295051826) (lf 16846315699) (lf 16846315699)) (lf 3473785)) (node (node (lf 133602945179827) (lf 9150404814656219037748) (lf 133602945179827) (lf 133602945179827)) (node (lf 1810525) (lf 1826904) (lf 1810525) (lf 1810525)) (node (lf 16846250171) (lf 127550328864828) (lf 16846250171) (lf 16846250171)) (lf 1008901984982138926))) (node (node (node (lf 1155085) (lf 119857706909780) (lf 1155085) (lf 1155085)) (node (lf 614467) (lf 8855301948771138011194) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 97862440861732) (lf 6778560549) (lf 6778560549)) (lf 3178789)) (node (node (lf 14698127515) (lf 9150485859658302554128) (lf 14698127515) (lf 14698127515)) (node (lf 51132458688581) (lf 963882476215369804) (lf 51132458688581) (lf 51132458688581)) (node (lf 15906726093) (lf 909818389160493094) (lf 15906726093) (lf 15906726093)) (lf 3359063)) (node (node (lf 7046897701) (lf 927827290783072284) (lf 7046897701) (lf 7046897701)) (node (lf 12544308438262711230546) (lf 1004410480989077554) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1117027414004498612) (lf 1062957271447273528) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 107215269134371)) (node (node (lf 64324987412517) (lf 9150449850652492824628) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510321693) (lf 134155384815704) (lf 6510321693) (lf 6510321693)) (node (lf 1056863) (lf 115461874925636) (lf 1056863) (lf 1056863)) (lf 1116991674574110772))) (node (node (node (lf 1140973579) (lf 1080983768276009050) (lf 1140973579) (lf 1140973579)) (node (lf 125358017388738) (lf 918839882737614912) (lf 125358017388738) (lf 125358017388738)) (node (lf 16577781959) (lf 129749620326436) (lf 16577781959) (lf 16577781959)) (lf 3162419)) (node (node (lf 10537361549) (lf 783712102706954268) (lf 10537361549) (lf 10537361549)) (node (lf 130306960629957) (lf 981902372551442516) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943823) (lf 11140792358) (lf 16040943823) (lf 16040943823)) (lf 3440993)) (node (node (lf 1941675) (lf 9150395804158429397038) (lf 1941675) (lf 1941675)) (node (lf 135254830145734) (lf 127550328922168) (lf 135254830145734) (lf 135254830145734)) (node (lf 16577880247) (lf 1098993765584617528) (lf 16577880247) (lf 16577880247)) (lf 783715955829489692)) (node (node (lf 3825655861) (lf 9150512901047276126260) (lf 3825655861) (lf 3825655861)) (node (lf 794719) (lf 882782497342423052) (lf 794719) (lf 794719)) (node (lf 2023647) (lf 9003002007648207601732) (lf 2023647) (lf 2023647)) (lf 927843788759089210))))) (node (node (node (node (node (lf 90117) (lf 1080966176089964602) (lf 90117) (lf 90117)) (node (lf 66524816023605) (lf 1116991671688134708) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827035) (lf 1044912086343680012) (lf 1827035) (lf 1827035)) (node (lf 1056889) (lf 13288276038) (lf 1056889) (lf 1056889))) (node (node (lf 5301985295) (lf 1117024662070427760) (lf 5301985295) (lf 5301985295)) (node (lf 98531217785703672605851654) (lf 927847081992372288) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584161895) (lf 107758045659172) (lf 7584161895) (lf 7584161895)) (lf 3359035)) (node (node (lf 270359) (lf 7084360458003596869660) (lf 270359) (lf 270359)) (node (lf 990904631520952460) (lf 1080983764853276756) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8855513644349823500462) (lf 8560280133385698639910) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3162467)) (node (node (lf 25841409253391) (lf 7600923345159537033262) (lf 25841409253391) (lf 25841409253391)) (node (lf 66526963769431) (lf 778300) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528306077785) (lf 1062970465587003448) (lf 66528306077785) (lf 66528306077785)) (lf 878307490923020316))) (node (node (node (lf 873787397950750854) (lf 1008911880586788928) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 35738222026781) (lf 8855301946572114755638) (lf 35738222026781) (lf 35738222026781)) (node (lf 876647) (lf 8707754992490189996044) (lf 876647) (lf 876647)) (node (lf 1157561459784024256) (lf 14764703832) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1187983) (lf 783705505637187600) (lf 1187983) (lf 1187983)) (node (lf 57730333745223) (lf 8855419045659984740416) (lf 57730333745223) (lf 57730333745223)) (node (lf 1117020816129425608) (lf 127550328864804) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3342661)) (node (node (lf 4362346513) (lf 7527109337371195686940) (lf 4362346513) (lf 4362346513)) (node (lf 1728595) (lf 122606955348004) (lf 1728595) (lf 1728595)) (node (lf 7986913395) (lf 882803388063383602) (lf 7986913395) (lf 7986913395)) (lf 3506545)) (node (node (lf 1974417) (lf 981880382318870574) (lf 1974417) (lf 1974417)) (node (lf 104576584825607806998102042) (lf 990900776048754758) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 140754200477928) (lf 990902974870536252) (lf 140754200477928) (lf 140754200477928)) (lf 837765199141748782))) (node (node (node (lf 5033271307) (lf 112163272949836) (lf 5033271307) (lf 5033271307)) (node (lf 1564847) (lf 1080963973643927606) (lf 1564847) (lf 1564847)) (node (lf 1990819) (lf 882796790993436708) (lf 1990819) (lf 1990819)) (node (lf 3440913) (lf 1098999263142838360) (lf 3440913) (lf 3440913))) (node (node (lf 3691175955) (lf 7379562399781945344016) (lf 3691175955) (lf 3691175955)) (node (lf 120410416455883) (lf 8265105225299742343240) (lf 120410416455883) (lf 120410416455883)) (node (lf 15772246187) (lf 97867675353126) (lf 15772246187) (lf 15772246187)) (lf 3408207)) (node (node (lf 6912663591) (lf 8043681221830785957916) (lf 6912663591) (lf 6912663591)) (node (lf 8929206034056095482002) (lf 1004410480183771174) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7852679253) (lf 5906071608) (lf 7852679253) (lf 7852679253)) (lf 3391869)) (node (node (lf 6863008549520194945170) (lf 8264979113515059462196) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 51133398294605) (lf 15838576735) (lf 51133398294605) (lf 51133398294605)) (node (lf 7852499005) (lf 1099005860212703292) (lf 7852499005) (lf 7852499005)) (lf 837768497676632116))) (node (node (node (lf 9887797105876965343236) (lf 131952334995540) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1728707) (lf 1080966172667183162) (lf 1728707) (lf 1728707)) (node (lf 15906676933) (lf 115454224302116) (lf 15906676933) (lf 15906676933)) (lf 3424553)) (node (node (lf 14698373275) (lf 8855355968876922372112) (lf 14698373275) (lf 14698373275)) (node (lf 59928551710733) (lf 8265105227498765598796) (lf 59928551710733) (lf 59928551710733)) (node (lf 1080994218402152652) (lf 1098969576328626214) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3293529)) (node (node (lf 10994736874783047434250) (lf 1008892084881096732) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 65426781003847) (lf 122608700391480) (lf 65426781003847) (lf 65426781003847)) (node (lf 2023543) (lf 111056580591672) (lf 2023543) (lf 2023543)) (lf 864770297587589136)) (node (node (lf 16443154611) (lf 9150485879449511854132) (lf 16443154611) (lf 16443154611)) (node (lf 105180088500219139439820828) (lf 76969572335628) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 115457138689183988937637950) (lf 134153572876356) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 918841538581725238)))) (node (node (node (node (lf 155655) (lf 918839888039215168) (lf 155655) (lf 155655)) (node (lf 33539064487979) (lf 8265123228703135580212) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555800609) (lf 990868890009960460) (lf 53332555800609) (lf 53332555800609)) (node (lf 8658034801) (lf 13556711498) (lf 8658034801) (lf 8658034801))) (node (node (lf 11745222795) (lf 6862891436130552741904) (lf 11745222795) (lf 11745222795)) (node (lf 127007486189767) (lf 8855365002464456196160) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584161865) (lf 1044943972181000228) (lf 7584161865) (lf 7584161865)) (lf 3375425)) (node (node (lf 221199) (lf 810733700471226396) (lf 221199) (lf 221199)) (node (lf 1062970472097415308) (lf 1117024657037197396) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1657386792662171752) (lf 11408965674) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3342691)) (node (node (lf 11745452199) (lf 8265006131814288850990) (lf 11745452199) (lf 11745452199)) (node (lf 66526426865737) (lf 1004411581708681284) (lf 66526426865737) (lf 66526426865737)) (node (lf 113643749955258445950943320) (lf 1099008059235991608) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 927831143905607708))) (node (node (node (lf 1171591) (lf 1116998268757737507) (lf 1171591) (lf 1171591)) (node (lf 4094124061) (lf 7896107283534492270646) (lf 4094124061) (lf 4094124061)) (node (lf 1925349) (lf 8707773006888699510796) (lf 1925349) (lf 1925349)) (node (lf 3285391) (lf 127558113624156) (lf 3285391) (lf 3285391))) (node (node (lf 5570256915) (lf 6862999522521609830416) (lf 5570256915) (lf 5570256915)) (node (lf 1477237858288345156) (lf 9150666030031676768320) (lf 1477237858288345156) (lf 1477237858288345156)) (node (lf 7449976939) (lf 1099005860212703268) (lf 7449976939) (lf 7449976939)) (lf 3260743)) (node (node (lf 303139) (lf 9150422815860589019164) (lf 303139) (lf 303139)) (node (lf 50033618214931) (lf 14965768228) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577896691) (lf 107764085456946) (lf 16577896691) (lf 16577896691)) (lf 3309941)) (node (node (lf 30240126951443) (lf 9150566940944269787182) (lf 30240126951443) (lf 30240126951443)) (node (lf 138003542139083) (lf 122609103208522) (lf 138003542139083) (lf 138003542139083)) (node (lf 1007723) (lf 14764703804) (lf 1007723) (lf 1007723)) (lf 918841538044854318))) (node (node (node (lf 13624254603) (lf 1080976073842098252) (lf 13624254603) (lf 13624254603)) (node (lf 96718788228421268288241696) (lf 7379562422871689527354) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047258181) (lf 990883183660941348) (lf 7047258181) (lf 7047258181)) (node (lf 3375389) (lf 9003074078436385194076) (lf 3375389) (lf 3375389))) (node (node (lf 1946378259) (lf 7896071233846752313360) (lf 1946378259) (lf 1946378259)) (node (lf 129207314800843) (lf 8855446071655795523656) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129722712141) (lf 882796790993584166) (lf 62129722712141) (lf 62129722712141)) (lf 3162451)) (node (node (lf 819750800901554310) (lf 7600977378459460927516) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 51132995625029) (lf 1004410480452206634) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528305913909) (lf 134148203708472) (lf 66528305913909) (lf 66528305913909)) (lf 3359103)) (node (node (lf 8929061901273685835922) (lf 7527136372163099492404) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398229021) (lf 115461539430482) (lf 51133398229021) (lf 51133398229021)) (node (lf 14020102023849557327932) (lf 8707755023276515573828) (lf 14020102023849557327932) (lf 14020102023849557327932)) (lf 918833285130903604))) (node (node (node (lf 13758472331) (lf 981902379597906006) (lf 13758472331) (lf 13758472331)) (node (lf 97926681079912863791333380) (lf 900825484228100160) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274535) (lf 129749620293668) (lf 7047274535) (lf 7047274535)) (lf 3244331)) (node (node (lf 51131384569869) (lf 1008885487811330064) (lf 51131384569869) (lf 51131384569869)) (node (lf 59929625468941) (lf 8855446073854818779212) (lf 59929625468941) (lf 59929625468941)) (node (lf 7584211023) (lf 8707745999584586399782) (lf 7584211023) (lf 7584211023)) (lf 3473755)) (node (node (lf 15772016811) (lf 9150593952646429409308) (lf 15772016811) (lf 15772016811)) (node (lf 103367511432038939215151126) (lf 778296) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147447) (lf 14764703800) (lf 8121147447) (lf 8121147447)) (lf 918823943845543952)) (node (node (lf 93696104730989123407757334) (lf 8265060178308352278580) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709890863261) (lf 6272640659568023879692) (lf 123709890863261) (lf 123709890863261)) (node (lf 2105567) (lf 9002956971651933814852) (lf 2105567) (lf 2105567)) (lf 1008913531129298998)))) (node (node (node (node (lf 1204359) (lf 105558753935395) (lf 1204359) (lf 1204359)) (node (lf 102816351084699) (lf 9150593965840568942644) (lf 102816351084699) (lf 102816351084699)) (node (lf 12987084341976450695200) (lf 107761535320076) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8657969217) (lf 134153975529546) (lf 8657969217) (lf 8657969217))) (node (node (lf 13892968591) (lf 702640712344371216) (lf 13892968591) (lf 13892968591)) (node (lf 118211393151111) (lf 1008911876090396736) (lf 118211393151111) (lf 118211393151111)) (node (lf 136904835915977) (lf 720932) (lf 136904835915977) (lf 136904835915977)) (lf 3506497)) (node (node (lf 1269903) (lf 8855247889082935050268) (lf 1269903) (lf 1269903)) (node (lf 12322920488879339945998) (lf 105012756152332) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 132507192107241) (lf 120957688315946) (lf 132507192107241) (lf 132507192107241)) (lf 3244397)) (node (node (lf 16040452239) (lf 8265042160611307880494) (lf 16040452239) (lf 16040452239)) (node (lf 12691900403601495457864) (lf 14966882372) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 113643749955258445145505848) (lf 945863679390810172) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 981874339434151964))) (node (node (node (lf 13355835527) (lf 963880284506996808) (lf 13355835527) (lf 13355835527)) (node (lf 4094074909) (lf 7600977392753112088630) (lf 4094074909) (lf 4094074909)) (node (lf 1925351) (lf 127552744914956) (lf 1925351) (lf 1925351)) (node (lf 3482023) (lf 134155988795496) (lf 3482023) (lf 3482023))) (node (node (lf 1728659) (lf 8264952072126085890064) (lf 1728659) (lf 1728659)) (node (lf 127556839325892) (lf 8265060189303468556360) (lf 127556839325892) (lf 127556839325892)) (node (lf 16040960235) (lf 7453250308979743342630) (lf 16040960235) (lf 16040960235)) (lf 3457353)) (node (node (lf 1368227) (lf 864776895999770652) (lf 1368227) (lf 1368227)) (node (lf 102158438020455122562727954) (lf 122609103093796) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880275) (lf 115460666966066) (lf 16577880275) (lf 16577880275)) (lf 3408249)) (node (node (lf 92487031319405306755432466) (lf 7084369478396991160372) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9224371956933029675162) (lf 14966997074) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315739) (lf 990907372917112892) (lf 16846315739) (lf 16846315739)) (lf 95663149309998))) (node (node (node (lf 13624369291) (lf 1008919579315667022) (lf 13624369291) (lf 13624369291)) (node (lf 1597507) (lf 7896071256936496496698) (lf 1597507) (lf 1597507)) (node (lf 7315693605) (lf 97860293378084) (lf 7315693605) (lf 7315693605)) (lf 3359007)) (node (node (lf 10537361555) (lf 9150449830861283524624) (lf 10537361555) (lf 10537361555)) (node (lf 8634058123378647646346) (lf 7896134317226884448332) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13429734148749317144652) (lf 1062940778772758566) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3293523)) (node (node (lf 3825524773) (lf 8265060165114212745244) (lf 3825524773) (lf 3825524773)) (node (lf 64327672078421) (lf 122607492333618) (lf 64327672078421) (lf 64327672078421)) (node (lf 136905641320629) (lf 107758045659192) (lf 136905641320629) (lf 136905641320629)) (lf 3473791)) (node (node (lf 64325255864371) (lf 8043645206227906461748) (lf 64325255864371) (lf 64325255864371)) (node (lf 53332555767837) (lf 120959097602136) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056891) (lf 909834882774548548) (lf 1056891) (lf 1056891)) (lf 981891933230809140))) (node (node (node (lf 13758603405) (lf 1117010368419266646) (lf 13758603405) (lf 13758603405)) (node (lf 1026932878649893058) (lf 8855337980866691924032) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15638257863) (lf 5906071588) (lf 15638257863) (lf 15638257863)) (lf 3457327)) (node (node (lf 85837127663781805736280076) (lf 9150666003643397701648) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 130306960629963) (lf 1008919572671791182) (lf 130306960629963) (lf 130306960629963)) (node (lf 16175194347) (lf 8117477210822571278374) (lf 16175194347) (lf 16175194347)) (lf 3318163)) (node (node (lf 129204361715851) (lf 810743596075876398) (lf 129204361715851) (lf 129204361715851)) (node (lf 1108007568553951430) (lf 12818513976) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712130775) (lf 115454627168312) (lf 16712130775) (lf 16712130775)) (lf 981891930814890000)) (node (node (lf 135252682399910) (lf 8043708256622689763380) (lf 135252682399910) (lf 135252682399910)) (node (lf 1008927827197264028) (lf 91268860657676) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 2056415) (lf 1098986069003272260) (lf 2056415) (lf 2056415)) (lf 900827140340645946)))) (node (node (node (node (lf 1335435) (lf 963877535526600768) (lf 1335435) (lf 1335435)) (node (lf 1126004372998078618) (lf 7600923349557583544374) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 17181712606) (lf 8707745985290935238668) (lf 17181712606) (lf 17181712606)) (node (lf 17249018049) (lf 8707854105766852788298) (lf 17249018049) (lf 17249018049))) (node (node (lf 149534722342924) (lf 9150287701274697891856) (lf 149534722342924) (lf 149534722342924)) (node (lf 8486466157489704943750) (lf 8265105220901695832128) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803273) (lf 16375513124) (lf 136905372803273) (lf 136905372803273)) (lf 3195205)) (node (node (lf 122058542629006) (lf 7527091322972686172188) (lf 122058542629006) (lf 122058542629006)) (node (lf 999912930287337614) (lf 14966423564) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 17248952557) (lf 11945836594) (lf 17248952557) (lf 17248952557)) (lf 3408241)) (node (node (lf 1974447) (lf 9150503890549486485550) (lf 1974447) (lf 1974447)) (node (lf 104576584825608357357961290) (lf 1098986074036666436) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153058410315284712) (lf 1098986069003108412) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 1116982328255512604))) (node (node (node (lf 1646737) (lf 1117002671837872200) (lf 1646737) (lf 1646737)) (node (lf 516143) (lf 8855355989767643299894) (lf 516143) (lf 516143)) (node (lf 1990891) (lf 9002956940865608237068) (lf 1990891) (lf 1990891)) (node (lf 3293453) (lf 1098993765584666706) (lf 3293453) (lf 3293453))) (node (node (lf 1286291) (lf 7379517363785671557136) (lf 1286291) (lf 1286291)) (node (lf 99740291233317385855918146) (lf 963880277192114248) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040943819) (lf 9002776811174164250662) (lf 16040943819) (lf 16040943819)) (lf 3244363)) (node (node (lf 10773348927598900822020) (lf 8855301932278463594524) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1089990970954113218) (lf 122609640030244) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16309182643) (lf 134152364916786) (lf 16309182643) (lf 16309182643)) (lf 3506553)) (node (node (lf 102816485367955) (lf 7084387492795500675124) (lf 102816485367955) (lf 102816485367955)) (node (lf 53332555817045) (lf 14764728412) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846119099) (lf 134148203937852) (lf 16846119099) (lf 16846119099)) (lf 1008913530592428078))) (node (node (node (lf 15944059559947) (lf 119859854393428) (lf 15944059559947) (lf 15944059559947)) (node (lf 680003) (lf 9150449853951027707962) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 1098976173398310948) (lf 15906709733) (lf 15906709733)) (lf 3227941)) (node (node (lf 12550627475) (lf 7600977371862391160848) (lf 12550627475) (lf 12550627475)) (node (lf 59928551710789) (lf 981896874993287244) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057823949) (lf 11140562982) (lf 132507057823949) (lf 132507057823949)) (lf 3424599)) (node (node (lf 162734700544036) (lf 8265069172313467502620) (lf 162734700544036) (lf 162734700544036)) (node (lf 12544308438262509879364) (lf 11946156082) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 136355885498548) (lf 1098986069003108408) (lf 136355885498548) (lf 136355885498548)) (lf 734172510832263184)) (node (node (lf 33538930286629) (lf 7527172400960118521908) (lf 33538930286629) (lf 33538930286629)) (node (lf 6241820749) (lf 1098999268176199772) (lf 6241820749) (lf 6241820749)) (node (lf 1007735) (lf 13154058308) (lf 1007735) (lf 1007735)) (lf 1116999922052169780))) (node (node (node (lf 1140973575) (lf 1117012567442522202) (lf 1140973575) (lf 1140973575)) (node (lf 1630279) (lf 7896125303430559924288) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 134148203708452) (lf 16577781927) (lf 16577781927)) (lf 3227955)) (node (node (lf 14832345243) (lf 8264925057125391384604) (lf 14832345243) (lf 14832345243)) (node (lf 121509793800333) (lf 1008923970718318676) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943791) (lf 127554489745446) (lf 16040943791) (lf 16040943791)) (lf 3473761)) (node (node (lf 15906201741) (lf 819750795330633774) (lf 15906201741) (lf 15906201741)) (node (lf 53332287348821) (lf 129755190755384) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577781975) (lf 120952453791800) (lf 16577781975) (lf 16577781975)) (lf 819744752848519196)) (node (node (lf 4362543159) (lf 963869282075836468) (lf 4362543159) (lf 4362543159)) (node (lf 778331) (lf 909804095509299212) (lf 778331) (lf 778331)) (node (lf 2023615) (lf 8707908145663846449220) (lf 2023615) (lf 2023615)) (lf 107214866645050))))) (node (node (node (node (node (lf 155653) (lf 1116994973108994106) (lf 155653) (lf 155653)) (node (lf 8120639541) (lf 8043744285419708792884) (lf 8120639541) (lf 8120639541)) (node (lf 1827031) (lf 1062926485121597452) (lf 1827031) (lf 1827031)) (node (lf 1056881) (lf 120959567364166) (lf 1056881) (lf 1056881))) (node (node (lf 9731956875) (lf 6420169578360718196752) (lf 9731956875) (lf 9731956875)) (node (lf 98531217821732469624815622) (lf 7896134310629814681664) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584161893) (lf 1044942872669356068) (lf 7584161893) (lf 7584161893)) (lf 3391803)) (node (node (lf 270351) (lf 7379508363183486566428) (lf 270351) (lf 270351)) (node (lf 1062962225558880396) (lf 1117012562409111636) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1974385) (lf 8707854085975643488294) (lf 1974385) (lf 1974385)) (lf 3195235)) (node (node (lf 61026049810471) (lf 864786791604420654) (lf 61026049810471) (lf 61026049810471)) (node (lf 66526426882121) (lf 1826876) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528306077753) (lf 1098999263142838328) (lf 66528306077753) (lf 66528306077753)) (lf 900827138327379996))) (node (node (node (lf 2483134469) (lf 1008913531800387648) (lf 2483134469) (lf 2483134469)) (node (lf 4362575931) (lf 9150449851752004452406) (lf 4362575931) (lf 4362575931)) (node (lf 942183) (lf 111060070252556) (lf 942183) (lf 942183)) (node (lf 3187075) (lf 15570108504) (lf 3187075) (lf 3187075))) (node (node (lf 1187981) (lf 8264925050528321617936) (lf 1187981) (lf 1187981)) (node (lf 57730333745221) (lf 9150566950839874437184) (lf 57730333745221) (lf 57730333745221)) (node (lf 1117024664621465800) (lf 134148203937828) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3162439)) (node (node (lf 6509830161) (lf 837755298235498524) (lf 6509830161) (lf 6509830161)) (node (lf 50033618231379) (lf 122607492284452) (lf 50033618231379) (lf 50033618231379)) (node (lf 7852679251) (lf 11945869362) (lf 7852679251) (lf 7852679251)) (lf 3539313)) (node (node (lf 131954281660560) (lf 1008901980485746734) (lf 131954281660560) (lf 131954281660560)) (node (lf 121510733439179) (lf 13556768842) (lf 121510733439179) (lf 121510733439179)) (node (lf 140754200461544) (lf 1098989367538040892) (lf 140754200461544) (lf 140754200461544)) (lf 864786796906020910))) (node (node (node (lf 5033517067) (lf 963882483530252364) (lf 5033517067) (lf 5033517067)) (node (lf 1581121) (lf 1116992771199762486) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 909818389160312868) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457297) (lf 1099005860212703320) (lf 3457297) (lf 3457297))) (node (node (lf 5838659603) (lf 7527136352371890192400) (lf 5838659603) (lf 5838659603)) (node (lf 129206509478091) (lf 9150548940839411433544) (lf 129206509478091) (lf 129206509478091)) (node (lf 9224444023324234301610) (lf 8117369124431514189862) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3457359)) (node (node (lf 100617059360903) (lf 8265042150715703230492) (lf 100617059360903) (lf 100617059360903)) (node (lf 51133264076883) (lf 12819152934) (lf 51133264076883) (lf 51133264076883)) (node (lf 8121131109) (lf 120952453562424) (lf 8121131109) (lf 8121131109)) (lf 3416479)) (node (node (lf 8929061901273753084066) (lf 8855274923874838855732) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 6241869909) (lf 15839518828) (lf 6241869909) (lf 6241869909)) (node (lf 7315628093) (lf 1099008059235991612) (lf 7315628093) (lf 7315628093)) (lf 864790095440904244))) (node (node (node (lf 9887797112474035109892) (lf 131948912214083) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1613893) (lf 1116994970223018042) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 5906038820) (lf 16443547845) (lf 16443547845)) (lf 3457321)) (node (node (lf 8043618171440365453450) (lf 9150503874056812068880) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 59929625468997) (lf 8855401037858544992332) (lf 59929625468997) (lf 59929625468997)) (node (lf 1957999) (lf 107763280150566) (lf 1957999) (lf 1957999)) (lf 3359067)) (node (node (lf 10994736881380117200906) (lf 1080949679992766492) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 65426780905495) (lf 108864469516344) (lf 65426780905495) (lf 65426780905495)) (node (lf 8121147507) (lf 1062960569982206008) (lf 8121147507) (lf 8121147507)) (lf 864780748316999696)) (node (node (lf 16376045746) (lf 7600977391653600460852) (lf 16376045746) (lf 16376045746)) (node (lf 123709890977997) (lf 9395535884) (lf 123709890977997) (lf 123709890977997)) (node (lf 2105595) (lf 945863679793578052) (lf 2105595) (lf 2105595)) (lf 963877534855512118)))) (node (node (node (node (lf 286739) (lf 918841539252813888) (lf 286739) (lf 286739)) (node (lf 94905178124558541550665754) (lf 8855419039062914973748) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12987084341976450695256) (lf 1098955282677465100) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 8658034785) (lf 120959835799626) (lf 8658034785) (lf 8658034785))) (node (node (lf 13892706443) (lf 7084252365015470014480) (lf 13892706443) (lf 13892706443)) (node (lf 113812943986823) (lf 9150512907644345892928) (lf 113812943986823) (lf 113812943986823)) (node (lf 8121032777) (lf 13556596772) (lf 8121032777) (lf 8121032777)) (lf 3408193)) (node (node (lf 188431) (lf 7896017197248293535772) (lf 188431) (lf 188431)) (node (lf 1695823) (lf 9150593984532266614870) (lf 1695823) (lf 1695823)) (node (lf 1657395039200723052) (lf 909820588183748650) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3178857)) (node (node (lf 11745452175) (lf 8855301942174068244526) (lf 11745452175) (lf 11745452175)) (node (lf 66526963769417) (lf 1004413780731969604) (lf 66526963769417) (lf 66526963769417)) (node (lf 113643749955258445950943288) (lf 891820483057057852) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 89620667334684))) (node (node (node (lf 1368199) (lf 1116999922857476160) (lf 1368199) (lf 1368199)) (node (lf 35738221977629) (lf 8265042165009354391606) (lf 35738221977629) (lf 35738221977629)) (node (lf 1990885) (lf 115458116829196) (lf 1990885) (lf 1990885)) (node (lf 3293443) (lf 129757136912476) (lf 3293443) (lf 3293443))) (node (node (lf 5570453523) (lf 7084360451406527102992) (lf 5570453523) (lf 5570453523)) (node (lf 13490512069) (lf 7600977402648716738632) (lf 13490512069) (lf 13490512069)) (node (lf 7315742795) (lf 6567806593440074252326) (lf 7315742795) (lf 7315742795)) (lf 3293511)) (node (node (lf 319523) (lf 7379562406379015110684) (lf 319523) (lf 319523)) (node (lf 102158438020456222141603906) (lf 122608700391460) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846332147) (lf 882803389405626418) (lf 16846332147) (lf 16846332147)) (lf 3342709)) (node (node (lf 63225610018867) (lf 8855446057362144362542) (lf 63225610018867) (lf 63225610018867)) (node (lf 121510733373595) (lf 1098989372571549770) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007707) (lf 15570108476) (lf 1007707) (lf 1007707)) (lf 927837191689322542))) (node (node (node (lf 11476787339) (lf 1117004870861127756) (lf 11476787339) (lf 11476787339)) (node (lf 11806492703664705601568) (lf 7527136375461634375738) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047258149) (lf 1062940778772611108) (lf 7047258149) (lf 7047258149)) (lf 3391773)) (node (node (lf 3959660571) (lf 8043645186436697161744) (lf 3959660571) (lf 3959660571)) (node (lf 8634058124478226456770) (lf 9150593976835685220424) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7584194661) (lf 11140530214) (lf 7584194661) (lf 7584194661)) (lf 3195219)) (node (node (lf 1035927981531652258) (lf 918820091528314908) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 64327672045651) (lf 11409285162) (lf 64327672045651) (lf 64327672045651)) (node (lf 7852564565) (lf 909834881834975288) (lf 7852564565) (lf 7852564565)) (lf 3383707)) (node (node (lf 1482805) (lf 7600923348458071916596) (lf 1482805) (lf 1482805)) (node (lf 6241869853) (lf 122609640079442) (lf 6241869853) (lf 6241869853)) (node (lf 14020102023849020457020) (lf 9002902928456405270596) (lf 14020102023849020457020) (lf 14020102023849020457020)) (lf 918841538447507508))) (node (node (node (lf 10537279629) (lf 1008923977362178134) (lf 10537279629) (lf 10537279629)) (node (lf 97926681115941660810297348) (lf 7896107289032050409536) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986798663) (lf 134148203675684) (lf 7986798663) (lf 7986798663)) (lf 3309867)) (node (node (lf 10478020867438799962124) (lf 1080943082922999824) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 121509793849541) (lf 9150593979034708475980) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584210991) (lf 108862791794726) (lf 7584210991) (lf 7584210991)) (lf 3490139)) (node (node (lf 12550758539) (lf 9150666010240467468316) (lf 12550758539) (lf 12550758539)) (node (lf 103367511432038939215052822) (lf 1826872) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986667575) (lf 15570108472) (lf 7986667575) (lf 7986667575)) (lf 918841536031588368)) (node (node (lf 135801968418983) (lf 8855355988668131672116) (lf 135801968418983) (lf 135801968418983)) (node (lf 123160135155916) (lf 747674507715854348) (lf 123160135155916) (lf 123160135155916)) (node (lf 2105535) (lf 990899676335767620) (lf 2105535) (lf 2105535)) (lf 1080963977066709046)))) (node (node (node (node (lf 1335431) (lf 105564055699520) (lf 1335431) (lf 1335431)) (node (lf 138001260109979) (lf 9150666023434607001652) (lf 138001260109979) (lf 138001260109979)) (node (lf 12987084341976450662432) (lf 7748515293456293724172) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8657838145) (lf 945866978328461386) (lf 8657838145) (lf 8657838145))) (node (node (lf 7600842263877932630150) (lf 8043483056850111528976) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7896134315035445444742) (lf 1080969471202066496) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136905372803301) (lf 14764703780) (lf 136905372803301) (lf 136905372803301)) (lf 3522881)) (node (node (lf 1564827) (lf 9150395794262824747036) (lf 1564827) (lf 1564827)) (node (lf 12322920488879339913230) (lf 122604942196748) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194349) (lf 127554758180906) (lf 16175194349) (lf 16175194349)) (lf 3342701)) (node (node (lf 8781505959233624260750) (lf 918829987132964910) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12691900407449987498056) (lf 1004418178778546244) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 113643749955257345633878072) (lf 107758045659196) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 1008895937198424092))) (node (node (node (lf 13356032135) (lf 981894683016511560) (lf 13356032135) (lf 13356032135)) (node (lf 532543) (lf 918834385179476022) (lf 532543) (lf 532543)) (node (lf 1990887) (lf 129751768203276) (lf 1990887) (lf 1990887)) (node (lf 3383707) (lf 134156257230956) (lf 3383707) (lf 3383707))) (node (node (lf 12013756563) (lf 8855247882485865283600) (lf 12013756563) (lf 12013756563)) (node (lf 1663051) (lf 8855355999663247949896) (lf 1663051) (lf 1663051)) (node (lf 16846266603) (lf 7748398214159633039398) (lf 16846266603) (lf 16846266603)) (lf 3539273)) (node (node (lf 1400995) (lf 7896071240443822080028) (lf 1400995) (lf 1400995)) (node (lf 102158438020456222074355730) (lf 1564708) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880243) (lf 11946098738) (lf 16577880243) (lf 16577880243)) (lf 3424633)) (node (node (lf 102816619602099) (lf 819754093865517108) (lf 102816619602099) (lf 102816619602099)) (node (lf 9224371956933029609626) (lf 1564760) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846315707) (lf 1098993765584617532) (lf 16846315707) (lf 16846315707)) (lf 107214061338670))) (node (node (node (lf 13624500363) (lf 1080977171206242382) (lf 13624500363) (lf 13624500363)) (node (lf 565315) (lf 8043645209526441345082) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 97860561813540) (lf 7852564549) (lf 7852564549)) (lf 3490079)) (node (node (lf 10537361547) (lf 7527172381168909221904) (lf 10537361547) (lf 10537361547)) (node (lf 8634058124478159274122) (lf 8265069198701746569292) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507057873101) (lf 1098969576328593446) (lf 132507057873101) (lf 132507057873101)) (lf 3342675)) (node (node (lf 7046750245) (lf 8855355975473992138780) (lf 7046750245) (lf 7046750245)) (node (lf 64327403610181) (lf 122607492366386) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905641205941) (lf 990899676335603768) (lf 136905641205941) (lf 136905641205941)) (lf 3506559)) (node (node (lf 33538661834789) (lf 8265006135112823734324) (lf 33538661834789) (lf 33538661834789)) (node (lf 6510321741) (lf 127556167467096) (lf 6510321741) (lf 6510321741)) (node (lf 1056887) (lf 8117477227315245695044) (lf 1056887) (lf 1056887)) (lf 1008913530995081268))) (node (node (node (lf 918820095555379338) (lf 1008926174237950042) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 112163609419970) (lf 9150485886046581620800) (lf 112163609419970) (lf 112163609419970)) (node (lf 15638257831) (lf 120952453562404) (lf 15638257831) (lf 15638257831)) (lf 3506479)) (node (node (lf 10478164998020038606860) (lf 6641611578635998052380) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 121509793849485) (lf 1080977167783460942) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175194343) (lf 8707773021182350671910) (lf 16175194343) (lf 16175194343)) (lf 3375457)) (node (node (lf 8633913991695749628042) (lf 8264952088618760306734) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 122060220809414) (lf 120959097602104) (lf 122060220809414) (lf 122060220809414)) (node (lf 16712130743) (lf 990907372917112888) (lf 16712130743) (lf 16712130743)) (lf 1008895936393117712)) (node (node (lf 1107989974220161190) (lf 8265069185507607035956) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 121510666272924) (lf 8117315066942334484492) (lf 121510666272924) (lf 121510666272924)) (node (lf 2056383) (lf 8560280149878373056580) (lf 2056383) (lf 2056383)) (lf 918836589504331834)))) (node (node (node (node (lf 1597579) (lf 981890282822516800) (lf 1597579) (lf 1597579)) (node (lf 1126004372998013082) (lf 864791189650931766) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 843877) (lf 9002893890470824935436) (lf 843877) (lf 843877)) (node (lf 17248952545) (lf 14093582418) (lf 17248952545) (lf 17248952545))) (node (node (lf 1224996691971784716) (lf 6641611572038928285712) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1646665) (lf 8855401031261475225664) (lf 1646665) (lf 1646665)) (node (lf 9150666052579048063176) (lf 115454627168292) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3227973)) (node (node (lf 2214830097) (lf 9150404801462079504412) (lf 2214830097) (lf 2214830097)) (node (lf 1071978770998050958) (lf 1044957718492545036) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 17248952553) (lf 945853783786061874) (lf 17248952553) (lf 17248952553)) (lf 3441009)) (node (node (lf 16174817455) (lf 927837186387722286) (lf 16174817455) (lf 16174817455)) (node (lf 104575551798932480008470554) (lf 1099000917779185732) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1153058410315284712) (lf 13288128572) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 1116999920441557020))) (node (node (node (lf 13422952582) (lf 927853686511222860) (lf 13422952582) (lf 13422952582)) (node (lf 1581247) (lf 9150503894947532996662) (lf 1581247) (lf 1581247)) (node (lf 1925315) (lf 8707854071681992327180) (lf 1925315) (lf 1925315)) (node (lf 3326221) (lf 9003002015344788996178) (lf 3326221) (lf 3326221))) (node (node (lf 1482899) (lf 7527091316375616405520) (lf 1482899) (lf 1482899)) (node (lf 99739700883462732043010058) (lf 1008916274136907848) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943787) (lf 801731996895559718) (lf 16040943787) (lf 16040943787)) (lf 3293515)) (node (node (lf 1368103) (lf 9150449837458353291292) (lf 1368103) (lf 1368103)) (node (lf 981902380672499858) (lf 127556167467044) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007157) (lf 111055640952888) (lf 2007157) (lf 2007157)) (lf 3539321)) (node (node (lf 133603213615283) (lf 7527109350565335220276) (lf 133603213615283) (lf 133603213615283)) (node (lf 53332555817037) (lf 14967079004) (lf 53332555817037) (lf 53332555817037)) (node (lf 1130536563082215610) (lf 1044956066809086012) (lf 1130536563082215610) (lf 1130536563082215610)) (lf 1080959579020197934))) (node (node (node (lf 15944059559941) (lf 123156241842260) (lf 15944059559941) (lf 15944059559941)) (node (lf 1614019) (lf 8855337977568157040698) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 4026990628) (lf 16443580645) (lf 16443580645)) (lf 3309861)) (node (node (lf 14698111123) (lf 918813494458548240) (lf 14698111123) (lf 14698111123)) (node (lf 42336231399437) (lf 1008918473160163404) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177957) (lf 990883183661121574) (lf 16175177957) (lf 16175177957)) (lf 3490135)) (node (node (lf 162734700691494) (lf 9150512887853136592924) (lf 162734700691494) (lf 162734700691494)) (node (lf 1761367) (lf 12818284600) (lf 1761367) (lf 1761367)) (node (lf 1117027414004498612) (lf 13288128568) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 783715955024183312)) (node (node (lf 64325524332597) (lf 900818887158333492) (lf 64325524332597) (lf 64325524332597)) (node (lf 51132995575837) (lf 1062977068226936936) (lf 51132995575837) (lf 51132995575837)) (node (lf 1007727) (lf 120959433146436) (lf 1007727) (lf 1007727)) (lf 837769597188259894))) (node (node (node (lf 3154255887) (lf 1080987066810892384) (lf 3154255887) (lf 3154255887)) (node (lf 47834058006599) (lf 8265060184905422045248) (lf 47834058006599) (lf 47834058006599)) (node (lf 15503777959) (lf 891820483057057828) (lf 15503777959) (lf 15503777959)) (lf 3359031)) (node (node (lf 14832345229) (lf 8855220867485170778140) (lf 14832345229) (lf 14832345229)) (node (lf 130305886822541) (lf 1080981565829988436) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911055) (lf 129753513033766) (lf 16040911055) (lf 16040911055)) (lf 3490145)) (node (node (lf 1941645) (lf 9150404811357684154414) (lf 1941645) (lf 1941645)) (node (lf 48934106603593) (lf 134153237332024) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577781943) (lf 127550328864824) (lf 16577781943) (lf 16577781943)) (lf 837759151358033948)) (node (node (lf 66524816023607) (lf 981883680853753908) (lf 66524816023607) (lf 66524816023607)) (node (lf 778327) (lf 9395699724) (lf 778327) (lf 778327)) (node (lf 1958079) (lf 9003056050843736145988) (lf 1958079) (lf 1958079)) (lf 963877535123947578))))) (node (node (node (node (node (lf 286725) (lf 900825489529700416) (lf 286725) (lf 286725)) (node (lf 8120705081) (lf 8265105214304626065460) (lf 8120705081) (lf 8120705081)) (node (lf 1827023) (lf 1098955282677432332) (lf 1827023) (lf 1827023)) (node (lf 1056865) (lf 127556637229126) (lf 1056865) (lf 1056865))) (node (node (lf 9731956871) (lf 6641530507245635469328) (lf 9731956871) (lf 9731956871)) (node (lf 98531217821735768159698950) (lf 8043708263219759530048) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642313) (lf 1098986069003108388) (lf 66528037642313) (lf 66528037642313)) (lf 3522875)) (node (node (lf 778273) (lf 7527082315773431414812) (lf 778273) (lf 778273)) (node (lf 1062970472097464460) (lf 1080987063388209236) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13577380161132323242088) (lf 8707908129171172032550) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3228003)) (node (node (lf 11142328850567594852366) (lf 7896071250339426730030) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 53332287332425) (lf 12818513980) (lf 53332287332425) (lf 53332287332425)) (node (lf 66528305946681) (lf 1062977062656868408) (lf 66528305946681) (lf 66528305946681)) (lf 918823944650850332))) (node (node (node (lf 4630618117) (lf 1080969474624847936) (lf 4630618117) (lf 4630618117)) (node (lf 33539064504349) (lf 7527172402059630149686) (lf 33539064504349) (lf 33539064504349)) (node (lf 106994141370981130044981282) (lf 7748542315054057996300) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3219847) (lf 15838576728) (lf 3219847) (lf 3219847))) (node (node (lf 1204243) (lf 8855220860888101011472) (lf 1204243) (lf 1204243)) (node (lf 1477237857281687620) (lf 8855446067257749012544) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 1117024664621449416) (lf 1044956066809085988) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3211591)) (node (node (lf 6510092321) (lf 8264979100320919928860) (lf 6510092321) (lf 6510092321)) (node (lf 63227757764691) (lf 12818251812) (lf 63227757764691) (lf 63227757764691)) (node (lf 7852679219) (lf 945853783786094642) (lf 7852679219) (lf 7852679219)) (lf 3178869)) (node (node (lf 1466419) (lf 1080959575597416494) (lf 1466419) (lf 1466419)) (node (lf 138003542139091) (lf 14966931530) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056315) (lf 14093533244) (lf 2056315) (lf 2056315)) (lf 878307492130979886))) (node (node (node (lf 9597722763) (lf 981896882039767116) (lf 9597722763) (lf 9597722763)) (node (lf 11806208975238779568160) (lf 9150548930943806783542) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1876069) (lf 11140382756) (lf 1876069) (lf 1876069)) (node (lf 3490065) (lf 1099008059235991640) (lf 3490065) (lf 3490065))) (node (node (lf 5838921751) (lf 7600923328666862616592) (lf 5838921751) (lf 5838921751)) (node (lf 113813212455051) (lf 8265123239698251857992) (lf 113813212455051) (lf 113813212455051)) (node (lf 1941613) (lf 9002812839971183280166) (lf 1941613) (lf 1941613)) (lf 3490127)) (node (node (lf 127005875364007) (lf 8855337961075482624028) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933972369477) (lf 14966636582) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121131093) (lf 127550328635448) (lf 8121131093) (lf 8121131093)) (lf 3506557)) (node (node (lf 8929043885775664726162) (lf 9150422829054728552500) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 51133398294557) (lf 16375513183) (lf 51133398294557) (lf 51133398294557)) (node (lf 14020102023849557459036) (lf 7453376426261984362564) (lf 14020102023849557459036) (lf 14020102023849557459036)) (lf 878307492533633076))) (node (node (node (lf 9731940491) (lf 131954482479188) (lf 9731940491) (lf 9731940491)) (node (lf 46734412161093) (lf 9150593969139103825978) (lf 46734412161093) (lf 46734412161093)) (node (lf 1099008067021611204) (lf 120952453529636) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3522857)) (node (node (lf 1286173) (lf 8043708236831480463376) (lf 1286173) (lf 1286173)) (node (lf 51132458639373) (lf 9150548943038434689100) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584211051) (lf 8117450189224807006246) (lf 7584211051) (lf 7584211051)) (lf 3391835)) (node (node (lf 12550791339) (lf 1116978477548601372) (lf 12550791339) (lf 12550791339)) (node (lf 103367511432038939215151174) (lf 122609103093816) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147495) (lf 14093533240) (lf 8121147495) (lf 8121147495)) (lf 864770297789153296)) (node (node (lf 31339772796967) (lf 918833285667848244) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709890977949) (lf 76971719819276) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105591) (lf 8117513256112264724548) (lf 2105591) (lf 2105591)) (lf 981884785264377910)))) (node (node (node (node (lf 77978150488493595035746308) (lf 927847087293972544) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 94905178124558541550600218) (lf 9150566944242804670516) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12986944728738600517664) (lf 7305793435686459179020) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 8658034753) (lf 127556905664586) (lf 8658034753) (lf 8658034753))) (node (node (lf 11745222791) (lf 7526974222785304559632) (lf 11745222791) (lf 11745222791)) (node (lf 127008023060679) (lf 963875879145603136) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807751488355205487820872) (lf 111056580591652) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3440961)) (node (node (lf 778255) (lf 8043591149838238384156) (lf 778255) (lf 778255)) (node (lf 12322920488879339946054) (lf 9150666047623862812768) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1657395039200723048) (lf 882798991359115306) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3211625)) (node (node (lf 11745419407) (lf 9150449847353957941294) (lf 11745419407) (lf 11745419407)) (node (lf 12691792317210438565960) (lf 13154902084) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 113643749955258445950812216) (lf 909834881834975292) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 107212853379100))) (node (node (node (lf 1630343) (lf 927851487487967304) (lf 1630343) (lf 1630343)) (node (lf 4362575925) (lf 8855337975369133785142) (lf 4362575925) (lf 4362575925)) (node (lf 1876163) (lf 9395961868) (lf 1876163) (lf 1876163)) (node (lf 3318163) (lf 134155183489116) (lf 3318163) (lf 3318163))) (node (node (lf 1269907) (lf 7527082309176361648144) (lf 1269907) (lf 1269907)) (node (lf 15638012103) (lf 918844280784126024) (lf 15638012103) (lf 15638012103)) (node (lf 7315742763) (lf 765703200144965670) (lf 7315742763) (lf 7315742763)) (lf 3375433)) (node (node (lf 352291) (lf 7527136358968959959068) (lf 352291) (lf 352291)) (node (lf 102157552558725185994768402) (lf 108858027065380) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16443662547) (lf 108863597101106) (lf 16443662547) (lf 16443662547)) (lf 3252619)) (node (node (lf 63225878470707) (lf 9150593962542034059310) (lf 63225878470707) (lf 63225878470707)) (node (lf 9224371956933029675210) (lf 1099000918181838922) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007675) (lf 15838576700) (lf 1007675) (lf 1007675)) (lf 95663149137955))) (node (node (node (lf 13624270987) (lf 113262784577614) (lf 13624270987) (lf 13624270987)) (node (lf 11806492703664705568800) (lf 7600923351756606799930) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852630117) (lf 11408850980) (lf 7852630117) (lf 7852630117)) (lf 3490077)) (node (node (lf 6107144219) (lf 8265006115321614434320) (lf 6107144219) (lf 6107144219)) (node (lf 8043708269824413548682) (lf 9150666034429723279432) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129722662989) (lf 91265371144230) (lf 62129722662989) (lf 62129722662989)) (lf 3227987)) (node (node (lf 1035923583015338118) (lf 7896125283639350624284) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 64327135158341) (lf 1098983323848310826) (lf 64327135158341) (lf 64327135158341)) (node (lf 7852433461) (lf 13153894456) (lf 7852433461) (lf 7852433461)) (lf 3408255)) (node (node (lf 33538930286643) (lf 864790090139303988) (lf 33538930286643) (lf 33538930286643)) (node (lf 53332555767885) (lf 1098993770618060882) (lf 53332555767885) (lf 53332555767885)) (node (lf 14020074998952721350716) (lf 111063828348996) (lf 14020074998952721350716) (lf 14020074998952721350716)) (lf 107214463991860))) (node (node (node (lf 112710479126669) (lf 1080981569252753494) (lf 112710479126669) (lf 112710479126669)) (node (lf 97926681115943859833552900) (lf 8043681241621995257920) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040927463) (lf 111055640952868) (lf 16040927463) (lf 16040927463)) (lf 3326251)) (node (node (lf 10478164982626875817996) (lf 8855446040869469945872) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 130305886871749) (lf 9150666036628746534988) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449960495) (lf 8560181054193896308774) (lf 7449960495) (lf 7449960495)) (lf 3539291)) (node (node (lf 15772115115) (lf 7084360467899201519662) (lf 15772115115) (lf 15772115115)) (node (lf 103367511432038389123694614) (lf 115461539381304) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16712130803) (lf 15838576696) (lf 16712130803) (lf 16712130803)) (lf 107212048072720)) (node (node (lf 104465887019174) (lf 9150503893848021368884) (lf 104465887019174) (lf 104465887019174)) (node (lf 1008927827197264028) (lf 7231871351402665394188) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 2056439) (lf 1044942872669519940) (lf 2056439) (lf 2056439)) (lf 864793393975787578)))) (node (node (node (node (lf 1597575) (lf 105558753960000) (lf 1597575) (lf 1597575)) (node (lf 855786745484361882) (lf 7379562420672666271798) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101313244) (lf 8117450174931155845132) (lf 15101313244) (lf 15101313244)) (node (lf 17249018097) (lf 8707809069770579001418) (lf 17249018097) (lf 17249018097))) (node (node (lf 1187857) (lf 8264843985735028801552) (lf 1187857) (lf 1187857)) (node (lf 8486430125394151096454) (lf 1116998268757901376) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789388489) (lf 15570108452) (lf 132506789388489) (lf 132506789388489)) (lf 3547567)) (node (node (lf 1826971) (lf 7084369465202851627036) (lf 1826971) (lf 1826971)) (node (lf 100949364644899552838074382) (lf 1004410478438940684) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175194345) (lf 97860561862706) (lf 16175194345) (lf 16175194345)) (lf 3285391)) (node (node (lf 1581231) (lf 8265060175009817395246) (lf 1581231) (lf 1581231)) (node (lf 1794139) (lf 122608700555332) (lf 1794139) (lf 1794139)) (node (lf 136905775554793) (lf 990899676335603772) (lf 136905775554793) (lf 136905775554793)) (lf 1008913529384468508))) (node (node (node (lf 1187975) (lf 1008916278633300040) (lf 1187975) (lf 1187975)) (node (lf 516155) (lf 7896125297933001785398) (lf 516155) (lf 516155)) (node (lf 1892547) (lf 134149814779916) (lf 1892547) (lf 1892547)) (node (lf 3178765) (lf 990907372917162066) (lf 3178765) (lf 3178765))) (node (node (lf 14161240211) (lf 9150395787665754980368) (lf 14161240211) (lf 14161240211)) (node (lf 50033081294923) (lf 9150503904843137646664) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906726091) (lf 8117333095634495160358) (lf 15906726091) (lf 15906726091)) (lf 3162443)) (node (node (lf 1466531) (lf 8043645193033766928412) (lf 1466531) (lf 1466531)) (node (lf 120410953375891) (lf 778276) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846315731) (lf 120958225186866) (lf 16846315731) (lf 16846315731)) (lf 3449251)) (node (node (lf 100617462112403) (lf 8264961099116549947444) (lf 100617462112403) (lf 100617462112403)) (node (lf 9224371956382669815962) (lf 778328) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250203) (lf 120952453791804) (lf 16846250203) (lf 16846250203)) (lf 981880387217866798))) (node (node (node (lf 7453250302387237781643) (lf 117660831105108) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 581699) (lf 8265006138411358617658) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 11945787428) (lf 7852564517) (lf 7852564517)) (lf 3522847)) (node (node (lf 12550643867) (lf 8855337954478412857360) (lf 12550643867) (lf 12550643867)) (node (lf 1679437) (lf 9150512914241415659596) (lf 1679437) (lf 1679437)) (node (lf 16175177963) (lf 882796790993616934) (lf 16175177963) (lf 16175177963)) (lf 3424597)) (node (node (lf 7046897703) (lf 9150503880653881835548) (lf 7046897703) (lf 7046897703)) (node (lf 64327672045637) (lf 882810542271004722) (lf 64327672045637) (lf 64327672045637)) (node (lf 136355885498596) (lf 1044942872669356088) (lf 136355885498596) (lf 136355885498596)) (lf 3539327)) (node (node (lf 64325524299827) (lf 8855301945472603127860) (lf 64325524299827) (lf 64325524299827)) (node (lf 53332555702301) (lf 134153237332056) (lf 53332555702301) (lf 53332555702301)) (node (lf 1056879) (lf 8707773037675025088580) (lf 1056879) (lf 1056879)) (lf 1080962877555081268))) (node (node (node (lf 1171471) (lf 1008926176385433690) (lf 1171471) (lf 1171471)) (node (lf 125357748953282) (lf 7600977398250670227520) (lf 125357748953282) (lf 125357748953282)) (node (lf 16040911015) (lf 127550328635428) (lf 16040911015) (lf 16040911015)) (lf 3522863)) (node (node (lf 10478164998020239958028) (lf 7527055294175667142684) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 130305886871693) (lf 9150666037728258162766) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175194319) (lf 115459861659686) (lf 16175194319) (lf 16175194319)) (lf 3408225)) (node (node (lf 1400973) (lf 8855247898978539700270) (lf 1400973) (lf 1400973)) (node (lf 135254830145746) (lf 127556167467064) (lf 135254830145746) (lf 135254830145746)) (node (lf 16577880279) (lf 1062964968028782648) (lf 16577880279) (lf 16577880279)) (lf 1008913528579162128)) (node (node (lf 35737953558581) (lf 8855364995867386429492) (lf 35737953558581) (lf 35737953558581)) (node (lf 123160135041180) (lf 8560036924712169029644) (lf 123160135041180) (lf 123160135041180)) (node (lf 2023663) (lf 8707854102468317904964) (lf 2023663) (lf 2023663)) (lf 918841538850160698)))) (node (node (node (node (lf 1335443) (lf 981891934036115520) (lf 1335443) (lf 1335443)) (node (lf 9224227823600260169882) (lf 8043645207327418089526) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876645) (lf 7453376395475658784780) (lf 876645) (lf 876645)) (node (lf 17248952513) (lf 120960372670546) (lf 17248952513) (lf 17248952513))) (node (node (lf 149535729000462) (lf 7084333429808762830864) (lf 149535729000462) (lf 149535729000462)) (node (lf 48933166964805) (lf 9150548936441364922432) (lf 48933166964805) (lf 48933166964805)) (node (lf 1117024664621465828) (lf 1098993765584617508) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3260741)) (node (node (lf 4362346525) (lf 7084387479601361141788) (lf 4362346525) (lf 4362346525)) (node (lf 1071978770998018190) (lf 1062972117002059788) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1153054011731837160) (lf 1044932977064607794) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3457393)) (node (node (lf 1581201) (lf 9150512897748741242926) (lf 1581201) (lf 1581201)) (node (lf 104576584825608357357961242) (lf 13288333382) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140754200477940) (lf 108857557303356) (lf 140754200477940) (lf 140754200477940)) (lf 810743601377476654))) (node (node (node (lf 1138699) (lf 112161125466188) (lf 1138699) (lf 1138699)) (node (lf 1564859) (lf 9150512902146787754038) (lf 1564859) (lf 1564859)) (node (lf 1925283) (lf 765703198936973348) (lf 1925283) (lf 1925283)) (node (lf 3375377) (lf 9003074072938827055186) (lf 3375377) (lf 3375377))) (node (node (lf 1482909) (lf 9150404794865009737744) (lf 1482909) (lf 1482909)) (node (lf 99740291179273090748661770) (lf 1080973869248577608) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846250187) (lf 7231925408891845099558) (lf 16846250187) (lf 16846250187)) (lf 3342667)) (node (node (lf 3691372583) (lf 7527172387765978988572) (lf 3691372583) (lf 3691372583)) (node (lf 1089988771729391762) (lf 134155384815652) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121131123) (lf 491576) (lf 8121131123) (lf 8121131123)) (lf 3187075)) (node (node (lf 102816619585683) (lf 837768492375031860) (lf 102816619585683) (lf 102816619585683)) (node (lf 6510321755) (lf 15570108511) (lf 6510321755) (lf 6510321755)) (node (lf 7852630109) (lf 1062970465587003452) (lf 7852630109) (lf 7852630109)) (lf 1116988376039227438))) (node (node (node (lf 42333143965709) (lf 123158389325908) (lf 42333143965709) (lf 42333143965709)) (node (lf 1630403) (lf 918836584202731578) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 107756703383588) (lf 15638241477) (lf 15638241477)) (lf 3326245)) (node (node (lf 12550627467) (lf 7896125277042280857616) (lf 12550627467) (lf 12550627467)) (node (lf 59929625469003) (lf 1080976068271833164) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175177933) (lf 1044926379994873894) (lf 16175177933) (lf 16175177933)) (lf 3178841)) (node (node (lf 162734700691492) (lf 963856087936303132) (lf 162734700691492) (lf 162734700691492)) (node (lf 48934106587207) (lf 14965768248) (lf 48934106587207) (lf 48934106587207)) (node (lf 134706416615604) (lf 1098987168514752568) (lf 134706416615604) (lf 134706416615604)) (lf 810737552788455440)) (node (node (lf 64325255864357) (lf 8265042163909842763828) (lf 64325255864357) (lf 64325255864357)) (node (lf 6241820701) (lf 1099005865245966440) (lf 6241820701) (lf 6241820701)) (node (lf 974959) (lf 127556503011396) (lf 974959) (lf 974959)) (lf 864791194952532022))) (node (node (node (lf 5301739535) (lf 1080987068958376032) (lf 5301739535) (lf 5301739535)) (node (lf 98531217821735768226848834) (lf 8855355995265201438784) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9076870068535266164902) (lf 13153894436) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424567)) (node (node (lf 120956816408716) (lf 9150368772665060474908) (lf 120956816408716) (lf 120956816408716)) (node (lf 130306960629901) (lf 1117010363385823316) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040911023) (lf 134151559610406) (lf 16040911023) (lf 16040911023)) (lf 3514795)) (node (node (lf 15839084684) (lf 7379562416274619760686) (lf 15839084684) (lf 15839084684)) (node (lf 66526426882133) (lf 134155384815672) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577650871) (lf 134148203937848) (lf 16577650871) (lf 16577650871)) (lf 864776894657355804)) (node (node (lf 8120639543) (lf 1008905279020630068) (lf 8120639543) (lf 8120639543)) (node (lf 778319) (lf 945832893065134092) (lf 778319) (lf 778319)) (node (lf 9445859000902036996286) (lf 9003074065242245660740) (lf 9445859000902036996286) (lf 9445859000902036996286)) (lf 981886984287633466))))))
set_option maxRecDepth 524288 in
private def p24115 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1042206c3f90819103e1fc840e8e1f09743874efd824e3bf220dc40108353b8e0998ee284f3097413c4ee784c63b9a78ac1251d793a1630a8e849da312c47684ead84c23ab21a1c53b06853c4e229813a832b090c0ca4321880e0c82726c2611c990ebe20183ae84e7097413942d584c20b52167c261059d0b3613082cc8637101c18d4319880e0c6218fc407063d07ce12081f283eb09040fa433b84c60cea10fc23f043d086611f8218842f08fc10b4151826605420a6c1330299063609a818c838704dc0e141c7826e071a19ec2630679052e099814a8533097c14c4379880a0de21bbc40506ed07c612081f0839704dc0e541c5826e07120e4c137039105d609a81748537097c14d429784be0a5a14ac25f05290b4613082d085a70984169434184c60d021b9c40506e50dd62028374876f100c1db43b388060eca1d8c40307610ed620183b49ab309846ac44178802105a20cc40108313c0e12f8f029dc3098c7704e6d880a39b2738c2411ce13c4622e85589e1f117424f8f0d886a1562331c7370cc53c2e1e28a028dbb1bfc36e467f8e6e19fa784c0230062046a782cf050aa13c1e0b382169e0b1a84395470f88c61c3a781c03508fa0a6a047c08f0116008a136c25504d93c0621b8017029d3bfe120857503e13bf61fc86150821348606f8d20867f098c19f4ee987a63ba277dc11f04463be606680f09def0384042811a9deb116c2514ecb82423b2a328c6970ca13ba60938ee89de703442d88325073d3bc61c4837f153510561fc841489eb11d425144f389ea13cc22241ef848207ba777c6f90e6b1cdc39a4eed88ea127a19fc53b067d0a3e202857b051e0de2775c4050c663b8c2bd8378867f02e419f4ee987f218542088e8904990e76067832507391c2e0bf818b029a052c219801102e9086e11f821a8cdf12bc020842702c61c2c344866e9dcf02cc1a04ee581be0872771c02d02a13b862018405067511ee23d84770bfd3b7e0b3821894cb259c5328223152d3b7613180b3067d3b6e131833e9cbf01f411c84ed0c223a4428786719cbe19c2761c07d0311087611f821c987b035c07f4c2b8c0615242e54c2989fe13ec222439386be0e4a60dc12f0082059220dc61d0835305e50a8ec3141d30466088c1b182e0b6c61e4c1b982230a416c8c1a98530b7c608cc2b18520b946084ed98bde17942d14ed78c0a172a72cc259096239647684df785c20b746fb4ed5804e3b3a769c23f0a5a14c410c4ed1825e01140b24ecf88a209ba350c6f30d413b3628e85170bfd16f621984350b793b2e37b87450c9a03c2319c47d0c653b261c484109d8f188420c4ec589da08ec03e81869d8718142d684d107921734760c50d1d7f1d0c3a2871a9d7b0fe430884129cc701a4731803100453aee22984af025e010409d81631d7319a432c4eb78c4206c275ac195009e024c1684eb3808a058a33cc73f0cf13ac67588de108aa38d2758c44f08a2378a1a1c0b9068507a611c81e89d0b08d47424eaf84be00cc049829a8383008c0e081f09d5b012c1674eab8e9a19c2754c3f9082603bc753c6f71d4b1d143264ea38ad63a0a750c50f1d3f397c3604e9d8976140a0a7c133029d18ce09986329d2b3a6c6f08e951b9d3a6e74d82dd05b630d274dce1105d23092128c23d04a13a66085809c9d2f033c1d04e9585c60b6c6094e9389da143a748c4ed027e062218ec40701260c72747ce8f1bc20b9c61a4e8f85ca0bac6094e8d986238b41748ddc9d170fe40938e8508263a2634986fd8dfe1bf2743c23903f63a16093824e9d0708e409f84ed031204340f545a58a5611142b8855c8b4316942f385a09d031c4c32d4e7f8c4a1a6273ec4270e221cfc381413b8256009409d4e7b895a134a73cc12b1cef078409d4e75895e134a739c69d0e271cbc3894e718afe07c2737c12b02751ade35b873f0d310bee008803c84f30bec13c4e6d8afe0dda735c5970b3217fa734c5930cfa1d3439841b18802106a003c007000a06c2733c0af02350c76280831c9ccb101c280832084eb097413a4e6381f2046a6b2c13703c635920d8c52703613986203831c8d5b1bcc3564e5f8e9a1c6272ec73f0d6d1a9612e82788c4b18943524e5384ba394a334c73f0cd1396e0e680c08da31a9c35c462b8c561b42387c2f904f1189e313870e8d4f189c353427784ba09da72cc2bf1caf18bc3364e558c0a143a729c46504f11af605880c08c5f18bc35e467b8cf619ae397866a9ca30284727c6fb0c8b1c84322463580fa027a319c03502a1093611a824c8ac313b430883fb00fa049420986f50df618d431986e50c8a1c7c1d0809d05c614320c6c04d031a05d22adc561085a156a6e2c201040a07e45124da59b4a0d141a88d509b4b354c1a58d729acb02c429881c69ab3035406c82d29a9b35646b282e91a99356617182dd1ab1315608980fe98a736140f08c6683af075c62a8c529a53393c69481cf03b6315a694cd2503a231c262acc5518f607446944d218bda17940b6821c83af075c62dc1dd039e076c62d4c0d84c609746da8c0d1b3637141748843108e0c944224c5583a6077c62a4d1784c6098412e8d9b1b4a36d46e082d90732211a629cd1703af34840eb81e118a5348663681d51a41345e62e8d1703b2352a727cd1b18c2075469f4e4d85e209e2125c1270495) (q (ReplayFast.packedGroup 6 0x14147e18a1308023c2c4f78f1709a2271c11f80d7187a0f9c5078fd9023601dc0498fcb13f13c2e1f580ff187a03644e38a0f044a3c2c6d54fc39fae276430488b702463d8c7e18a03048608944e380d702ce08742f785f30b76283c1df875703f626e408d818f03e53f5e7b181a1032e28544bc8fe500b201cc7eb89ee9fcf04947e04fd7916e18147e981251fad3f960d081971ec63f0c7eb4fe3849a03cc7f0c64f0d253f7e03f809c9fbb0adc4fc4fdb82ce05fa7ecc50503493d8e7ec89d9122a3f6c02c8f629fb722dc08e8f6f0d26193c32382311f5e027474c897900fe0f841e689f913de3d745074f63916e04747b786930dfa3eb4509864f0462302402f8f6313dd3f6645b819712f2245408e86351f5a3f5e75b8a129fab3e5c1364fd389a23eca107c0cd041d035606980d50045083e115820e9fa3036407f4fcf873e0d242e34fcd8a5e3b727e5c4eb056e143474f83129f931b9c3614fc789163cb27e2c27b0629158606885b10ac13f0e50a88b712f204947da8fc18c6a3c527dfc609044a3e1a78bc61309a216bc1128fa107720f2478b4fbd8aee17fa7ddc2b71f7313c418945358a6a17fa7dbc6930dfa1052317c62f0ca93ed61dc83bf1e2f3c5c07f4fb380fa13b476f4f6f84623dba7d8c6f90d620aa27c5c22b1f153ebe03e809c9f5b0f647d5c607057d18d637d86450c693ea61188f909f4f0584762420f8b5e083a30ec61d08313e96202811a9f4718247d0c24d0b9a3e7e394868c9f3b1acc37d4f9b824e3c727a4cf490a193c963088f251e293e660858f869f2f197c3514f959c9e10527c9ceab0c7d3e4608f83d91e393e3e2dd83b68197032c0784f8d89ba1112033c06700453e2e06683d91d953d462758f509f1301f47c3c24d1eaa02727c2c4ed1eb61c942864f5f89a218141f080cf0b5a0adc2e68f5f07413e0e2e68f818ca21d227bfc0d107413df605d80229ef711d47bcc02d029d3dde79282be9d333a640794f7588ea053a7b9c46304e53dc632886b49edf18241264f6d89d60c4a7b5c47d05313da648a89d9023e3d6c349864f1ec73d8c20b4f67819e0f347b2c5ad07413d8e1dc83e5141e3d8606780f09ebf1a243a34a0394063c727aec2c30639144607185bb0769142e28885d70a153d6e08f8f598c2609327abc5dd041d3d5632386929ea718541264f1d8c2a3c727a8c07f06253d3e22e84a29e9b1c7c2874f4b81e63a9c15f427d89d609f418a47258d2a1c927a4cf3b08293d1e783803c9e8b033c7a1c5ad1e830c941cf4f3f89d6143a79ec2bf1e771bf43914f3980fa18142458e931e6f3b5404f4f358d8218fa799c48b1d253cc627881889e5f11d47714f2d813e3b542874f2b8c561a7a794c5ad073d3c9e16e8c7e9e4b1734791c7290ded3c8678a8f1f9c9e027a78ec24d1e371a4c37e82be9e330c2c18282c307e13c5e06c8a0e9e0f00ac08d462d8c5a195277bc45b093d3bce7288f149dd704443844edf813a143476ac6490e493b3e27b831e9d93116c7764a0387a2280a763c28906f13b0e2d686ec9d6b01fc04f4eb38c0e0f642084ea98e3e1432751c6870e013a5e05c853b03913a3e00980c09d1b172c22785cc8cdf04bc337470b82661c2a0e0c241038115861de85609d1704847544e8784c23ad273cc1ff1d4539660998eea873b0fec1ce4df78c1a3b223abc2351d151d567478e8c8ea708fc783475188063bda3a6c3fb1de51d161718df68e870ba476a473f808a396239bc23b1d851cbe1218ede8e43100476346ff84aa3b3a379c4b11d651bb61fd8e968d2f115c73c44138c2a3a1a127c235049d061e11d818682cb04bc0b24163825e058a198c1230c690afe1fc841284ff095c13f428584ae0a120f5c23903d5062611d81888367096415f4131826206ca125c2350495092611a8248848f08d4123426b84aa09aa134c25504d109be12a826e84b7096c198428184ae0a02141c25705050a1e12b8286865b096c196433584b60cd2197c25b065d0e861fd83a086270ffc189439b87f60e6a329c6970ca51a5634b86948d0f1a5c34346818d2e1a0233bc6970ced199e34b86668c931a5c32441118dfe0442327c6ff0c9d1b1e37f86c68d131bfc37646478dfe191a007c689001d197e344865e8c7b1a2431e462d8de618b2371c6f30dc518ee379863a8da71bcc369471f8e421c7a362c7210d891ace39086b28ce71c8433946658e42199236bc7370dad1b6e39b86da8d631cdc35847298e8a1d0a373c7450dcd1a163a286848e0b1d3438246318e9a18c2372c74d0dc91b663a686d88d831d3436046838e9a1a0a33ec74d0cf91c5e38b87288de31c5c37846e18e2e1b8235dc72f0d7518e639786388caf1cfc32b46cb8e7e1b2a2f1c7530bc51d3e3ab85e28e971d3c2f147098eaa178a383c7510bc51c163a585e2884f1c1c21347038e0a109a32bc703084d195638484268223195408846538cae0442318c6530221003e318800e8c5b18b400746298c52003a326c3f908261bdc3a2864d1df139de095844f1ced084611b8210841b08dc106420f846e083a1d1c3fb07450e7e1fd839e86cf0ff41b3436b87fa0daa1b7c3fd06dd0da61fe836886db0ff41b6431187fe0c4218bc3ff062d0c3e1ff830e862b0ffc18a42bd84b20af2160c25905810aee12c82ba8667096c199441187f2) (ReplayFast.packedGroup 6 0xbc1568294a103118c352507f85ba09ba83ec403080e41ee02a84c305a90b362018407059a10ac3524343880a100c1a1507982423e7c15f50778c2613ac0918b1d963a093a83ac6111e2a3e7e79d850e9e9b184c1244b1d9e9a1a4258acf9f0b952c4658e8b11162941ce202840306793b862978ee0867b02cc19e434384c60d0a588c159162141c620184071fc712dc1664f99805e0a52395c3e100be047430282311f323f8a393c3bf12c119e62dd80e30439001e22a87270e5619e4350800704d93e8630485ad1f413dae01a8f6a9bef0fe41e885471bee3bbc2c7506f8c2e168a836c473052d41ae2fb851ea0d30e6456d5067896e0b42832c4d1091d418e26182d2a0c30fb41fb905f81b20eda82dc043095a416a0d9c4ad0365416e17181b2a0b30ba413550538afe0dca14dc02f0535050605681d5026205047374fd383c63f4a827cf2b04dd40ee2978fbf874a3b9a5eec615057d18b622c80291cdd050633c8658825b04b40a081430c592f5e08f8fe2866702b42948332979f11842af4bcb8d2a1cf25cdc60f049d2e1e215843b0aad2d8603e81231f7d2d5e1158a508e5b2cd40d3872d08b2115c5ab81e317351cb682c8b450e5a054c5b04b1383461282396c241047e3d8c0e680290e5a2d145c3815316252e1e120904f1aca40ec0d38bcb179e2f5c5ee8b5d0b0e2e1a5eec58100521a5c2e0865d0d4209b414e842d086a05f42518bdc97af2d140a99052979f2d140a9905a97972f2c5e7834717ad2f2e1aa834f1795416e120823f1ec607348278521034e414c82d8550a0bb134476f505ba076069c829834f16dd41660aa8b44a0af090c11e81a49d033a04269505580e2069281ac20b2069414e1208b7d1aca2d42356c6ad0ca9406e21984e2968b406c5a2505188c2155c21d84e2a09f08fc120904d8162072a819d0170ce21cda522c1fb14892d5e11f8241173640cc5ab4bdf8082018a5edc23f04862f56261805502e904461ff808302212dce5b98bdb17ae16145ea4bdb8b12161c5ef4b7396e62ddc2c18b7c97a72f4c5ed858716e9412e1568276a04709bc81186a29fc33f84078504988be1a92823c65d0c760192822c44d00520d1c1528fd51cdd410e234827e858300bc14c4045808a12c4160504188ca09e281fc2fd0d4940f62978556a07708fc1209039817214ec0e55037896e138a81ac003000a059433d8130a06714c40e2503180820192817c4af183540b631c865aa05703f4060490192060894480502988e60a62813c529015a096a80fc2b1203d40962a8872d8e5a408e32f8e6ea04307ec4e7501f88be09da80ec52f1dcd406e1208243203300b40a5501789da143280ac22f048d404e11b85af0e0940463098f8782463e1a29ac5390a69403e2d785cca01b10642f383789f73020c7dc500b809e011c182500980de03fa803c0e30b760eca791c6071e45021e30c859e810b02140438022a00b186420c5003806e008a800cf55049d3ffe06685af04193ff630383bf057d3fee1de82b71c193fe630a8ff7824a10527fac56d018e07aa7f9c3d901e53fc61f089ee9fdf116413649ef845627ba340c6810e013fb62b581ea9e7f122479f4e1b8ad2163a6eacc110e8a37541748e1a9fd702dc08d4fe989160aa27f2c5ad078a3b5a7eec0d704393f662808093063d3c2e0638f0a9faf07347b181d69ea7049c7a94fd38a6215727d6c0cf078e03c24ecc3e109a218140908fad13b23cd2253c11d0c0a017c7e944a5894a10a42534e99823a191c3278e989f8304741e98fc09f9701fc08e8fad1f87393c04e4fb582ce08727c2c4610ab13e0e0908fac9eef16b42e64f698d8a1bea7b1c0b103853c8e2088f230b953cd63038f768763098c13083b09e1715b40f44eeb859203841da4a0f8586283a60bc0c70ada3baa50ac0dd0235284e79a809e941f17942f483b5022639824fccf8101e527be06685af1f0603ca4ecc6fb0bba3aa24e3c315062611a431782c0937318f4351469b8c4e1a6a0b7c16f043925e67838022922b3c8c20847d98fb2028c0d18a15033225e4276819f13b2245403689b9142610044fc89ef141e305c11289c71e1308fc06b811a941f03641f380fe93f326e450987d9033e276448a806d1e1526e63ec81a3142a06644bc819f13b2245403681271f6a26e24f1c42b087615724dcc6150fb20afc37d871f1d26122c01d89e2922b24544dc89ef0fb2067c0cc81a313b225e450a82310c1213447c249b9922a26e4090811f14263adc4ec49b9922a26e47d68a13122a1f644fc8231033e27624fcc7d9033e068c7b48a1493731c0434a8f6f13b2067c3ec48b78db61be23edc2bf1c9e3eba3ecc9f902ee3d8c0348059116e3f5c4ec81230fb61f643048a0f142a066c4bc807d1f5e3efc32289c70d2208fc06b8217043a093c2f785f303f626e40df8f0903e5283e7eb89d90c123d8c4fc807313de05f40bb806900b222dc09184d11fa636bc4bc8225138e035c10e85bb0b72283c169831d1fba3842501c6e70ded27e64fc8a150836280c4f788b713f228540cd89791fae2764304812314260f547e14a0393f228547b18a0314260fac30e4a0393f228540cd89791fae276445b81231ec6280c11289c701ae03fc45b8fd713b2182409183b91f870afc78bc6fb0c8a0cc24fccfd713b2182445b81231ec6))) (q (ReplayFast.packedGroup 6 0x7d2615c23307b215246158410a187404c2d7822b21831d042e550bf87fa39dc2d686e70e9542f6237849e968313f45a050bb8c06151c2c750b984c6097c1b945d5826e098c29d84448b2b06e40f840d18b6203441cf45918b2a17542c850b787162a4a85ac0d9068142ce2a385caa16304844464c2b8df21bdc39a87290b1e176c6154e039c4a376c1508e02a15f3f2476750ad8b5a033c855c5cb1f033e0407850a98a9e1f6248ac915201d429e1ed854f0ba142966b68d5d0542353a851c48d055542863068414a13f06d47385099818e0daa84bcecb057d3c6e1da83af01ba3b6a6a6c6151e36092a602c61108292fee308840c84df00a41374bf99a9a30145fc82db17f542562e285c11b09423e07180db068142361c585470b2939a67348ff481ef1b9c34640f581ea040407b4001800209aa842c1ff14453ffe3068ffea0ff2bbc1c18ae4a0fb038c10f506d806a053a834c56b172940ce14f8c889f3b3e7420a50238d661ce2810c0b1038d3ffe1c68ff3a10a10527ddc2af005e41b27c4ceef08293dbe38385929e8b1cd438e4f1d805e0a5a731c1331cc505062948140838311040e04521808214825cac60317293c4e27690329de704847f94ee182463e22743c2431d0d2db62378b6c96b302d45ac4b3b824a2cea50ac4591429044611d81109d9f020c7dd4e91824a3c7273bc3c71e890e761e3839c9cb708ec7484bb388b22eca6fbc22b1ffd1d0e08f8f6e84ab09543a146f3825e1bca125c6150495363e0448ece976700a4135477d97660894118877c97671fbc1158780975f0e941694bab9cce03025d4c46520952e5e2bf8378972b0e246fb4b8d82ce19e25c0c3e70c392dde15f8f6906292db6259845b08892d9e04184f1062d2d8e5a2815502a62dda5acc117022a2d5629a81c895f30e0c57c4b4b96960b9416d8da29697365c16f8d8e968f26bc03e88f0844308841118910968701fc3498647013d2d0627c8444941f0f945078418967701f47e18f148eaf18543ab4b3380fe13ac18a4a158052408a3a8c7512006100c50a4b3189d641d2596c12101e12c8e0928ffc95f3183470d42f185e22c8a34dcee117650bc634d8ee11772258482082f1177a2be45d98399174d2be65d9840508060d7c1a28af88d371204839896104f60acc34d896093730d7c813469b8bf212042f585a30d362ee42028b6d0b1226e456247278e4e258a591c481007d2c8681089b49623000413649b986be2eca4b0cba1080e10147818b468e2b029401e403f807e2c420e8c71503a2076c5aa471596be07545a9470b86960b6483442f18806101c1788eac8d370a8c1508b968c6f0494779452181d6019201fc03f167111ae1e6908c889b1324247412b8d3609aa01fc12b007e41f4224c05902fd00fe095907105ae00945e0844d007e1a8c5908448807f100c0958407096e0b5400c803f20e20b5c0128bc10c7a197c032908901ce396a224c12b20e20bbc5e0815916c50d0e13789b900c904ae095896106862f145d382e300862c8c2248b39179239dc5c2412b92c20d0c5e28b23174e010c171844902562ce2224c4010806197431d8b2c82572cc402c8305178a3c4c0e68bc108922c8c0aa815902562e9c17184ad0086096402c84650e16039c032846b0abe18dc38a852109a6120c32b470b8be6045c2fc80c101622d0410d81f10e152cb603280e707e12c8e0128b38868725843878bc106862ccc591844b16592cce0138b2c964725841a18b230d4618f4200840316620fc416b80e700ca010c5994b2386861c3c59882d716452cc6200840307d92c8e5e08b2116590d0e1a1870f17821004201844d004a0fb41f882d701ce11ac3518b21171a2d645c0804303aa01948169088964309ac1528bb888d7009431e8065008605645b343438e1e2f041a18bd902f211ac095844d004a2c8432c865d0d422c8c5c68b9d172a2d0c5a582590a4a12c432b4b2396462cc45d4834f175d2cc65d58bc096432c840ac8b7e964741fc5d34b21a11205640f08b5e88d710142038b2d167e2cec5998b2304aa112c0138525069e41fc09784b10d32195c235846916423c0c5984bd98a62078c5e74bab97560b74152826a979b049c30a824f1d123bf25d5cb9717562f645e6834f20fd2c160928f3492c325845de8ba7211e41cc2f585f90806166c84a8bb307320d14582509588062f645e6834d212d423e5de8961212a2e9c8398401080a100c8478bd917a20d1484c508f9782160c5e6834d211d426e8398bb29f2b01fc0928b8b9f2a027a5a1c405080e11ac2348b431e062e2a84acbbd12c22f042f585f90b3642545c68b9d172e160c1a9909b073242768398b94a137100c58250958bf225842f5859b177a2f0484d90950b062ee284dcbc117b217e42f5859b212a16245bf509987322c041c18af8a12b42545d78bd906a241cc2018bd1212f0e6458250958802100c1ab8b05077e2c22849c0b10391424679d850ca11f0e64201840515f22ee41af8295174125865d38bbd1dc225841cc8bb292c3016408b908f01fe2582847c40108060f7c846c3d916012586200840312c2422e1e88968a113113409d433387320cca843c5310162078c0e447078e6a1c1a81fc463207d18a631486bb20b542167778592a10712b416f839905750a56202840705290bf617e8e52852b) (q (ReplayFast.packedGroup 6 0x2b728efd01f1781477623190369e470f640908f229d13396c7449120a3b70f143a651bb80da03fa070c0e1237547668e985c893f327e42e551d788c2138a10dc0e31f1e0cfc10d51d581c6086e2dd821aa3a71d2434a824ca3a311cc16051cf8ae63b1a8e6c6a50565472e5e5858ca39310c42218556a38f119413b51c588ba155a8e1c2f3003547062f38ec6a37f17a418c51bd85123b1c2fb8318a377037401151b989ee433a00dc01b08890dce18c85f706e501be03783029f1f038c7c751b7898e0c122dbc5b30b6e11128dac4710aee1112001c3ff07f6000a35bc02723521adc13551b3804a1a5a8d8c6170a3d46be30b85730b35000e35486250d761a6415e800304d546a61ff83fb235146b6023804b1cc146ae1ff83fb095a0aea821c3ff07fa410a8d4c0430579469e0598022a34b14a419a51a389d60f4c83c48b7980a22dc1b64d4d824e35328d0c2410aea17fa7c6c4d71f19418e309917280ab0154831519d806a46728cfc495092211128cec47d052d466e2bd8378a04b10cc21584a288af115c8125199a15221a42a487cea153151c85445338a6e14cc2ff51978aee17fc29b8372a32b14b429585fea20b048c3079105049d464e2d683c50b8d464624d851ea31f048c04f4f3181063cc2891c23122454636278813f0e6d462e22d849ca3133a943468246a23b049c88e51878ae215bc22251858c3609428c1c4eb0a19400609190009aa735cc6bf834f1aa546062ba8eff210e021a8bfc12300fe184c2758f2ca2fb126c8375001a002027a0d5c1ab03d1396e3088ff68ce31224305807d1d2619c472d517b8c163fdc37c86fb0e6a1c7c2c591798bbe143a00dc01b05a545de2b98378a2eb08c45eb433986720eda8b9c4ed00fa3f1a8b8c42b05a945be183830322db118c13b516b8176090c04780d5023545a60998194a2cf07240eb516587d6105a528c229045e29428b1c123049944963059124a2c30f141928e3c867714bc19d50cd887243328afc37d10d1457601e802b005e0c7a8adc02f0079449e30591269f6f183c0938e85071a3eda178c2f11781456650089cf116241dc4f8513388e60abc25050798c2241e2897c9310456293a874d11121d141b6245850a9e8b3d142c54ee59a9e0a946b64e3f82da3b926bec4592265340630c81b08b2b15e42ca4ccf8afe07ca566c47d20d92b16017837295772aec71f8acd06f62b1251eca3d199e2a0251ec1fb040e28f2667c1ff1431328e8978c048a27144c0ff8207142d28c66be8c6502aa333a289ca3103f629d2237c51308dd3126651815902ae3122651cca302a63402666cd6d199a055463051579ade2ff41748d4ea2ab183420851539ce609a28a8ccfb02a6325a8a7c15702b2312a66accd502aa31b28a6c2e717f9452e6688d8102aa319a71fcabb071238fa55dcabd15820e0c55d5149826a05fa8a3c15d228b198c3474dc99c0e37241518ddea287014410980b501c9450614f8d9c9c0f0a7c1528e06a27f30bc70582dd1bb544f67558e5aa2770a245cb513986a60d446f14c25805a44c2580c2d918490f2e1e583d7160131ee6e18ce302aa31ea89ad139212307ec1038a4897f718448488bfa88ef11dc0a64f3d8c223cf42864f59a26a3d6289ccaa903fe288289bc48d09162c2a89ac725223d3f56316845900523f5264fc347193d3e5e3168f97176544ce228844b195144c623b814ea253326416d8c8ca1eb0e141c5885688df11bc723c45b094129961c38a649c7f0dfc5614e39844644a26ffc48d09162bba6f8ce391be237fc1a48de89c7338e41a383551c7d38e6723834f1c7114ee29d90f4a25f18447cf512d87822b6a895c389129944a60668bd6a24f30142438f9ea24b121c2875123819e0f0459651218c26093a88fc6130a193cee79d850aa23b3edc7424f498c223d2288dc1270c2a10547448f52a233184c284511785860c6a88ac6130a121c947ac51138ad20d9a888c2250462249a887c071060944360b38fdc9f0316bc0668f809f1316b406783cd073d3e067c085cc9d473e0c751820e9e970894118892a9baf17a40d84dd585ba358257cc60d07063e2457c4c11824a3d2a3a2cc111baa1d1417582e71bad442e1148a4c9e97017c1eb8f4aa21308cc45650f9845e43e2445c88b111a08ac460510789a2403a4f7c60313dd222e1128231111540562a486030246080c80a91059796386a881cd6d0b0635c2880cd691c52161471250ff8966138a87ec3bf126d43ee0938414a1f308a452c50f79f860afa7f9c60d0ad20e0c7f950f581720d02879c1b503e143c63038b768b23152c2c850ef824a3ffa876c22f0462221a875c01b00e924561ec89149f3b3e7415450e9927208ac52b50e7844a248a490c22512414396044831aa1c70f0455250e189a22a02281c4290a05437e49d822b14b1435e3078613159d1c2e7058ddb1c3a1c2c71150d5a1aa435c1c2837f14d5140e2158502a1bb0124023811aa1b700cc14b50d99e762fea86bca7506fa2a5a86aca9f14da0e2c54750d3817a008a861c811103620643c187f10c06151c1ff8569218543462a485471215384615b8e109f5b08b47d6429b85360aca867c46f0941433600a8296a19702c481545918e6a1642864c11f0462091c5e590baa1570f7c8554c2b8c06048461550c7836a086a862c133026e) (ReplayFast.packedGroup 6 0x1bd437e8709202638da857cb230f4e097c13084e509e20c644084fb987063d7e908881a9d9f2c8c3d3825f04c201f404191070ed13b2e680882507b20484303826104c620647678f8f0fe203341158f5f10360dec76584109ebf098c6994ecf903234044128263103e280c6c7cd331035280e1ec81210c0e0dec73b8a0308210fce1f991e908360fcc8f4825f04c23b7c76743f384be3d7c1f98ecf215e363c4144ecf904a0484303880d07c22c8c3d3826104c6204415f86f50dee1b0475287291d9e3ee440f8f8f0fe2486417191ee87e73d7c41281210c0e20341f080e7003a097413082630ed201d43a282bf07e61bdc7c78ea524761fc2857c80d16461e9c12f826124893d7e4068b230f4e097c13082631ebe08ac3f88f8f215e20449218829248b129c8728768a15f207c40683e116461e9c15b90af1d853d7e40680e7003a09741308f5f10523a540d18074a487097c1308ede9ebf2c8c3d3825f04c2129c3b48f5f220f43944084f5f96461e9c276860507c2098413183ff1ebe207c7c787f1220e1d0480990531a0220b2591c199164520d630588349e5b191437d82be906b01fc27584891e591fce13082630fe63e3c41a4883a48622043088882a487182c306887e9647065c59152419e6e41b27a4c4eb1e9148fe7c58f82a47b48f41ef83d910bd48f63c783d10f2d3f267b68fc90dd948ee02f9218a0a7097c131856b0ad21f84829881aa4730ec440f519387d2207c40c854723252c8e0cd8b22a46f153c855523587ce0ec2893c38d224d484612f826306e947be115900e96471da400b8b230079404602f8636964720a45918e6584ba097c721d1ef05652c8e2d88b23102116c628085b096472c8c68088249c6f1fc42d68f8f103d2c8e03f8125013e191437d8f1516463e0c1dc881f07621e0a2d8c25f04c2024c19045618c3a0c242b087b50b622d2c68bc25d04c61fea5a5c441085e213e05f855e8ff738dc6f6834f1c851ed6131838707160df44408d3310d916c61d883d1078a21da2b0c61d06121e5c1c383d11c450ec606c83b086131e3c125c24b10be18742b0830904ba098418191e88497158412580d910b6035c3fd8d170452392a184c25d04c20c243a288428ac3092c06c885b01ae1fec08980c91cca217c5a588190ac201b43b745618c2a049c2d88561109e484491a456184be0984190850109ee1ed4433856124692d2e0d08b4a9dbf13dc18c4b4b8496044c036876f1696399442f812500b2036442d825d04be098443386110636213c7fd84eb10860c042638ede9ccb01b4125805901ae1fec089876f0e4220645a5861d10ce08948084b4b84be098403e807f1695092e1258e4b817e1f3a6dfc0931cc9345e12e8261077e302c6cb8da305ba0c0c4214b4b909e39943da424b81fe11040e6842f0abe0ec442d824b045e2064039884303420f248f48867230a13448cc8e4a849711040e6842f0abe0ec4125885f22ca40148cc8d16849711040e6842f0abe0ec442d825d04c20efc6e09199049636fc5a5923580e6210a125c607077e16b426385cd18ea1d240ef86950496461440c50c18b5a39dc30185470dca43028d7c49b235d48ce1188900a4630f7c4a9522f841e295a916cd711936076c6d8522b871a0e1c54b5023a0460aa2914c38d13fd0b060f984790afe0b027cec611090e0e347ce522782420f0484b5225844a403a911c38d091a3e72910c4790ae60b02259c4b3096a17fa90bc08309e22dda86fc1df03b636ea850c4e109b21112494d0df044a08c449440b9817239b2832ce9701be046a7f4c52f06813efe2fb85e90b453ec6121808b00a6046a6a8cd510692356a75fc04300c531b6634858318d934e670582dd185d34d617990369a6715cc1bb4d31819e485a697c07f070209f47b48e5a9a5704841e082be936707fc4d9470d9f623012381cc050df21ac47f446a5824a4282313c32306ed11a62e3844d9d7e1422223c57f03e90036174800d1a550ab624a9186850b14cc1a0400d801a0b5c13a400d855a0b8c17582d7053a34dc69886a51ca64124223842d1a7634e47df8d331a6a0d7c23482570b060d242928627001a002c14286250d4e1c342268702855b0b5c13a82ad1a5d115e29284568c4f1494234844f06be160c12d86cd0c4e41921d2c52f074a0d0290fc57503e53d567aa809aa303460490ec1b51dfd3ece08e805f1f65486e1118f5aa433033411580f2a42f04841e08ebd14060e7a48fc42b0876157a480c901045e08a448f521580e603fa7dec4051f7941760eb87d8820b181482e40a1885a138a04dc09b020a02828bcc60b0d1e1a4439a871f22f2164a2a2c545099a171a909c609019e0f345eb5211877a0adc1d04a1380fe284c59943a1857e280c1d051078c0a441a907c429086a157a906cf3b1e29482e0be80fea413081c742520789da3e7e3088f9f1cb5481621d81c903e1480e406880b00454806244815ca3ff47a474a4f279e4e32328fecddf05d238c28fdc4b705a547e65fe8dd59baa353a8fbd1c903c947d629d901d03c940b61748c9898770d1c1aa8c3a80c30094737902d00c147ce22d84e323e310cc215849ea3df10dc217849ea3db10e4218849ea3d710fc21884e2a3d310f421784e2a2d304d48b451e7972e2b3466751e5845629328f1cbab01f6046a8f0c94d07b2)))) (q (q (ReplayFast.packedGroup 6 0x4614037822f0f9e0dec3f9878e8f9f1e5c05f87d48f9b0e0c42f479d84ba09843ce837f0f1e0fac20d91ff10851e763e78d010f3911b68c2806f07d6210c20d91e90fa602fc91a846d0f9a08bc60647d38a9e02fc3e6479d8f3a0fac42647cf888210bc680879d10d2155c3e387cf0fa602fc85447f3a30a01bc1178e4a8eb3097c13082631c2e0d7c700474f8e9e1d641bf838510621fcc3a7858104ba097c20d8e428fe71d3c3ac83830fe30dfc42f47598e9e48443ac886d0712215a3acc0e710ae1d643b947e19d6e01ba3a7d2110e9e21cc42b80e70ed21dca3d3d18500dd1dce010825d04c61dcc6c98d23069203040f18d9a8e9f1d3c3d387599d6e1d623e9c25d04c2098c70c82dd1bd51f3e12e825f068e0d241af8dcc8f8f09741318c3b182a0d2460e47ab82ce06923d3c74f01ce1a843b987859a0221a23b9c02104c61e123a7c0e724220ee401082630e9e1dcc35087830f0b0d1c1aa8d271b6a078c060478390d2217c1c08831230a01bc01d8e910edd1dce3b9876910d11dce1bd88810ed346143acc23100dd1d3e1dc887310da461403782310c9b461403786150c9a21ac06792268c9b048413082631f1e19343fe46d39ba20d7c6e34457804a115a350c25d04be098c6c9835f1b191a1612f82611d2243943b8467b9fc2458a32ac05f1675194e08f8f608b8f16b430485ca82cb010c2588164866700a422c83328a9b0acc418433385b2413c1994131815a082c098867b1da10fce06b8216877b367c1508db8802f0ef412e825f1c060ef414e8017085e10dc1f9441183b618b219ac3fd07f60cd21f9cb1300790f3e130826310b60ec41d785e5083248f21dec3f3192610442a685c70ca6388c03683b10caa0ef41e7885a8cab0ec432a83c90ee5195632a83b107b61a14390841900de179c30c90b910d2405442b4685879221da32ac3b10fa60f24220842f04ba37b47ea855f1a2d194e2e380fd0a9918c60928fc3081d171e208825d04c244fa208cc9307e609742088d9517661a8c32f846d04ba36543168dbb03be350a2b0ceb707e11046208854d87e60084060441199260974130854d0822374c5d986a30cbe18b40ed8d628a9b09741318de517661a8c32f862d03b635ca208cc9307e610442a687cd07d21f3c3e9832524221f422a6c1db03c21104217855f1afd104612e8261076215341cc8411108d153612e8ded17661a8c32f862d03b635ea1f9c54d039a09846498fd50c5a19743508bb307e634e42b080fd1c4515861308d3905ae007403a803b04c2382c1308d3900da1e1412f90e5105e0adc0cf87f31b52088c037454d84ba376a291c49b0565143625682db09a511b6220842f0abd0fce130826305b20d2c70a437389da13ac1b1c7ab0b6220f2189ce7f04d90ae62f785e50b3d02a6092809c80df01bc0548373104a181c3b48125057e2c8c31a87a681530dcc41283f30f060ee41df923880df01bc2638021002e007412e82610152068c41484d1060a480a054c3f300da1e0a037c81906e620941f9878301520ec440f83bf215e181c1fc8e3716461e9c11d806f0e121c1437e86890e820afc20685c702020d241cf406f86e620941f9878301520ec440f83bf00de20a43038e370ac6414c15c882d081a1bd437b86e50e52171c29e854f0ac21f1c404846d235e206a054c0a9215e0dcc412860707f20fcc3c18e3716461e9c11d826307720fa440f88190626464c2e3882d0a9e1f1c1b186f50dca1c146c7846d8ada476c3f0921d0fe10d8e1dc8e3706e6209430383130b8e206412e8263081a0d541a48dd8862720641dc90af06e6209430383f91c6e2c8c3d3823b0e8e1d0437e8705081a158c15cc37b2172206a054c373104a2034037882907e61e0c05483b1103e09849218ffb102102a61b980a9072e0fb2129c07d0157049487b40a987e61e0c40f881904c2098c82f85f106e62094406806f105238dc59187a70eb2097c18c88110a1a02a409281a30ed102a604184f107aa181c1fc823b04a6097413182bf242e1bd437b86c10e0a1ca4189846d0b8e0ae4291854d0caa1b4c0548dd905ba30b2054c363066a02a405586308a1b0fcc07e878280df0dcc41283f30f060974130850500de0ee4329850d101a47a40368e948a1b0dcc412806f07722c8c3d384ed0c0e0fcc3c18e3707d2207c40c850d1e7a2fec391871b02021a243948fce80df14141b9882507e61e0c1d8881f077e194c12e82611c5a01bc8f4465396461e9c2768769024a3cf2208c07306050dce20d83f30f06459440c880d246a207c12f826104c620a48f484d11c2220441b9881b064a38821f9ce3716461e9c11d825d04c20fcc765882d20a6180c8578411104a3d7c1158fb90e0a1d04329811d0ed201c48878303098e0ee42e646539ebe3b2c41686031c6e0fcc8578b230f4e08ec8298411104a3ee43a586851bee069c3a780cd1d9e098413186532422206c06387e1217e207c1f283af0bde3c040fa50bf9d9620b48578f5f217e484410480e7079a430a85fc411104a484440d8f5f04563b2c41683f3141e207c1e690c110313ee61fd83ff103e283c4084f5f9ebe3b2c4168603215e2c8c3d3823b20a6098c13087f11f1e207c85f88189c6f098413185af1c6d10468578ecb105a180c8298b230f4e08ec130826307f204841ec8fb90822) (q (ReplayFast.packedGroup 6 0x2cb43d187b70192087a3b8c3df0f6113ee27d81948ba3183c80045cf8ba2174c2e7476f8bce09423b6cf171ff1001e29380070aa11da627584368eb303f402580748e9f25141e68ac688ff15c423f46d38a323a52350c61520011a160068f8d0a3d193600685b50b72467a30fc3550692379a2d8c35306a20d146f5454d80ea05fa291c121023e0474467421f826e04d42dd821e8a13047c08e876488db04841eb805f21ed11061ec85cc887b08bc118890a886f184c58e442f88b6138a206cb4322410fb630a911c84bb15b412e43eb833e00f21e7c3311f261cda1d8c15719fd0dce1b581091e510c26306840c84fb03f403a42639c2617046d042618bca094212fc7010d2a482212ec3252131092e24681ff21dd04060928f1e80df2c543a1401d8c3e094200bc22b1df1003600b9211001a092c802810110be00743cb806f04c648f43b486a1068e36ca125c00d082e040413e806e820301bc1bd838310d201bc1bd801d0f1e1da408083c100de0dec2048782820301bc1bd8409001a0f3c3c1406f90ae00743c8800d04c2098c080886d0e42106403790050c02179408f8873075e21ac118810587be151c8564101803a1e44006826302020f4c08287691b65041600e879107a60404006825d068e1da46cb401d803a0034802810510da0ec443588570776092c3f280bf0fa207e4006825d04c635d41a38d548497487c78080bf16461f441008756820b003480283b101ce02fc184800d04ba098c1bd88770faa0c94082921f1e022c8c1008da51ae9041600682630fd607e46ba825d04c6369200ec105003907262758f58820b00341d88441085e098c05f855d04960dfc43d919922c10076220842f04ba098c080885710da459420d855703910036908800d003a0fac1b98437001b0dcc908801d001a04141f6887f04fa016412e825f04c200ec3bb80fd0f2e04748c282b300de12048bf88530b620c6c3dd8f0100ee487c04c87eb227a18fa1f6c105242200741bd8867242200741bd800d00b20ee401d86370edd041612e825f0a460dcc908801d04fa4844082801c86e7106c6808e65242200741b9883b06fe20c21b9c38522bd00861189212803b0084436801d00de461408040218fc20076010837310e643d4419803b001a016400e879d0f2201d411883e5242621aa1b9cd0100430034010886d00b20ee41b980fd0f210dce118868510a200ec7e5877086c735441aa83471af104c62948130820b0dec1c188688203215c1c488728043215c3da8832801b0084006810105ae1b4c082836310be0dfc440826104c647a41fb83ed09363b6482f4363820a003421b410580420dec1c088310042040436982d7085e10f4271825d04be0acc01081010a321b4a080c25d04be09841b18101020a00841f5800d086e0404006802104ba097c159849b04fb1fc44404101801a097412f827d02020dcc159843788da20e21f5c38106f620c21b9c02107020dec12e825f0a9909f6006802110fe0dec4334101801a0dcc21b87bb09020d8c010825d04be0984182810121ca214c041827d0e460faa13ec25f04c2439442986c704fa00ec41c43eb898e0fac2844101898e12043bb807d0201142628491190f4e220a080c3b90a161c8c3238689013e040408e879707d2217c7a1887688db1ed442f4437801a0dcc24085b11646214c21b917f0eed10de2178437007612821f5c4eb09da214c2d887ba86e712041b1802107720974130837307d646dc90643eb86f61dba1b9c02107020dec01d883086c70034010884906f6210a006c0210f0a193420d91e90da6210c01087850c9a106c8f486d3001a069c01d876d10960dcc302836306ba0dfc1fa846d07d50d8e1b183fd04c2098c7c792350fee210c3c48237019a16bc1bf811d109a3bfc60b87e286c701fc03e83628da7097412f82630eb21d3c36982e30f8e30523acc25f04c61dcc3ac82dd18720d7c611478580421f341be83850f091f36418837f1a0220ea3e3c35f181d1b4e12e825f04c2098c369474f85d20b6c3a7477384ba097c1318de906be372a3a7c25f04c2098c60f835f184d0fae426825d04c247fa010d2110041041615985190609008642b802110da04143c8841b07d6211412e826310e247a42688b4b1be10416010886d10ae0414419838b1a0221ca082c25f04c2106c438803b0ee21934422810510a246fc0d8464d8836097421b825f04c20c146808ef70565041608e805f09d601fc082402190ae0ee41c4887300421e443b483890c9a21ca010c857071221cc3e38857071221cc00681a71dfe1f94130826300423e3c3fe81a9017e1f42010c857070e20cc1c4887308120ee412e825f04c221ac01083ec801b48443a787730f2200343ce87c7a30a02fc037822f0fa11e7642b8441085e097413188730aae0e24436841b07d6072643891e9108a13446f8400d90ae1104217825d04c6003443985570a8e36d41a38d9a801b461403788570772097412f8261001a21141f583e910da1ed44358833004316b41598305093600ec26388711e4a1dc2006cd0105ae215c1dc8441004210bc130826310da0fb40938f8f20be169c05f8f350abe072400687c68ee71d3c3ce83b9088210bc13187cf0d421e0c3b98355068e213c6da47838f9a1e0a3e7c7cf0fa60dec1bf88808fa71f3c3e688688f9f) (ReplayFast.packedGroup 6 0x31146598cc108a612bc39f834119e101862ac8137026a085c06b80f303ea192c00d878103f601bc10f8793027e032410c85e50b4e08240bf8061056a0594031c4190f2a0efc20980f71ec901860998bed0f0208bc0378793026e04cc09a8063012e009415b8cb31982010460d841f09de050403083a30e6e19dc37742b7804a04cc09a8ed1008609e465b870f196218b416e904684f30adc3c94097826604d461f8ed11889018e3c981330cda19a431d8659012e1c3c03182b71895018e218843f02660094844806309c61e1c28c83c91a05025e33486590cda18ec218843f0266025c012862d2112018c674851909c5025e0998135187e311462182dd004e40c200dc06f0ab204dc09a821701ae03cc0fa864b027e08642d3821f041204cc1188233103a0f34328827902fe006c0b28097187e31145f08ed10f6219b417c863b1886009c0314097846604cc23480970cd21964316870f17dd11a6118823300de00943d884df00c6209c31d84ed0c0a1974844869708d11ec6218843f1016138c02f81a30ec9025e099813517d63b445f8406380de0604099813505ae137c0d2809717be018c0218cb282cb00342218431087e10e48e1401b801a04d4118821f103a0f34119806f026e085c06b81f50c9604fc1048443086210fc0998439196e312c5fa8041004a1ec432c865d0cd218ec0b28c1b1d8633cc27786eb003619cc16b873700c51ec60998c4b17ea18b48448ce7203e340a13cc17d043e08242188133026a313465c8d050ef633d476886690cb209e43168cea8ca3087c2ac8231103a0f341198135098e17040bf87b10ca214240d18071104e134440547b1843e08242218137003e04cc09a8c3f195a32dc65d8453208232c40148141068232d2328c1330ca2311a3bdc00d088610c421f84390ef5194600684af026a131c0bf8059043e08242218137086210fc099843908a619446628cc7208232fc31686590cd23b44660877b85ea006a328c21f0ab2207409b8135042e032410c85a704121cfc1cf86ef0ca203ba39fc529206a0502325c7df04621dea079c55900de192c09f80f28c9704dc09a821701ae08642d381f5043e1f7c3f3864b0ef503ce09980f303f23322325c11f079a484c3af8fa281e71564104821f026e04d410c85a7042e035c0998caf019201bc21880f30f021e4c30481fb04921a4c345868d0d123aac3948f31056e33742e68f65098e1cfc16d817f04f2335a15bc3c50f1903ce0068133188204d46578137042e044c10c85f10b4e087c1048559088610c421f843901e633843258cdd0f5a20743d8880b0036336415b8e61101d1ec617982f919b2335c7688eb90c591eb608f8fa28c97087c32540f3843e03cc325c3df079a2162079c559043e04dc09a8217098e05fc02c80c901e62074304917481e704cc66e8559043e04dc09a821701ae131c0bf864b00b2032407985090f5301c41fa464b80b2484c09a8137042e044c10c85f100de192c75586e51e623b0c40782b51cc115660cf855883eb04dc0998135043217bc0fa444d889a3dda3d3c0cd246d1e760398fd08ebf131c2244559834246143ce87970862110c2ac813703ae1d7c03787d70fb219c43e047a5886210fc09a84e321d605fa3d1c1fb03de1fa23d0cc4914611e7e244850e8f3b04dc8fb4797826e04cc0f7479183f61f023c7c61723211dde304900f1f42200410f88748ee71dcc0998ccd026645423b9c133090233340ab8159188d0fce03f900080df01bc0cb83f300de1ddc3be878e87e70fcc09b878f1a5202fc3b9478f826631c466d81531a7d1e266698d8702aa31aa206c12308191e1609191208f0713ac3bcc207091210da3bbc137026a085c10c81130be245a23b9c7c5044a1f0a3b8c12303911d76112916281e3131c0bf406f81e21ee420d806e83ef0f9420c40f18eee1e9430a81f70ef2047c09b813504620f6407887a3043e08643db85a724263e8c02c84c7229103c63bb87a503ee1de408f80f100b238e20fbc06f0eba1ee40fb83b90c391d760fb806f0e920f543d4474980e6137c8a441f787e61e8c03787770f4a068c3ae812308361ee407880590eee1e9409186151ca20afa078c7770f4a452426382250b5e3e8a037c7bd0eee1e940fb8779023e01bc3cf87850d261a44327871f01e21edc10f87a30ee61d243dc40f18eee1e9408f87850d26193c11880cf079a03c23a4c7770f4a08c408f8613019a3bec07683e1079a01643d487b72292283c26391830f5901be037813703c907de03781370e921e0c3bb87a50266080c0fb87bf243e1e823a4c7710d1a1ca43de80bf0f3e1ddc3d283f30f46089430987490f52134485387b08e931e7c8b287b90e9216bc3bb87a5044a3b5c1e887b08ee31ddc3d283f30f4608947a687bc8e93153c3d8406f8eee1e940378231044a1de41f987a280df1e443c4853d0eee1e9403787b70e921e3a037c7770f4a1ef429e8613043e1e8c2d7877100dd1d263a486950e851e4622184310abd1e3e1e685c68f0b1ddc3d2822f026e04cc12381f70f090fce09b813507e51e2605f87788eef04dc09987770f0b07bc3d04777a30a1efc3bb81ff03421ef48f684891a8d1dde09b87770f3e07948c291c88eef1ddc11487a28f0707943cf4777826e04d41308218843f038c10f477384620f6409080172246))) (q (ReplayFast.packedGroup 6 0x1a4439b85d7049d006e03180f3012e006c2ac806101ce1df40d1806f043e131c00f87ef104e13b43028099079a3b047bb4099903a01b441183d902423e02036c3e5082d007e10f84c705ae01b404c80f51006007c1ef886281eb1d0c34687290d161a0c08f860900de04a42769115090a120c2448111003e0f3407a41119a02201207ac2590b5e37dc10785c90a4e12c4317804481331d0c34687290d161a0c08f860904b201bc094880110fa1ddc2d78df7041e13b488a83cd0b92149c2588045090a120c317406d8e861a34394860908820f642d7824880c303cc031801b0ab201843be81f500da068c10f84c701321fbc11480bf0f89026611287ff10020efc124406181e6018c0388097056a006c2ac81a3043e131c03081f500da02643f787ff100216b409383a31f4502662d781f50346087c263803b01ea02647d183b922dd03d603788271046207440384ed0c0a03d4245844c813301bc3048127030a21f441b869109da122c38f911880c315640d1821f098e01bc3c0879900c213b43ca81271eb1018e079801b0ab201bc0c08135034a1d2426f877d02fe016403187810eb6182477040638ab2006c079811100de1d9403e87ef0a12060409a81a509be05fc02c80990c823a94031921882231564284801b00de06040d280f30e9204d426f817f00b21df43a186930c8e04447d7876082231d0c349864f0ab2142406680ec81e7006c0798559022205040b2881d079201bc0c081a50836208c30381c882cb006c2ac81650efa08bc11280bf0f85059600d811100de06042ac81a50282059404b41418ab201bc3fa880b0ed618243ae86930c8e0cc2088c1a3022103ce04b801b086210fc09a80f30306068c271814083071564405806f030206940b2877d1702208c30380f5039105960998cdb18e205546d68519209236bc16d8d9081e703cc088c55900de06040d2813502c903ce00d81a3026a0adc0bf90eb170204d40d1817f00b201bc304818301e60d941ea8ee10ed503ce13c8f9a812f006c04b8111083215643be825300db10c421f813500da068c079441988320186218843f026a068c030806d01e705fc8b284e280c303cc0998d010f364724030878c81e7068c218843901e510662ac825380de06040c4c41b0349044600d81110312094c112880084a706242ac877d00de060412983b906ca06948dd80d9044a0e8e1df87fe86cb15643be874907aa08943fa4253831204d412981a304f205fc15bc5190ee509e630a812700de016411287db0ec1094e0c4855900de06040d285590efa04d4036817f098e0894124c12700de200c2768f3c831315643be806f086210fc09a87ef104616bc30380f5031205fc26381c90346138c41384ed03ea20747bf8ea90dd507d606c83e923750726037876500fa049478f82be8223025c00d855902221e043f78823039203d6037818107720efc1ea881d101603643a480f48393156430385af00de06040998135031205fc263900f0e8e1a247bf881d01b2072466e8c75237605540d285191b790726263855907d247ac0d18b050ec90626037805900da094c3b24111812e006c30481850d1a1ca4088818900b20724039806d03060f541e8883e830701bc0c188008313025c30481850d1a1ca4088818903931e541e8878c831318240c2868d0e5204441dc8137026606248dd81ef01b201bc09981c9027e336a0e4c7e9077e1f9a0c4c13502fe15640378181088604dc218843f0266069426f80bf01fe157c0f78d5903ae1e4469e4185826e04cc1248f530f4504463048097003601bc09a81110b9a131c0bf80591f3620043ca806d03072d843ba41118b5e3e6c40040f5a012069204bc01b0ab201bc073877d012e044408580cd0fde20043a183d90d261a2c3278eab01ea17740c4813f0f2e1f7207ac1350f5a131c0bf805901e904462ac801b01ce1df404b81110d261d1c3a1882303063a9437b8f82830704d43f788230b5e181c779875f0881044637e85590036039c3be809702223e0c41141118c9e044440083d91659044600f83d907be217204bc5590036039c3be841b012e07d410f84c703060f3408887ff0fde200c507811f03921fe20c1c431026610e466e8c7502aa36f4802849e82230f7c40a83cd07be03342d784c700de182408f87430d261a2c34686910d061ca438f8df7041e17240c181850222447c507887883070b5c0998c4119b207641778a1519ad0446363860900de04dc099813f030a060c88f87ed10aa111c1ff8111062e21bc1b29012812f106c2ac80e70efa025c2d783b901ce15640378431026604d40fa83e5043e131c69a87ad19b231bc6868827103a06140aa86050899087e0378181026a41540bf41f5826a1e940b2d1eb028302940bf40f39a02127a04bc3b90ab2039c3be806f02661fbc401811f09da3d6c34986891d861ffc1f287f523d613446708c7902aa4452031c3df102901862a38c7a803f1d0c34687290c12033409a92250ebe2f5a00dc137026a085c06b80c9043217940fa855900de03cc325813f00361e040fd8061003e04dc09a82190be2085c06b85590f02182415a821f022609e4031806f012e093c3458eab1e6239843c5409782461ea43ad40638266334200fc22f00de087c3c9813f02fa007c3bd8062803f087c1048443026e007c099813519ea) (q (ReplayFast.packedGroup 6 0x20ee6658c5f02aa355a41cc15702b2310a41bc1531a1120ce7938be4906345346b5424b84962f8a417c3831565206e11f811a8f83371440d474f8f821d3a416c5fd0a3d20a62f3906a904f10a421a8556904b0b541d6830a9047166c011481f94d207ec90f8a26903b40cc63f481b8fb2081c4d94819956624fc1ec8ab31f3629a240ac53903c920463ec922913b9203e56e875714f120362bc81f086e30dc4203480b898a0e8a2dcc5b90b6a19422c9c60b0b2520262fb85e90b3d02e605c8e70900f17ec1bc480587b243f2401c5bb20f9186e30d878a90031dd47c247ff858e39823fec01901291fe601881508fef3ef42bd83a28feb042c23647f386ce0c22151c7f318fa0a8c64247f3854a0a7c64547f19802160c60147ef96120f644b347ed87a225aa2bcc57d0af20e8a284c5090fd703841da44bf897e101a3f4c04d01291f9e3f387e91b86161c6dc47e98b0a16246dd459da28236641518d8c89df13bc2ce47e79a96351c2c18d42896704f45a2853503da12cc1d141bb8376008a3f2d06f0b42118427745db81aa046a1b4c0b100450d9e37c86f50db61b941b383690bb604241cf47e3917623640fe88c28fc303841d947df8a120eba3eec43302e91f6e2e285c31c691f5e0128ebe8fab17ec2f6859e8fa7014c3e8c04f02351ee62b587b88b9b004c00a8011092217323e7c517219d1f3625f82d48f8f04fc30481fb0f8b451c12747a783f604fc3d344ad895a096422785251cfa39ea02bc0e10592015a3e1cbf302a62ff23e0c3d9077e250a3dfc0df01b6008a3d2c7770f4a01d407c85f885a7014c16947bd9b92380a3ddceaf15991ee609f81ff1cd1007e0fd813f003d1ede120811a8f6b19e429d47b18c1a049491147a9817a023a3d3c15d228a3a123d2c01b0eee110c03a440587be10123d1c2072109173e2a383df0b9d09be22c826e8f37023c0ca47998062046a3cacccf067d1e4e3b280f9023517ce12182410be62d123c8c05102351e3e2d7822b1e451e3603f84eb1f8d1e2e2b985a2807f00fc7d84787807e4192259c03f09650a1601f8284801b00fc0064781807e478a3bec03f232d1dee01f8b548eef00fc86e4533807e14ca3bac03f23291dce01f8f468ed700fc8d04765807e2eaa3b0c03f1d9914d601f85348d3700fc78445ff807e3faa21fc03f087d17e601f8f0688f700fc23d43cb807e0f2a2f5c03f1cd5166e01f8e66880f00fc2ff411b807e046a202c60321650b6606685af13f1018e08f822d2312018a14ac20707122f320b7c4ef0b3d045e1ea82d8807f2ee401f8117178225840aa8b38822f101c7dd8ba0807f00fc14f803f022e05bc7ea8b3882df00fc132816f068e1a6a01fcbb9213600fc5c98bc9052a2e841af834923be00fc5e485eb080a17e424085830b362bfa3afc435085a12822f9ca2d027e264a166c38115fd00fe5c982cd177a407c820803e85e30e241bf8a0683cf27fc1c189fa83a3062c0bf41cf885a127a0b7c16f173a0d1c8398bd082df0d541a4909c822f045c0b78b7f16be0784594416f822e05bc5a985f9039e0bc409e81f31ac9073e22e811702de2d4c29881cd0abd05be5c281d51671045e0e881e705e217e40e781f308ea431422e81f10a620e8c2f9811702de421a0f3c5f9027a07cc0e781d183a22cfc0ee8b2a83a3077c0ed8b88839f35940e88b25039e2caa003c45503ce001a39fc4750941082e105873e88d7146477b4403840e2912200c96312be0e0c4b342cd859a11ac1e2840308020f7c845446b859a100420187270802100c235475d88aa3c1413742eb870a2bea166c2cd0772045c90a42cd859a100420182df85be2ba41e28adc85bf0f441df8ada85b30b641e9912c85b325441dd894c859b0b345d382d917260b7c1668ba705c240fc58d42cda0e20b3216fc2cd178a0b7c5d342cd8806101c75682cd0eba2e641758b168ebb0b941738b1e8eb70f543ab44f98bee17a427e84f90ea315542cf427996c609e23a4c9211259136e3b790f289ab135426d83a28e8f0f546a645558aaa154c1d146b7959a2e5a356c911079a282a34bc60509a2405a33bc6110a1d19b608e83e1247519561eb86548cd311742af46518932124c1d1464d81c616ec863464b8122008a320c5af0f4d0e860678121074118be0928f208c3f066c5ea42838d5a0a0a2e6c4950c9a142407245c98bee17a42ce45b786f6446a006c00d22d5169600690a0855b00341564559801a469a284c00d0b6d13ce00691b481c3003407040d5801a0352277c00d230d12c600690d2890b00345a04469801a1d42226c00d16d911160069002810b00340424443801a3df2220c00d185110fe006897880cf00340334419801a13ca1e5c00d1cc50f2600685a48047003401143a3801a11121b2d1c103610ce627b878e866712248bc42b787b241d213ccb45167a055c5934253893615cc837424b97da055460140f5824203d2124c6090eb9087e1a9861e83eb0d2c19941c98c1248920e0c56b049506ae1229232830b0b7435b4183824e3a220b2c12320c5030e06181aa828301fc8c740978886025a09ac61521f504a617791dc81bb037419c408f801a0604037808e8223048484b40f58c0e2452079c3cd21590266301908c812f15e40e0408987ba0f2a031c11f1f5901860448e60803f048c31f86451d56) (ReplayFast.packedGroup 6 0x2c361c5837d16190d3e64e834f1949299e07d811a86e32f8c736434b9dce0e9c1b8834a9127232411888928447299c554822312d50d5e7118e2906ae376a563cbf517e114e629c8fdc869714cc76e421f8696087a1a9cbfb17ea2b1c5de835106a637f25fdcbf1158e390472483551be92ef672283571bdd2c561df89fc8b6327fc1ec890a869716c41a5835717790d2e2d8834b1be5210e0ca81a48ff71fec1178b148e4b1c948904089822e02244214bf597ea0d441a98d9a97eb36ec1ab8d948fef0ddc2f387f693872a4c11889628ff7270c4ea45378cf214ec29b421f8ff6087c6fc83471c792fc66db8dc106aa365a5f7c3d107be244229bc219042e14dc8474bed8912142a4b4c4891d250f0e42183c307ba25a25f5c3c512d121be43791e08fef17bc2fb87f68cab19544f34be397c614ea5f3cc3d212526d64da89ff12e62804458813f0c223c4a175c2eb15752f8e33c8e9693df22d448989c5023a27ba5efc05f01352f5e483822b13791c96392850a97a3017c7aa4bcd993a3144647813118b12c5e58b8c7e979332947cb8df2978b17bc2fb85fb0fed0b4e25b82d2816b02d40e34bc19fb218cc59f42eb859a0baa5dec34d1bc92ee67ea8be705ce32823dac7b5207119564b9890b140227fc32a88b08ce3265446e8a3515c219c456f4b1d9e5e18cc1594819963a20625b6c1b521e617bc10c44d396da134a5d5c5790a25246648c81fd12912e9e1ec888c97432154918438595da0e145714b9d8c1a162a2bcc57903e52e4e5c98b5c8f2301343c84b998f5206524f7c05f13dd2e4e59381d516a12e2615a8dbe970b42546c585c31b052e0630491d8902b205456d4b5f895e2d7a5bfd0ed221222325b6ce7304d52d961fb82e096c7023c08d4b618e62162a3f2c51909ae1f920ddce3f03760862523c40303f6081c1be8a4686c70d8c6a94b5f88a63a047374b2590d643a41c4884c95b741340f242f190862c4a0f3c7d905e2079a426cf4b15b511ee23d884c96472c945914b57972e466c0a84b559c0a0d7c70f4b53908a29d410289c89697144c201838707164244554417382e606520f3c1e70fb12d0e6348f971aad2d067c5887a967f140404981948afb333c757857d03e5130622e849e897b12f426085ea967b460c74f8b328fe31fc46034b3b83c234fa595c59916552ce67b58b2d9cda18cc1ba4b2b8eea19a2594d1e7159a466c0a64b25a1be31cc0ee8ca4964731946a181e11afd20c64188d4e958f24a4563848915b52c7e4b18a93044629824e1c22513852b6e56d822b14b5217e21e885f139d1f36185830507561f3258eca69046224fa490ca75091229ca435c86b16ae248258dc3bf15452c5e1528c96962b08a452b4ac7925212247a5486b84622482170c86b158e0b82589cddd1f2e3252044c08912c52c2670f8d131c1a04c469b4aff95fe272c1188906960b2c146434b019602366a582cc8306923202580c3550692364a57fc22f046624ba574cd2d1bca374c0988d0e95b73d2c49e4ac785ce2c02522d1d507e128c618e829a945b0fdc8f08914876f03841db481b88523c320e2c5fb0bda168a05ac0b510360712513c7d9091a12244f048839bfe220a50bceb51daa460a4fccc7f205a2f924eec1df142912fe0a385a4897712ec25f446789c2119a170cc1305c2373a16ecddf05ba383a4d9c91f23ad264e214901a885f250c2174979891a122c55549678bba3e8a4b0cc6d1faa355c2c18d5a85bb0b74619495f8c163eca4a8c57d1ef1250e219842b0941073e21a81ce86970d2c71d49278462292a492cd951f2e31ca490c925044a24ca48acded1f2e328246cc48b091a25b245dcddb1f2e324a242c485063d220e55b8489156922064aa848912ad21fe570848915bd111e736853b088d1bce540823112ad028621d80a0808b1bcc72b804490fb07847cb43a187820e82320c2290c811eee23e87ba837b16d40de487b82423aca43cc0291fdd135600d84d48eb30bd43ac42158a7208522d9c2af23a103762d980dc88f704f423d467b823a19ea3d6c2310f5921de119923690eb182c79f4873878e43022a2c60b0a8903d64de89eb01ea241a438ca810a8e29e2437c85507c2258a2eace71028e175220cc01b0831100e2018a1d03fe2a5a412c8250609207640e8c9290c7218c1178231122121b600d844290d7383461882dd1bb921a64348845040a2a02434c8451395219e119893c90c72754119893890bf08cc49941bd837a08623a8cb8f053e2d92156c4910c2e0ab43a842eb85d62c22113c01b0109088642f822113aa089c52b4221844208b44e1485f92720884493485d8c0615242c6485ba45629d41c48a6a901708ac4dd44198832202a42cc97f027e285a42bc05102e9215620483d510a90b361c3838d059921561e891e090a73eec8bb47f78fee101a428c22b01e9213e62b8c91191a313c0988c70859f014c167484d8f32053a422c201040e1f622ffc5ff18ba31040ab8c768bff21140ac815319bd0d062ff834081b7036c222484b9b52367414f8d909093054c59a48478f6e014c222480388a2454c26942c1959a0b0235bd007067e200a23dcb4508f5111e35b8446908b33240aa8d46891f006c06a80fe842b085405a81ca8257112c095848e9087045c5748add078e254a41ec7750aad20be558882f156d))))) (q (q (q (ReplayFast.packedGroup 6 0x2b342bc80f504f220f207ac1cd03ca02fc3da83f7043e1d2420185ff12c220c437940a1a10203d4006c01b0fca46140d28243009e05e4006826108c2475c4c990ff206e12d42f582b31dc6028401781730ab1098640480bd037f2c743cd400d80361f948c281a5009e05f414e8575243e07c48c08145001a078c1fb81cd0036168422d850912560bc207ad05101e906e60ab8c96825347e4419815905b9037627084d90af206e425f404f837e037475b8197009e138426c84df05ae131c14e801b0ab604a42358f7b039e0a3c2bc8b7f136a1f640f3901f0a8e2f22094c0dd009e137c12885e902fa065c11e84e100360984094870f120214cc825831884c303740df804f0ab609442f2817d1d6e08f40bc801b04c22f8c0eb835284c3156c27084d905ae0a743fb82b91202245410f8b2304c210043f682330fcd0ae63fb82d7053a0bcc3c082b302261eec10e85791fae3d8c0f38ae8837f461406ec0dd0ab6037402784df02f2069427084d9003606fc240846b1d92073c1478b3f0af23b745bf87c122b2407c1b141bf81ba013c26f817d09c2136400d81bf082e240435e81d7101a1f642d887c10b0506fe0d2824305ae0a7417c82b3037e1d94060818f0afa02c43e081d70a71037600d817d02f2013c26f81a5057203744808d01179e14c476981ab1a522d9206ecd0105e603745e742b983ba006c0be804f09be13640d28d010b42194415c89010b620ac416b829d16250ae617980dd837e0fc406e80c0837f090c05d80fb16c5013e027801b037e146c28a85190fca09e440041bf9366013a050c31d1a660a6a027c0a102fa146c26e819b09ae068428a85190836006c27791cd159a15e401c87c1009e3f5c5bf81d7047e14d2027d0810fb22dcc0278583091e16c2027c3c30f020d2c0278363037d0a2e1458484837f47e44f340a1937a46142ce80a1034a26f40be829d003642042d088090572126481b81bf16fe0b8445d89e722722c4a0dfc1bf243d16762ce81a4837f15d40f8876b028a06fc849459d937a006c68087f107ed06fe0df859c878b2c541e883c514150da63088f32850718643c54173811605ca09bc13706d1095e12b8282896704dc259420b83aa082a2eac5d5199d20565848daa8e4f1c9c1e88bea8a23144440a83ae8caf139c2748656962b2c544ff433f867e479c3da47ff96761ffa5bfd02103ad2cee1468a2c8263342c6b08d3f1ace04c468d41c38162070a29ccc611f2e353a0e1d0210a72070a3e8c355193d0b4e16987d123f527be1448dbe81eb26f405f80f4879704f45a283ca937b07743ec91f306e1240607f803901a9214604787808ffb272c11289bc8fe300e400647578072008a32ac5e71789110609288ac83bb110491681dd03be31c21a9c3710fb109863ab8c0081eb02844c9826102f20d4c0cb8bf5098e09442f385e51ef207cc810821903ae03d43ec86550ff903d684981d70fb21ff442880f513de1a942448f3a84c30d4c13087f088af32547178c3108ae387a3f8c0a1132605e41a98197003609442f380391ef206ec0f98ada8eaf38bc0ee8daa86e344041b8910289c70f5c80844639dda42f45cc4441a45a2cec6304353a1020d4a1b8c5870b1238ca1a9c1a508822fd41b8817906a60fdc5c6853701120d8c42f8d4486e3118c2208bf502f202848f983f706e23b7410f885f10de36f40ac8c7488c711045fa817d0f8202848f9902103ae1f643f887e716fe218c57f83d500be1d5c481444197ea006c0f280b1181a06e4271846308820692271cbf5181a138c0f281b506a747cc1fb835310de21ac6a244e3834a2fd40f28c0d037202c400d890108c61106220808f1326188c2718179096613ea480cc0d17ea07940da81cd053a47cc1fb835310de21ac63a8159120130360d29081181a07345fa80a123e60fdc56d8167171a14dc0448d751af6319c6aa90451b0130360d2840321022fd405083f715b6087c603c1670a6d300e09290b09803314c6a2465587121952284c993206e14225fdc5f70f35160e6c28d7b0b0636025faceb723e62fd45fd841697eb006c0d885ed007202f45fa8bb897f703041fa80b123aa075c0d587e70fb12fd6070811b011e0692283c60b0a0d2fbe10381ff11710dc61b88e7090cf219c3ec4bb987ea105a27ecdab0fce1fb21a6ce23185e36a41a680eb0e4d0a66730831b09fa0a625b2c5b11b552bc6016803c81230c7456680908b3b3484011434d9c4638a41a68e1c877b16741de8d9493df244c1f089ee922b16c40f38914945b023418f495f87e20c0a3ffc023011a1ffa455cabf09122b02279c4f306f12146459888710a222aa495c2d7206e2d92493c033012923a683f8aea8b632fbc2d847ef846608a449547ed8fde0f7c3f647fd8fb225d44888a1113d6257c45945339d1e1d943fe80c0869714cc1a5486d81fe30f442b43c390da0fda08bc0690045022608b83c30111024618d8319012244c23b8caf111d22a443b88b028e930fdc4378bb9145908263a48209124d2fc611e823f03550826104822b0e912f5e5398231128d2f3613d8b3290cf08bc433490198ee3f546cc41ab835608cc480480b88b61cfa0d5c1ab10162402325c4ed0e110236046864a81eb2f5c07a4bbd863e02348fd4bb9977237b2574c925179a3e5c57449c18ff60dec4e882251381) (q (ReplayFast.packedGroup 6 0x17ec11e8037017a02cc051837722fa106c3e08b9303cd045601b84fd00ea09046b28bb520ae17d42fe85ed0bf605f40bb801b004600e401783791f9a04543ac902b069a1314156851e822b17d408a83b30036008c0178b450bfa17b4516851f203e2e3c59a830108b20b54254815316922d745a8820b16dd13f622080f901761ddc25944c7970a352c6a285bf1a910d0e0138342897f00b409b42178176035c11f82170966046c0238c548967006c21f42178176006c25f84c70966085a263c0bf017608fc4284217817e070c34d8037009a02520e1c0d70386085a25fc0bb01ae08fc01b801b243e1edc3cc808f011a1fa47bd8ed91fb912ce046869a894320e441d449980b2026a235c1d51f2d11a62578e7d1ce9111674f887488630dec19283bb06ce3bf2200c037111d0dce03e83638c1a0e345c5435386a6439c497435384624792020c453004a076c020865b1cdd0d3e5de8fe2869b106c06d4341806e0abc8ad4065805a1c5201ec03700790106020866b0c7240bc11580648607278c2ae83c90a5e0dda175c17710850b7625282cd806e0032160c60f0b19037e8a5914f01bd0a6627584ed133d09e676d821e844f033c7a041c58b161cec36e868906e5066616e878482671f341828e9d080d04c66d28d551aea0d1c6bd40ef813e01dc18f40db85d62aec1668b0c814b1e543da40a3802600f204ac02b0129021608e805f01dd00ee2ef8ffe806f068c0288037017e021401d82790ebe19a2042c037047e090402880bf1ec608f40d1803b0faa12943e08b7316a22df43ec81d9164d018650084d113cd00fe4f5803f1f36272a01bc0a5006e014405d8061091d01c61c587d880c3089c5334051834601442f68b45176a06c403884810076407c3af84a5171e1f5422e913322ee3b74030875102a62072030cb450482090c11e85f310b201841bd8347145607ec5b7407180a217b40d88bb5048208f401d81c516962da2033c46b069e2c12028c19900a2068c01b803b1ef61d7c4a18353094a487c26380bd088a021424c811b08d2036c0298299069a2b6c2aa85bd0bd5018655e899114521e9c5354051833200ec01b806104ea09dc8b680710862028c028406180ce00dc3de80a302623efc25980610236014c00d88228263019c05280a30f7a067c01d811b0582006c099803b006e068c411846900a639846eb83f106060b840448a3d11063602033c4c7033e00ec01b84a100ce340476c801b104638fc10484690e9e0fc46d540678076131c250803700ce09d413b916d00e210c4028c823023601440bf40678076131c0cf84a1039a00dc033801b1046046c0f1846900a601448fa84ef0a2604c2033c03b098e068c0cf84a1039a00dc08d80bd097e479c2ca8797108e3b74033846901b60d0420081cd043e0fd410482d7124a11ac7cb8b00868347e41b18341168513be0f7895103e112fe263803b0346067c2508513003611a48fa8363097d131e0518764826700ec78e842900763e6478e90cd086610d409987f6897f29ac4c88941068228a408f87c6896700ec7cc8f1d219a10d424c44a1817a089a24cc1331a6512162af85a088d71f445824463a25231fa22bceef0b2511065a2884916d110e600d84b088032b041038a6a87872c8410081f914390ebe46c89490912251a1a9c439086212821a0d137115504ce2348340806b04cc01a8022869b140c867434b8ede07ca19fc15319d10b3e1d682ce81bf037c8a5433b9b7e015459f42f195da21d456a42dd890e45e215cc9791241037e65381531a05036e06f80da8537438c49e4261845e442a108c547220906fe0098b3a83771fd4608417391c20e0c46f41498882275207ac0cd042103761208bf10f822d72050c37103ba1f6202bc4b31019013e05d83ca807f00fc4ff83db13d500fe1ea83d113cd003600684e109b2137c00d803f009e3adc0d88d01082e06942f68827207a0bcc17c87f708d628c2027c03f001a138402781cd02fa05e400d80a1104e155c81e8fd308d614ac2ca8377017a02fc02b819704a205342f487ff05360be417787df0bfe2054427872701d61f0a02bc04f001a138401f80a11fa602fc2ab852b207a0ddc0bc8ed3104e11ac26f81cd098e006c0d28623048620f4280829b05f20bbc3ef8056814300fc00684e109b2137c02781cd02f2131c00d91850aaa154c0d28493051e13fc76c87a90516065423e814905660be417780bf1e3606ec19d81e300af2054098884f0e4e0f340ac83df01421dc201fc00d09be013c0bc801b03ca02f401f8eb70362105c0d285e905f203740df403f81ea013c05f81e5001a138426c84df039a05f40bc803f05f20bbc02b819704a20cfc2f2901f075e0d341b887ed1c5e387c1a4845680af05e4027800d09be138407a81a508c605e402781e50036003426f81a501ba1ed40be84d909c203d401f82ef05f214443d48243017a02fc01c811b0046037c27e8b25069900fe05e80bf03ca006c01c8023007e069419f823d04a21fdc2f48d210ffe015c7bd81cf0af22b6a02bc2b3159a15e456d8435053500fe05e80230f5200fc02b895e81eb013c05e81e5001a137c0bc801b230a168440481a509261e6c06e8ee2814321ac49490e911160f44906400d809e05f40bc829d0036420400680a10a3613740cd84d70342145428c841b0566) (ReplayFast.packedGroup 6 0x5f4012800d1ee62cdc5db811906aa2e4208cd1b30cba1b8c0f0800d07fa0fe45c88fd5054a0e442c0858702322de2012c2d702f22c645a68b37170600948d986590cba397431d91a90a422e941798bba85430a8482142a388a24162125c2db2355073e36086e5062a17741cf412d86c604b424b89f902a61284672412d825a00dc00d81bf04960a8c00e8251094a073c2f385e5055e00e41df837908b6123c2fc8edd20c10a8e05f88688497085c8c2812d06c600dc05f81a504c2126c1a0884b103d04b61b1803704960074096845b017e05fc43485f5054504b61b1803708b604b2151c2d50036312483783bf103e4884151829f054a054c67743bf8072110a125c037034a09442f381f304950d8e82481b8849740640dc4243841638c20f4ca51139e08944df41198a3204620dfc037083602ec20b80fb048606b6047811a8273179c0d8412d84960b52061c6910e3e1a3c33f86630916184c28590010a1e057c0ae8453021a01e42ef84ab027207a406181ad025903be0779185130a182401b88a3024606fc0778363081a093c1df86930c8e05044ce84071012457207ec75f0ade03f2203c5970cd211742cc852d2372101a206c98501de07ec4bd8f7b243d0efe1b189850c1200dc451812301de01bc12786930d1a191c3948141133a13e41df853d0afa169c20680bf11f1103630480ef0462172c1dc83d9200a26921dfc98506c60efc0778087017e26947d488f8877f182401b88a3024603bc2ba85730b2e25ec4d081fb049e1a3c33f8f0b034e07921b1c037037e03bc0378fbf0b420d8c4b98553077e179c2b8868503490efe01b83bf01dd0d8e01b8985132203bc1008363077f41bc0d243638b42471c91090a4869b15c472341bf806e06fc0d2918501dd06fe077861709360b3441485a281df06fc28681bf01de106c4d240ef86c603bc3ad899481df06fc0778363006e26a430788a300de0fb41c189a1069a0fcc4ce4363837e0d8c28641bf837e02221b1c207135106fe75b81bf134909562fc8558837f269c12885e70bd206fc1dc83d907aa0efc47c89950f3a268a0dfc9a9091200dc451812501de01bc598920d133a3b1c4d083831fe606fc8bd81ff0a7a17044bd87e71eea07ca077c037114603bc4ce807f132226a412a89a5006e228c092836284ab26a407780371d6e106c4c28207081903be4d4899101de0e344d2841b006e06944d4899101de0e3475b89a481df26444d487af0f6600dc4518629134a18340928ff70df21bec35886450e3e03bc4d3848720da328c8bd809b2146113c12a86990a7e195a077c4f70c5226944c88037114626a43068ff70df6191409287b104f603ba314c6290836269a314c6291d6e2612314c037114626444d4820703310cde01183370fc117f63028ff08a9328042a48b0a8bf70334106440d930a269c4ce840d11450b5616a883a89432fcc1748cfc85ab128416a4441999a06e60dc815302b233ea0dcc1b9188d092e12584410bf60ba46548157189917ee5f4815717c1092e3c482e9049511060a9815917ee0ba4683405188820142259c441096517e622087d28beb11043c84133888204ca169c44105a511ee220847a8be7110459544bd888212f225dc441097517b622088228bd711043cc45e388821e1a2edc4410f0116f6220877a8b6311043ba459f88821dca2cec4410ec9166e2208fa48b2b11043b04583888217e22bec4410bd5157e220859a880f1104203411b8882046a0c8c19118491456017871480432c0c54a802112c90b860f186bc850b0f640908f831d4e4862139c4410f2205d20fac1f31479034e0d1800d01a611040d180fb0ee5034e0be80ff0882068c00684dd09be09cc26b81a101a6036406b8d5901f2145428d82e1017e09845ac828503ea36aa21fc441087d00ee8938487007514d608e811f0a6700dc462451f8882176a0eac2c3064104ee0ea813a83eb34946d38d9118e207d46d0451197ce1af2286c1a11309142653c84d1152908ee11d864a806b02e401a425984b2010c3144503806e0baa18dc08d0635135611c856b1edd134e1c19154877b00dc14e915b07791316755867d1cf112a651784db14b91276305879e8417082c16b8497806e116a028c77700a1082e1058c32802300443c943c788a21432113c3c7044d005600a8b3a88b700443d2445980221dda1f7c127006e300a1dbc245148d0ece22884d280a3014403a439b8b5a0efc1cd434d89ee0a3c8de82891d8e470440382c50efa195426a84971051098613087fc867f08e4301856b0bc50ce6383858c8607003419c4301813e3b5433b42d5867e3212156cba110dd0a5e304860514fd090e75b81a484833b647df84c4847f137c7b9423d805a00f2105c2e31c1d079e1f083d51289046622d8993093904561ba8377052e17dc8d640fd8c2e167a06ecd33060500460088243047a0222008c119203e17b40be80110a0a08fc12085fb047a01645c7872d166a3ac42cf8fd703ca18b43e080dd0fb2196c5bd80fd17a61c4c08a41198bda05f441641158a1a0b942df8e75175a2f6c5a74011806e00445a2813d0bfa04642f6823d05d605f428f4011806e0d044038010811300dc0d24011847a090c0d28fcd003609046b285f509fa079c08a801100d6012c20d83b7166a2d141f7808902a62dd20f3cbb50482))) (q (ReplayFast.packedGroup 6 0x99c4a78235006e223c308921d12460d4c12485af22361a4c34586c700160d8459942a3854209b44aa8037111e04940cb88f70c6a215478a426d834209b449781a3111e0a840cd876d11ed09b6151894b125e255c0d1826d060624fa136c2a112ae0e04136894e8547068c44782a1125e255c151893f0496253c15d82a507d90aee0fd917d0aea246a152c37b12990a8e03f86151f2a1a841c081fd129d0a864ab8d0112a50a1e44789550c260fcc4a542818706396a0cec93f1d6e254c01b888f033a0a044aa419d824a06741b988f68503183401b888f071a3fdc37d871f090e3a4c13fc19711ed07f6122824b127e09b44ab819903fa080c4a9891b120e0e342bf90f306a6446a136c2450496094e2b9815122ed092e125892e81730684137895700720a3c00d8253029e39645ab8b2d01720abc2ac8e71011e0dc484381b50bc5094e4aa826f12ae333c48d825303fe23dc262813f0cc24802129c26d12aa09bc01b888f1d6e094c317895284df473c429861a84db00dc4478039003601dc03f859b12960384144833a84a7255c01b888f0072006c1dc872112a604940d08955110220d44a5828922762d5c48d8e5f11ee024c6df8b3f0b36038402a424b8496081c4ab825304d9092e01b888f0496252c1b291cf12a6255c89583ec8333106c1038955006e223c125894b06ca24fc0cc838b129909b64aa8d0104cf00dc44782670e021a543c28037111e0914309916306a62bfc90e81fb1235099e01b888f22ee09ec4a9826d1296473c133893e84db048c309807f09d62ccc59e8b770d921a542e2916284cf04d41c3894c8497048c03f83f31d6a17442eb863f12ae1b047e291768483106c4a9423b99aa36220aaccbd02aa347a048c09107560eb423d41e38bea078622c8185801a05fa0a8c03700360ddc01782fb0ab104ee86c8676823309042aa4115905e0e141c0838d15cd01c60388810820f14b4295859481bb393c72d4001800208ea056c001067d01d600084d48093000419c40478002404a019c0010e95009600087088017000438240098bd60542002d16d04ea09dc8b88306800711742d883a280032edc001800117222ea4012400180022e7a001c003000a02b400d80b30002011c0118033173d00160568025006e006c80e8001000a012407c80e10752004403a81cd05ae00bc5978ba306a22852002c0250a5e166c76e4003800602b40008025000a0a745df8b9f08e600bc2d981150036117481484b101b9001659b802917620ff41fc8347071e0fec1fe86df0dc21b2c34f832d084209b2001cb3700520a9422580ad07fa0fe401b845b05ae09ac34f86e1071e0e541a3858916e100060008bbf00062edc14f83fd07f20a8435586e116d616241ca400380162e42000c0050006002c0568b91176e2f0c228829f00022e9417a8bbb06a20782001c2d7001602b41ff83fb07fa0bfc17b8b91176e2eec5d2829f06a2000c20f841d05761b4413f400387fe0fec1fe800305ce0a0400482bc800b009408380050a5e2f0c28c82cd23d6264c226845d23160d8c1d14005800a2ec2083c0051762002c012852f17222edc14f8001174a002c5c8801b04f600948e285990b2e34041bc84bb0ca2041a000c3ff07fa114416d824b0006397414086990001002e00591c70049002e056802508ca0a741588bbf208640fc7298e4d0d522f0c16b8391174900165db8005068a061419a813a800b00145c8800b0d9e1aec01280ad20822eec23283ff207e393408c8bc2830b1b3c35d8005015a00941ff8b9105fa41042328bc31776393408cd0831749002e002802507fe0fec1fe832f065a002c21282870d561b8417183fd07f20e3a002c3ff07f60ff45db8347053e0614197832d000a04620c2c3ff07fa1b3431586a70d3e09fc140841d162104ee056802516b62eec0f190ca8233002c21083130501043e0df8e8e820f0ff41fc8ac307fa0fe4571826715f503ae0f185310a2102b6176802501d602b45ad853103c60bcc3348bbe81d70bb40878bc308a203ac58c8027004a0a8c0c28699174a1b2c0838b5b066a09ba083c0250a62041c5df81e30cd1041e59b815916d502b658c810f178603ac01282ed08a2046405380ad17620e945d281070309046658c810f178603ac0128b8305da0ba42288b37027611ac32c81070d960464137d03b176104661fd83fd2349043e01282ed07f60ff45ec8b5b1706043c5d880ad04de0cbc36a865f0231043e075801b004a1184297901d05de40f41d3810f177d09be1768347176d04665b58411166d03ae5c1839f17760bb4132811916320fec1fc80eb04de0f8a1cfcbbb05da0d445db42ef85da112c0128b1905de2e940c282f3854a2eda177c2f3096e2ebc00c83a485db009417682e3853a471c5c84107974a2cdc1718106821f11342be410787fe416c72e87110d7e18f42f08107021e176422987d71f8e39ea176cb19004a0bb45d48b9085db2e7c0128b911ca60b5c80f8bbf20861aa435d82ef23522f0c5d282ed177617145c143358a5202b419a43918d7646aa1b1c4b50af907861ff83fd07f20a7c1c786df0dc2189434f81e0804b00945e18bc70b822e0a137c6f10d3e09bc59b42ef85ae0bbc8d48ba485cf0ffc1fe86b91cba1a9c34c81e196220a0208ccb1917760b9c5c8402582fa2c645c18bc7006e) (q (ReplayFast.packedGroup 6 0x12c422c827082e304e41bc416d80ca11020a6c039025b006c2ac4117800a0a02089c4ef2031041e17f830481f711d40d2818b04f102c605880c1800a030207ccf2d17bd03de785868109a503ae13682ac81af047402f82d281ab081c2448779049e177c8e540bb8e8603dc7b340b782d2078205ac3231a65018636e864706d60434081809c80ab13b4339871f1d8a03c488f404fa1f20892026c2671b61010e81284f5175500fe1c18e1b1dde134a008cf11020e3c3a002c037000a0044006801c802300fc00d80bb0022044c2c18116807f006c05d8011022605fc026843e802300140cb80bf0022046c06c80fb016a02fc002803f06963d8c0d09185037e215c8f889e303ae0f1406f403f800a02d405d80bf009e05fc0cb8273086605343b79204800b001402780d7005a123a002c03f000a035c01b804300aa05f462a81a5032a11bc2204055817602fc01b81a5011e0042021c03f000a02fc01b859f0226034c008403f800a00dc27e8184800b02ec00d80b7035a035401c803722b602dc05d81ad01b203e40218055037e035c0cd831d02f200148e387451fd203ac05a80bf06ea1c2c6948061138200fa021c005238e02ec05b81ad01ae03e40bc830a800b02dc05d80d702d206b407c80d900360354021812d00720012096c0371fb20a348ad4043817602dc0d680d7037e03e406c8179016a02fc073830b1d6201543a2826105be302c6d18d9700862b1c1a140b782ee02fc06b886d02da247c05a843b212603fc05b80d90856123c5ea81bf03ae0f1401c827706161d1410f812d101d05b60bd84b910d9035e01b80fb01ae00342cf40d7817e02ec81580fb02fe006c06b8171087d035e05f80bb205605fc05a818d0bb502d605a80d70176006c0b682511a4210fa05ac0d7017602fc047910d0ea61edc2da80b482db00dc0d280d3017602fc0b681c302fd05b606b80bb02d9070e0e183cb03dd08964eb822513890a86093812511a507be05d80bf03de0a840f9433f885a0cfa16dc34705b50cee3058968851710a414540fd893603f211fc2cd047d00560098014825f04bc23440a18b420282145c435051506d60da81ee812b025408d423b84760ec419d433f887614c4406433b906e32aa19cc4d107b60cd64b38f5882e705cc47242d389a217f2078c16101e109e60bf81851de90156169805502fd09b61ed886e83d3047c091888682df16c45e7410f93a63e2448140fd807a14642c1833501fa043c05f803d005a487c56d81e501c6450c0bf410f866a03f401b816f203e00f4016921f0056456c8bb858301463a3c2ed810f01ae09e4136918513fe273c1e189e703d21d1a19ac03d0b06146424a84910c2e165c19a843b097a12ec20c85cd017e247a19ac4910c2e006c197c517000505be01e80370b06146417d901f0922185c00d832f02de165c0fe84bb09ee20920b7c32f0a32125430b801b02de130c0bf432f8a32407c182432d8a4a0d241af825a863f00dc4754053811a008c0298e608627006c4048e61063e17e401792210b6615641bb4307885210d424243038bf212c2180c03722b90bfe805805380a6046a01acccf006a0de2114c1bf1771083630491d30b8d06a62d781a904520832179c5df0a0d025e5668477063d01a603482cd05e501a617f82f30072407c04b882922fa156c00d87e705de008c060806904e317d40bf409785e6407c00d80970bfe0c0413880a113c6206c2ae83c91dc614c40f843019ca6028204bc2f3007200dc80f85a1230a119472981a50bfe168401b818b030a1214907806b012e3b8a17fc1e305e50bf66d68c7102b234fa0f1c039006e006c0f184b085ef3efc23f42f3a03e00dc57885fe85df02f4058905c803b00748c283eb094a0bb6016844085cf07fc25442e383fe3fca0a8c15106f105b60b684b285b70a7c4dc8f2b10f10af601c87be8577142c76a8bde854b0fbc291893885473b946b442a18bce17bc2fb8fdd0b790a1e8c282ea85033a3c01e4011802205fa05bc0b7216901864f389f100c238444fe427f8c0e1052136c1cd22cd09265f7824884cf36bc2df8daa84970494180424991a607ec45f42418ac6002a0f5c13f0e6e177c0f541fd8b2e12ec001419d9c5a1704717419999f2060e0a98c92817302e40ce892f0306254c0cc83ec833b06840ce41838836067205cc19d0172253c0c183830481067605c894f030606740c18581110225540cc80b9129e15a42c9873b0e7a1bf434a81fd125e092444782811d6e254a124c9550332060c05c894f0ad2160444085930e7a1a540fe819f125d07f60cc8785080106761bf894c833306744aa8199125e02e44a781830b0200dc44788811d6e254c1c1920704fd06761248199840e060a05cc19d125e07f40c180b9127e06644a9819d1f6e24ba0ccc183033a0664497419d817206740c14249834224ba05cc0b90495060e150826d12aa10244ab82a3125e099c4a782490306246c2b681fb08261a3c345867f1d563fd4741813d11ee2cfc0b383531a7d060e4ab826d12aa0a8420482a3125e099c4a781830402241c90e83530b6e25320c1c95704da25541508409054624bc133894f006e223c152818284930a8c4978037050e092448d428784da07ec1434249806e09b44a582a3125e09244838201050d09264ab826d12aa13ac1508409125e) (ReplayFast.packedGroup 6 0x8401f8a6111d6258c90d86930c9e033458f812301da258c01f8a61230a2a4c01088eb24361a2c3418df7034e16bc58f812301e22e0429e81e481e301644b1803f14c24614549802124361a2c34180f1041d015677f8a40807f00fc01091850036015407782bd1f6a031e2dc8ed8817704f400f40559526184c10b896311d6270c3a18ee10d22016402a403f957a00848c28a930c2623ac091816509161e340778af3003e04f43e2820103f627fc90e8a40804300fc8c28b0b004215242ad8021140208146b8403f806e23b40028965023a2a540108a01045a080412386930dfa00fc58380bb031a2c0a05dc03f006e23b40028965023a2a540108a01045a080412386930c8e03ec5838615037600247ae833101dd00fe01b88ed000a259408e8a95004228041168201027e00fc08e8bd1048d00fe00481b1082e18641f28549026100860a5810915fa031c09c8b0b03fe00fc0028965152a1d0c347867f006e23b43458eab03d603bc7fa81431e161a3439486830d26193c09f82310c0621940108b8d14c616bc336820f039206bc746812e8043052c09c8b0b03fe042457e803f000a259454a87430d1e19fc7fa81430d261a2401b813f046223b408e8861160600847b38f890176083402f84ac807f3adc0848afd02722c2c0a581ff0c0600dc476800512ca047458381c107b20e0c01f8abf01ee2d0429e800d034e298c52284c68213052c09c8b0b006e23b400d8109160e07040bd8abe821304e4585814b0c0600144b2803711da3adc54a813f04621d0c347868b0cfe3aac33d81ff021203240f5859b0f5203ba0a5ca430296136c5318139161600144b28eb7032e094458385e7168207cc1c18b2915f9052e09f800512ca2a54521803711da04740a58a630f562db20a5c7430d26193c00b413f800a259454a87430d26191c01b88ed07b20f841e68b0700122c0c507814115e904e609c9185152904e66808b07000a3ea44b24131841a2c0a07dc8ed1d6a2bd2061c5d30bba143a05dc0bb1f120e647d040979e2a1bec32281251d69025628e832e803f059c59f4009812a29e40048aaf006e2374091809715ba185400f819b15be122c3c68ad101263f6413d870d07022b64149883f0a3e3ea405c401f80122abc077876d06620e0400f8ad923ce28d204bc095006e062404b8a35006e237404a8a7900122abc680818502462b845cd86930c8e0504568848d0d221c7c34586830c1e1f1409e81bf033614040498b3f15be0bac3db816102f2059c89280c902e63d5c52f4097806e237404a8a7900122abc680818502462b845cd86930c8e0504568848d0d1e198c0af860f0f8a04f40df8841027e03bc20d8b3f15be12940288179018609d40b98a151b3102560048aaf033e06840cb88dd15be03bc00280b9023a3ce2004c00914f202540cb80ef006e237456e81250c6a00147c180b8812b002475b8a78801300dc46e883f048a048c04b8ae1030a2e6c3458683012a106c0df8adf10fe069405c907715a21404049841704520c7414583ad05960024743816102ce083c52f40979a02025656e8fa9000a02e2001c0030b323d3a004c18f0f6e0022018c14b0062025a045c30b060a3c642b083ad0592025200ccacd0c663dac2ea8e6c8027125c0098eb7006e069400c8169011634040d885e901f6065200cc0131d6e00dc0d2801b003200b40c785ec80330064009904902623a5409c81bf017104c609882af00263adc01b81a51fb20b4468091f08273039c0098eb7006e069400c90491d2a05cc69f8eb71a0204e40fa41739fb60d4a098c0131a021292009c4970026006601b800d085d004e00990490eaa00141fb401380260d0401b8131033205cc00c8fd90ce105ce260847108ba3bb40f940198026117401b801b068206648f884f3094a14f424081c7038623a40b9801903fe182c2b5858d0e721c7c43a82f1024a089200ccaed00322b5a0e1c1c31ad1089656982e315ad071e11288bc833304c41a0803709022b7456f88dd00322b447ec8f7b01de487c72f8a34826304c40e681990682412400283f7055a38146ee8c95053e3e5a098c19900260d0401b801b2092120478791770cd20cfc297800501720fdc15681c716aa04c40fc8a368027004c0ccc1991ad1004e00981cd0682412401b848104c2092c14e875f094a00f42c09177103a00b476e815319ee33fc672852506921d72125c0130682412401b8481049644e4133802b007212941898aad156a2acc59888d484cf001405c8013017a0d0401b801b09020c0c18d826711b623848d188e284cf006c0098341017a0c0c18d90492272001405c8481023a099c5758ad5106a45fc576918514f9099e1bd838904ce2cc4572917715dd099e569917715ad092e05e801b0495098605e801b1a9e35746b88355053e092e56e8adf11ba2abc00c803915a20c0c18d4225947628e400c8a3283df13b403e824a803301fc275824a80270d0401b8481002607bc00c80c083df00f400d83bf0172071c0f0c13703ad071e4f589ed115e279c8d18fc113ca3f644b84013807200b40098341006e1d7c25291771012487c8ae81c703ae27ac4f688af13b627a469789e4833306640e1d01f1bb60a746498bb30d46197c2088da8833300f40168198835b059c5b6418d823e0f045ee4185840e2b820bdc2cd0072)))) (q (q (ReplayFast.packedGroup 6 0x151c3c782e682272b3c10280fb9d6e2b3c0108547000a251c565838902422e54615878f20d2158c4f08a5d21e628ba072c019003a0692051c0fb03fe081c50d409187ca3baa045c029006e028c013803d005a022c00e81a502ce1e6c2f88218811700f40168037004e028c0458091094a1102048c037004e202408a408b806e456c01e802b000a039488b859f05f6009c025808b128605d2045c16b02f205dc412404b85da00f2014c03701460bec0138005026e456c2cf802d0052012c00e81a5012205ac08981cb0ebe022a089d21f025212942334091800a1e6c0cb8809094a022e3de8090809700dc013801d042606943cd85f7101207cc25287bd06e2144c53a8949046234fa014c0271aca421c1a581f304262fec0d240278052009c00c83410116001409f81dd0096014431682d70cb63e5c50a871302d20d540898e268097068c0138177003200a41a0808b027e09940258505192a326c64c8c4f192620743ac84af06aa118c40141138032068c28283c7009a1d64131408b812a00a2025c019077200a404a804c8053022c64b8dad0052076c6b64029822600640bf808b1c62345464b81a30a0a04fc0148b5f05ae082c172804b04fa38aa089c177004d01360af804c81fb0164055408b8336009c24b806b0902110425f8112804f066c0138095203e3dec09c808b01fa0d0440e816903ba04ac50a41699c520a7c704412b86aa35a40a98cf881fb068c013808b053a03f481282fb203e04e400c82d71d360b4427b915c8117022c013901f0272025400c812b1ae2455c43e8d3e8257022c013901f0272066c7bd80190256077c7cb8153094104ae045802703363dec04a815319fd022e0138019012a0622013c13f0336009c13281830f79009e00c8003004e04fc132902d23fa05648ab40278336000c04580191052141409f80271afa09ac351869d0cbe1c4c0b4819d193231841d983c708463234095861f088216042c290191ef2326c879881a833b00647cb8441039a07740c88f792362206a0b4cc971ada104417e408b80321414001808b004e04fa045c13f1afa09ac34e8713011639d47188c9902b235ba045cc4f1a2a0564685400397ca000c0ce8c32800705a40018019186a17046044003800604fc1328037033e30c40d28eb7000a0fdc00e82cd0115067e6048be5027e067c6178351142a076c5fe419f85ae004c6198be5033b05645fe406f806e028a001c00300de04fc132819d005a00f404a82b2833b04fc5f28c2f0006308414f8c3706aa2ff40ef8fd480df1f0c5f2400397fa2f9400181591865000e5fe8c2f030201bc5f2813f08e63eec00982af063a140416b82c5000630dc1aa89dc81930914002894717ae3e445654085848a039c5eb90d7006e235c02f8f8700fe2ae4567811f048a081c0448b9b01261a4c3278085019203347ec87b714ba18cc00f4085806e235c01083dd0109066602f8fde828b16bc20240df805a10e2069c4e90cdd010e01b851305f6010c0a284388087010c25281b8812308242ff40438a262d4c00c81a30336010c41480d303e643cc17d87dd1ef1010e0cd851316a6006c00c81a30086409422f80bf01be06d417d809102ea153206fc51316a6066c00d804301be11740f681e481bf3dec0f940d38a26006441481f300ca05fa048cb530272073416b8f97017e082463840198a32110400c80df09ee3f6476f82cd09be06840cc834f0a3605e406980910cf21874104881903ce36aa0ccc019053a3dcc3de4129803615e206fc23f09be0b3400c81a30a32034c0be81a10f7a0bec20d90670252206200cc41b0a32034c16684d709ba006426f80eb07ee037a01fc037007d051e01b859e80633f640184057828e015a0c9c0db1ad100962b58024831b2c5c6494189993231c42e08c9a830b09947588451089602547184183959a11020bdc5471fc905ce268833482d3025461b41659b521704714415f8fb606720a5c4d11c59050e0178136827f04e405bd01f003611040168037000a00f409f82e10226063c05b85ec827f00b401e817b0141044e0898440827304e409f8de1059a353c63f815302b233944058dde827331fc09f8de11a9e146409c413f98fe36446a785c11bc6025409cc1591bbd04ce7a88f691e2904c63f1805f123224b2072c0a30b3e0bec072412fa07a155c2958376821313441ea920c81f728fc0fd8a8c812b042407d803708ba04bc39f8095007a1f3c0158286825f042407d8517012a00142be87150056173408d4109868203ec8e38109006e11743e78095007a167c2be859722ee00b40f982151f9a339467c8ced1986311c16d8cf6821304f407d803708ba407c3e780a305f60c0408480fd0afa004c3e68179022b46143cd81a4821303ec22e87cf060200dc17d901f0036409425284f30836117425184710b2a146481287cd05a21b4c08a81831ad103de2b580f681f703ec04ac01b012903ee24d8013059a34042cb85990936124c002801b00720ac407d830506160c0c0fe83f10bf2176c0c982c3026503ee01b801b00d646142f684b1034a064c2f940f785822f2c5cd409588ba209c5c38095093d03c6091811f11310156275805481db01fc2758ea11ed90156305850e807f001401f8a61230a2a4c010896324361a2c34180ed13fe03346fb81a9034e0152076d1851526) (q (ReplayFast.packedGroup 6 0x51e4ad893112ba0a544ac40f987ae03e2099c07b013d04c6002893881132e340444119820a06ec2d687ac821f467486d819481fb00dc05240e584ca1ef206ec26f04a502e601384a4806f051c01b81b08123007c0444037815e17a401b8053849600bc02940378c3218842f38497004e004c0df8417000609d416783f501c200dc017802d1baa1ef40f98130806f18842f380e1075200bc562841b006e004c15940379a02106c0728059006e081c55b4059812203f454080dd14f600241bf841b14fe122411481bf017215a443882970b161ccc3948145149a16ec3988eab00b1037606e810f0afe0542087c0dd012214cc1b28b9714ee09ec07e8a81083629fc2228b3281fb340404840dd801203f4048802700260a0c540838b01ba29a207eca19012203f46808a8081fb07fc6b440dd812206fc05c85350a66106c1b28a7f106a29da047c08f025d02462998a7d024a009c53f861101fa037400d80910bf23e546028a770c6a0c744c040dd802629fc2998a7d024a29a409f82650f7a09ec0178a131f3a29dc5408fbf00a5024653e853314fe037407e809114f60dec00440fd800a02e42af807700120f4c31740dd802629a41048e07027d02460098a7f14fa0294147801b0bea17e40488a811a66168408c80c8812314cc0928489106a07bc53b89ef130101660718533171a08747d38980801b003406e87d8801b01640f5802713ae04cc13d8b330d861b9c07e89d5001a273c002837f13a20244087814983620c8c2f383768123273c002890300b207ac01389d7026609ec59986c30e5205144dd800d06fe27442dd80e30b362e3402c81eb004e275c099827b16661b0438c80fd13aa0c344b7827d0d2e02444e5413381ba03f44ea800d139e1f641bf817113a1037606e80fd801a273c0f580051206047401389d700b213ac03f861107120f4c5bb837b0fb209ec8bb89d0801b059402c81eb004e275c0028903139e05244ea83d302660ad4308807f001a04fc13280fd060905960028903139e05244ea83d300b207ac03f89cb00be18c20a4c9cf1a02156c8548e2881bb34044ea4059939a0374680812f00b200144814059804e01647ec40dd939a03743ec814902ca27541c489ce82cb0d944e8837f139d05263ec8149001a389c712809502c905e67cf8c050bbe115a0a4c0270912275a06ec7d91392009c4eb8487139e156c854828680b307ac4eb817d00be272c13d89d50c22052402c89cd00fe13ac0bc8b7680b3016407380b701b905f64ea89d70c2207ac1ec80aa810f0e0c2b488b7021a021a0bcc3d3139d05be0138a108033006407d415f823a06620a2c22b028904be0138088825306fc02840df9d6e029206ec0a51e31001e0e98006815308ac16c406980d20ef2038c29d00e100d62bf803481433404052402584720092043c0dd0151015e10883ef02be099a00cc325023d0036166800d0142015c00c82cd01be0d3404340df8142006416e40a18142015e2ad809500ae0296166800c80af3efc30c816e801b006400e8089014a02540068fbf02f201bc11e879a801b007406f84e109b20064311812f0252064402b800c825f00740bc812f1ad200640449135048e2f043038f95014504be06d80df014a1384097410185ee0852052c10101be138426c817900320074044822502fa10e40f287a904ee00b401780a5032a04a41ba821f1012100c0c9417d81be028480f808a8203037c17c808a81d7040472d40df803203ac16680df085e168206fc01902fa0b340bc899301d609b40508441044a037a075c019136602fc04a83f701d632546b581591c5502ae745810b015500c63198030850f12947194281840a122424e85df10b9057e091815e810b077452c8b33149d006e00d8756806f00dc04240578036015a078c03701e104c601b813084fb00dc493427980360af2063c01b018d09c601b82a083d300dc0f4426d806e09e2135c01b0605014e00d805284cf00dc15242558036095208cc01b0231098e00d8336829300dc0a4426180361faa125c01b1459023600d808c849300dc4494247806e092211fc037174d08b601b888a844b00dc17d4219803617b210ac01b0aa9084e00d84f8842300dc291420b80361692070c01b01c1082601b915a840700dc5a341fd806e1d9a0fac0370ec507b601b88b083d700dc45641e7806e22ca011c01b0045077601b88c0839700dc44241c9806e22720e3c0371141070e01b889e838300dc45241bb806e239a0dac037118d06be01b88f0835300dc46141a5806e23220d1c03711dd068601b88d0833f00dc45a419d806e22520cdc0371151062601b8886830700dc45c4177806e22320bac037111105a601b889a82bf00dc44b4139806e22fa09bc03711e504ae01b88a6823f00dc4654115806e233a089c03711a5041601b889081f700dc46640e5894a1ef2064c0b30181003601b800d01c9021655b88d515622abc1bf821080c7018c6808085230a018a042c0c914e5018e0108acf000a251c07d8a7300c62b2c1c48bd71dd1018e07d803700c62784042804303490216002894701f629cc0428ab5023e2b3c307802102260f945eb81051591044e07d8005128e00845eb83df1a89018e002894701f629cc0428ab5159e0084101806300da2b2207dceb700422b3c002894715960e2407d811313c2) (ReplayFast.packedGroup 6 0x7440974097967e043a038c02d0bf2008a029c02d0045013e0b386b6801b057c76a88748013013c0048eb700190026027814300e2034c04b8123009e16040a7800904da0084145836521520f7c118874304fa0834349817d0c8e057c03681908013053c3078071012e048c00490d101a900260ae80d3012e013c11887430d261a3434886c70e521c7c029800913d21f243e583df080a05ec2e783651d3204b42ee85a90b56030c266805b00fe271a029c7430d1a1ca434986890462013c0d884170bce0f94029817b1f12189c4fd4053812e1d0c348871f0d1a1ca41188581009e156c06989fd140a42a420283651c52030c02989f282bb01c40698097009e1cac0ae890d06ca24220aec09702461e0a0a7c5690b0201c40a7802105160dfc42290c8829f01c404b804f029e1e1434786930e6a193c0aa890b087a1cac004841707720f9432989fc82ab15a41bf90ba829f1604422412d812e048c13e817313c9049e1918e6c81a7049c0698844824f013c68080970246091402787d901720a7c5cd81bf0d1e1a4c33186470282057409e812f024e24241188dac824f007c0d58dac812f025c069cd01009d025e04b8eb7009d025e00687d900e207a40f690a9001a067c30280d480e306fc027c071009e07b2029c07f0b121742027c09700e203bc0028127009e13b402981250c2245cc06989050cea1c8c39b850f02ae029a093c053024a041e31a8f8281a7014c37e8f8301a5025e0cb809681a701c44854097801a01c404b80051215025e7d48052808f16bc023921923de3a8c74685670aca19ba023c6830c2248642d78df723de011c1158ea30a8a3b5c29380d280e300140388155001a014c0a7804f03123a4409688f5024e3af438086950f0a211437a86e5020e059c5c68537121e34cc486809708620c94484827b17120e6a0aac12d00e200140cb88f4825b014c1e8812c829f0f44029412d80e204b40028188825b013c7f3805280e304b43ec80531f5201c2096c0530242013c1e98ebd0df61c7c0a78295067604b4006414f80a60e240278489029b151c8bd413580be02aa057c56b03fe12242c9404f80a6067c027800d032e0a0c03e80050516049478f8f8280e34614006404f809e1f64029825f0fb204d41c48020809f014c02780711f35013e1228231009e085c145407187a20082029c07100a6003405780dd108902be00681e7024605bc05789eb067227fa057c1e700e20034091816f0c26014c42281fb136e487c09e80af12ea037412686930c8e3ad44fa8f5d000a244400681e702de184c50586ad019e19ea06ec863042e1fea057c4ed079d01c68c2816f03ce01c43ec819712ea01f479b833a80e3079c08e8005122100be09f8265014e00bc05c90a480a7029c4ef805300e235a2029c13f04ca0534057800d00a60a8c4ef40af93be03745038d6906fa00fa029c1e702de12040028911023a1da44fa843709da25d404984e5023602bc029414d83ce0014488816f053a4614006872b0a71050e68087d8825b065c0e440e384ae0db206bc0c1155209c4002893d1f060f6437b8ea501ae005c52d40d7971a094c4c7811301822aa4002893d1f822a5a060c0c114b6094c089806d1502038c06b893c81c7094c03690e115022a5c1ed80d907ce482c71640c1825a038c2dd83e5076a0ad4060821c825b094c54080e30b76044c5c6898f09da01f434b87191d56061c0b0821c8183044c129816102ce263c76286751d561b1c38c8f510d2e2a345078058816713b415b40a798c20a7409f80c9025a0014058859d014e156c04a80c91dfe4614183885f0ff217fa053c29d059a04fc0648039025a030405380b101660a74064813f10f21a643658d691faa050c6bc8d3b05b6409c6af835d055e1eec11d4143853a032409f88790d321b2c6b481d91a3a1494196825b1a320d7415787bb02a904b60e68fd4816704fc13280b304aa04b40608459039a2fe450a40c983c604fc6b48347059a0a7405880c91aee318c68e814d17fe125c16b8142829b3474174814388d63502083c581035646140b2402980d6041a003c13f18c2050c1328007192e0acc0ab8029188d001e04a8006828701940038c61012a06e2014c47d005e053c0c784590431001e0038c9119260af409f8265092e116416b8029103a0d040c64029993631842c3852508aa09a434f87170dc215441c981d702863222003cc93057a04fc1328c9b0166125c63084590b0e008c0a6802d005e00a4623881d000e315a15ec13f19360d546494279863a04ba0b5c16b09f5031e13c80c71f6902267ec812e804f009c0444091804e0242042c0270109018e013806281e3009c0784021804e008201fc027007d004e0138012809f009c02742b9804e1422158c0270a050ab601383ae854b009c15c42a1804e2c6a14fc027144d0a5e01389428527009c46c428f804e24a2146c0270f450a2e0138912850f009c4c64283804e25da13ec02713ed09de0138a8a84eb009c57b41a3804e068a0d0c0270341067e013819e84df009c49d426d804e2822133c0271445094e0138aaa8497009c553421f804e29620f7c027154507ae01389b0826f009c09b412b804e04aa0f2c0271359074e01388fc8377009c5874199804e2a720cac02712d9064e01389988323009c4f6417d804e28320b2c7ef0fb1))) (q (q (ReplayFast.packedGroup 6 0x45ec0ff86110156122483a84e91662049414e81470efe24cc48b85412276095c0438934806713442854031824a03e200ac015005b0014137401580420004129860304960054004802d033200c4146923f1406087c32681ee8063066401081a107121a9437c873502a900b600780010496094c301801500120f4c0d083890d4a1bd437286c10d0600b41468ccf213e2ca4738913b172e39b410f8181034e09dc13d832301a201fc18883150bba03d42368044805b094c000824b071235a200ac3d303420e2435286f90e6a1b5c09282050a962be41ac858f03320c8c2b18376801f0a9405c8001001e00b400480310c06081400a824b026229c400282110f1a2a24019813d2402199433187390e3a0a02019c001012208846d640158062003c092802d001208141528015024a08141c6803b0d4a1be42c88020802b0054031403194ea0a94007802d00120004554812504a618443c6800501ae2a941298611024a20ac49e829b1a5618bc31b9079241a1bdc03d805d0bba3a941d082590466032a016c00f054a00040028057005a2aa412980d7105629d449e861122e61e34552829b131e2a34695862f0c6e41e490684e30a02024c37c807b00f201742ee86b11a620e8415a825903660c841948e5d04f61a6437f82a6805b00040028057001e0a940168a7110b6018c0bc9207008625fa016c0010c06001402b800f054a00b4125893922e6262c018827b006606b452b90b704960aa435786b50d661ac434186d90cce192439c871d17be027c04d91250a16030c08685df0b260db454d8e71199e069c09e85fb01ea01040ad403384f6000412582a5144242dc81180ae80630004016800500ae003c301824b0f1a2a248b98fd9131500b600780b90f620e3413d86a50df21ac407290a2802b216c0bc400f8226003c0028014804b019406940158342000408a81a9071a015c60286f90dea1bdc37d87351d4a1ca438f80af06d2060c0e181ad03ba05dc0d0861103fa08fc1168046801f044c0d48001022a06840048205000a015c01d40019a020002006c4d10575000600080b9006e00f4104802d025a43543d040078252145409640039d763442000c0010342000c0f785ad004206fc0d88d0104de18042f385e504a604740678877001200340038198801b09bc2d6837f044e21cc374828f0db643cc12e8266800f06fc137802103de06841b2837704ee0c8c29d8f8903e21bac37282670ce61d048c68145050e1cbc10f4003801a01b402c4001801a0164302800106ca283c00181bf036234042f38007154a2a6449b84890a8e15a41bf858b0e661ca40a28a55001e43cc2ad8e28801f00c450f801f0f722622003c417077234040df800300020d943028007126a24f42b4837f064a12242a381c4800f16b4006805900020d945078003037e34040d885e9000e0054302811d019e21dc004812f063a0b1c21c40078c0a047c07d811302ee15a41bf80c10912151c5b04003834a003402c8001141e0d9414e81bf082e340449982cd102e204c5478a91152e04fc0978089023a15a40c28269063a09ec35182b505ea3d9c00186e90dd6016c02e86db0c8a04cc00780c506560dba000c001059a003402c9165027e09940038177036a047c275802505663c0c22040258902025472a804d0e460f9434480fb1cee0692003c00d00b204fc1328001059a4594302829d000e24c408e80250566025402683e5150e0cf454185ad019e019c43b8f96804b3c0c2d98440800f003402c813f04ca4594003827b004a12246808a13023a24f2003c4eb059a181415984811caa03b439182b50c8e12641824001859a003402c91650c0a0a74000806d1a022a940898a8d127a16b408e807f079a033c09f8fc904ca0ad41828a9710ee3e5c003402589d62ccc74f8e548003003402c8001006a07dc2f283e5004a2e5c14880330592098a01ac0fb00aa2a1a019c3e503ee179413040258002003402c802500aa06940c1854709121814006805903fe15ac2c6873b0d8e105c0b883e504f62ccc07d402580da2a1a000c00d00b245940008931004a00cc0a48f888067286c2b585810146122430286e90e6a02a42c640258002003402c916512620f340678e6d06463ca43728741072e2a0c2238145180e293a000c4eb0b5a0e5c24482cd001a01648b2860500aa07f40bb81f5015a141c26684c900ea1ba437586ef0d121b9c36b86c50d0e00940c18b971cda09ec00085650ace109c3358033006a0ad483d831716ce02040b1820f0a6e077201ac30500d600d2019c323079a09940d2854706b500062758033000208dc0e18c0703b901d6006805922ca05dc2d684890b0218147c483231cda060c12382390ad601d40248349034902b62d687230e3e1a240568f89024e060a02ac48900aa1c8c3638b3304f605c2060c32506fe1b643729113073a09ec15a83188153151c541400d801a0b5c114400d801a340406b8039014e0384102859b00121ea4097400d801a3404060400d815206fc0068417025e024c18e83ad023500363058489025e057426883e10a161c6c39491ef171a07740068a4e82bb182c2448935126224cc2b4887506fe053e2a38f44815306fc13783e10342017c08e80211a02035c30185470152009c10f414385d204fa096c379201a0dd42bb83e51dcd043e144808881a7) (ReplayFast.packedGroup 6 0x80c4d781af12d613b408e86051f8d003e14e80b9001e00542458005002e009400a848b004e41e4090840f0bba139427682990dea1bec0cd86e50c8a1c0c5ef80eb04f6266c03b832103aa0ad437689aa804f0054245829d0172080c0d7811d013e190c35882ab0552099413d87bc804b36b400a801701d2009410181af0b8a4902012c3d31946006627680ee802f05a447f920712d500560dd81eb026e01f4092809f0c8a1bec13f400f853a02e40cb8441014a0a740124001802e00dc00a8019001e000409280171ffa1bd43728f890646009c6998a8e804f005400c800f006a00040138125002e3ff437a86e51ece0ad47c486c106be2ccc13c8a82802f005400c800f006a00040138125070e0eec1bd8f150dea18d43728005002e24b453680b51f11005e1dd8f150dee3a9437a86e50d820dec0168935130e005c0638a52805b34cc8bb91cf064609ec5998f891261009e1cb81250c0e0a84010838706f6018c0cc8d3322ee473c191827b04ee0afc03f86f5039e033c0164001802a00640928035001e00040f78021070e0f441bd8063033245dc8e7827b04ee01fc87884f1050e001401e826e8003001400080150032049401a800f004e1bd437b86350d823a9401f837b0082013402a80471262011449a404786f6009c37b8ea50dea1b0400b804f008d01565438a99008b0114599404f86f6009c37d86450dea1b040928635009e45dc13d8b33171a260a027c1251d6a2a12026c00100b2043c54c8f5d130d005e1e88125002d011e0428a53008b09ec8bb404187a20e1c0928a6f125a25fc5c68017149500fe01386fb0c8a049431a80ef152201640928f5d1d6a2a0a013cf151f060f444994001802a000405282d707aa00141fb814a803300d400a8019023e0dec0d24019801e005401a801901f6011c0d48607000206948e79177036a09ec01f8059004e010201fc1a109d60f4407d82d7000a015c0bb8ebd16ee1bd404186c103860c3c0228ea3007d011e1c381a4803301042d683970342005400780191a6100d6002803500020fc400a88051c45006619181a51a66006201ed23f171a087a01ac015000200d4023812f000a181c7ca80a504de24c47ae803c808f00d40bb80d9008e01cc1f480fe808f00040d080a5007b01642688e26806b00f4013803500b1009e0d080e7002a2764013822c806b005401e887b0df61c7c0d08001042204bc7ae81b509d63d2433b81a50342120c266818103fa00d401fcb8d03b900d6751878f006a0a1201ec001042200540978607006201647ca83d9082a1bec322809f0216039c7ae8111171a44ba01ac5430cdd00560008115006a29c412580150422003c302917313161e34544848b007e0f7c026837d153645dc13d803d008e295c1aa80171ee20a9a026c001001e005401a824b14e2122c08a82110c0a1e345449173131600fc026800d00b2039c2d0901f06ae3d741f8404d8a7a00540008115006a29c412582110c0a45cc4c5878d15123f64023c0150002003c08a803514e200fc12582110c0a45cc4c5878d1512039c01e8a5721d203342d790aa807b059c00f8537167100d60008035002a003c5448047007e0454108824b007a092c3028115042245dc54d80c91d6a285c0ab863f09a23aac34186c10dca3cc47a88e7713162a840228b8d245d011e12584eb0422045472a87230c8e3ad201ec27b142500d60078001006a03740048015049618148e78211007e19042a78a5701e62a8401e82c3043500f6073824b022a01641fb84a7009e262a01ac00f006a02f404640358072084c1358e60802b0004098400f800200d408a800f023a04c2007c001006a04c400080351552180c00a8489152604540078ef1007a2a2443a871d0e461cd43638b3304f62e5c1bc91350ac6151c2c6403d800200d45498aa9001e011c778400f806a000400a8aa909122a4c4108115001e0a7401e8a9b0ad20154186805b093a2fb419d80c309ce13a44c5804d0e761b7432386890266089c5508f5d00b2133c02f8061013a0c9c08680e2809b000401a801515522a4c01e8a9b0ad2180c244804c80b715a43018489029d01562b4860309122a240a78874809b151c2c5403d806a00045548115002a003c01e871d0e461cd436380af144244ec5cb8bcd151100f6007803500022aa400a8875021e2a2201ac015001e00d406b811304e22a5c55283bb1e2a1bd431a86c10dca263c01e804d153e1d34192837b14b60d9c13d8055151a024c6df869b056a0e7449e405587763c5437d86451d690136089913b172e2f34546403d802a00d454b86110226035c55283bb1e2a1bd436086f90db6289411c803d153e011c54684eb166609ec1bc85ad0481011e087800e807b0dec12e4035802a122401a81a50712011c184803d0df21bec39a871f0712151c26882f31739011e1e98041800a05da01ec01500b200f40da84eb034a0e24244813a807b06941c4800f0112043c097827b023e3d7407d801907761fca01ac015091200d402c8005007a24cc1ec8f8301662cc437a80ef15061b9418e8f5d056a3d9c548403d891200ee1c4814c806b0f5401a4037800a24ca01ac2d7024a00542448ebd241a1bec26784cb0c8a04cc0a1801509124834092803502f20e2415c4035802a18440078001040a002405f8035071202ac49940358912)) (q (ReplayFast.packedGroup 5 0x3e000800f00250046008801c802b0894009809501720a5c41288090601004600580b7002a0734053815902a6076c0ef820501be46146d6801100260bbc67180710609000e0c58dfb0006306200ac01b0011002e00580a7002e05b2005c159002a002c38a8065005636b40ed8009003204bc158816b09fe001c10a85c8800f04bc003804280330074005c00b003200040f188448033002c00a8159003636b400480b10ab6316a005c00500a2461401c8001040201ac0054015802a005e00980b7012a022a006c197001a006400b860707aa008c0cd8005026a23fa00bc12f230a00340978eb7135d003600b8019001a04ac0f2860d006200140e9400d802e122400c80050042070400688fa8043001400c8021039604841eb8ebd0df61c7c01940218212006600c80210012008c012812f014e0072012c20503f225f2011d185025d0086097801b83c6007200cc12f01be006400f84db04a2179c0f881f3036e3de4219827302fe01ac00d8064803f02c42774019825e461400b8997133603bc0c984890076071a00bceb7025d005604a80b70026078c00482cd00720054182845903c100562fc81e0801f0b3401c80a7040200a4005c4390011001e00380170016003c0df8eb710cd001e007829d002a001c00581bf1d6e04bc00080171e96059c0de817f01fa082c0a884790259005e14e80b900d10056005800f037e0a7405c8015025e0004112806f00a6008c3d0802f108a0edc0d6884d002a0004097800b001e06fc14e80b91b5a005c7b585fe802f122c14981370e861a4c32381411fb209d200aceb7001d002e0078eb7002e0a7405c800f091a36b40008207025e00543078235091a06fc1178009003208b40d68b8d02ea06742b585ad0016040c00f858d00921cc4275867d020a02ec7f6401f8a8e0922005c56b0002081c30782350f8a448407b813d0d16170c2e0801f001613ac08c4019840e183c09180d50b821c9200bc0010462005a00ac0010c1e12340df80f1040e093c347873501320082007c00f002a00041038fb7001e00540028057025e00041038b9b053a02e400c802503460ccc1c5831e804b059c0008057040e2e6c3498647014a112404d4019800212348888dac802f123400c4015853a0072007c005001e00542458024802b005c00a800f053a036c00c802702ce14dc1bb8375165a17dc2bd8096804f29941114019853a02e46d64017832e00560078005002e00540dd81eb026e065408e807d013e191437d8faa802b005c24580150c220e1c00c816911fe04948b94019803241e200bc017004b06ec1c38020802f0054308840b07b205a48b988fe802b) (ReplayFast.packedGroup 3 0x800d001500060068017000202dc8c2823d001202540098809011e0ac2000c005001a007405c8001000e000c008823105590036002800f230a003c0538015001a006410281f90272247408e8eb7020e2922005c1cd022d00260058008803307340c0801e800f001c0044017817a0022001c00318d100460018c5c801f003c008801583c60022008c2010001003e0018c608017003c0974003801602dc0018011002702e4050806f044a005425940118006012a007c06f044a1ea402982090b4205ac0804003802204bc00080b700160a7401c80a7059a05641008009001e000c7cb826b0485000e0c0800305a9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24115 : (runProg 6 (evenMask 217) (s24115,get4 s24115 0) p24115).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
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
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h20 h40 h62 h68 h74 h76 h82 h84 h86 h88 h94 h104 h106 h126
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have u4 := (R u68 Z141 68)
  have u10 := (R u74 Z459 74)
  have u12 := (R u76 Z565 76)
  have u75 := (R u76 (R u74 (R u68 Z593 68) 74) 76)
  have u80 := (R u76 (R u74 (R u68 Z602 68) 74) 76)
  have u92 := (R u76 (R u74 (R u68 Z605 68) 74) 76)
  have u108 := (R u76 (R u74 (R u68 Z606 68) 74) 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s24115 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4498,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z1405 20),(R Z5569 u106 106),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6977 u92 92) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3264,Z7774,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z315 15),Z4716,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1787,Z5723,Z1787,Z1787⟩,⟨Z2647,(R Z7251 u82 82),Z2647,Z2647⟩,Z3579⟩,⟨⟨(R u15 Z726 15),Z5103,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1971 u104 104),(R Z5843 u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u127 Z2852 127),(R Z7389 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3764⟩,⟨⟨Z1129,Z5455,Z1129,Z1129⟩,⟨Z2247,(R Z6496 u94 94),Z2247,Z2247⟩,⟨Z3071,(R Z7682 u92 92),Z3071,Z3071⟩,Z4146⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4537,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1501,Z5604,Z1501,Z1501⟩,⟨(R u49 Z2511 49),(R (R Z7002 u40 40) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3300 127),(R (R Z7821 u40 40) u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R (R (R Z379 u4 4) u24 24) u40 40),Z4804,(R (R (R Z379 u4 4) u24 24) u40 40),(R (R (R Z379 u4 4) u24 24) u40 40)⟩,⟨Z1821,Z5743,Z1821,Z1821⟩,⟨(R Z2696 u84 84),(R (R Z7283 u82 82) u108 108),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3639⟩,⟨⟨(R u15 Z762 15),Z5128,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2029,(R Z6172 u82 82),Z2029,Z2029⟩,⟨Z2912,(R Z7577 u92 92),Z2912,Z2912⟩,Z3830⟩,⟨⟨(R u88 (R u86 Z1223 86) 88),(R Z5488 u106 106),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2319,(R (R Z6576 u40 40) u104 104),Z2319,Z2319⟩,⟨(R (R Z3121 u92 92) u108 108),(R (R (R Z7705 u40 40) u94 94) u104 104),(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩,Z4318⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4595 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5634 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2537 113),(R (R Z7177 u82 82) u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3393,(R Z7843 u108 108),Z3393,Z3393⟩⟩,⟨⟨(R (R u74 (R Z510 u66 66) 74) u106 106),Z4838,(R (R u74 (R Z510 u66 66) 74) u106 106),(R (R u74 (R Z510 u66 66) 74) u106 106)⟩,⟨Z1896,(R Z5772 u106 106),Z1896,Z1896⟩,⟨(R u113 Z2744 113),Z7324,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3680⟩,⟨⟨(R u20 Z925 20),(R Z5150 u106 106),(R u20 Z925 20),(R u20 Z925 20)⟩,⟨(R Z2134 u106 106),(R Z6248 u92 92),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2968,(R (R Z7637 u92 92) u94 94),Z2968,Z2968⟩,Z3873⟩,⟨⟨Z1277,Z5526,Z1277,Z1277⟩,⟨Z2352,(R (R Z6644 u40 40) u104 104),Z2352,Z2352⟩,⟨(R u62 Z3195 62),(R Z7729 u94 94),(R u62 Z3195 62),(R u62 Z3195 62)⟩,Z4370⟩⟩,⟨⟨⟨(R Z268 u22 22),(R Z4661 u106 106),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5689 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2572 113),(R (R (R (R Z7231 u40 40) u82 82) u92 92) u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3508⟩,⟨⟨(R u79 Z659 79),Z4872,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1933,(R Z5800 u106 106),Z1933,Z1933⟩,⟨(R u86 Z2798 86),(R Z7351 u94 94),(R u86 Z2798 86),(R u86 Z2798 86)⟩,Z3729⟩,⟨⟨Z1023,(R Z5173 u106 106),Z1023,Z1023⟩,⟨Z2197,(R Z6454 u92 92),Z2197,Z2197⟩,⟨(R (R Z3017 u106 106) u126 126),(R (R (R Z7660 u40 40) u92 92) u104 104),(R (R Z3017 u106 106) u126 126),(R (R Z3017 u106 106) u126 126)⟩,Z4002⟩,⟨⟨Z1306,Z5548,Z1306,Z1306⟩,⟨(R u62 Z2368 62),(R Z6901 u82 82),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R u63 Z3244 63),(R (R Z7752 u40 40) u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩,Z4428⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4516,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1447,Z5574,Z1447,Z1447⟩,⟨Z2454,(R (R (R Z6985 u40 40) u94 94) u104 104),Z2454,Z2454⟩,⟨(R u63 (R u62 Z3268 62) 63),(R (R Z7781 u40 40) u104 104),(R u63 (R u62 Z3268 62) 63),(R u63 (R u62 Z3268 62) 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4755,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1796,Z5728,Z1796,Z1796⟩,⟨(R u20 Z2665 20),(R (R (R Z7258 u40 40) u82 82) u104 104),(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3613⟩,⟨⟨(R u15 Z731 15),Z5107,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1975,(R Z5848 u106 106),Z1975,Z1975⟩,⟨(R Z2881 u24 24),Z7396,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3773⟩,⟨⟨(R Z1154 u24 24),Z5459,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2254,(R Z6532 u94 94),Z2254,Z2254⟩,⟨Z3091,(R Z7686 u92 92),Z3091,Z3091⟩,Z4156⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4544,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u62 Z1507 62),(R Z5610 u106 106),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u113 Z2525 113),Z7012,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3321,(R (R (R Z7826 u40 40) u104 104) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z421 1),Z4811,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R Z1843 u4 4) u40 40),Z5748,(R (R Z1843 u4 4) u40 40),(R (R Z1843 u4 4) u40 40)⟩,⟨Z2700,(R Z7290 u82 82),Z2700,Z2700⟩,Z3645⟩,⟨⟨Z811,Z5135,Z811,Z811⟩,⟨Z2090,(R (R Z6188 u82 82) u92 92),Z2090,Z2090⟩,⟨(R u49 Z2932 49),(R Z7587 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3847⟩,⟨⟨Z1236,(R Z5492 u106 106),Z1236,Z1236⟩,⟨Z2328,Z6608,Z2328,Z2328⟩,⟨(R u63 (R u62 Z3125 62) 63),(R (R (R (R Z7713 u40 40) u94 94) u104 104) u108 108),(R u63 (R u62 Z3125 62) 63),(R u63 (R u62 Z3125 62) 63)⟩,Z4334⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4608,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1628 u24 24),Z5648,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2542 49),(R (R Z7183 u82 82) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3399,Z7850,Z3399,Z3399⟩⟩,⟨⟨Z618,(R Z4852 u106 106),Z618,Z618⟩,⟨Z1906,Z5780,Z1906,Z1906⟩,⟨(R u62 Z2755 62),(R (R Z7332 u92 92) u94 94),(R u62 Z2755 62),(R u62 Z2755 62)⟩,Z3688⟩,⟨⟨Z962,Z5155,Z962,Z962⟩,⟨Z2139,(R Z6302 u92 92),Z2139,Z2139⟩,⟨(R u62 Z2978 62),(R (R Z7641 u92 92) u94 94),(R u62 Z2978 62),(R u62 Z2978 62)⟩,Z3879⟩,⟨⟨Z1286,Z5532,Z1286,Z1286⟩,⟨(R u62 Z2356 62),(R (R Z6652 u40 40) u104 104),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u62 Z3199 62),(R (R Z7734 u40 40) u104 104),(R u62 Z3199 62),(R u62 Z3199 62)⟩,Z4385⟩⟩,⟨⟨⟨(R u86 Z281 86),(R Z4668 u106 106),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1733,Z5708,Z1733,Z1733⟩,⟨(R u49 Z2597 49),(R (R Z7235 u82 82) u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3517⟩,⟨⟨Z687,(R Z4884 u106 106),Z687,Z687⟩,⟨Z1943,Z5807,Z1943,Z1943⟩,⟨(R u63 Z2811 63),Z7359,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3737⟩,⟨⟨(R u86 Z1052 86),Z5183,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2211,(R (R (R Z6466 u40 40) u92 92) u104 104),Z2211,Z2211⟩,⟨(R u63 Z3024 63),(R (R (R (R Z7668 u40 40) u92 92) u104 104) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4008⟩,⟨⟨Z1364,Z5553,Z1364,Z1364⟩,⟨Z2383,(R Z6914 u82 82),Z2383,Z2383⟩,⟨(R u127 Z3250 127),Z7757,(R u127 Z3250 127),(R u127 Z3250 127)⟩,Z4454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4524,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1473,Z5581,Z1473,Z1473⟩,⟨Z2477,Z6993,Z2477,Z2477⟩,⟨(R u63 Z3272 63),(R (R Z7801 u40 40) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4760,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1800,(R Z5733 u106 106),Z1800,Z1800⟩,⟨Z2678,(R (R (R Z7272 u40 40) u82 82) u104 104),Z2678,Z2678⟩,Z3617⟩,⟨⟨(R u15 Z741 15),Z5111,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1999 u40 40),(R Z6036 u82 82),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7450,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3810⟩,⟨⟨(R u88 Z1162 88),(R Z5466 u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2265 u12 12),(R (R Z6543 u40 40) u104 104),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3095,(R (R (R Z7690 u40 40) u94 94) u104 104),Z3095,Z3095⟩,Z4168⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4564 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u62 Z1516 62),Z5615,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u113 Z2529 113),(R (R Z7018 u40 40) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3327,(R (R Z7830 u40 40) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R Z4819 u106 106),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨(R u68 Z1860 68),Z5755,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u49 Z2719 49),Z7297,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3654⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5140,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2107,(R Z6200 u82 82),Z2107,Z2107⟩,⟨(R u113 Z2947 113),(R (R Z7605 u40 40) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3858⟩,⟨⟨Z1259,Z5506,Z1259,Z1259⟩,⟨Z2343,(R (R Z6631 u40 40) u104 104),Z2343,Z2343⟩,⟨(R u63 Z3140 63),(R (R (R Z7717 u40 40) u94 94) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4342 u106 106)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4628,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R (R Z1655 u80 80) u92 92) u94 94),(R Z5656 u106 106),(R (R (R Z1655 u80 80) u92 92) u94 94),(R (R (R Z1655 u80 80) u92 92) u94 94)⟩,⟨(R u49 Z2547 49),(R (R Z7197 u82 82) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3458⟩,⟨⟨(R u15 Z634 15),Z4856,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1920,(R Z5789 u106 106),Z1920,Z1920⟩,⟨(R u62 Z2767 62),(R Z7339 u92 92),(R u62 Z2767 62),(R u62 Z2767 62)⟩,Z3703⟩,⟨⟨(R Z967 u84 84),Z5160,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2147,(R Z6402 u92 92),Z2147,Z2147⟩,⟨Z2989,(R Z7646 u92 92),Z2989,Z2989⟩,Z3883⟩,⟨⟨Z1290,Z5536,Z1290,Z1290⟩,⟨(R u62 Z2360 62),Z6672,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u62 Z3203 62),Z7742,(R u62 Z3203 62),(R u62 Z3203 62)⟩,Z4400⟩⟩,⟨⟨⟨(R u86 Z289 86),Z4684,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1750,Z5713,Z1750,Z1750⟩,⟨(R u113 Z2622 113),(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3536⟩,⟨⟨(R Z694 u10 10),Z4899,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1957,(R Z5818 u106 106),Z1957,Z1957⟩,⟨(R u63 Z2826 63),Z7371,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3746⟩,⟨⟨(R u86 Z1059 86),Z5422,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2229,(R Z6471 u92 92),Z2229,Z2229⟩,⟨(R u127 Z3049 127),(R (R (R Z7672 u40 40) u92 92) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4028⟩,⟨⟨(R (R Z1390 u75 75) u92 92),(R Z5559 u106 106),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨(R (R Z2397 u106 106) u126 126),Z6924,(R (R Z2397 u106 106) u126 126),(R (R Z2397 u106 106) u126 126)⟩,⟨(R u127 Z3254 127),(R Z7761 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩,Z4472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4528 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1495 u94 94),Z5599,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2504 u80 80) u104 104),Z6998,(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨(R u127 Z3296 127),Z7807,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),Z4765,(R (R Z374 u4 4) u24 24),(R (R Z374 u4 4) u24 24)⟩,⟨Z1815,Z5738,Z1815,Z1815⟩,⟨Z2687,(R (R (R Z7276 u40 40) u82 82) u104 104),Z2687,Z2687⟩,Z3632⟩,⟨⟨(R u79 Z754 79),Z5117,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2024 u104 104),(R (R Z6075 u40 40) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u88 Z2898 88),(R Z7569 u92 92),(R u88 Z2898 88),(R u88 Z2898 88)⟩,Z3826⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),Z5478,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2300,Z6564,Z2300,Z2300⟩,⟨Z3108,(R Z7694 u94 94),Z3108,Z3108⟩,Z4178⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),Z4576,(R u76 (R u68 Z176 68) 76),(R u76 (R u68 Z176 68) 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5621,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2533 113),Z7025,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3375,(R Z7835 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z452 65),Z4827,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1874,Z5765,Z1874,Z1874⟩,⟨(R u113 Z2733 113),Z7305,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3663⟩,⟨⟨(R u20 Z878 20),Z5144,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z2128,(R (R (R Z6208 u40 40) u82 82) u104 104),Z2128,Z2128⟩,⟨(R u113 Z2956 113),(R (R Z7615 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3862⟩,⟨⟨Z1265,Z5519,Z1265,Z1265⟩,⟨Z2348,(R (R (R Z6636 u40 40) u104 104) u108 108),Z2348,Z2348⟩,⟨(R u127 Z3165 127),(R (R Z7724 u94 94) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4354⟩⟩,⟨⟨⟨Z247,(R Z4654 u106 106),Z247,Z247⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5660,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2551 49),(R (R Z7222 u82 82) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3488⟩,⟨⟨(R u79 Z648 79),Z4866,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1929,(R Z5796 u106 106),Z1929,Z1929⟩,⟨(R u86 Z2789 86),(R Z7345 u94 94),(R u86 Z2789 86),(R u86 Z2789 86)⟩,Z3716⟩,⟨⟨(R u20 Z985 20),(R Z5165 u106 106),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R Z2159 u10 10),Z6412,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R Z3013 u126 126),(R Z7650 u92 92),(R Z3013 u126 126),(R Z3013 u126 126)⟩,Z3930⟩,⟨⟨Z1297,Z5540,Z1297,Z1297⟩,⟨(R u62 Z2364 62),(R Z6688 u108 108),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u63 Z3235 63),(R (R Z7748 u40 40) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩,Z4414⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4698,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R Z1763 u66 66) u106 106),(R Z5718 u106 106),(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,⟨(R u113 Z2634 113),(R (R Z7246 u82 82) u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3553⟩,⟨⟨(R u74 Z702 74),(R Z5095 u106 106),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1967,(R Z5838 u106 106),Z1967,Z1967⟩,⟨(R u127 Z2846 127),(R (R (R Z7378 u40 40) u104 104) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3760⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),Z5429,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R (R Z2240 u75 75) u108 108),(R Z6483 u92 92),(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,⟨(R u127 Z3057 127),(R Z7677 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4130⟩,⟨⟨(R u20 Z1396 20),Z5564,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6972 u92 92),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3258 127),Z7765,(R u127 Z3258 127),(R u127 Z3258 127)⟩,Z4482⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4502,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1407,(R Z5570 u106 106),Z1407,Z1407⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6979 u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 (R u62 Z3265 62) 63),(R (R (R Z7777 u40 40) u104 104) u108 108),(R u63 (R u62 Z3265 62) 63),(R u63 (R u62 Z3265 62) 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4724,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1788,(R Z5725 u106 106),Z1788,Z1788⟩,⟨(R u20 Z2654 20),(R (R Z7252 u82 82) u108 108),(R u20 Z2654 20),(R u20 Z2654 20)⟩,Z3589⟩,⟨⟨(R u15 Z727 15),Z5104,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1972 u104 104),(R Z5844 u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2855,Z7392,Z2855,Z2855⟩,Z3765⟩,⟨⟨Z1141,Z5456,Z1141,Z1141⟩,⟨Z2248,(R (R (R Z6507 u40 40) u94 94) u104 104),Z2248,Z2248⟩,⟨Z3085,(R Z7683 u92 92),Z3085,Z3085⟩,Z4148⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4538,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z1503,Z5605,Z1503,Z1503⟩,⟨(R u49 Z2514 49),Z7007,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R Z3316 u126 126),(R (R (R Z7823 u40 40) u104 104) u108 108),(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩,⟨⟨(R u88 (R u68 Z385 68) 88),(R Z4806 u106 106),(R u88 (R u68 Z385 68) 88),(R u88 (R u68 Z385 68) 88)⟩,⟨Z1826,Z5744,Z1826,Z1826⟩,⟨(R Z2697 u84 84),(R (R Z7284 u82 82) u108 108),(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3641⟩,⟨⟨(R u15 Z766 15),Z5129,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2083,(R Z6176 u82 82),Z2083,Z2083⟩,⟨(R u49 Z2914 49),(R Z7578 u94 94),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3831⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),(R Z5489 u106 106),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2321,Z6587,Z2321,Z2321⟩,⟨(R (R Z3122 u92 92) u108 108),(R Z7708 u94 94),(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩,Z4322⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4596 u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5635 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2538 113),(R Z7178 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3394,(R Z7845 u108 108),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z524 15),Z4849,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1899,Z5775,Z1899,Z1899⟩,⟨(R u113 Z2745 113),(R (R Z7325 u40 40) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3682⟩,⟨⟨(R u20 Z926 20),Z5152,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2135,Z6256,Z2135,Z2135⟩,⟨(R u62 Z2971 62),(R (R (R Z7638 u92 92) u94 94) u108 108),(R u62 Z2971 62),(R u62 Z2971 62)⟩,Z3874⟩,⟨⟨Z1282,Z5528,Z1282,Z1282⟩,⟨Z2353,(R (R Z6647 u40 40) u104 104),Z2353,Z2353⟩,⟨(R u62 Z3196 62),(R Z7731 u94 94),(R u62 Z3196 62),(R u62 Z3196 62)⟩,Z4374⟩⟩,⟨⟨⟨(R Z270 u22 22),(R Z4662 u106 106),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5690 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2573 113),(R (R Z7232 u82 82) u92 92),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3510⟩,⟨⟨(R u79 Z660 79),Z4873,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1934,Z5803,Z1934,Z1934⟩,⟨(R Z2800 u126 126),(R Z7352 u94 94),(R Z2800 u126 126),(R Z2800 u126 126)⟩,Z3730⟩,⟨⟨(R Z1046 u22 22),(R Z5174 u106 106),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2203,(R Z6456 u92 92),Z2203,Z2203⟩,⟨Z3018,(R (R Z7662 u92 92) u108 108),Z3018,Z3018⟩,Z4005⟩,⟨⟨(R u74 Z1324 74),Z5549,(R u74 Z1324 74),(R u74 Z1324 74)⟩,⟨Z2370,(R (R Z6905 u82 82) u92 92),Z2370,Z2370⟩,⟨(R u63 Z3247 63),(R (R Z7753 u40 40) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩,Z4436⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4518,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1452,Z5577,Z1452,Z1452⟩,⟨Z2467,(R Z6988 u94 94),Z2467,Z2467⟩,⟨(R u63 Z3269 63),(R (R (R Z7798 u40 40) u104 104) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4756,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1797,Z5729,Z1797,Z1797⟩,⟨(R u20 Z2666 20),(R Z7262 u82 82),(R u20 Z2666 20),(R u20 Z2666 20)⟩,Z3614⟩,⟨⟨(R u15 Z732 15),(R Z5108 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1976 u104 104),(R Z5850 u106 106),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R (R Z7427 u40 40) u92 92) u104 104),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3774⟩,⟨⟨(R u88 Z1156 88),Z5460,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2256,Z6536,Z2256,Z2256⟩,⟨Z3092,(R Z7687 u92 92),Z3092,Z3092⟩,Z4158⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4545,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u62 Z1510 62),Z5611,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u113 Z2526 113),Z7014,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3324,(R (R Z7827 u40 40) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u1 Z424 1),Z4814,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1844 u4 4) u40 40),Z5750,(R (R Z1844 u4 4) u40 40),(R (R Z1844 u4 4) u40 40)⟩,⟨(R u49 Z2701 49),(R Z7291 u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3647⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5136,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2096,(R (R Z6192 u82 82) u94 94),Z2096,Z2096⟩,⟨(R u113 Z2940 113),(R (R Z7590 u40 40) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3848⟩,⟨⟨Z1238,Z5501,Z1238,Z1238⟩,⟨Z2329,(R Z6612 u108 108),Z2329,Z2329⟩,⟨(R u63 (R u62 Z3126 62) 63),(R (R (R Z7714 u40 40) u94 94) u104 104),(R u63 (R u62 Z3126 62) 63),(R u63 (R u62 Z3126 62) 63)⟩,Z4336⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4612,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1629,Z5653,Z1629,Z1629⟩,⟨(R u49 Z2544 49),(R Z7184 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3451,Z7851,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z619 15),Z4853,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1911,Z5783,Z1911,Z1911⟩,⟨Z2756,(R Z7333 u92 92),Z2756,Z2756⟩,Z3697⟩,⟨⟨(R Z964 u84 84),Z5157,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2141,Z6312,Z2141,Z2141⟩,⟨Z2981,(R (R Z7642 u92 92) u94 94),Z2981,Z2981⟩,Z3880⟩,⟨⟨Z1287,Z5533,Z1287,Z1287⟩,⟨Z2357,(R Z6654 u108 108),Z2357,Z2357⟩,⟨(R u62 Z3200 62),Z7739,(R u62 Z3200 62),(R u62 Z3200 62)⟩,Z4387⟩⟩,⟨⟨⟨(R u86 Z283 86),Z4676,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1735,(R Z5710 u106 106),Z1735,Z1735⟩,⟨(R u49 Z2598 49),(R (R Z7236 u82 82) u92 92),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3521⟩,⟨⟨Z691,(R Z4885 u106 106),Z691,Z691⟩,⟨Z1944,Z5811,Z1944,Z1944⟩,⟨(R u63 Z2814 63),Z7360,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3738⟩,⟨⟨(R u86 Z1053 86),Z5188,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2212,(R (R (R Z6467 u40 40) u92 92) u104 104),Z2212,Z2212⟩,⟨(R u63 Z3025 63),(R (R (R Z7669 u40 40) u92 92) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4014⟩,⟨⟨Z1366,Z5555,Z1366,Z1366⟩,⟨Z2389,Z6917,Z2389,Z2389⟩,⟨(R u127 Z3251 127),Z7758,(R u127 Z3251 127),(R u127 Z3251 127)⟩,Z4456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4525 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1490,Z5582,Z1490,Z1490⟩,⟨(R Z2478 u40 40),(R (R Z6994 u40 40) u104 104),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3273 63),(R (R Z7802 u40 40) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4761 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1809,(R Z5734 u106 106),Z1809,Z1809⟩,⟨Z2681,(R (R (R (R Z7273 u40 40) u82 82) u104 104) u108 108),Z2681,Z2681⟩,Z3618⟩,⟨⟨(R u79 Z748 79),Z5112,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2001 u40 40),(R Z6054 u92 92),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2886,(R (R Z7470 u40 40) u104 104),Z2886,Z2886⟩,Z3813⟩,⟨⟨(R u88 Z1165 88),Z5469,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2266 u12 12),(R (R Z6544 u40 40) u104 104),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3096,(R Z7691 u94 94),Z3096,Z3096⟩,Z4170⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4568,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u62 Z1519 62),Z5617,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u113 Z2530 113),(R (R Z7019 u40 40) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3335,(R (R Z7831 u40 40) u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4822,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5757,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u113 Z2727 113),Z7299,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3656⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5141 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2108,(R Z6204 u82 82),Z2108,Z2108⟩,⟨(R u113 Z2952 113),(R (R Z7612 u40 40) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3859⟩,⟨⟨Z1260,Z5510,Z1260,Z1260⟩,⟨Z2344,(R (R Z6632 u40 40) u104 104),Z2344,Z2344⟩,⟨(R u127 Z3162 127),(R Z7719 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4343 u106 106)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4636,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1659,Z5657,Z1659,Z1659⟩,⟨(R u49 Z2548 49),(R (R Z7215 u82 82) u92 92),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3460⟩,⟨⟨(R u79 Z645 79),Z4857,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1922,Z5790,Z1922,Z1922⟩,⟨(R Z2776 u22 22),(R Z7341 u92 92),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3704⟩,⟨⟨(R u20 Z972 20),Z5161,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z2148,(R Z6404 u92 92),Z2148,Z2148⟩,⟨Z2995,(R (R Z7647 u92 92) u108 108),Z2995,Z2995⟩,Z3884⟩,⟨⟨Z1292,Z5537,Z1292,Z1292⟩,⟨Z2361,(R Z6674 u108 108),Z2361,Z2361⟩,⟨(R u63 Z3232 63),(R Z7743 u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩,Z4404⟩⟩,⟨⟨⟨(R u86 Z293 86),Z4688,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R Z1759 u106 106),Z5714,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2623 113),(R (R (R Z7243 u82 82) u94 94) u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3540⟩,⟨⟨Z695,Z4901,Z695,Z695⟩,⟨Z1958,(R Z5819 u106 106),Z1958,Z1958⟩,⟨(R u127 Z2834 127),Z7373,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3756⟩,⟨⟨Z1065,(R Z5424 u106 106),Z1065,Z1065⟩,⟨(R Z2236 u108 108),(R (R Z6474 u92 92) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3050 127),(R (R Z7673 u92 92) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4032⟩,⟨⟨(R (R Z1392 u75 75) u92 92),Z5561,(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨(R Z2398 u126 126),(R (R Z6925 u40 40) u104 104),(R Z2398 u126 126),(R Z2398 u126 126)⟩,⟨(R u127 Z3255 127),(R Z7762 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩,Z4476⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4532,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1496 u94 94),Z5600,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u108 108),Z6999,(R (R (R Z2505 u80 80) u104 104) u108 108),(R (R (R Z2505 u80 80) u104 104) u108 108)⟩,⟨(R u127 Z3297 127),Z7813,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R (R (R Z376 u4 4) u24 24) u40 40),Z4766,(R (R (R Z376 u4 4) u24 24) u40 40),(R (R (R Z376 u4 4) u24 24) u40 40)⟩,⟨Z1817,Z5739,Z1817,Z1817⟩,⟨Z2690,(R (R (R Z7277 u40 40) u82 82) u104 104),Z2690,Z2690⟩,Z3633⟩,⟨⟨(R (R u79 (R Z757 u75 75) 79) u80 80),Z5118,(R (R u79 (R Z757 u75 75) 79) u80 80),(R (R u79 (R Z757 u75 75) 79) u80 80)⟩,⟨(R Z2025 u104 104),(R (R Z6076 u40 40) u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u88 Z2900 88),(R (R (R Z7571 u40 40) u92 92) u104 104),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3827⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),Z5479,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2316,Z6566,Z2316,Z2316⟩,⟨(R Z3118 u108 108),(R Z7696 u94 94),(R Z3118 u108 108),(R Z3118 u108 108)⟩,Z4182⟩⟩,⟨⟨⟨(R u76 (R u68 Z185 68) 76),Z4584,(R u76 (R u68 Z185 68) 76),(R u76 (R u68 Z185 68) 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5622,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2534 113),Z7026,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3378,(R Z7836 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u76 (R u74 Z486 74) 76),Z4828,(R u76 (R u74 Z486 74) 76),(R u76 (R u74 Z486 74) 76)⟩,⟨Z1892,(R Z5768 u106 106),Z1892,Z1892⟩,⟨(R u113 Z2738 113),Z7306,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3665⟩,⟨⟨(R Z889 u22 22),Z5145,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z2130 u106 106),(R Z6212 u82 82),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2958 113),(R (R Z7617 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3863⟩,⟨⟨Z1267,Z5521,Z1267,Z1267⟩,⟨Z2349,(R (R Z6639 u40 40) u104 104),Z2349,Z2349⟩,⟨(R u127 Z3166 127),(R (R Z7726 u94 94) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4356⟩⟩,⟨⟨⟨Z249,(R Z4656 u106 106),Z249,Z249⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5661,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2568 113),(R Z7226 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3491⟩,⟨⟨(R u79 Z656 79),Z4868,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1930,(R Z5797 u106 106),Z1930,Z1930⟩,⟨Z2791,(R (R (R Z7346 u40 40) u94 94) u104 104),Z2791,Z2791⟩,Z3719⟩,⟨⟨(R (R u20 (R Z993 u4 4) 20) u24 24),Z5168,(R (R u20 (R Z993 u4 4) 20) u24 24),(R (R u20 (R Z993 u4 4) 20) u24 24)⟩,⟨(R Z2161 u10 10),(R (R Z6423 u40 40) u104 104),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R (R Z3014 u106 106) u126 126),(R Z7651 u92 92),(R (R Z3014 u106 106) u126 126),(R (R Z3014 u106 106) u126 126)⟩,Z3978⟩,⟨⟨Z1299,Z5542,Z1299,Z1299⟩,⟨(R u62 Z2365 62),Z6698,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u63 Z3237 63),(R (R (R Z7749 u40 40) u104 104) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩,Z4416⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4704,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1765,Z5719,Z1765,Z1765⟩,⟨(R u113 Z2635 113),(R (R Z7247 u82 82) u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3557⟩,⟨⟨(R u74 Z704 74),Z5098,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1968,(R Z5839 u106 106),Z1968,Z1968⟩,⟨(R u127 Z2847 127),(R (R Z7380 u40 40) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3761⟩,⟨⟨(R u86 Z1112 86),(R Z5436 u106 106),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2243,(R Z6486 u92 92),Z2243,Z2243⟩,⟨(R u127 Z3061 127),(R (R Z7678 u92 92) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4138⟩,⟨⟨(R u20 Z1399 20),(R Z5566 u106 106),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6974 u92 92),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3259 127),Z7766,(R u127 Z3259 127),(R u127 Z3259 127)⟩,(R Z4488 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4506,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z1409 20),Z5572,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6980 u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 (R u62 Z3266 62) 63),(R (R Z7778 u40 40) u104 104),(R u63 (R u62 Z3266 62) 63),(R u63 (R u62 Z3266 62) 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4753,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1789,Z5726,Z1789,Z1789⟩,⟨(R u20 Z2660 20),(R Z7254 u82 82),(R u20 Z2660 20),(R u20 Z2660 20)⟩,Z3591⟩,⟨⟨(R u15 Z728 15),Z5105,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1973 u104 104),(R Z5845 u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2859,Z7393,Z2859,Z2859⟩,Z3767⟩,⟨⟨Z1142,(R Z5457 u106 106),Z1142,Z1142⟩,⟨Z2250,(R (R (R Z6508 u40 40) u94 94) u104 104),Z2250,Z2250⟩,⟨Z3086,(R Z7684 u92 92),Z3086,Z3086⟩,Z4152⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4540,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u62 Z1504 62),Z5606,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u49 Z2515 49),(R (R Z7009 u40 40) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3318,(R (R (R Z7824 u40 40) u104 104) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u88 (R u68 Z391 68) 88),Z4809,(R u88 (R u68 Z391 68) 88),(R u88 (R u68 Z391 68) 88)⟩,⟨Z1832,Z5745,Z1832,Z1832⟩,⟨(R Z2698 u84 84),(R (R Z7286 u82 82) u108 108),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3642⟩,⟨⟨(R u15 Z767 15),(R Z5131 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2084,(R Z6184 u82 82),Z2084,Z2084⟩,⟨(R u49 Z2920 49),(R (R (R Z7581 u40 40) u94 94) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3832⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),(R Z5490 u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2326,(R (R Z6603 u40 40) u104 104),Z2326,Z2326⟩,⟨(R (R Z3123 u92 92) u108 108),(R Z7711 u94 94),(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩,Z4326⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4600,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1606,(R Z5636 u106 106),Z1606,Z1606⟩,⟨(R u113 Z2540 113),(R Z7180 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3395,(R Z7847 u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z525 15),Z4850,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1900,Z5777,Z1900,Z1900⟩,⟨Z2750,Z7328,Z2750,Z2750⟩,Z3684⟩,⟨⟨Z960,Z5153,Z960,Z960⟩,⟨Z2137,(R (R Z6266 u40 40) u104 104),Z2137,Z2137⟩,⟨(R u62 Z2976 62),(R (R Z7639 u92 92) u94 94),(R u62 Z2976 62),(R u62 Z2976 62)⟩,Z3875⟩,⟨⟨Z1283,Z5529,Z1283,Z1283⟩,⟨(R u62 Z2354 62),(R (R Z6648 u40 40) u104 104),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u62 Z3197 62),(R Z7732 u94 94),(R u62 Z3197 62),(R u62 Z3197 62)⟩,Z4378⟩⟩,⟨⟨⟨(R Z272 u22 22),(R Z4663 u106 106),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1712,(R Z5691 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2575 113),(R (R (R Z7233 u82 82) u92 92) u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3512⟩,⟨⟨Z669,Z4874,Z669,Z669⟩,⟨Z1941,Z5804,Z1941,Z1941⟩,⟨Z2806,(R (R Z7355 u40 40) u104 104),Z2806,Z2806⟩,Z3733⟩,⟨⟨(R Z1048 u22 22),(R Z5175 u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2209,(R Z6458 u92 92),Z2209,Z2209⟩,⟨(R u63 Z3019 63),(R Z7665 u92 92),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z4006⟩,⟨⟨(R (R (R Z1336 u82 82) u92 92) u94 94),Z5551,(R (R (R Z1336 u82 82) u92 92) u94 94),(R (R (R Z1336 u82 82) u92 92) u94 94)⟩,⟨Z2376,(R (R (R Z6910 u40 40) u82 82) u104 104),Z2376,Z2376⟩,⟨(R u127 Z3248 127),(R Z7754 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩,Z4448⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4520,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1470,Z5578,Z1470,Z1470⟩,⟨(R Z2475 u40 40),(R Z6991 u94 94),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3270 63),(R (R Z7799 u40 40) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4757,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1798,Z5730,Z1798,Z1798⟩,⟨(R u20 Z2667 20),(R (R (R Z7265 u40 40) u82 82) u104 104),(R u20 Z2667 20),(R u20 Z2667 20)⟩,Z3615⟩,⟨⟨(R u15 Z735 15),Z5109,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1977,Z5858,Z1977,Z1977⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7436 u94 94),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3793⟩,⟨⟨(R u88 Z1158 88),Z5461,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2259,Z6540,Z2259,Z2259⟩,⟨Z3093,(R Z7688 u94 94),Z3093,Z3093⟩,(R Z4162 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4548,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1512,Z5613,Z1512,Z1512⟩,⟨(R u113 Z2527 113),(R (R Z7016 u40 40) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3325,(R (R Z7828 u40 40) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u1 Z426 1),Z4815,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u68 Z1848 68),Z5753,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u49 Z2706 49),Z7294,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3649⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5138,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2104,(R Z6196 u82 82),Z2104,Z2104⟩,⟨(R u113 Z2943 113),(R Z7592 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3849⟩,⟨⟨Z1239,Z5503,Z1239,Z1239⟩,⟨Z2330,Z6626,Z2330,Z2330⟩,⟨(R u63 (R u62 Z3127 62) 63),(R (R (R Z7715 u40 40) u94 94) u104 104),(R u63 (R u62 Z3127 62) 63),(R u63 (R u62 Z3127 62) 63)⟩,Z4338⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4616,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1630 u24 24),Z5654,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2545 49),(R Z7186 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3452⟩,⟨⟨(R u15 Z621 15),Z4854,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1918,Z5784,Z1918,Z1918⟩,⟨(R u62 Z2764 62),(R (R (R Z7336 u40 40) u92 92) u104 104),(R u62 Z2764 62),(R u62 Z2764 62)⟩,Z3699⟩,⟨⟨(R Z965 u84 84),(R Z5158 u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2142,(R (R Z6323 u40 40) u104 104),Z2142,Z2142⟩,⟨(R u62 Z2982 62),(R Z7644 u92 92),(R u62 Z2982 62),(R u62 Z2982 62)⟩,Z3881⟩,⟨⟨Z1288,Z5534,Z1288,Z1288⟩,⟨(R u62 Z2358 62),(R Z6656 u108 108),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u62 Z3201 62),Z7740,(R u62 Z3201 62),(R u62 Z3201 62)⟩,Z4388⟩⟩,⟨⟨⟨(R u86 Z287 86),Z4680,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1736,Z5711,Z1736,Z1736⟩,⟨(R u49 Z2608 49),(R (R Z7237 u82 82) u92 92),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3524⟩,⟨⟨(R Z692 u10 10),(R Z4886 u106 106),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1955,Z5812,Z1955,Z1955⟩,⟨(R u63 Z2815 63),(R (R Z7363 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3739⟩,⟨⟨(R u86 Z1057 86),Z5190,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2214,(R (R (R Z6468 u40 40) u92 92) u104 104),Z2214,Z2214⟩,⟨(R u63 Z3037 63),(R (R (R Z7670 u40 40) u92 92) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4016⟩,⟨⟨Z1382,Z5556,Z1382,Z1382⟩,⟨(R (R Z2395 u106 106) u126 126),(R Z6920 u92 92),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨(R u127 Z3252 127),(R Z7759 u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩,Z4458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4526 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1492,Z5584,Z1492,Z1492⟩,⟨(R Z2479 u40 40),Z6995,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3274 63),(R Z7803 u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z349,Z4763,Z349,Z349⟩,⟨Z1813,(R Z5735 u106 106),Z1813,Z1813⟩,⟨Z2684,(R (R (R Z7274 u40 40) u82 82) u104 104),Z2684,Z2684⟩,Z3619⟩,⟨⟨(R u79 Z749 79),Z5113,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2002 u40 40),(R Z6056 u92 92),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u88 Z2889 88),(R (R Z7471 u40 40) u104 104),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3817⟩,⟨⟨Z1181,(R Z5474 u106 106),Z1181,Z1181⟩,⟨(R Z2267 u12 12),Z6548,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3097,(R (R Z7692 u94 94) u108 108),Z3097,Z3097⟩,Z4174⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4572,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5618 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2531 113),(R (R Z7020 u40 40) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3341,(R (R Z7832 u40 40) u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z449 65),Z4823,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1871,Z5758,Z1871,Z1871⟩,⟨(R u113 Z2731 113),Z7301,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3660⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5142,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2109,(R (R (R Z6206 u40 40) u82 82) u104 104),Z2109,Z2109⟩,⟨(R u113 Z2953 113),(R (R (R Z7613 u40 40) u104 104) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3860⟩,⟨⟨Z1262,(R Z5514 u106 106),Z1262,Z1262⟩,⟨Z2345,(R (R (R Z6634 u40 40) u104 104) u108 108),Z2345,Z2345⟩,⟨(R u127 Z3163 127),(R Z7722 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4344 u106 106)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4638,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5658,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2549 49),(R (R Z7216 u82 82) u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3465⟩,⟨⟨(R u79 Z646 79),Z4859,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1923,Z5792,Z1923,Z1923⟩,⟨Z2782,(R Z7342 u92 92),Z2782,Z2782⟩,Z3706⟩,⟨⟨(R u20 Z974 20),Z5162,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2150,(R Z6408 u94 94),Z2150,Z2150⟩,⟨Z3006,(R Z7648 u92 92),Z3006,Z3006⟩,Z3885⟩,⟨⟨Z1293,Z5538,Z1293,Z1293⟩,⟨(R u62 Z2362 62),(R Z6678 u108 108),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u63 Z3233 63),Z7744,(R u63 Z3233 63),(R u63 Z3233 63)⟩,Z4408⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4694,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R (R Z1760 u66 66) u106 106),Z5715,(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,⟨(R u113 Z2624 113),(R (R Z7244 u82 82) u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3542⟩,⟨⟨(R Z696 u10 10),Z5088,(R Z696 u10 10),(R Z696 u10 10)⟩,⟨Z1959,(R Z5820 u106 106),Z1959,Z1959⟩,⟨(R u127 Z2837 127),Z7375,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3758⟩,⟨⟨Z1075,Z5427,Z1075,Z1075⟩,⟨(R (R Z2237 u75 75) u108 108),(R Z6478 u92 92),(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,⟨(R u127 Z3051 127),(R Z7674 u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4034⟩,⟨⟨(R Z1393 u75 75),Z5562,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R (R Z2399 u106 106) u126 126),Z6928,(R (R Z2399 u106 106) u126 126),(R (R Z2399 u106 106) u126 126)⟩,⟨(R u127 Z3256 127),Z7763,(R u127 Z3256 127),(R u127 Z3256 127)⟩,Z4478⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4534,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1497 u94 94),(R Z5601 u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2509 49),Z7000,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3298 127),(R (R (R Z7818 u40 40) u104 104) u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4799,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1818,Z5740,Z1818,Z1818⟩,⟨Z2694,(R (R Z7278 u82 82) u108 108),Z2694,Z2694⟩,Z3635⟩,⟨⟨(R u15 Z760 15),Z5125,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2027 u104 104),Z6092,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u88 Z2903 88),(R Z7572 u92 92),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3828⟩,⟨⟨(R u88 Z1217 88),(R Z5481 u106 106),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2317,Z6568,Z2317,Z2317⟩,⟨(R Z3119 u92 92),(R (R (R Z7698 u40 40) u94 94) u104 104),(R Z3119 u92 92),(R Z3119 u92 92)⟩,Z4184⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u84 84),Z4592,(R (R u68 (R Z190 u66 66) 68) u84 84),(R (R u68 (R Z190 u66 66) 68) u84 84)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5623,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2535 113),Z7032,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3380,Z7839,Z3380,Z3380⟩⟩,⟨⟨(R u76 (R u74 Z488 74) 76),Z4829,(R u76 (R u74 Z488 74) 76),(R u76 (R u74 Z488 74) 76)⟩,⟨Z1893,(R Z5770 u106 106),Z1893,Z1893⟩,⟨(R u113 Z2739 113),(R Z7320 u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3668⟩,⟨⟨Z917,Z5146,Z917,Z917⟩,⟨(R Z2131 u106 106),(R Z6222 u82 82),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2965,(R (R Z7635 u92 92) u94 94),Z2965,Z2965⟩,Z3864⟩,⟨⟨Z1268,Z5523,Z1268,Z1268⟩,⟨Z2350,(R (R Z6640 u40 40) u104 104),Z2350,Z2350⟩,⟨(R Z3175 u126 126),(R Z7727 u94 94),(R Z3175 u126 126),(R Z3175 u126 126)⟩,Z4358⟩⟩,⟨⟨⟨Z258,(R Z4658 u106 106),Z258,Z258⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5669,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2569 113),(R (R (R Z7227 u82 82) u92 92) u94 94),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3495⟩,⟨⟨(R u79 Z657 79),(R Z4869 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1931,(R Z5798 u106 106),Z1931,Z1931⟩,⟨(R u86 Z2792 86),(R Z7349 u94 94),(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3722⟩,⟨⟨(R (R u20 (R Z995 u4 4) 20) u24 24),Z5170,(R (R u20 (R Z995 u4 4) 20) u24 24),(R (R u20 (R Z995 u4 4) 20) u24 24)⟩,⟨Z2189,(R (R Z6450 u92 92) u94 94),Z2189,Z2189⟩,⟨(R Z3015 u106 106),(R (R (R Z7653 u40 40) u92 92) u104 104),(R Z3015 u106 106),(R Z3015 u106 106)⟩,Z3990⟩,⟨⟨Z1301,(R Z5544 u106 106),Z1301,Z1301⟩,⟨Z2366,Z6702,Z2366,Z2366⟩,⟨(R u63 Z3238 63),(R (R Z7750 u40 40) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩,Z4422⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4710,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1770,Z5721,Z1770,Z1770⟩,⟨(R u113 Z2636 113),(R Z7248 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3572⟩,⟨⟨(R u74 Z715 74),Z5099,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1969,(R Z5840 u106 106),Z1969,Z1969⟩,⟨(R u127 Z2849 127),(R (R Z7381 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3762⟩,⟨⟨(R u88 (R u86 Z1118 86) 88),Z5441,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2244,(R Z6490 u92 92),Z2244,Z2244⟩,⟨(R u127 Z3062 127),(R (R Z7679 u92 92) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4142⟩,⟨⟨Z1401,(R Z5567 u106 106),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z6975 u40 40) u92 92) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3261 127),Z7767,(R u127 Z3261 127),(R u127 Z3261 127)⟩,Z4492⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4514,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z1412 20),Z5573,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6981 u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 (R u62 Z3267 62) 63),(R (R Z7779 u40 40) u104 104),(R u63 (R u62 Z3267 62) 63),(R u63 (R u62 Z3267 62) 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4754,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1791,Z5727,Z1791,Z1791⟩,⟨Z2664,(R Z7256 u82 82),Z2664,Z2664⟩,Z3596⟩,⟨⟨(R u15 Z730 15),Z5106,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1974 u104 104),(R Z5847 u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2880 u40 40),Z7395,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3769⟩,⟨⟨(R Z1153 u24 24),Z5458,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2253,(R (R Z6514 u94 94) u108 108),Z2253,Z2253⟩,⟨Z3087,(R Z7685 u92 92),Z3087,Z3087⟩,Z4154⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4542,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1506,Z5608,Z1506,Z1506⟩,⟨(R u49 Z2524 49),Z7010,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3320,(R (R (R Z7825 u40 40) u104 104) u108 108),Z3320,Z3320⟩⟩,⟨⟨Z406,Z4810,Z406,Z406⟩,⟨(R (R Z1841 u4 4) u40 40),Z5747,(R (R Z1841 u4 4) u40 40),(R (R Z1841 u4 4) u40 40)⟩,⟨(R Z2699 u84 84),(R Z7287 u82 82),(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3644⟩,⟨⟨(R u15 Z768 15),Z5134,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2086,(R (R Z6186 u82 82) u92 92),Z2086,Z2086⟩,⟨(R u49 Z2921 49),(R Z7582 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3842⟩,⟨⟨Z1235,(R Z5491 u106 106),Z1235,Z1235⟩,⟨Z2327,(R (R Z6604 u40 40) u104 104),Z2327,Z2327⟩,⟨Z3124,(R (R (R Z7712 u40 40) u94 94) u104 104),Z3124,Z3124⟩,Z4328⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4604,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1627 u24 24),Z5641,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2541,(R (R (R Z7181 u40 40) u82 82) u104 104),Z2541,Z2541⟩,⟨Z3397,(R Z7848 u108 108),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z531 15),Z4851,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1901,Z5779,Z1901,Z1901⟩,⟨Z2753,Z7331,Z2753,Z2753⟩,Z3686⟩,⟨⟨Z961,Z5154,Z961,Z961⟩,⟨Z2138,(R (R Z6268 u40 40) u104 104),Z2138,Z2138⟩,⟨(R u62 Z2977 62),(R (R Z7640 u92 92) u94 94),(R u62 Z2977 62),(R u62 Z2977 62)⟩,Z3878⟩,⟨⟨Z1285,Z5530,Z1285,Z1285⟩,⟨Z2355,(R (R Z6651 u40 40) u104 104),Z2355,Z2355⟩,⟨(R u62 Z3198 62),Z7733,(R u62 Z3198 62),(R u62 Z3198 62)⟩,Z4380⟩⟩,⟨⟨⟨(R u86 Z276 86),(R Z4664 u106 106),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1723,Z5703,Z1723,Z1723⟩,⟨(R Z2593 u82 82),(R (R Z7234 u82 82) u92 92),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3515⟩,⟨⟨Z671,Z4878,Z671,Z671⟩,⟨Z1942,Z5805,Z1942,Z1942⟩,⟨(R u63 Z2808 63),Z7358,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3735⟩,⟨⟨(R u86 Z1051 86),(R Z5176 u106 106),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2210,(R Z6464 u92 92),Z2210,Z2210⟩,⟨(R u63 Z3023 63),(R (R (R Z7667 u40 40) u92 92) u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z4007⟩,⟨⟨Z1343,(R Z5552 u106 106),Z1343,Z1343⟩,⟨Z2378,(R (R Z6912 u82 82) u108 108),Z2378,Z2378⟩,⟨(R u127 Z3249 127),Z7755,(R u127 Z3249 127),(R u127 Z3249 127)⟩,Z4450⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4522,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1471,Z5579,Z1471,Z1471⟩,⟨(R Z2476 u40 40),Z6992,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3271 63),(R (R Z7800 u40 40) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4759,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1799,(R Z5732 u106 106),Z1799,Z1799⟩,⟨Z2668,(R (R Z7267 u82 82) u108 108),Z2668,Z2668⟩,Z3616⟩,⟨⟨(R u15 Z739 15),Z5110,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1998 u40 40),Z5869,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7448 u108 108),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3794⟩,⟨⟨(R u88 Z1161 88),Z5462,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2264 u12 12),(R (R Z6542 u40 40) u104 104),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3094,(R Z7689 u94 94),Z3094,Z3094⟩,(R Z4164 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4560,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u62 Z1513 62),Z5614,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u113 Z2528 113),(R (R (R Z7017 u40 40) u104 104) u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3326,(R (R Z7829 u40 40) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4817,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u68 Z1854 68),(R Z5754 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u49 Z2707 49),(R Z7296 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3652⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5139,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2105,(R Z6199 u82 82),Z2105,Z2105⟩,⟨(R u113 Z2946 113),(R (R Z7598 u40 40) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3854⟩,⟨⟨Z1248,Z5504,Z1248,Z1248⟩,⟨Z2342,Z6628,Z2342,Z2342⟩,⟨(R u63 (R u62 Z3128 62) 63),(R (R (R Z7716 u40 40) u94 94) u104 104),(R u63 (R u62 Z3128 62) 63),(R u63 (R u62 Z3128 62) 63)⟩,(R Z4341 u106 106)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4624 u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1631 u24 24),Z5655,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2546 49),(R (R (R Z7195 u40 40) u82 82) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3456⟩,⟨⟨(R u15 Z622 15),Z4855,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1919,Z5786,Z1919,Z1919⟩,⟨Z2765,(R (R Z7338 u92 92) u108 108),Z2765,Z2765⟩,Z3701⟩,⟨⟨(R Z966 u84 84),Z5159,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2144,Z6346,Z2144,Z2144⟩,⟨(R u62 Z2984 62),(R (R (R Z7645 u40 40) u92 92) u104 104),(R u62 Z2984 62),(R u62 Z2984 62)⟩,Z3882⟩,⟨⟨Z1289,(R Z5535 u106 106),Z1289,Z1289⟩,⟨Z2359,Z6670,Z2359,Z2359⟩,⟨(R u62 Z3202 62),(R (R Z7741 u40 40) u104 104),(R u62 Z3202 62),(R u62 Z3202 62)⟩,(R Z4396 u106 106)⟩⟩,⟨⟨⟨Z288,Z4682,Z288,Z288⟩,⟨Z1737,Z5712,Z1737,Z1737⟩,⟨(R u113 Z2621 113),(R (R Z7240 u82 82) u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3525⟩,⟨⟨(R Z693 u10 10),Z4898,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1956,Z5814,Z1956,Z1956⟩,⟨(R u63 Z2821 63),Z7367,(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3741⟩,⟨⟨(R u86 Z1058 86),Z5420,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2215,(R Z6470 u92 92),Z2215,Z2215⟩,⟨(R u127 Z3045 127),(R (R (R Z7671 u40 40) u92 92) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4024 u106 106)⟩,⟨⟨(R (R Z1388 u75 75) u92 92),Z5557,(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨(R Z2396 u106 106),Z6922,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3253 127),(R Z7760 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩,Z4470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4527 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1494 u94 94),Z5598,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R (R (R Z2502 u80 80) u104 104) u108 108),Z6997,(R (R (R Z2502 u80 80) u104 104) u108 108),(R (R (R Z2502 u80 80) u104 104) u108 108)⟩,⟨(R u127 Z3295 127),Z7806,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z353,Z4764,Z353,Z353⟩,⟨Z1814,(R Z5736 u106 106),Z1814,Z1814⟩,⟨Z2685,(R (R (R Z7275 u40 40) u82 82) u104 104),Z2685,Z2685⟩,Z3620⟩,⟨⟨(R u79 Z750 79),Z5116,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2003,Z6064,Z2003,Z2003⟩,⟨(R u88 Z2892 88),(R (R Z7567 u92 92) u94 94),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3823⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),Z5477,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2295,(R Z6552 u108 108),Z2295,Z2295⟩,⟨Z3099,(R Z7693 u94 94),Z3099,Z3099⟩,Z4176⟩⟩,⟨⟨⟨(R u76 (R u68 Z172 68) 76),Z4574,(R u76 (R u68 Z172 68) 76),(R u76 (R u68 Z172 68) 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5619,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2532 113),(R (R Z7021 u40 40) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3372,(R Z7833 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z450 65),Z4824,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1873,Z5759,Z1873,Z1873⟩,⟨(R u113 Z2732 113),Z7303,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3661⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5143,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2122,(R (R (R Z6207 u40 40) u82 82) u104 104),Z2122,Z2122⟩,⟨(R u113 Z2955 113),(R (R Z7614 u40 40) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3861⟩,⟨⟨Z1264,Z5517,Z1264,Z1264⟩,⟨Z2347,(R (R (R Z6635 u40 40) u104 104) u108 108),Z2347,Z2347⟩,⟨(R u127 Z3164 127),(R (R Z7723 u94 94) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4350⟩⟩,⟨⟨⟨Z244,(R Z4652 u106 106),Z244,Z244⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5659,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2550 49),(R (R (R Z7220 u40 40) u82 82) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3467⟩,⟨⟨(R u79 Z647 79),Z4865,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1924,Z5794,Z1924,Z1924⟩,⟨(R u86 Z2783 86),(R Z7343 u94 94),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3710⟩,⟨⟨(R u20 Z979 20),Z5163,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2153,Z6410,Z2153,Z2153⟩,⟨(R (R Z3012 u106 106) u126 126),(R Z7649 u92 92),(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩,Z3886⟩,⟨⟨Z1295,Z5539,Z1295,Z1295⟩,⟨Z2363,(R Z6686 u108 108),Z2363,Z2363⟩,⟨(R u63 Z3234 63),Z7746,(R u63 Z3234 63),(R u63 Z3234 63)⟩,Z4410⟩⟩,⟨⟨⟨Z300,Z4696,Z300,Z300⟩,⟨(R (R Z1762 u66 66) u106 106),Z5717,(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,⟨(R u113 Z2633 113),(R (R Z7245 u82 82) u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3543⟩,⟨⟨(R Z697 u10 10),Z5093,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1960,Z5835,Z1960,Z1960⟩,⟨(R u127 Z2840 127),(R (R Z7377 u40 40) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3759⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),Z5428,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R (R Z2238 u75 75) u108 108),(R Z6482 u92 92),(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨(R u127 Z3056 127),(R Z7676 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4036⟩,⟨⟨Z1395,Z5563,Z1395,Z1395⟩,⟨(R (R Z2400 u106 106) u126 126),Z6929,(R (R Z2400 u106 106) u126 126),(R (R Z2400 u106 106) u126 126)⟩,⟨(R u127 Z3257 127),Z7764,(R u127 Z3257 127),(R u127 Z3257 127)⟩,Z4480⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4536,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1499,Z5603,Z1499,Z1499⟩,⟨(R u49 Z2510 49),Z7001,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3299 127),(R (R Z7819 u40 40) u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R (R (R Z378 u4 4) u24 24) u40 40),Z4802,(R (R (R Z378 u4 4) u24 24) u40 40),(R (R (R Z378 u4 4) u24 24) u40 40)⟩,⟨Z1820,Z5741,Z1820,Z1820⟩,⟨(R Z2695 u84 84),(R Z7282 u82 82),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3637⟩,⟨⟨(R u15 Z761 15),Z5127,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2028 u104 104),Z6096,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2906 u104 104),(R Z7575 u92 92),(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z3829⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),Z5486,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2318,(R (R Z6575 u40 40) u104 104),Z2318,Z2318⟩,⟨(R (R Z3120 u92 92) u108 108),(R (R Z7700 u94 94) u108 108),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩,Z4314⟩⟩,⟨⟨⟨Z194,(R Z4594 u106 106),Z194,Z194⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5630,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2536 113),(R Z7173 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3392,Z7842,Z3392,Z3392⟩⟩,⟨⟨(R u76 (R u74 Z497 74) 76),Z4836,(R u76 (R u74 Z497 74) 76),(R u76 (R u74 Z497 74) 76)⟩,⟨Z1894,(R Z5771 u106 106),Z1894,Z1894⟩,⟨(R u113 Z2743 113),Z7322,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3670⟩,⟨⟨(R u20 Z922 20),Z5148,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z2133 u106 106),(R Z6232 u82 82),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u62 Z2966 62),(R (R (R (R Z7636 u40 40) u92 92) u94 94) u104 104),(R u62 Z2966 62),(R u62 Z2966 62)⟩,Z3866⟩,⟨⟨Z1273,(R Z5525 u106 106),Z1273,Z1273⟩,⟨(R u62 Z2351 62),(R (R Z6643 u40 40) u104 104),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u62 Z3194 62),(R Z7728 u94 94),(R u62 Z3194 62),(R u62 Z3194 62)⟩,Z4362⟩⟩,⟨⟨⟨Z262,(R Z4660 u106 106),Z262,Z262⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5673 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2570 113),(R (R Z7228 u82 82) u92 92),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3496⟩,⟨⟨(R u79 Z658 79),Z4870,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1932,(R Z5799 u106 106),Z1932,Z1932⟩,⟨(R u86 Z2795 86),(R Z7350 u94 94),(R u86 Z2795 86),(R u86 Z2795 86)⟩,Z3725⟩,⟨⟨(R (R u20 (R Z996 u4 4) 20) u24 24),(R Z5172 u106 106),(R (R u20 (R Z996 u4 4) 20) u24 24),(R (R u20 (R Z996 u4 4) 20) u24 24)⟩,⟨Z2191,(R (R Z6452 u92 92) u94 94),Z2191,Z2191⟩,⟨(R (R Z3016 u106 106) u126 126),(R Z7659 u92 92),(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩,Z3994⟩,⟨⟨Z1303,Z5547,Z1303,Z1303⟩,⟨(R u62 Z2367 62),Z6706,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u63 Z3241 63),(R (R Z7751 u40 40) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩,Z4426⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4712,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1786,Z5722,Z1786,Z1786⟩,⟨Z2645,(R (R (R Z7250 u40 40) u82 82) u104 104),Z2645,Z2645⟩,Z3575⟩,⟨⟨(R (R Z721 u80 80) u94 94),Z5100,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨Z1970,(R Z5841 u106 106),Z1970,Z1970⟩,⟨(R u127 Z2850 127),(R (R Z7382 u40 40) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3763⟩,⟨⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z5454,(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2245,(R Z6492 u92 92),Z2245,Z2245⟩,⟨(R u127 Z3063 127),(R (R Z7681 u92 92) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4145⟩,⟨⟨(R u20 Z1403 20),(R Z5568 u106 106),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6976 u92 92),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3263 127),Z7768,(R u127 Z3263 127),(R u127 Z3263 127)⟩,Z4494⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24115 ok24115)
