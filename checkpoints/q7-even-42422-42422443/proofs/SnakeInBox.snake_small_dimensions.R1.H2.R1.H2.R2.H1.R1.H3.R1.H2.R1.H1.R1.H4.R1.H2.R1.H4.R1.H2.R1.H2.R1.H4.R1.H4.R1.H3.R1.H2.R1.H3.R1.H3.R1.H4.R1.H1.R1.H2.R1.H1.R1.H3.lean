import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s28481 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 89620667023388) (lf 1099008064738918470) (lf 57349)) (node (lf 127555698213028) (lf 963880281621315608) (lf 127555698213028) (lf 127555698213028)) (node (lf 5973368853) (lf 134153237594132) (lf 5973368853) (lf 5973368853)) (node (lf 16846315739) (lf 7748542319452104507412) (lf 16846315739) (lf 16846315739))) (node (node (lf 11476787339) (lf 109963646361658) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730989123407757334) (lf 9298077833243826683932) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718491165) (lf 846770192460890120) (lf 68725718491165) (lf 68725718491165)) (node (lf 3318163) (lf 7969885242734605287460) (lf 3318163) (lf 3318163))) (node (node (lf 10268893331) (lf 981902379597906006) (lf 10268893331) (lf 10268893331)) (node (lf 516151) (lf 13422297140) (lf 516151) (lf 516151)) (node (lf 13282196226605860044900) (lf 8707529812508821061644) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3506497) (lf 8707755008982864412714) (lf 3506497) (lf 3506497))) (node (node (lf 6936696433977169445004) (lf 113263120072720) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 129207314800843) (lf 963882476215304256) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846315699) (lf 8560262104693537964044) (lf 16846315699) (lf 16846315699)) (node (lf 3187075) (lf 1062950674377703480) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335435) (lf 89620667564060) (lf 8707908153360427843666) (lf 1335435)) (node (lf 1941669) (lf 9150548914451132366872) (lf 1941669) (lf 1941669)) (node (lf 119311441748167) (lf 134154914824255) (lf 119311441748167) (lf 119311441748167)) (node (lf 141304224719085) (lf 1099005862360186900) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10537246853) (lf 112161125400640) (lf 10537246853) (lf 10537246853)) (node (lf 66524279136281) (lf 109963645501486) (lf 66524279136281) (lf 66524279136281)) (node (lf 106994141370981130044981282) (lf 945857082320945160) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424537) (lf 1098997067340775460) (lf 3424537) (lf 3424537))) (node (node (lf 84628054144109948558278664) (lf 1135043456478969976) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1728707) (lf 963882476215304244) (lf 1728707) (lf 1728707)) (node (lf 16040960235) (lf 6567788564747913576460) (lf 16040960235) (lf 16040960235)) (node (lf 3244363) (lf 7969840214434912895026) (lf 3244363) (lf 3244363))) (node (node (lf 1319063) (lf 702645107840745496) (lf 1319063) (lf 1319063)) (node (lf 59928551710733) (lf 981896882375311436) (lf 59928551710733) (lf 59928551710733)) (node (lf 7986667575) (lf 7748371182666264117268) (lf 7986667575) (lf 7986667575)) (node (lf 89620398759960) (lf 7748542341442337062972) (lf 89620398759960) (lf 89620398759960)))) (node (node (node (lf 10000375941) (lf 10939662382) (lf 10000375941) (lf 10000375941)) (node (lf 92487031319406406267060242) (lf 918820090991247388) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 14564384921) (lf 76971988058120) (lf 14564384921) (lf 14564384921)) (node (lf 974959) (lf 6936777502612443775012) (lf 974959) (lf 974959))) (node (node (lf 5570207763) (lf 112163609403468) (lf 5570207763) (lf 5570207763)) (node (lf 67623924883483) (lf 113263120072750) (lf 67623924883483) (lf 67623924883483)) (node (lf 7315726437) (lf 107758314094600) (lf 7315726437) (lf 7315726437)) (node (lf 3309861) (lf 7231970444888118886438) (lf 3309861) (lf 3309861))) (node (node (lf 1269787) (lf 85765396856848) (lf 1269787) (lf 1269787)) (node (lf 12027736546106338197510) (lf 1135043453861691444) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13429788193594314408012) (lf 7969822179145682452492) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3359067) (lf 8707908135768241799218) (lf 3359067) (lf 3359067))) (node (node (lf 1319069) (lf 981868287690653720) (lf 1319069) (lf 1319069)) (node (lf 1062962225558880396) (lf 136352864600176) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13872496543862660726840) (lf 7231925398996240449556) (lf 13872496543862660726840) (lf 13872496543862660726840)) (node (lf 112163272884240) (lf 1099005865044541500) (lf 112163272884240) (lf 112163272884240)))) (node (node (node (lf 13745036271623) (lf 107214598045750) (lf 13745036271623) (lf 13745036271623)) (node (lf 33538930286629) (lf 918820090991345692) (lf 33538930286629) (lf 33538930286629)) (node (lf 104576584825607806998102042) (lf 765702099425329160) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8658067577) (lf 7231970443788607258660) (lf 8658067577) (lf 8658067577))) (node (node (lf 1946361877) (lf 981896879892283468) (lf 1946361877) (lf 1946361877)) (node (lf 33539064504349) (lf 136347495825454) (lf 33539064504349) (lf 33539064504349)) (node (lf 7047274535) (lf 134154914824200) (lf 7047274535) (lf 7047274535)) (node (lf 3424565) (lf 1099005863568146470) (lf 3424565) (lf 3424565))) (node (node (lf 1286173) (lf 112155286732816) (lf 1286173) (lf 1286173)) (node (lf 128107668906181) (lf 927843783054721082) (lf 128107668906181) (lf 128107668906181)) (node (lf 131407344877774) (lf 8560172032700990390284) (lf 131407344877774) (lf 131407344877774)) (node (lf 3342697) (lf 882806688208945208) (lf 3342697) (lf 3342697))) (node (node (lf 1351813) (lf 900819991233216536) (lf 1351813) (lf 1351813)) (node (lf 7583932433) (lf 9150566958536455831630) (lf 7583932433) (lf 7583932433)) (node (lf 9445854497302812360920) (lf 7453331363877431509012) (lf 9445854497302812360920) (lf 9445854497302812360920)) (node (lf 107212584779800) (lf 1062957271447470148) (lf 107212584779800) (lf 107212584779800))))) (node (node (node (node (lf 548871) (lf 837759151358033948) (lf 1098997069890912330) (lf 548871)) (node (lf 12550758539) (lf 1135017067461705752) (lf 12550758539) (lf 12550758539)) (node (lf 6241853509) (lf 846767995786592294) (lf 6241853509) (lf 6241853509)) (node (lf 16846119099) (lf 7969939277134040809492) (lf 16846119099) (lf 16846119099))) (node (node (lf 13624500363) (lf 927843788759089210) (lf 13624500363) (lf 13624500363)) (node (lf 135801968418983) (lf 9150512887853136592924) (lf 135801968418983) (lf 135801968418983)) (node (lf 2097368) (lf 846774590507466760) (lf 2097368) (lf 2097368)) (node (lf 3227913) (lf 7969903257133114802212) (lf 3227913) (lf 3227913))) (node (node (lf 12282159251) (lf 1117010368419266646) (lf 12282159251) (lf 12282159251)) (node (lf 11806208975238779568160) (lf 119852807749684) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1621361844068098148) (lf 6567779557548658819084) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3195205) (lf 134151827849258) (lf 3195205) (lf 3195205))) (node (node (lf 846763051944411276) (lf 136352864600080) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8634058123378647646346) (lf 1135019264605519936) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1135043461982863588) (lf 1062926485121892364) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3416479) (lf 1099008063799394360) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7158066364012550996100) (lf 1135014318951071772) (lf 134154914857048) (lf 7158066364012550996100)) (node (lf 15906152589) (lf 837755296490569756) (lf 15906152589) (lf 15906152589)) (node (lf 972895731106496662) (lf 134155988697151) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 9445872513900345131196) (lf 7305658340891777351716) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1171471) (lf 117658683621440) (lf 1171471) (lf 1171471)) (node (lf 66524816023577) (lf 102262098051118) (lf 66524816023577) (lf 66524816023577)) (node (lf 1876163) (lf 1062950674377408520) (lf 1876163) (lf 1876163)) (node (lf 3375389) (lf 8707908128071660404772) (lf 3375389) (lf 3375389))) (node (node (lf 84628054252200188107194376) (lf 819738698689216528) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 125907840344261) (lf 1135019264605519924) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040943819) (lf 8560036924712169029644) (lf 16040943819) (lf 16040943819)) (node (lf 3244369) (lf 1098981675117281330) (lf 3244369) (lf 3244369))) (node (node (lf 1269903) (lf 702645109048705048) (lf 1269903) (lf 1269903)) (node (lf 7315628109) (lf 963883583377424462) (lf 7315628109) (lf 7315628109)) (node (lf 16712130743) (lf 8707601874500905631764) (lf 16712130743) (lf 16712130743)) (node (lf 89620398407696) (lf 1098989372369879100) (lf 89620398407696) (lf 89620398407696)))) (node (node (node (lf 13221798021) (lf 100066497314868) (lf 13221798021) (lf 13221798021)) (node (lf 133603213598867) (lf 85769423585308) (lf 133603213598867) (lf 133603213598867)) (node (lf 16711885001) (lf 738671705165299720) (lf 16711885001) (lf 16711885001)) (node (lf 2105595) (lf 8560090981101837107236) (lf 2105595) (lf 2105595))) (node (node (lf 10134659219) (lf 119860190797914) (lf 10134659219) (lf 10134659219)) (node (lf 103916399648923) (lf 138551887888430) (lf 103916399648923) (lf 103916399648923)) (node (lf 7315693605) (lf 108857825738760) (lf 7315693605) (lf 7315693605)) (node (lf 3227943) (lf 7969876236634862157862) (lf 3227943) (lf 3227943))) (node (node (lf 3959644171) (lf 963856087935844368) (lf 3959644171) (lf 3959644171)) (node (lf 113812943986823) (lf 100063074844726) (lf 113812943986823) (lf 113812943986823)) (node (lf 15906726093) (lf 1098979473543856140) (lf 15906726093) (lf 15906726093)) (node (lf 3490139) (lf 7305757431078695960632) (lf 3490139) (lf 3490139))) (node (node (lf 319523) (lf 819738698689445912) (lf 319523) (lf 319523)) (node (lf 1695823) (lf 8043744298613848326220) (lf 1695823) (lf 1695823)) (node (lf 136905775554777) (lf 1098976175545794580) (lf 136905775554777) (lf 136905775554777)) (node (lf 119859854393360) (lf 909834883042984004) (lf 119859854393360) (lf 119859854393360)))) (node (node (node (lf 1188963496369373188) (lf 918841538581725238) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11363464596172608782356) (lf 1134992876326354972) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 137453652033690) (lf 891802890870751240) (lf 137453652033690) (lf 137453652033690)) (node (lf 8658034753) (lf 7969840206738331500580) (lf 8658034753) (lf 8658034753))) (node (node (lf 86321931657363) (lf 1117004868713644108) (lf 86321931657363) (lf 86321931657363)) (node (lf 68723839311925) (lf 109963377033268) (lf 68723839311925) (lf 68723839311925)) (node (lf 16577798375) (lf 1062977062656868360) (lf 16577798375) (lf 16577798375)) (node (lf 3359035) (lf 6936804527508742930474) (lf 3359035) (lf 3359035))) (node (node (lf 51131384569877) (lf 136347495333904) (lf 51131384569877) (lf 51131384569877)) (node (lf 127557845983430) (lf 918844287629230138) (lf 127557845983430) (lf 127557845983430)) (node (lf 13577380161132323242088) (lf 8560181039900245147660) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3309933) (lf 7969885253729721565240) (lf 3309933) (lf 3309933))) (node (node (lf 56628540203047) (lf 9150404799263056248856) (lf 56628540203047) (lf 56628540203047)) (node (lf 1728595) (lf 9298276019115222040654) (lf 1728595) (lf 1728595)) (node (lf 9445854497302006923448) (lf 8707709960891962720276) (lf 9445854497302006923448) (lf 9445854497302006923448)) (node (lf 918841536568459288) (lf 1099008064604700740) (lf 918841536568459288) (lf 918841536568459288))))) (node (node (node (node (lf 1204357) (lf 109964250284060) (lf 8707908148962381332554) (lf 1204357)) (node (lf 1548459) (lf 9150503878454858579992) (lf 1548459) (lf 1548459)) (node (lf 1531274456747098132) (lf 134152767397944) (lf 1531274456747098132) (lf 1531274456747098132)) (node (lf 14020102025499227553884) (lf 1098993767732101140) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 9887580933094851559428) (lf 981886984287633466) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 9076653869361651826838) (lf 4295393326) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17181638816) (lf 97862709297160) (lf 17181638816) (lf 17181638816)) (node (lf 3195149) (lf 7969939285930133831716) (lf 3195149) (lf 3195149))) (node (node (lf 14429905047) (lf 119859854573658) (lf 14429905047) (lf 14429905047)) (node (lf 11806492703664705568800) (lf 112163608428596) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 136904835899593) (lf 7305649320498383061004) (lf 136904835899593) (lf 136904835899593)) (node (lf 3162439) (lf 7231952437086679138354) (lf 3162439) (lf 3162439))) (node (node (lf 778273) (lf 112157702848528) (lf 778273) (lf 778273)) (node (lf 6241755211) (lf 1117005965339246656) (lf 6241755211) (lf 6241755211)) (node (lf 138554908754148) (lf 1099008060846604300) (lf 138554908754148) (lf 138554908754148)) (node (lf 3359103) (lf 8560172059089269456956) (lf 3359103) (lf 3359103)))) (node (node (node (lf 2483101701) (lf 10939269166) (lf 1062977062656868444) (lf 2483101701)) (node (lf 11142328850567594852366) (lf 963856087935991836) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1777753) (lf 738667307118723080) (lf 1777753) (lf 1777753)) (node (lf 1153060609204256956) (lf 6789167521225479897124) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 13892706443) (lf 10939662400) (lf 13892706443) (lf 13892706443)) (node (lf 16711622839) (lf 112155286831150) (lf 16711622839) (lf 16711622839)) (node (lf 1892547) (lf 945859281344233480) (lf 1892547) (lf 1892547)) (node (lf 3359007) (lf 6936777503711955402790) (lf 3359007) (lf 3359007))) (node (node (lf 119307817394325) (lf 918817891967762448) (lf 119307817394325) (lf 119307817394325)) (node (lf 1026932878649893058) (lf 1135020364117164084) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 9224444023324234301610) (lf 7748434228663000907788) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424597) (lf 1098986073163857970) (lf 3424597) (lf 3424597))) (node (node (lf 1318945) (lf 702645112269930520) (lf 1318945) (lf 1318945)) (node (lf 51132458639373) (lf 1135020369217814606) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577781943) (lf 6936723450620822208532) (lf 16577781943) (lf 16577781943)) (node (lf 10939170832) (lf 972880879779774524) (lf 10939170832) (lf 10939170832)))) (node (node (node (lf 2617434119) (lf 112161125400628) (lf 2617434119) (lf 2617434119)) (node (lf 1089973376418857106) (lf 900819991501651996) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1117012018962432152) (lf 828743699054886920) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2056439) (lf 7231952429390097743908) (lf 2056439) (lf 2056439))) (node (node (lf 12013723795) (lf 136352864952440) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150620029098) (lf 1117004865827602478) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15638241477) (lf 111056849027080) (lf 15638241477) (lf 15638241477)) (node (lf 3244331) (lf 7969885243834116915238) (lf 3244331) (lf 3244331))) (node (node (lf 10537361547) (lf 13422149648) (lf 10537361547) (lf 10537361547)) (node (lf 8486466157489772093634) (lf 109963377508406) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16980484301) (lf 846753701934104588) (lf 16980484301) (lf 16980484301)) (node (lf 3162467) (lf 846777891189915704) (lf 3162467) (lf 3162467))) (node (node (lf 1368227) (lf 918817891967991832) (lf 1368227) (lf 1368227)) (node (lf 131405532717199) (lf 1117004865827897420) (lf 131405532717199) (lf 131405532717199)) (node (lf 141303956283625) (lf 7748461254658811691028) (lf 141303956283625) (lf 141303956283625)) (node (lf 136352529055760) (lf 8560235113882099269700) (lf 136352529055760) (lf 136352529055760)))) (node (node (node (lf 1812045835) (lf 981884785264377910) (lf 1812045835) (lf 1812045835)) (node (lf 31339772796967) (lf 981894680399265820) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389369947) (lf 90166127788040) (lf 8389369947) (lf 8389369947)) (node (lf 2105593) (lf 1098981674177757220) (lf 2105593) (lf 2105593))) (node (node (lf 85772108734610) (lf 963883580894396494) (lf 85772108734610) (lf 85772108734610)) (node (lf 11658900734477227950108) (lf 1116992771199516724) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 16040911015) (lf 6124985642184786214924) (lf 16040911015) (lf 16040911015)) (node (lf 3506491) (lf 7969840210036866383914) (lf 3506491) (lf 3506491))) (node (node (lf 85837127663781805736280076) (lf 1116992771199516688) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 99740291233317385855918146) (lf 112163608428608) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7718199347) (lf 909804096717406220) (lf 7718199347) (lf 7718199347)) (node (lf 3539313) (lf 1098989372101443640) (lf 3539313) (lf 3539313))) (node (node (lf 1035927981061849222) (lf 918817891968090136) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 133605361377491) (lf 9298276023513268551766) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389615707) (lf 7969876226739257507860) (lf 8389615707) (lf 8389615707)) (node (lf 963877532842246168) (lf 1098989373040967750) (lf 963877532842246168) (lf 963877532842246168))))) (node (node (node (node (lf 1204359) (lf 963859940924637212) (lf 1098997070427783250) (lf 1204359)) (node (lf 15906201765) (lf 9150512885654113337368) (lf 15906201765) (lf 15906201765)) (node (lf 65426780905495) (lf 134153572704324) (lf 65426780905495) (lf 65426780905495)) (node (lf 14020088513050138345532) (lf 1044916484390486036) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 9887797112474035109892) (lf 1116994973108994106) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 31339772813337) (lf 138546787024942) (lf 31339772813337) (lf 31339772813337)) (node (lf 876647) (lf 846777889042399240) (lf 876647) (lf 876647)) (node (lf 3490065) (lf 1098993768805842980) (lf 3490065) (lf 3490065))) (node (node (lf 48929945329673) (lf 136350381572208) (lf 48929945329673) (lf 48929945329673)) (node (lf 680003) (lf 13422690356) (lf 680003) (lf 680003)) (node (lf 1117020816129425608) (lf 738667310877016076) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3293511) (lf 8707691962986127622194) (lf 3293511) (lf 3293511))) (node (node (lf 778267) (lf 117655261069328) (lf 778267) (lf 778267)) (node (lf 59928551710789) (lf 136347495825472) (lf 59928551710789) (lf 59928551710789)) (node (lf 8121147495) (lf 6789140490831622602772) (lf 8121147495) (lf 8121147495)) (node (lf 3473791) (lf 7748524327043827548220) (lf 3473791) (lf 3473791)))) (node (node (node (lf 4630618117) (lf 112163272884270) (lf 4630618117) (lf 4630618117)) (node (lf 30240126951443) (lf 819740897712701468) (lf 30240126951443) (lf 30240126951443)) (node (lf 8120901657) (lf 882782497342062600) (lf 8120901657) (lf 8120901657)) (node (lf 1007735) (lf 8560054952304818077732) (lf 1007735) (lf 1007735))) (node (node (lf 1140957193) (lf 138549404860480) (lf 1140957193) (lf 1140957193)) (node (lf 1531963) (lf 7516717102) (lf 1531963) (lf 1531963)) (node (lf 1990851) (lf 1062952873400696840) (lf 1990851) (lf 1990851)) (node (lf 3178789) (lf 6936804525309719674918) (lf 3178789) (lf 3178789))) (node (node (lf 7969822190145161576596) (lf 83570400100368) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1026932878448541828) (lf 1135024762163740724) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 68727060930637) (lf 1098976175008923660) (lf 68727060930637) (lf 68727060930637)) (node (lf 3424599) (lf 1098989371698790450) (lf 3424599) (lf 3424599))) (node (node (lf 2214797329) (lf 837753097467314200) (lf 2214797329) (lf 2214797329)) (node (lf 112713566560397) (lf 1135024767264325718) (lf 112713566560397) (lf 112713566560397)) (node (lf 66527500640313) (lf 6789167512429386874900) (lf 66527500640313) (lf 66527500640313)) (node (lf 13086752784) (lf 1044938474623041596) (lf 13086752784) (lf 13086752784)))) (node (node (node (lf 11208417415) (lf 136352529055796) (lf 11208417415) (lf 11208417415)) (node (lf 31339638579221) (lf 7527109337371195686940) (lf 31339638579221) (lf 31339638579221)) (node (lf 67626072694811) (lf 1044916484389896200) (lf 67626072694811) (lf 67626072694811)) (node (lf 2023615) (lf 828752497564123172) (lf 2023615) (lf 2023615))) (node (node (lf 14161436819) (lf 138551887888451) (lf 14161436819) (lf 14161436819)) (node (lf 1548349) (lf 117655261069358) (lf 1548349) (lf 1548349)) (node (lf 16443547813) (lf 1044950569250865160) (lf 16443547813) (lf 16443547813)) (node (lf 3506479) (lf 1098997067474993190) (lf 3506479) (lf 3506479))) (node (node (lf 14698111123) (lf 138546786975760) (lf 14698111123) (lf 14698111123)) (node (lf 8486466157489704943750) (lf 9150512902146787754038) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584210991) (lf 7453367388276404027404) (lf 7584210991) (lf 7584210991)) (node (lf 3178857) (lf 7305793459875714990136) (lf 3178857) (lf 3178857))) (node (node (lf 1315079680977813508) (lf 83570400329752) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 130855776862350) (lf 963883577471844430) (lf 130855776862350) (lf 130855776862350)) (node (lf 136905641238713) (lf 8707691946493453205524) (lf 136905641238713) (lf 136905641238713)) (node (lf 819744752580083736) (lf 8560262135479863541828) (lf 819744752580083736) (lf 819744752580083736)))) (node (node (node (lf 5033517067) (lf 1135007172595253302) (lf 5033517067) (lf 5033517067)) (node (lf 65424633258023) (lf 7600977378459460927516) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718605853) (lf 801731996492808200) (lf 68725718605853) (lf 68725718605853)) (node (lf 3219847) (lf 882795693092667428) (lf 3219847) (lf 3219847))) (node (node (lf 1237015) (lf 1117005968225271886) (lf 1237015) (lf 1237015)) (node (lf 16980091037) (lf 963872580610506804) (lf 16980091037) (lf 16980091037)) (node (lf 9076870068535266164902) (lf 7231790286609372577804) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3350935) (lf 7305793452179133595690) (lf 3350935) (lf 3350935))) (node (node (lf 103914386186389) (lf 7516717072) (lf 103914386186389) (lf 103914386186389)) (node (lf 120410416455883) (lf 13422690368) (lf 120410416455883) (lf 120410416455883)) (node (lf 16443662515) (lf 8560235083095773691916) (lf 16443662515) (lf 16443662515)) (node (lf 3424633) (lf 972878680756518968) (lf 3424633) (lf 3424633))) (node (node (lf 1908903) (lf 1116976278525181976) (lf 1908903) (lf 1908903)) (node (lf 1089990970752647314) (lf 134149814607884) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980599027) (lf 1098986071150592020) (lf 16980599027) (lf 16980599027)) (node (lf 1116982327987077144) (lf 1062958370959097926) (lf 1116982327987077144) (lf 1116982327987077144)))))) (node (node (node (node (node (lf 90117) (lf 89620667072540) (lf 945866978596896842) (lf 90117)) (node (lf 1400875) (lf 981894680130830360) (lf 1400875) (lf 1400875)) (node (lf 6241804357) (lf 134150351478804) (lf 6241804357) (lf 6241804357)) (node (lf 16846315707) (lf 909808494763917332) (lf 16846315707) (lf 16846315707))) (node (node (lf 13624270987) (lf 109964250529850) (lf 13624270987) (lf 13624270987)) (node (lf 101717107957927) (lf 7896134290838605381660) (lf 101717107957927) (lf 101717107957927)) (node (lf 778331) (lf 882798990016725000) (lf 778331) (lf 778331)) (node (lf 3350935) (lf 891802892347424804) (lf 3350935) (lf 3350935))) (node (node (lf 10268893319) (lf 117658683834454) (lf 10268893319) (lf 10268893319)) (node (lf 516143) (lf 112155286831156) (lf 516143) (lf 516143)) (node (lf 1621357445551800420) (lf 1098959682334261260) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3522881) (lf 8707773023381373927466) (lf 3522881) (lf 3522881))) (node (node (lf 720662262378037388) (lf 117661166649360) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 120410416439435) (lf 981896874993221696) (lf 120410416439435) (lf 120410416439435)) (node (lf 16309182643) (lf 8707836057283482812428) (lf 16309182643) (lf 16309182643)) (node (lf 3219847) (lf 134152767373368) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597579) (lf 107212853608476) (lf 1099005866520936530) (lf 1597579)) (node (lf 1548429) (lf 1116976278525575192) (lf 1548429) (lf 1548429)) (node (lf 135804250415315) (lf 134154914881624) (lf 135804250415315) (lf 135804250415315)) (node (lf 141304224719037) (lf 1099008061383475220) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 13758472325) (lf 112163272884288) (lf 13758472325) (lf 13758472325)) (node (lf 35737953542169) (lf 918836583665713198) (lf 35737953542169) (lf 35737953542169)) (node (lf 1892581) (lf 972878680487821320) (lf 1892581) (lf 1892581)) (node (lf 3490073) (lf 1044925280483508260) (lf 3490073) (lf 3490073))) (node (node (lf 84628054252200188107210772) (lf 702645106632753168) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1613893) (lf 981896874993221684) (lf 1613893) (lf 1613893)) (node (lf 16846266603) (lf 6936723446222775697420) (lf 16846266603) (lf 16846266603)) (node (lf 3293515) (lf 846774592655032370) (lf 3293515) (lf 3293515))) (node (node (lf 1319055) (lf 702645108243398680) (lf 1319055) (lf 1319055)) (node (lf 6241755205) (lf 112163608723532) (lf 6241755205) (lf 6241755205)) (node (lf 16712130803) (lf 7969732111551181389844) (lf 16712130803) (lf 16712130803)) (node (lf 100066497421366) (lf 7969903270327254335548) (lf 100066497421366) (lf 100066497421366)))) (node (node (node (lf 13221601413) (lf 136350381572142) (lf 13221601413) (lf 13221601413)) (node (lf 102816619585683) (lf 927827290380206108) (lf 102816619585683) (lf 102816619585683)) (node (lf 136903762043081) (lf 1044912086343319560) (lf 136903762043081) (lf 136903762043081)) (node (lf 974943) (lf 7231925407792333471780) (lf 974943) (lf 974943))) (node (node (lf 3422773267) (lf 113263120769102) (lf 3422773267) (lf 3422773267)) (node (lf 94905178124558541550665754) (lf 119860189937710) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047258181) (lf 1044942872669356040) (lf 7047258181) (lf 7047258181)) (node (lf 3326245) (lf 7305757421183091310630) (lf 3326245) (lf 3326245))) (node (node (lf 3959660571) (lf 85766202163216) (lf 3959660571) (lf 3959660571)) (node (lf 12027736550504384708614) (lf 109963377115190) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13429788191944845590604) (lf 828739303424589836) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3391835) (lf 1099005864373452850) (lf 3391835) (lf 3391835))) (node (node (lf 1319065) (lf 83570400280600) (lf 1319065) (lf 1319065)) (node (lf 129756131049612) (lf 138551887888496) (lf 129756131049612) (lf 129756131049612)) (node (lf 113643749955258445145505848) (lf 801722103706828820) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 113260637044752) (lf 1099008064067829820) (lf 113260637044752) (lf 113260637044752)))) (node (node (node (lf 13745036271621) (lf 109963377926198) (lf 13745036271621) (lf 13745036271621)) (node (lf 33538930286613) (lf 927827290380304412) (lf 33538930286613) (lf 33538930286613)) (node (lf 138003407855819) (lf 828752495148040200) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658067569) (lf 7305757420083579682852) (lf 8658067569) (lf 8658067569))) (node (node (lf 3556974613) (lf 981896882039767116) (lf 3556974613) (lf 3556974613)) (node (lf 68723570860085) (lf 138546787516462) (lf 68723570860085) (lf 68723570860085)) (node (lf 7986798631) (lf 127550328897544) (lf 7986798631) (lf 7986798631)) (node (lf 3359031) (lf 1099008062591434790) (lf 3359031) (lf 3359031))) (node (node (lf 15944730714125) (lf 113254932578320) (lf 15944730714125) (lf 15944730714125)) (node (lf 118760746303684) (lf 102262098100282) (lf 118760746303684) (lf 118760746303684)) (node (lf 7584211053) (lf 8707745985290935238668) (lf 7584211053) (lf 7584211053)) (node (lf 3178861) (lf 8560172056890246201400) (lf 3178861) (lf 3178861))) (node (node (lf 1876133) (lf 7527091320773662916632) (lf 1876133) (lf 1876133)) (node (lf 184725470298188) (lf 9298140911126400680014) (lf 184725470298188) (lf 184725470298188)) (node (lf 9445854497302812360888) (lf 7969840197942238478356) (lf 9445854497302812360888) (lf 9445854497302812360888)) (node (lf 109962102767640) (lf 134153572679748) (lf 109962102767640) (lf 109962102767640))))) (node (node (node (node (lf 77978150488493595035746308) (lf 89620667170844) (lf 1044946171204436042) (lf 77978150488493595035746308)) (node (lf 15772115115) (lf 7600977376260437671960) (lf 15772115115) (lf 15772115115)) (node (lf 6241853461) (lf 134151559438374) (lf 6241853461) (lf 6241853461)) (node (lf 2072701) (lf 945837291782946836) (lf 2072701) (lf 2072701))) (node (node (lf 7453250302387237781643) (lf 927848738104918074) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7010591510958326464662) (lf 8043744272225569259548) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1769632) (lf 882803388063301640) (lf 1769632) (lf 1769632)) (node (lf 3293449) (lf 909817290856939556) (lf 3293449) (lf 3293449))) (node (node (lf 14429642899) (lf 1135024764781297750) (lf 14429642899) (lf 14429642899)) (node (lf 11806492703664705601592) (lf 7516717108) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 136904835915977) (lf 6789140486433576091660) (lf 136904835915977) (lf 136904835915977)) (node (lf 3227973) (lf 8707908131370195288106) (lf 3227973) (lf 3227973))) (node (node (lf 846764701413179532) (lf 138551887888400) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 8634058124478159274122) (lf 963883575726948416) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1135043461982863588) (lf 134149814583308) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3441021) (lf 7453367414664683094076) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1089541) (lf 10939170862) (lf 8707908156658962727000) (lf 1089541)) (node (lf 1062952877562298508) (lf 85766202310684) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 1108004270019068054) (lf 134155988697183) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1153060609606975676) (lf 8560036937906308562980) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 3154255887) (lf 117660831105088) (lf 3154255887) (lf 3154255887)) (node (lf 11511056563710617616408) (lf 1116994970222805038) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1876131) (lf 134152767078408) (lf 1876131) (lf 1876131)) (node (lf 3391773) (lf 1099005863433928740) (lf 3391773) (lf 3391773))) (node (node (lf 101715094462613) (lf 837753097467133968) (lf 101715094462613) (lf 101715094462613)) (node (lf 112713432342661) (lf 963883575726948404) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040943787) (lf 1098969577939058700) (lf 16040943787) (lf 16040943787)) (node (lf 3293521) (lf 7305793456577180106802) (lf 3293521) (lf 3293521))) (node (node (lf 1237135) (lf 900805697581842456) (lf 1237135) (lf 1237135)) (node (lf 6241755149) (lf 981897981886939214) (lf 6241755149) (lf 6241755149)) (node (lf 16577880279) (lf 1098968478964285460) (lf 16577880279) (lf 16577880279)) (node (lf 89620666875920) (lf 945859282015502396) (lf 89620666875920) (lf 89620666875920)))) (node (node (node (lf 882795696851353733) (lf 102265520603188) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 837769598262853778) (lf 1116978477548339228) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14564270233) (lf 747678904554258440) (lf 14564270233) (lf 14564270233)) (node (lf 2105591) (lf 8707664933691781955620) (lf 2105591) (lf 2105591))) (node (node (lf 10403094675) (lf 13423108208) (lf 10403094675) (lf 10403094675)) (node (lf 138001394393267) (lf 963882476215304238) (lf 138001394393267) (lf 138001394393267)) (node (lf 6778560549) (lf 1062958370958917640) (lf 6778560549) (lf 6778560549)) (node (lf 3309863) (lf 882796792604295206) (lf 3309863) (lf 3309863))) (node (node (lf 6107389979) (lf 1134992876326060048) (lf 6107389979) (lf 6107389979)) (node (lf 127008023060679) (lf 1116992771199598646) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104127590605) (lf 7231970430594467725324) (lf 139104127590605) (lf 139104127590605)) (node (lf 3539291) (lf 7453331383668640809016) (lf 3539291) (lf 3539291))) (node (node (lf 352291) (lf 837753097467363352) (lf 352291) (lf 352291)) (node (lf 5302214727) (lf 9150548943038434689100) (lf 5302214727) (lf 5302214727)) (node (lf 136905775554745) (lf 6936804515414115024916) (lf 136905775554745) (lf 136905775554745)) (node (lf 10939662352) (lf 8707773037675025088580) (lf 10939662352) (lf 10939662352)))) (node (node (node (lf 1188963496839159814) (lf 927841589735833654) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 11363446580124630417428) (lf 918844285615964188) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 137453651968154) (lf 909817289648668680) (lf 137453651968154) (lf 137453651968154)) (node (lf 8657969217) (lf 846766896073637924) (lf 8657969217) (lf 8657969217))) (node (node (lf 86321931657349) (lf 1117004870861127756) (lf 86321931657349) (lf 86321931657349)) (node (lf 68723839311901) (lf 918834384642424884) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638257863) (lf 134155988697096) (lf 15638257863) (lf 15638257863)) (node (lf 3391803) (lf 7231952432688632627242) (lf 3391803) (lf 3391803))) (node (node (lf 51131384569869) (lf 138546787024912) (lf 51131384569869) (lf 51131384569869)) (node (lf 127557845983428) (lf 109963645943866) (lf 127557845983428) (lf 127557845983428)) (node (lf 1990771) (lf 8707754992490189996044) (lf 1990771) (lf 1990771)) (node (lf 3342701) (lf 7969903268128231079992) (lf 3342701) (lf 3342701))) (node (node (lf 10847144912192639614982) (lf 837753097870065688) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6107619411) (lf 981902374027870294) (lf 6107619411) (lf 6107619411)) (node (lf 9445854496202495295672) (lf 1098981673104015380) (lf 9445854496202495295672) (lf 9445854496202495295672)) (node (lf 927831143637172248) (lf 7748542346939895201862) (lf 927831143637172248) (lf 927831143637172248))))) (node (node (node (node (lf 1335429) (lf 918823944650850332) (lf 1099005865984065610) (lf 1335429)) (node (lf 1400973) (lf 7896134288639582126104) (lf 1400973) (lf 1400973)) (node (lf 1531274456746983444) (lf 134153035833404) (lf 1531274456746983444) (lf 1531274456746983444)) (node (lf 14020102025499227553852) (lf 972858889547218964) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 81000833945388945089052676) (lf 981891933633462330) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 9076653868811560468630) (lf 13422198830) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 843877) (lf 1044932977064558600) (lf 843877) (lf 843877)) (node (lf 3244301) (lf 945846087875969060) (lf 3244301) (lf 3244301))) (node (node (lf 1253401) (lf 1117012565295038554) (lf 1253401) (lf 1253401)) (node (lf 565315) (lf 113263120072756) (lf 565315) (lf 565315)) (node (lf 16712016101) (lf 7453223273088327909388) (lf 16712016101) (lf 16712016101)) (node (lf 3211591) (lf 7305739413381651562546) (lf 3211591) (lf 3211591))) (node (node (lf 221207) (lf 1135019264605519888) (lf 221207) (lf 221207)) (node (lf 7315497035) (lf 1135020364117164096) (lf 7315497035) (lf 7315497035)) (node (lf 138555110105316) (lf 6125057704176870785044) (lf 138555110105316) (lf 138555110105316)) (node (lf 3383707) (lf 8707746011679214305340) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630585349) (lf 13086752814) (lf 134155988697180) (lf 4630585349)) (node (lf 11142328850567594819598) (lf 85769423536156) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8120901719) (lf 801717702841434120) (lf 8120901719) (lf 8120901719)) (node (lf 1056891) (lf 6936741473815424745508) (lf 1056891) (lf 1056891))) (node (node (lf 13892706439) (lf 13087146048) (lf 13892706439) (lf 13892706439)) (node (lf 136901614297241) (lf 113254932676654) (lf 136901614297241) (lf 136901614297241)) (node (lf 1990891) (lf 972880879511109640) (lf 1990891) (lf 1990891)) (node (lf 3408159) (lf 7231925408891845099558) (lf 3408159) (lf 3408159))) (node (node (lf 119309428007061) (lf 927825091356721168) (lf 119309428007061) (lf 119309428007061)) (node (lf 918844288368394372) (lf 981902372551442484) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1941613) (lf 801717705660317708) (lf 1941613) (lf 1941613)) (node (lf 3490133) (lf 8707755013380910923826) (lf 3490133) (lf 3490133))) (node (node (lf 2214830105) (lf 9150287705672744402968) (lf 2214830105) (lf 2214830105)) (node (lf 59928551661581) (lf 981902379933450326) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577650871) (lf 7231871355800711905300) (lf 16577650871) (lf 16577650871)) (node (lf 100066497314832) (lf 8560262131081817030716) (lf 100066497314832) (lf 100066497314832)))) (node (node (node (lf 4765048839) (lf 117658683621428) (lf 4765048839) (lf 4765048839)) (node (lf 8929061901273685835922) (lf 7527091322972686172188) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1794139) (lf 846758097832804360) (lf 1794139) (lf 1794139)) (node (lf 2056431) (lf 7305739405685070168100) (lf 2056431) (lf 2056431))) (node (node (lf 14161207443) (lf 136352865214584) (lf 14161207443) (lf 14161207443)) (node (lf 9224227824150620029082) (lf 1117005965339246638) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16443613413) (lf 1062960569982205960) (lf 16443613413) (lf 16443613413)) (node (lf 3309867) (lf 1098987171870195750) (lf 3309867) (lf 3309867))) (node (node (lf 12550643867) (lf 119852807602192) (lf 12550643867) (lf 12550643867)) (node (lf 7896134315035445444742) (lf 1117002670965456950) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1135037413930598604) (lf 8560136003903971360780) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3195235) (lf 8560136028093227171896) (lf 3195235) (lf 3195235))) (node (node (lf 1400995) (lf 927825091356950552) (lf 1400995) (lf 1400995)) (node (lf 130855776895174) (lf 1135019264605814860) (lf 130855776895174) (lf 130855776895174)) (node (lf 141303956283609) (lf 7969822183543728963604) (lf 141303956283609) (lf 141303956283609)) (node (lf 138549404860432) (lf 8707809066472044118084) (lf 138549404860432) (lf 138549404860432)))) (node (node (node (lf 2885787659) (lf 100066497790006) (lf 2885787659) (lf 2885787659)) (node (lf 31339772698647) (lf 109961632677916) (lf 31339772698647) (lf 31339772698647)) (node (lf 6241869853) (lf 1044925280483049480) (lf 6241869853) (lf 6241869853)) (node (lf 3162371) (lf 7453367401470543560740) (lf 3162371) (lf 3162371))) (node (node (lf 83572884127876) (lf 963883583041880142) (lf 83572884127876) (lf 83572884127876)) (node (lf 12685107357) (lf 102258876825652) (lf 12685107357) (lf 12685107357)) (node (lf 16577781959) (lf 6567707499954620760076) (lf 16577781959) (lf 16577781959)) (node (lf 3522875) (lf 846770194608521258) (lf 3522875) (lf 3522875))) (node (node (lf 85837127663780156267462668) (lf 109963645501456) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 99739700883462732043010058) (lf 113263120072768) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577896691) (lf 8707773006888699510796) (lf 16577896691) (lf 16577896691)) (node (lf 3252619) (lf 7969939296925250109496) (lf 3252619) (lf 3252619))) (node (node (lf 1368229) (lf 927825091357048856) (lf 1368229) (lf 1368229)) (node (lf 1089990970954113218) (lf 1135043453861691504) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8389615675) (lf 882786896999645204) (lf 8389615675) (lf 8389615675)) (node (lf 981874339165716504) (lf 8707809067571555745862) (lf 981874339165716504) (lf 981874339165716504))))) (node (node (node (node (lf 1335431) (lf 963877533110681628) (lf 1044950569250947154) (lf 1335431)) (node (lf 12684976269) (lf 9298086838244058185752) (lf 12684976269) (lf 12684976269)) (node (lf 103367511432038939215151174) (lf 134153706922054) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 14020102025498287898684) (lf 1062930883168403476) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 9887797112474236461060) (lf 1135009371618508858) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 66524279136309) (lf 918834384642424878) (lf 66524279136309) (lf 66524279136309)) (node (lf 942183) (lf 882806686598234120) (lf 942183) (lf 942183)) (node (lf 3277077) (lf 972867685640241188) (lf 3277077) (lf 3277077))) (node (node (lf 48932092846101) (lf 136352529055856) (lf 48932092846101) (lf 48932092846101)) (node (lf 1614019) (lf 136352864600116) (lf 1614019) (lf 1614019)) (node (lf 7315742795) (lf 8560027917512914272268) (lf 7315742795) (lf 7315742795)) (node (lf 3342663) (lf 1098979476093993010) (lf 3342663) (lf 3342663))) (node (node (lf 778263) (lf 1135024762163740688) (lf 778263) (lf 778263)) (node (lf 42336231399437) (lf 138546787516480) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147479) (lf 6936714443421567451156) (lf 8121147479) (lf 8121147479)) (node (lf 3506559) (lf 8560181066288524214332) (lf 3506559) (lf 3506559)))) (node (node (node (lf 2483200005) (lf 113260637044782) (lf 2483200005) (lf 2483200005)) (node (lf 63225610018867) (lf 837755296490618908) (lf 63225610018867) (lf 63225610018867)) (node (lf 1549304248486510616) (lf 891789696731021320) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 1007727) (lf 8707628904894762926116) (lf 1007727) (lf 1007727))) (node (node (lf 10035172900632860393480) (lf 138551552344128) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 33539064487979) (lf 136347495432238) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990819) (lf 134153035546632) (lf 1990819) (lf 1990819)) (node (lf 3195173) (lf 7969822193439333613606) (lf 3195173) (lf 3195173))) (node (node (lf 972878684850667668) (lf 1116976278524854288) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1630279) (lf 1117012562409111604) (lf 1630279) (lf 1630279)) (node (lf 110016824881924623630630988) (lf 6936804511016068513804) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3490135) (lf 1098997068280299570) (lf 3490135) (lf 3490135))) (node (node (lf 4362346521) (lf 83567179055128) (lf 4362346521) (lf 4362346521)) (node (lf 130305886822541) (lf 119860190117978) (lf 130305886822541) (lf 130305886822541)) (node (lf 13872528070710259417176) (lf 6936741465019331723284) (lf 13872528070710259417176) (lf 13872528070710259417176)) (node (lf 13423108112) (lf 1062952873400959036) (lf 13423108112) (lf 13423108112)))) (node (node (node (lf 13355901063) (lf 138549404860468) (lf 13355901063) (lf 13355901063)) (node (lf 33538661834789) (lf 837755300114546716) (lf 33538661834789) (lf 33538661834789)) (node (lf 104575551798932480008470554) (lf 1062930883167813640) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1958079) (lf 8560118002699601379364) (lf 1958079) (lf 1958079))) (node (node (lf 7748434236364146507923) (lf 138551888470140) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738222026805) (lf 1135024762163740718) (lf 35738222026805) (lf 35738222026805)) (node (lf 15369543845) (lf 1062964968028782600) (lf 15369543845) (lf 15369543845)) (node (lf 3162419) (lf 1044926379995136038) (lf 3162419) (lf 3162419))) (node (node (lf 12550627467) (lf 100059182432272) (lf 12550627467) (lf 12550627467)) (node (lf 119310502125765) (lf 1116992771199991862) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449731119) (lf 7748515293456293724172) (lf 7449731119) (lf 7449731119)) (node (lf 3211625) (lf 7453367412465659838520) (lf 3211625) (lf 3211625))) (node (node (lf 1315106069256880132) (lf 1116976278525083672) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 7583948877) (lf 9150548944137946316878) (lf 7583948877) (lf 7583948877)) (node (lf 136905641107641) (lf 1098979474080727060) (lf 136905641107641) (lf 136905641107641)) (node (lf 878301993096364056) (lf 8707836088069808390212) (lf 878301993096364056) (lf 878301993096364056)))) (node (node (node (lf 9597722763) (lf 1135014320695902262) (lf 9597722763) (lf 9597722763)) (node (lf 65424633159703) (lf 7896125283639350624284) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389369933) (lf 828753594659684360) (lf 8389369933) (lf 8389369933)) (node (lf 3227907) (lf 8560172045895129923620) (lf 3227907) (lf 3227907))) (node (node (lf 3691192343) (lf 1135020366734786638) (lf 3691192343) (lf 3691192343)) (node (lf 138551150198940) (lf 102262098051124) (lf 138551150198940) (lf 138551150198940)) (node (lf 1908841) (lf 7305577262904345001996) (lf 1908841) (lf 1908841)) (node (lf 3375425) (lf 7748515309948968140842) (lf 3375425) (lf 3375425))) (node (node (lf 88521223348365) (lf 136347495432208) (lf 88521223348365) (lf 88521223348365)) (node (lf 129206509478091) (lf 136352864600128) (lf 129206509478091) (lf 129206509478091)) (node (lf 16577880275) (lf 8707809035685718540300) (lf 16577880275) (lf 16577880275)) (node (lf 3449251) (lf 8560262128882793775160) (lf 3449251) (lf 3449251))) (node (node (lf 1515685) (lf 1134990677303099416) (lf 1515685) (lf 1515685)) (node (lf 8929206034056095482002) (lf 846758100181942292) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980599019) (lf 7748524305053594992660) (lf 16980599019) (lf 16980599019)) (node (lf 1116999920173121560) (lf 134153706897478) (lf 1116999920173121560) (lf 1116999920173121560)))))) (node (node (node (node (node (lf 548869) (lf 107212853116956) (lf 8707809069770579001418) (lf 548869)) (node (lf 58827831894059) (lf 109961364242456) (lf 58827831894059) (lf 58827831894059)) (node (lf 6241804309) (lf 846766896274964516) (lf 6241804309) (lf 6241804309)) (node (lf 16846250203) (lf 8707773011286746021908) (lf 16846250203) (lf 16846250203))) (node (node (lf 11476885643) (lf 918836589504331834) (lf 11476885643) (lf 11476885643)) (node (lf 135802102669491) (lf 8043708243428550230044) (lf 135802102669491) (lf 135802102669491)) (node (lf 778327) (lf 134151827439624) (lf 778327) (lf 778327)) (node (lf 3178761) (lf 8707755005684329529380) (lf 3178761) (lf 3178761))) (node (node (lf 12282175639) (lf 117660831318102) (lf 12282175639) (lf 12282175639)) (node (lf 1564859) (lf 113254932676660) (lf 1564859) (lf 1564859)) (node (lf 1621361843598311524) (lf 6125057699778824273932) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3547567) (lf 1098997067743428650) (lf 3547567) (lf 3547567))) (node (node (lf 846764701413228692) (lf 119860189937680) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 8043708269824413548682) (lf 112157702848576) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 139104933028083) (lf 1098997065730162700) (lf 139104933028083) (lf 139104933028083)) (node (lf 3375485) (lf 8707908139066776682552) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1335443) (lf 1116982328255512604) (lf 1099008065544224850) (lf 1335443)) (node (lf 1941693) (lf 1134990677303492632) (lf 1941693) (lf 1941693)) (node (lf 119311441649815) (lf 129749620613212) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664527037) (lf 6936723459416915230756) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 13758603405) (lf 113260637044800) (lf 13758603405) (lf 13758603405)) (node (lf 66524816023605) (lf 963872580610506798) (lf 66524816023605) (lf 66524816023605)) (node (lf 1925349) (lf 101161244229640) (lf 1925349) (lf 1925349)) (node (lf 3522841) (lf 1062939679261425700) (lf 3522841) (lf 3522841))) (node (node (lf 84628054252196339615170568) (lf 83565970915344) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 6778626117) (lf 112157702848564) (lf 6778626117) (lf 6778626117)) (node (lf 15906726091) (lf 7231871351402665394188) (lf 15906726091) (lf 15906726091)) (node (lf 3178833) (lf 8560136024794692288562) (lf 3178833) (lf 3178833))) (node (node (lf 1564833) (lf 6715317487938654404632) (lf 1564833) (lf 1564833)) (node (lf 7315497029) (lf 1117004871196672076) (lf 7315497029) (lf 7315497029)) (node (lf 16712130791) (lf 738671708923527188) (lf 16712130791) (lf 16712130791)) (node (lf 10939293760) (lf 909830484996472892) (lf 10939293760) (lf 10939293760)))) (node (node (node (lf 11074183301) (lf 138549404860462) (lf 11074183301) (lf 11074183301)) (node (lf 133603213631667) (lf 963856087936040988) (lf 133603213631667) (lf 133603213631667)) (node (lf 119311441666201) (lf 1062926485121237000) (lf 119311441666201) (lf 119311441666201)) (node (lf 909407) (lf 7969795170742057713700) (lf 909407) (lf 909407))) (node (node (lf 5570256915) (lf 117661167542358) (lf 5570256915) (lf 5570256915)) (node (lf 94905178124558541550600218) (lf 13422690350) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047258149) (lf 1062957271447273480) (lf 7047258149) (lf 7047258149)) (node (lf 3162407) (lf 8560136018197622521894) (lf 3162407) (lf 3162407))) (node (node (lf 6107144219) (lf 109961631989776) (lf 6107144219) (lf 6107144219)) (node (lf 118211393167559) (lf 918834384642506806) (lf 118211393167559) (lf 118211393167559)) (node (lf 13429788193594314358860) (lf 8560117989505461846028) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3440987) (lf 1099008063396741170) (lf 3440987) (lf 3440987))) (node (node (lf 1335331) (lf 1116976278525034520) (lf 1335331) (lf 1335331)) (node (lf 1062962225558880396) (lf 1135043458961997944) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13872528070709319761976) (lf 8560090972305744085012) (lf 13872528070709319761976) (lf 13872528070709319761976)) (node (lf 117658683621392) (lf 7969885260326791331908) (lf 117658683621392) (lf 117658683621392)))) (node (node (node (lf 9739988966106397196292) (lf 109964250497078) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 31339638464533) (lf 85769423683612) (lf 31339638464533) (lf 31339638464533)) (node (lf 137453652033738) (lf 846766893925957640) (lf 137453652033738) (lf 137453652033738)) (node (lf 8658067521) (lf 7453331372673524531236) (lf 8658067521) (lf 8658067521))) (node (node (lf 3557007381) (lf 112161125695564) (lf 3557007381) (lf 3557007381)) (node (lf 68723570860061) (lf 1135043453861691438) (lf 68723570860061) (lf 68723570860061)) (node (lf 6912794663) (lf 129749620588552) (lf 6912794663) (lf 6912794663)) (node (lf 3424567) (lf 6936777505910978658346) (lf 3424567) (lf 3424567))) (node (node (lf 33537050976269) (lf 117653515960336) (lf 33537050976269) (lf 33537050976269)) (node (lf 127556839325892) (lf 1116994970222854202) (lf 127556839325892) (lf 127556839325892)) (node (lf 70926084186217) (lf 1098986070613721100) (lf 70926084186217) (lf 70926084186217)) (node (lf 3195245) (lf 8707746009480191049784) (lf 3195245) (lf 3195245))) (node (node (lf 1368103) (lf 7600878297068635340824) (lf 1368103) (lf 1368103)) (node (lf 184723188580368) (lf 1117005965339525198) (lf 184723188580368) (lf 184723188580368)) (node (lf 9445854497302812229816) (lf 846758099980615700) (lf 9445854497302812229816) (lf 9445854497302812229816)) (node (lf 109964250251288) (lf 8707908145663846449220) (lf 109964250251288) (lf 109964250251288))))) (node (node (node (node (lf 1106053) (lf 107212853215260) (lf 1062960569982353482) (lf 1106053)) (node (lf 1053944578863022218) (lf 7896125281440327368728) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5973254165) (lf 846774592856358962) (lf 5973254165) (lf 5973254165)) (node (lf 70926889492541) (lf 8560235087493820203028) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1155085) (lf 963872585778118714) (lf 1155085) (lf 1155085)) (node (lf 9076653869361651925158) (lf 963856089681149980) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17181638816) (lf 945853783786012680) (lf 17181638816) (lf 17181638816)) (node (lf 3326217) (lf 8707773020082839044132) (lf 3326217) (lf 3326217))) (node (node (lf 12282159239) (lf 1135024766928781398) (lf 12282159239) (lf 12282159239)) (node (lf 96718788228421268288241696) (lf 136347495432244) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16712016103) (lf 6936714439023520940044) (lf 16712016103) (lf 16712016103)) (node (lf 3293509) (lf 1099005863836581930) (lf 3293509) (lf 3293509))) (node (node (lf 270363) (lf 963882476215304208) (lf 270363) (lf 270363)) (node (lf 1679437) (lf 981897974504865856) (lf 1679437) (lf 1679437)) (node (lf 138555110105330) (lf 8707908114877520871436) (lf 138555110105330) (lf 138555110105330)) (node (lf 3506557) (lf 7969876248729490063420) (lf 3506557) (lf 3506557)))) (node (node (node (lf 872488965) (lf 100066497314862) (lf 1099005866923589720) (lf 872488965)) (node (lf 25841409253391) (lf 109961632137244) (lf 25841409253391) (lf 25841409253391)) (node (lf 1108004270018969750) (lf 134156257165407) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1153060609606910140) (lf 8707610890496253411364) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 5301739535) (lf 119857706909760) (lf 5301739535) (lf 5301739535)) (node (lf 11511308765289750364184) (lf 1135009369000722478) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1925351) (lf 882808885621522440) (lf 1925351) (lf 1925351)) (node (lf 3490077) (lf 1099008062457217060) (lf 3490077) (lf 3490077))) (node (node (lf 119307280507029) (lf 83567178874896) (lf 119307280507029) (lf 119307280507029)) (node (lf 125907571875973) (lf 113257214492724) (lf 125907571875973) (lf 125907571875973)) (node (lf 16846250187) (lf 1098971776962347020) (lf 16846250187) (lf 16846250187)) (node (lf 3342673) (lf 7969876243231931924530) (lf 3342673) (lf 3342673))) (node (node (lf 1564823) (lf 7526974227183351070744) (lf 1564823) (lf 1564823)) (node (lf 7315496973) (lf 113263120351310) (lf 7315496973) (lf 7315496973)) (node (lf 16577880247) (lf 6567788569145960087572) (lf 16577880247) (lf 16577880247)) (node (lf 107212852920336) (lf 8707809062073997606972) (lf 107212852920336) (lf 107212852920336)))) (node (node (node (lf 2617319431) (lf 10939269172) (lf 2617319431) (lf 2617319431)) (node (lf 1089973376620322978) (lf 1134992876326256668) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16711884953) (lf 765693303332175880) (lf 16711884953) (lf 16711884953)) (node (lf 2105583) (lf 1098976176619536420) (lf 2105583) (lf 2105583))) (node (node (lf 12013707411) (lf 13422690371) (lf 12013707411) (lf 12013707411)) (node (lf 138001260109995) (lf 981896874993221678) (lf 138001260109995) (lf 138001260109995)) (node (lf 15906709733) (lf 134153706717192) (lf 15906709733) (lf 15906709733)) (node (lf 3326247) (lf 8707745999584586399782) (lf 3326247) (lf 3326247))) (node (node (lf 85232590957988797898440714) (lf 102258474074128) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 118210990497927) (lf 918844287360794678) (lf 118210990497927) (lf 118210990497927)) (node (lf 16980484325) (lf 7748479264659274694668) (lf 16980484325) (lf 16980484325)) (node (lf 3318163) (lf 7748479288848530505784) (lf 3318163) (lf 3318163))) (node (node (lf 417827) (lf 83567179104280) (lf 417827) (lf 417827)) (node (lf 131405532717255) (lf 9298122895628379537484) (lf 131405532717255) (lf 131405532717255)) (node (lf 136905775456473) (lf 7231952420594004721684) (lf 136905775456473) (lf 136905775456473)) (node (lf 13087146000) (lf 1098989372906750020) (lf 13087146000) (lf 13087146000)))) (node (node (node (lf 1188963496839159812) (lf 927848737836482614) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 11363464596172608667668) (lf 927851484870721564) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 1126020317460381850) (lf 945846087204503560) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 17249050873) (lf 8560136017098110894116) (lf 17249050873) (lf 17249050873))) (node (node (lf 702645114753925252) (lf 1135019267223158860) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 68723570810909) (lf 963870381587218484) (lf 68723570810909) (lf 68723570810909)) (node (lf 15638257831) (lf 134156257165320) (lf 15638257831) (lf 15638257831)) (node (lf 3440955) (lf 7969822195638356869162) (lf 3440955) (lf 3440955))) (node (node (lf 85835946946058649289785356) (lf 100059853537296) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1663051) (lf 1117002671233892410) (lf 1663051) (lf 1663051)) (node (lf 7986896947) (lf 1098987170125365260) (lf 7986896947) (lf 7986896947)) (node (lf 3285391) (lf 909828285973217336) (lf 3285391) (lf 3285391))) (node (node (lf 12282290311) (lf 9297996766251510611992) (lf 12282290311) (lf 12282290311)) (node (lf 6107586579) (lf 9150566962934502342742) (lf 6107586579) (lf 6107586579)) (node (lf 2056315) (lf 7453367392674450538516) (lf 2056315) (lf 2056315)) (node (lf 927848735823216664) (lf 909835982554611782) (lf 927848735823216664) (lf 927848735823216664))))) (node (node (node (node (lf 1597573) (lf 918841536836894748) (lf 1099008065007353930) (lf 1597573)) (node (lf 1941675) (lf 8043708241229526974488) (lf 1941675) (lf 1941675)) (node (lf 1761367) (lf 107758515617860) (lf 1761367) (lf 1761367)) (node (lf 14020102025499227422780) (lf 8707836061681529323540) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 9887797105876965343236) (lf 102265521045562) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1515577) (lf 112155286732846) (lf 1515577) (lf 1515577)) (node (lf 876645) (lf 1062947375842476040) (lf 876645) (lf 876645)) (node (lf 3293453) (lf 8560235096289913225252) (lf 3293453) (lf 3293453))) (node (node (lf 13745439023113) (lf 1135026963804553306) (lf 13745439023113) (lf 13745439023113)) (node (lf 581699) (lf 117661166649396) (lf 581699) (lf 581699)) (node (lf 15638241481) (lf 7748371178268217606156) (lf 15638241481) (lf 15638241481)) (node (lf 3227975) (lf 7748461271151486107698) (lf 3227975) (lf 3227975))) (node (node (lf 221199) (lf 963883575726948368) (lf 221199) (lf 221199)) (node (lf 5167996941) (lf 981902372551442496) (lf 5167996941) (lf 5167996941)) (node (lf 2023543) (lf 6272631656766815633428) (lf 2023543) (lf 2023543)) (node (lf 3408255) (lf 1098986073834946620) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1409392645) (lf 13423108142) (lf 134156257165404) (lf 1409392645)) (node (lf 1466419) (lf 1116978477548290076) (lf 1466419) (lf 1466419)) (node (lf 5973401625) (lf 828739301008310280) (lf 5973401625) (lf 5973401625)) (node (lf 1056887) (lf 7305676355290286866468) (lf 1056887) (lf 1056887))) (node (node (lf 113259295359110) (lf 136350381572160) (lf 113259295359110) (lf 113259295359110)) (node (lf 16711622809) (lf 117653516058670) (lf 16711622809) (lf 16711622809)) (node (lf 1925315) (lf 103360267517960) (lf 1925315) (lf 1925315)) (node (lf 3490079) (lf 8707664934791293583398) (lf 3490079) (lf 3490079))) (node (node (lf 828750302635278484) (lf 963853888912556048) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8412634141899923931268) (lf 117655261069364) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 68727060930667) (lf 8560090967907697573900) (lf 68727060930667) (lf 68727060930667)) (node (lf 3359063) (lf 1098987172675502130) (lf 3359063) (lf 3359063))) (node (node (lf 2214830097) (lf 9297861658262689251352) (lf 2214830097) (lf 2214830097)) (node (lf 59929625468941) (lf 117661166862422) (lf 59929625468941) (lf 59929625468941)) (node (lf 2039929) (lf 8707610881700160389140) (lf 2039929) (lf 2039929)) (node (lf 102265520603152) (lf 8707836083671761879100) (lf 102265520603152) (lf 102265520603152)))) (node (node (node (lf 11208351879) (lf 119857706909748) (lf 11208351879) (lf 11208351879)) (node (lf 33538930286643) (lf 837755296893321244) (lf 33538930286643) (lf 33538930286643)) (node (lf 51133398278219) (lf 882786895388639240) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056383) (lf 7748461263454904713252) (lf 2056383) (lf 2056383))) (node (node (lf 12013756563) (lf 138551887888419) (lf 12013756563) (lf 12013756563)) (node (lf 9224227824150619963546) (lf 1135020364117164078) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15906676933) (lf 134153975185416) (lf 15906676933) (lf 15906676933)) (node (lf 3359023) (lf 1098993768940060710) (lf 3359023) (lf 3359023))) (node (node (lf 14698127515) (lf 7516569616) (lf 14698127515) (lf 14698127515)) (node (lf 8486430125394151096454) (lf 1135017069474971702) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1957999) (lf 8707709956493916209164) (lf 1957999) (lf 1957999)) (node (lf 3309923) (lf 8707709980683172020280) (lf 3309923) (lf 3309923))) (node (node (lf 1466531) (lf 963853888912785432) (lf 1466531) (lf 1466531)) (node (lf 113813011087502) (lf 9298276018015710412876) (lf 113813011087502) (lf 113813011087502)) (node (lf 141303956283577) (lf 828743701471100948) (lf 141303956283577) (lf 141303956283577)) (node (lf 138551552344080) (lf 1098993770953326660) (lf 138551552344080) (lf 138551552344080)))) (node (node (node (lf 5033271307) (lf 1116992774085738550) (lf 5033271307) (lf 5033271307)) (node (lf 65424767508519) (lf 1117002669220626460) (lf 65424767508519) (lf 65424767508519)) (node (lf 68725718605901) (lf 1062939679260966920) (lf 68725718605901) (lf 68725718605901)) (node (lf 3187075) (lf 7748515306650433257508) (lf 3187075) (lf 3187075))) (node (node (lf 85771907383428) (lf 113260637323342) (lf 85771907383428) (lf 85771907383428)) (node (lf 16980091067) (lf 109963645501492) (lf 16980091067) (lf 16980091067)) (node (lf 16577781927) (lf 6789068428839538032652) (lf 16577781927) (lf 16577781927)) (node (lf 3244349) (lf 8560136020396645777450) (lf 3244349) (lf 3244349))) (node (node (lf 85837127663781805736230924) (lf 13422297104) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 99740291179273090748661770) (lf 117661166649408) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846332147) (lf 1098989369148653580) (lf 16846332147) (lf 16846332147)) (node (lf 3375481) (lf 945857082992246840) (lf 3375481) (lf 3375481))) (node (node (lf 15637733541) (lf 963853888912883736) (lf 15637733541) (lf 15637733541)) (node (lf 981902380672499858) (lf 16375341064) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8255332411) (lf 8560172037099036901396) (lf 8255332411) (lf 8255332411)) (node (lf 89620399128600) (lf 1098993771087544390) (lf 89620399128600) (lf 89620399128600))))) (node (node (node (node (lf 1597575) (lf 981874339434151964) (lf 1062964968028864594) (lf 1597575)) (node (lf 1548453) (lf 8043744270026546003992) (lf 1548453) (lf 1548453)) (node (lf 103367511432038939215151126) (lf 134153975357514) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139105067245805) (lf 134150351454228) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10537246859) (lf 1135014320964337722) (lf 10537246859) (lf 10537246859)) (node (lf 35737953558553) (lf 100063074762798) (lf 35737953558553) (lf 35737953558553)) (node (lf 843843) (lf 891813885987192840) (lf 843843) (lf 843843)) (node (lf 3293461) (lf 8560262117887677497380) (lf 3293461) (lf 3293461))) (node (node (lf 48932092846089) (lf 138549404860528) (lf 48932092846089) (lf 48932092846089)) (node (lf 1630403) (lf 138551887888436) (lf 1630403) (lf 1630403)) (node (lf 7315742763) (lf 8707601870102859120652) (lf 7315742763) (lf 7315742763)) (node (lf 3162443) (lf 7231970451485188653106) (lf 3162443) (lf 3162443))) (node (node (lf 86441664369572614215221262) (lf 136347495825424) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 59929625469003) (lf 927853686846767180) (lf 59929625469003) (lf 59929625469003)) (node (lf 8121147447) (lf 7231862348601457147924) (lf 8121147447) (lf 8121147447)) (node (lf 3539327) (lf 8707755018878469062716) (lf 3539327) (lf 3539327)))) (node (node (node (lf 4630683653) (lf 117658683621422) (lf 4630683653) (lf 4630683653)) (node (lf 63225475784723) (lf 85766202359836) (lf 63225475784723) (lf 63225475784723)) (node (lf 14564384969) (lf 945832893064773640) (lf 14564384969) (lf 14564384969)) (node (lf 1007711) (lf 1098971778572959780) (lf 1007711) (lf 1007711))) (node (node (lf 1204243) (lf 112163608428579) (lf 1204243) (lf 1204243)) (node (lf 32439015923739) (lf 138546787123246) (lf 32439015923739) (lf 32439015923739)) (node (lf 8929278100447367282850) (lf 945863679390810120) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227941) (lf 828753597075750950) (lf 3227941) (lf 3227941))) (node (node (lf 972878685320454294) (lf 1134990677302771728) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12027736550504854511682) (lf 136347495825460) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13429788193594314408036) (lf 7231952416195958210572) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3539287) (lf 1062947375842820146) (lf 3539287) (lf 3539287))) (node (node (lf 4362346513) (lf 109961363701784) (lf 4362346513) (lf 4362346513)) (node (lf 129756131049668) (lf 1117012567778066522) (lf 129756131049668) (lf 129756131049668)) (node (lf 13872528070710259417144) (lf 1098971777499217940) (lf 13872528070710259417144) (lf 13872528070710259417144)) (node (lf 13423370256) (lf 134153035808828) (lf 13423370256) (lf 13423370256)))) (node (node (node (lf 13356032135) (lf 837769597188259894) (lf 13356032135) (lf 13356032135)) (node (lf 33538661834773) (lf 9297996768450533867548) (lf 33538661834773) (lf 33538661834773)) (node (lf 104576584825608357357961242) (lf 134150350864392) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153058960071049406) (lf 8707691955289546227748) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 1220629) (lf 927853686511222860) (lf 1220629) (lf 1220629)) (node (lf 35738222026781) (lf 119854284357678) (lf 35738222026781) (lf 35738222026781)) (node (lf 9003074085041038983332) (lf 134154512121864) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3195187) (lf 1062940778773053478) (lf 3195187) (lf 3195187))) (node (node (lf 14698111115) (lf 4295393296) (lf 14698111115) (lf 14698111115)) (node (lf 128106595147973) (lf 109963645550650) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943823) (lf 7969876222341210996748) (lf 16040943823) (lf 16040943823)) (node (lf 3228009) (lf 7748515317645549535288) (lf 3228009) (lf 3228009))) (node (node (lf 10773348927598900822020) (lf 1134990677303001112) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5302231057) (lf 9298122896727891165262) (lf 5302231057) (lf 5302231057)) (node (lf 141303956185305) (lf 7231970434992514236436) (lf 141303956185305) (lf 141303956185305)) (node (lf 837759151089598488) (lf 1098997069488259140) (lf 837759151089598488) (lf 837759151089598488)))) (node (node (node (lf 10403029131) (lf 102265520652346) (lf 10403029131) (lf 10403029131)) (node (lf 93696104730989123407855654) (lf 918820093407363100) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6241755165) (lf 846767993437601800) (lf 6241755165) (lf 6241755165)) (node (lf 3252619) (lf 8707745998485074772004) (lf 3252619) (lf 3252619))) (node (node (lf 5838675991) (lf 1135020368882270286) (lf 5838675991) (lf 5838675991)) (node (lf 532543) (lf 1116994970222805044) (lf 532543) (lf 532543)) (node (lf 66528037642343) (lf 666609716838957068) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408193) (lf 8560172049193664806954) (lf 3408193) (lf 3408193))) (node (node (lf 103914654638229) (lf 138546787123216) (lf 103914654638229) (lf 103914654638229)) (node (lf 113813212455051) (lf 138551887888448) (lf 113813212455051) (lf 113813212455051)) (node (lf 16577880243) (lf 1098993767195230220) (lf 16577880243) (lf 16577880243)) (node (lf 3506553) (lf 8707836081472738623544) (lf 3506553) (lf 3506553))) (node (node (lf 1908901) (lf 918844285347528728) (lf 1908901) (lf 1908901)) (node (lf 6241853523) (lf 972858889278578708) (lf 6241853523) (lf 6241853523)) (node (lf 16980599003) (lf 8707754996888236507156) (lf 16980599003) (lf 16980599003)) (node (lf 1134996726496591896) (lf 8707908146763358076998) (lf 1134996726496591896) (lf 1134996726496591896)))))) (node (node (node (node (node (lf 90119) (lf 819744752848519196) (lf 1098993771355979850) (lf 90119)) (node (lf 10994736881380117200906) (lf 1117002668952191000) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5570600981) (lf 134151425220644) (lf 5570600981) (lf 5570600981)) (node (lf 16846250171) (lf 1098989369685524500) (lf 16846250171) (lf 16846250171))) (node (node (lf 13624369291) (lf 918841538850160698) (lf 13624369291) (lf 13624369291)) (node (lf 100617327796375) (lf 927827292662120476) (lf 100617327796375) (lf 100617327796375)) (node (lf 778319) (lf 828760191729549320) (lf 778319) (lf 778319)) (node (lf 3211529) (lf 1098987171735978020) (lf 3211529) (lf 3211529))) (node (node (lf 14429659287) (lf 1117010366271782998) (lf 14429659287) (lf 14429659287)) (node (lf 1564855) (lf 117653516058676) (lf 1564855) (lf 1564855)) (node (lf 1621361844068098150) (lf 6272631652368769122316) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3178821) (lf 1044928579018391594) (lf 3178821) (lf 3178821))) (node (node (lf 846764701413228684) (lf 13422690320) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 8634004080183119200394) (lf 1117004865827602496) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104933028069) (lf 1044912086343974924) (lf 139104933028069) (lf 139104933028069)) (node (lf 3391869) (lf 1099005864776106040) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1597587) (lf 1134996726765027356) (lf 1062968266563747928) (lf 1597587)) (node (lf 1941645) (lf 85765397004316) (lf 1941645) (lf 1941645)) (node (lf 1108004270019068102) (lf 16375341148) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1153060609606975724) (lf 7231871364596804927524) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 918820095354028164) (lf 113262784528448) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 66524279119897) (lf 981886979388424238) (lf 66524279119897) (lf 66524279119897)) (node (lf 1990885) (lf 1044936275599491080) (lf 1990885) (lf 1990885)) (node (lf 3244315) (lf 134151425196068) (lf 3244315) (lf 3244315))) (node (node (lf 84628054252200188107210760) (lf 83566373568528) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 11953940561512599404548) (lf 1117004865827602484) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15906726059) (lf 747674510131773452) (lf 15906726059) (lf 15906726059)) (node (lf 3211601) (lf 8707709977384637136946) (lf 3211601) (lf 3211601))) (node (node (lf 1269911) (lf 6862891440528599253016) (lf 1269911) (lf 1269911)) (node (lf 5167947789) (lf 1135019269706186828) (lf 5167947789) (lf 5167947789)) (node (lf 16712130775) (lf 8560027921910960783380) (lf 16712130775) (lf 16712130775)) (node (lf 10939662403) (lf 8560199080687033729084) (lf 10939662403) (lf 10939662403)))) (node (node (node (lf 13221666949) (lf 138551552344110) (lf 13221666949) (lf 13221666949)) (node (lf 133602945163411) (lf 981870486713958428) (lf 133602945163411) (lf 133602945163411)) (node (lf 136903762043033) (lf 134149813927944) (lf 136903762043033) (lf 136903762043033)) (node (lf 115457138689183988937637950) (lf 801730899799851044) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 5570453523) (lf 119860190535770) (lf 5570453523) (lf 5570453523)) (node (lf 103916399648939) (lf 136352864600110) (lf 103916399648939) (lf 103916399648939)) (node (lf 7315693637) (lf 134153572483080) (lf 7315693637) (lf 7315693637)) (node (lf 3211559) (lf 1098981674311974950) (lf 3211559) (lf 3211559))) (node (node (lf 3959644179) (lf 918820090991050768) (lf 3959644179) (lf 3959644179)) (node (lf 127007486189767) (lf 927841584031465526) (lf 127007486189767) (lf 127007486189767)) (node (lf 16980484331) (lf 8707691942095406694412) (lf 16980484331) (lf 16980484331)) (node (lf 3473755) (lf 7231970454783723536440) (lf 3473755) (lf 3473755))) (node (node (lf 303139) (lf 1134990677302951960) (lf 303139) (lf 303139)) (node (lf 129756131000460) (lf 9298086866831360507980) (lf 129756131000460) (lf 129756131000460)) (node (lf 136905775554793) (lf 8707664924895688933396) (lf 136905775554793) (lf 136905775554793)) (node (lf 119857706909712) (lf 1098987173883461700) (lf 119857706909712) (lf 119857706909712)))) (node (node (node (lf 1188959098322862084) (lf 918834390481076278) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 33538661720085) (lf 1116978477548437532) (lf 33538661720085) (lf 33538661720085)) (node (lf 120410617757850) (lf 882795691481792520) (lf 120410617757850) (lf 120410617757850)) (node (lf 8658034801) (lf 7748479277853414228004) (lf 8658034801) (lf 8658034801))) (node (node (lf 83417800140907063963435012) (lf 112163273179212) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35738221977629) (lf 100059853537332) (lf 35738221977629) (lf 35738221977629)) (node (lf 16040927463) (lf 16375316488) (lf 16040927463) (lf 16040927463)) (node (lf 3277113) (lf 1098976177022189610) (lf 3277113) (lf 3277113))) (node (node (lf 51129237020685) (lf 7516618768) (lf 51129237020685) (lf 51129237020685)) (node (lf 1044953874296258756) (lf 1135009369000771642) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7584194665) (lf 891789698207891468) (lf 7584194665) (lf 7584194665)) (node (lf 3244397) (lf 1098986073566511160) (lf 3244397) (lf 3244397))) (node (node (lf 30239724199943) (lf 819738702581776408) (lf 30239724199943) (lf 30239724199943)) (node (lf 1513271052682756112) (lf 1135020364117442638) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 9187586568371679461560) (lf 8560136008302017871892) (lf 9187586568371679461560) (lf 9187586568371679461560)) (node (lf 918823944382414872) (lf 1099005865581412420) (lf 918823944382414872) (lf 918823944382414872))))) (node (node (node (node (lf 1138821) (lf 109962102800412) (lf 134153975332938) (lf 1138821)) (node (lf 1400997) (lf 918817894384107544) (lf 1400997) (lf 1400997)) (node (lf 6241689621) (lf 846777891391242296) (lf 6241689621) (lf 6241689621)) (node (lf 68726792364093) (lf 8707809040083765051412) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 42333143965709) (lf 963877535123947578) (lf 42333143965709) (lf 42333143965709)) (node (lf 9076653869361651925142) (lf 9150548916650155622428) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2097312) (lf 972875381952888840) (lf 2097312) (lf 2097312)) (node (lf 3178765) (lf 1098989370759266340) (lf 3178765) (lf 3178765))) (node (node (lf 14429642887) (lf 119857707090010) (lf 14429642887) (lf 14429642887)) (node (lf 11806492703664705601568) (lf 138546787123252) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15638257865) (lf 7231862344203410636812) (lf 15638257865) (lf 15638257865)) (node (lf 3342661) (lf 6936804531906789441586) (lf 3342661) (lf 3342661))) (node (node (lf 270359) (lf 981896874993221648) (lf 270359) (lf 270359)) (node (lf 5167996997) (lf 113257214492736) (lf 5167996997) (lf 5167996997)) (node (lf 136355885498596) (lf 1099005861823315980) (lf 136355885498596) (lf 136355885498596)) (node (lf 3539325) (lf 882808887232200764) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1409359877) (lf 102265520603182) (lf 1099008065946878040) (lf 1409359877)) (node (lf 61026049810471) (lf 927827290380156956) (lf 61026049810471) (lf 61026049810471)) (node (lf 1108003719927611542) (lf 666609712007053320) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1139548161054703804) (lf 1098969579549671460) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 5301985295) (lf 119859854393408) (lf 5301985295) (lf 5301985295)) (node (lf 12416639129) (lf 13422297134) (lf 12416639129) (lf 12416639129)) (node (lf 1990887) (lf 891816085010481160) (lf 1990887) (lf 1990887)) (node (lf 3522845) (lf 1098971778707177510) (lf 3522845) (lf 3522845))) (node (node (lf 101715631349909) (lf 109961363521552) (lf 101715631349909) (lf 101715631349909)) (node (lf 125907840311429) (lf 1117005965339246644) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772246187) (lf 6936777489418304241676) (lf 15772246187) (lf 15772246187)) (node (lf 3162451) (lf 8560172053591711318066) (lf 3162451) (lf 3162451))) (node (node (lf 855771900466610318) (lf 7600761203478323494936) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 59929625468997) (lf 1117005970708299854) (lf 59929625468997) (lf 59929625468997)) (node (lf 16577781975) (lf 6789149498030877360148) (lf 16577781975) (lf 16577781975)) (node (lf 10939121680) (lf 1098993770416455740) (lf 10939121680) (lf 10939121680)))) (node (node (node (lf 4764803079) (lf 13423370292) (lf 4764803079) (lf 4764803079)) (node (lf 1089971177395601554) (lf 819740898383806492) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 136903761928345) (lf 801722100888010760) (lf 136903761928345) (lf 136903761928345)) (node (lf 2105535) (lf 6936804524210208047140) (lf 2105535) (lf 2105535))) (node (node (lf 14161191059) (lf 13423370352) (lf 14161191059) (lf 14161191059)) (node (lf 7010609527555859234970) (lf 112157702848558) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16443580645) (lf 972888576092618760) (lf 16443580645) (lf 16443580645)) (node (lf 3162411) (lf 1098986072358551590) (lf 3162411) (lf 3162411))) (node (node (lf 10537361555) (lf 4295344144) (lf 10537361555) (lf 10537361555)) (node (lf 118211393151111) (lf 963880283634581558) (lf 118211393151111) (lf 118211393151111)) (node (lf 15906676941) (lf 7969840193544191967244) (lf 15906676941) (lf 15906676941)) (node (lf 3514795) (lf 7969840217733447778360) (lf 3514795) (lf 3514795))) (node (node (lf 1351843) (lf 109961363750936) (lf 1351843) (lf 1351843)) (node (lf 113813078204559) (lf 9150566957436944203852) (lf 113813078204559) (lf 113813078204559)) (node (lf 136905775325369) (lf 7453313349478921994260) (lf 136905775325369) (lf 136905775325369)) (node (lf 136350381572112) (lf 945863680062013508) (lf 136350381572112) (lf 136350381572112)))) (node (node (node (lf 1006739467) (lf 963870386754863158) (lf 1006739467) (lf 1006739467)) (node (lf 1499191) (lf 963880281889751068) (lf 1499191) (lf 1499191)) (node (lf 6241869901) (lf 972867685371379720) (lf 6241869901) (lf 6241869901)) (node (lf 2105597) (lf 8707709969688055742500) (lf 2105597) (lf 2105597))) (node (node (lf 702645114753925252) (lf 1135019269370642508) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11658630518499585720348) (lf 100063074762804) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 16040911047) (lf 6051198665889813790732) (lf 16040911047) (lf 16040911047)) (node (lf 3473723) (lf 1098979475557122090) (lf 3473723) (lf 3473723))) (node (node (lf 85837127663781805736280084) (lf 109963377033232) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 50033081294923) (lf 1135017069743407162) (lf 50033081294923) (lf 50033081294923)) (node (lf 8255332403) (lf 7748542315054057996300) (lf 8255332403) (lf 8255332403)) (node (lf 3482023) (lf 8707773031077955321912) (lf 3482023) (lf 3482023))) (node (node (lf 15503646887) (lf 109961363849240) (lf 15503646887) (lf 15503646887)) (node (lf 102158438020456222074355730) (lf 1135024762163953750) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8389615731) (lf 7748515297854340235284) (lf 8389615731) (lf 8389615731)) (node (lf 963859940656201752) (lf 8707773038774536716358) (lf 963859940656201752) (lf 963859940656201752))))) (node (node (node (node (lf 1138823) (lf 927848736091652124) (lf 8707836095766389784658) (lf 1138823)) (node (lf 11476967565) (lf 927825093638864920) (lf 11476967565) (lf 11476967565)) (node (lf 48934106587207) (lf 1062957271447494724) (lf 48934106587207) (lf 48934106587207)) (node (lf 114852675792889672121417788) (lf 1098997066267033620) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 9887797112474236461066) (lf 107214866874426) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 35737953558581) (lf 136347495333934) (lf 35737953558581) (lf 35737953558581)) (node (lf 827459) (lf 134152364376072) (lf 827459) (lf 827459)) (node (lf 3326221) (lf 8707809048879858073636) (lf 3326221) (lf 3326221))) (node (node (lf 31337759285257) (lf 1135026965952036954) (lf 31337759285257) (lf 31337759285257)) (node (lf 614467) (lf 119860189937716) (lf 614467) (lf 614467)) (node (lf 16712016073) (lf 7969732107153134878732) (lf 16712016073) (lf 16712016073)) (node (lf 3260743) (lf 8560118010396182773810) (lf 3260743) (lf 3260743))) (node (node (lf 516123) (lf 1117005965339246608) (lf 516123) (lf 516123)) (node (lf 51132458688581) (lf 1117010363385823296) (lf 51132458688581) (lf 51132458688581)) (node (lf 8121147507) (lf 6567779561946705330196) (lf 8121147507) (lf 8121147507)) (node (lf 3441023) (lf 7453376421863937851452) (lf 3441023) (lf 3441023)))) (node (node (node (lf 2483134469) (lf 112161125400622) (lf 1099008067020619880) (lf 2483134469)) (node (lf 32439284441139) (lf 1134992876326207516) (lf 32439284441139) (lf 32439284441139)) (node (lf 66526426882073) (lf 846753699786227720) (lf 66526426882073) (lf 66526426882073)) (node (lf 1056863) (lf 765702102780821540) (lf 1056863) (lf 1056863))) (node (node (lf 1140973577) (lf 136352529055808) (lf 1140973577) (lf 1140973577)) (node (lf 136351858475160) (lf 119852807749678) (lf 136351858475160) (lf 136351858475160)) (node (lf 1925283) (lf 1044938474622779400) (lf 1925283) (lf 1925283)) (node (lf 3522847) (lf 1098976176753754150) (lf 3522847) (lf 3522847))) (node (node (lf 972865490711134356) (lf 981868287690473488) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1026930679425286276) (lf 1117010363385823284) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 68727060930661) (lf 8707664920497642422284) (lf 68727060930661) (lf 68727060930661)) (node (lf 3408215) (lf 909824987438334002) (lf 3408215) (lf 3408215))) (node (node (lf 4362346525) (lf 83566373748760) (lf 4362346525) (lf 4362346525)) (node (lf 130305886871749) (lf 1117010368754810966) (lf 130305886871749) (lf 130305886871749)) (node (lf 66528440295513) (lf 1098969578475929620) (lf 66528440295513) (lf 66528440295513)) (node (lf 10939269136) (lf 1098997068951388220) (lf 10939269136) (lf 10939269136)))) (node (node (node (lf 13355835527) (lf 10939662388) (lf 13355835527) (lf 13355835527)) (node (lf 31339638579237) (lf 900822190524940316) (lf 31339638579237) (lf 31339638579237)) (node (lf 67626206978131) (lf 81370034634760) (lf 67626206978131) (lf 67626206978131)) (node (lf 2023663) (lf 7969822192339821985828) (lf 2023663) (lf 2023663))) (node (node (lf 14161240211) (lf 138551888207996) (lf 14161240211) (lf 14161240211)) (node (lf 9224227823600260169882) (lf 981902372551442478) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443547845) (lf 972892974139195400) (lf 16443547845) (lf 16443547845)) (node (lf 3457327) (lf 8707836071577133973542) (lf 3457327) (lf 3457327))) (node (node (lf 12550627475) (lf 136347495284752) (lf 12550627475) (lf 12550627475)) (node (lf 8486466154191170060422) (lf 9150503894947532996662) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584211023) (lf 1098981672567144460) (lf 7584211023) (lf 7584211023)) (node (lf 3342691) (lf 1098981675519934520) (lf 3342691) (lf 3342691))) (node (node (lf 1351717) (lf 981868287690702872) (lf 1351717) (lf 1351717)) (node (lf 130855776895118) (lf 8043744299713359953998) (lf 130855776895118) (lf 130855776895118)) (node (lf 136905641238745) (lf 8560117993903508357140) (lf 136905641238745) (lf 136905641238745)) (node (lf 89620398587928) (lf 972885277826285636) (lf 89620398587928) (lf 89620398587928)))) (node (node (node (lf 2885902347) (lf 1116999922186387510) (lf 2885902347) (lf 2885902347)) (node (lf 30239992635415) (lf 1135017067730141212) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398229021) (lf 134151424737288) (lf 51133398229021) (lf 51133398229021)) (node (lf 3195139) (lf 7969876235535350530084) (lf 3195139) (lf 3195139))) (node (node (lf 85772108734596) (lf 113262784806990) (lf 85772108734596) (lf 85772108734596)) (node (lf 139100906021021) (lf 918836583665713204) (lf 139100906021021) (lf 139100906021021)) (node (lf 15503777959) (lf 6936642381429482881036) (lf 15503777959) (lf 15503777959)) (node (lf 3277117) (lf 1098981674580410410) (lf 3277117) (lf 3277117))) (node (node (lf 86322065875085) (lf 112155286831120) (lf 86322065875085) (lf 86322065875085)) (node (lf 99740291233316286277107722) (lf 119860189937728) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16443662547) (lf 945832893736435724) (lf 16443662547) (lf 16443662547)) (node (lf 3408249) (lf 1098993770148020280) (lf 3408249) (lf 3408249))) (node (node (lf 1515687) (lf 83570400428056) (lf 1515687) (lf 1515687)) (node (lf 1089988771729391762) (lf 76972190040076) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8255135803) (lf 8707745989688981749780) (lf 8255135803) (lf 8255135803)) (node (lf 107212585173016) (lf 1044943972181180486) (lf 107212585173016) (lf 107212585173016))))) (node (node (node (node (lf 1204363) (lf 981891931620196380) (lf 134154512203858) (lf 1204363)) (node (lf 1351821) (lf 963853890657894424) (lf 1351821) (lf 1351821)) (node (lf 103367511432038939215052822) (lf 134154512228434) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139105067245757) (lf 8707908119275567382548) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 13758472331) (lf 13423108160) (lf 13758472331) (lf 13758472331)) (node (lf 66524816023607) (lf 102258876825646) (lf 66524816023607) (lf 66524816023607)) (node (lf 942187) (lf 909828284765110280) (lf 942187) (lf 942187)) (node (lf 3375385) (lf 8707836070477622345764) (lf 3375385) (lf 3375385))) (node (node (lf 84626873552489231146975240) (lf 138551552344176) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1663171) (lf 927853678659469364) (lf 1663171) (lf 1663171)) (node (lf 7181262891) (lf 1098968478427414540) (lf 7181262891) (lf 7181262891)) (node (lf 3195211) (lf 7748479285549995622450) (lf 3195211) (lf 3195211))) (node (node (lf 1319067) (lf 1135043453861691408) (lf 1319067) (lf 1319067)) (node (lf 51132458688525) (lf 963882483865796684) (lf 51132458688525) (lf 51132458688525)) (node (lf 7986896983) (lf 7305649324896429572116) (lf 7986896983) (lf 7986896983)) (node (lf 10939293712) (lf 1098987173346590780) (lf 10939293712) (lf 10939293712)))) (node (node (node (lf 4630814725) (lf 119857706909742) (lf 4630814725) (lf 4630814725)) (node (lf 92487031319405306755432466) (lf 109961632186396) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16711885015) (lf 972854491231649800) (lf 16711885015) (lf 16711885015)) (node (lf 1007679) (lf 6789203550022498926628) (lf 1007679) (lf 1007679))) (node (node (lf 3422724115) (lf 112163609141324) (lf 3422724115) (lf 3422724115)) (node (lf 67623924949035) (lf 112163608428590) (lf 67623924949035) (lf 67623924949035)) (node (lf 1876069) (lf 972885277557686280) (lf 1876069) (lf 1876069)) (node (lf 3260709) (lf 1098979475288686630) (lf 3260709) (lf 3260709))) (node (node (lf 972878685320454292) (lf 85764994203664) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 12027664488512300269574) (lf 138546787516468) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13429734148749317144652) (lf 7453313345080875483148) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3277145) (lf 134152364720178) (lf 3277145) (lf 3277145))) (node (node (lf 10805813401) (lf 927825091356901400) (lf 10805813401) (lf 10805813401)) (node (lf 112713499443340) (lf 1135026966287581274) (lf 112713499443340) (lf 112713499443340)) (node (lf 13872528070710259286072) (lf 6936777493816350752788) (lf 13872528070710259286072) (lf 13872528070710259286072)) (node (lf 112161125400592) (lf 8707908141265799938108) (lf 112161125400592) (lf 112161125400592)))) (node (node (node (lf 891803995751956615) (lf 100066497396790) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 29140480991253) (lf 109961632284700) (lf 29140480991253) (lf 29140480991253)) (node (lf 104576584825608357357895706) (lf 747687700647411720) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105473) (lf 1098979475154468900) (lf 2105473) (lf 2105473))) (node (node (lf 29139004497941) (lf 963882483530252364) (lf 29139004497941) (lf 29139004497941)) (node (lf 68723839311931) (lf 1117012562409111598) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047274567) (lf 118753430536200) (lf 7047274567) (lf 7047274567)) (node (lf 3375413) (lf 134151559413798) (lf 3375413) (lf 3375413))) (node (node (lf 14698373275) (lf 13422198800) (lf 14698373275) (lf 14698373275)) (node (lf 128107668906183) (lf 918836583665762362) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040911055) (lf 882782498953134092) (lf 16040911055) (lf 16040911055)) (node (lf 3309929) (lf 7969876246530466807864) (lf 3309929) (lf 3309929))) (node (node (lf 10773348927598900822020) (lf 819738699360550936) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7583948817) (lf 981897975981359182) (lf 7583948817) (lf 7583948817)) (node (lf 141303956054201) (lf 7305757411287486660628) (lf 141303956054201) (lf 141303956054201)) (node (lf 89620398735384) (lf 1044942872669552708) (lf 89620398735384) (lf 89620398735384)))) (node (node (node (lf 13624254603) (lf 107214866481210) (lf 13624254603) (lf 13624254603)) (node (lf 93696104730989123407855638) (lf 9150503880653881835548) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369885) (lf 828755793682972680) (lf 8389369885) (lf 8389369885)) (node (lf 3293443) (lf 1098986072224333860) (lf 3293443) (lf 3293443))) (node (node (lf 5838921751) (lf 981902377450422358) (lf 5838921751) (lf 5838921751)) (node (lf 516155) (lf 1135009369000722484) (lf 516155) (lf 516155)) (node (lf 66528037642341) (lf 8559955859918876213260) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440961) (lf 891806190882308138) (lf 3440961) (lf 3440961))) (node (node (lf 103914386137229) (lf 112163608428560) (lf 103914386137229) (lf 103914386137229)) (node (lf 120410282221707) (lf 927853678659469376) (lf 120410282221707) (lf 120410282221707)) (node (lf 16846315731) (lf 972854491500707852) (lf 16846315731) (lf 16846315731)) (node (lf 3539321) (lf 1098997068682952760) (lf 3539321) (lf 3539321))) (node (node (lf 1908921) (lf 927851484602286104) (lf 1908921) (lf 1908921)) (node (lf 5973368901) (lf 81370236551188) (lf 5973368901) (lf 5973368901)) (node (lf 16980598971) (lf 1098987170662236180) (lf 16980598971) (lf 16980598971)) (node (lf 1135014318682636312) (lf 1099005865715630150) (lf 1135014318682636312) (lf 1135014318682636312)))))))
set_option maxRecDepth 524288 in
private def p28481 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb3a0f8c1d103e1092e0ea824a849f075412743fb86420fea1fac32107e90d5e18e835685170c1c145428f860e0a3a129c1d504a509360ea824c84a30754128420d83a608321acc31d06b10d5618e835486a30c741a84353863a0d4a1c3c31f070d0e2618f838887f30c841fc5053863e414a892c31d224942ae0ea90aaa1130c1c8445131808e4182897c4cf0b151a863bd86a08d671acc0ce473b8e9e1cea372c77b0dc944b63048b3aa257054c0c051298386112c09e512780ba0d9a892c05d09ee0d62891c5fd0c550fde19083f6a24306dc16e814302dd447e0a18485223a0fac3a087430f261e24354873702de063c20e46af8e0a1aba88ec14b0bee0fac22e4e758bfe0b426d0cda11cea36742028e78a2370c1c082828a8ef31dec3bc5119996e310c0b28c58a22f445c88c816902d630ba88ccc5702ca310288bcc53186e059c65a51159bf23f742008fd4a22738747f18407203d444632586510c4d0fde2c183f6a21f054404e81809dab36dc76a84071d9d44366f58faf080e3e521fbc0d907ed442e18f852f09794426225910783861236337848c85a70c141695105833e069c09a433980920ce227ac0cf07f113c627a84f10cb9440e0df8134a2030c8406783f69d2717fc1694da19d2636842018da49d27103c2038e92a1ff0c841fb50fd89be013c28290fb80d243e63af868b8e9a1a2a87bcfc707963f323abc0ab046515b6271856d04f212840f586830ead0b5618282d4a1eb0c142ff82d4a1e7054c0c350f18cc21852877c4c30a0943b60e58073040d35ce6b990ed1abe0e646c450ed9ae643b41cb8d62a1db0e746b9cd731ae20ebc6ac4af187560e9c1ca8fc895cf14740e58073219a081c83a868e9393277c4e490ed15ce0aa457850ed853a0a8458649c993be276c4e4829f139943ae32886490bd143a63318614a1cf041c21546d3862e147c36990e0873f0e7c1cd8fe0a1cb067c0d38136a1c70c142ba857905a143860e58079040d1c363a6870ca1bf067c0d3813c8d3b1d3434e50dd8382436e324848ea1b30ebc1d88c44a1af339c2028cdca1ab03940b750d38ab20c0c0558230a1a319941864631814a027431880550051433e18983a5098e0c9a866c0732145432e83a86b8a19342ec336865c8db71e0436d50c79cfe13247f4413f897a16142a9413b8276068409f50c581b20fea13fc30104fd430e2f58708a18300cc193424780520424123828e870b01fc1c250bf8df61b563c986d48d571e2435550bd820e04f285dc5fb0bf212f285cc5290ac142de03f8386a16b17f431650b3828a117a858c07f071142be2fb814b058542b60238334a157160c06c824e831715cc25e85a50b1d06260c4819f03154276250909d0a85077626281dca15313940298342a14f076c343c0670cf31aec2f5c7830d0d179e2f5864b0bcd0f9e1e481db0d7619e439383ad07cd42963b386bc8e6b41c429d469f8e6a1e4c34f508ba1163dfa1f3c0b90ace0f9a33ec1db0d7a19f434990a3805a0eb405c8094a143089c6a0509f894242763b187810ea1426e0e3803703bd426628d853ea12f147429f5095843a3d3a849c3270a86424638587678ee61d9a846c5670a05422e2698f7d211a136472b84d71ebe00fc84546818e1a1a04847c6c103b5423636086810e1a136472b84d71ebe00fc18984bf074a0c9a845c4bf03b542262d98111051d421e385867d0ece42162b3853ea10716cc088842a8d371afc3b6869a8e3b1c743c0868ea103171c2e8865ca0ff010c19a507b8d461d3c3be40f78bfa11a2078c0f7002203c2002c3930009151618f907a8a83151424a8540a0fb146c1ce8542a0f714bc0448386866f0c6c1b08336a0ef181c16850718932140a833c0cb019206ba82dc5050d8b41dc362504189be41c4835433386360cca318c17702f602740d780c9208118be31786490c6141060e880a7005205dc0bd90408d9b075482d4005800a000c83346838d061b32832c6cb0e331d3438c46cfa0ca1b3a83cc7810e391c4618d83388ceb19d438850778f021d62830c31b20c141d63c086cea0e7007c07a50718e321414340875ea0df1c4c38f47238a3a1c8a836c107035d41ae002800120d3137c1a0475b8cf21d6a389c6790e25419e28d83748dbb0c6c19b46c78d8e1e0c36e47238ec6150a369c3750e461b4a832c7810ec5418e3c186c6a0c3135c19c505f819a03d2391c6810e4541763c086c48da31dcc3684b4b819e03d2087c10b021e00a2084c10d021200a2080c103020200a24f4c15508d10c3e17e830e8b270334127458d8b26129c2c649df93d22d2c153829b13bd2d2e4f48b4b053227e24f4c2a5052e0a8c4f4505b819a15e412750598342069c0c34f6da0b23d841cd8f6ca0b30e7c1d88f5aa0af06fc82ac1050279414e0a88155071141468288f6f07663d6a828c3a107363d92827c1a30352061a826c4031eed412e8258d5507623eea825c3b3075e35420edc1c703b5411e0e884af048a07c2822d045208e39c412b8f28a08b411412a82611c9941261f588dea08f3d5c822ce5f04b63c6a821c055208301640d7503f855e041409d5039808640e281ec04101e940ee1ff84091c15409e813903b005a00c4677503ba04e312401b8c2ea04f00bc01a803b186135fe6bf8d830762409a6bfc3b3075e35fa81cc3b90671) (q (ReplayFast.packedGroup 6 0x1340f551a381be06cc0b746178be2185a8bac0a505e643ca8a2c237215d44fe066824aa27b0444216512d820e10b2862c321063e119a7d5c15303092d062d0827e86ff0dfc0ae846a966f0de459b4b3d81ca387259dc0ff0b421e2259bc6490c9a11ac0d483d6965f1ab43784b2783ca1d3258dc13301e12c3602684e10d612bf63578614952f041c3c34a4b835211aa4b4c0950d2f1a5c38748598eb61c220b8c96910b22cf40b8913f07c22c9c0e0916b16822c3416f8afd014a43ca42ccb3d12d205c489f885907c20f7c5938b1b165e07048b590dd091e122c5a0865f087a2c3459b81bd061e1c0437c9155167617c41f584711f5611743a790c502820b4c57e49db8c0e082c16a47838d421bfc188417192d205c48d18969161a2cf4525913f10b20f7c58d8b2f0cde123c2449109033e10f44ed80f1166e03843c18b3b08e60fac6f28e0b05ba43147498afc8f0717f489e417192d22d048d18969167a292c58681b722961c0435686f907be2cbc54b808d08fe0bac0db878302e245d40a29145225a2bf254bca4b08fe0f7c597838d14962c340db914b0df61b5438086f90cca0bac89f87831f4a0f0c54b853321a645c42f986d2a3472c9c1f08b3c86930d241ea51a182aa061a8cfc4a50966163a8c9c2092325467621e83f2a337133c2c75199861e05c48cbc6ad0e014656369845ea327090c0145191829e05440145145828205148a2518f8aee44028c6c287049d462e0a990f4a313135c2c751878c96194431651858d2e1daa8c1c20d0455460633785ff0c5945fe2d5865ca2fb15f432e517b8a0a45e63ad86baa2ef181c16a517582860b740b8514b85d6452a8b9c4d70db945c6187861722df1db437e516d81d603a4014513f967a44fc59383e112d145162358b3aa17b110485e513f92d245140e0848f161a0bf4324848b167a0b641ef81bd16362cbc868844b087a1bec4ed8b37090a03f48a282f315fa44fc33f80ab152d44fe0a0814b227d45ae3379148a2ab055489e5145967a25a48a2866f14960b640da83e107be2c6c5938b2f09124424218843d13b62c3459b911d01c203f437f87010d421ab409080b902da05140a18b3b15fa17f48aa51698eb61d928b3c04306654596361870ea2c706ac09a51618bee0dbc22f515f838612428aec109052145165a08a4b05b208941118b0d12d22cf488e87010df20f841ef8b27165e45141e1515b8c1211b220fc5a101fe107a8acc105051d455e02080a68d531d04354515586f2057c23551538d561aca357c6af0f1d1e0e1b683790f062cea8a8c1a3035604da8a7c1050521453626a8330a297199418751498382123a8a3c4f706ad45161b683791676450e0a284790be2117a8a0c6f90f1944fe59d913d86f211aa89dc15f0c1211aa89cc0e102dd447e09086a50e9544760db90d18cd60c3a860c5730b1d1a6634c8700a1670894849c223078d1dc63818770a0d3070c22584908d471a8c380479d828a17c43cdc3eb08b91e662ad82328f2f17c422e4795835604f23c9c0fd02451ac600586b08f1306743a94787868a10b23c1c5f106e91e0606c858304a11dee006801901e91dce3b6861a8c630104318476f88e6447a123c307048d04fe269813e86270c4c849456d839215b23abc031214d1d3e241911c873f0e841cf46d380f21b4a3a6c3030ead1d2617e90d08e0b0c4c8604375890642ca1a1c31520d107760e381dc83b3071c0ec431185fa0c42118c3030461081e0e58206867b0c5419e4317862a0d0a140c301050107ae0e481ea84670c0c119427d862e0dd2120c30104f9077e0e381de839b0734120423f839a08fa186c2fd06190c2e17e830a86130bf4184432786260c9a19fc315067d0d0618a834087df0c641f7445b8906116a22fc48308bd1a9e38286a68e071c1438146f38e0a1bca352c7050d4906763a7819c8e671d3c39946ad8e9e1ab237cc74f0e911a663a786988d471d3c35146c38df21b0a34bc6f90d2d1a3637c868c80171d34005472b8e9a1caa34ac74d0d291b5e3b786d68e631dec39846e18ef61b8239cc77b0e711db63c487868e871e243a146eb8f121baa35bc7930d6d19fe3c9867e8e831e4c3a046e98f261ba2371c7930dc51cfe3b6873e8def1db437b46e78eda1b9a0a6c77302991ca63b987288e431dcc39046f58ee61bd2349c7730d251c9e3c187268d6b1e0435a46738f0219ca397c7810e5d191e3cc86468f231e7432347558f2a191a3a9c79b0c8d1d463cb86468d6f1e4432344a18ea6128235ac75109411ac63aa84a0833b1ad40ce46a78d6e067233fc6b103390536353814c801719fc005467b8cf6002a33bc677001519ce339800aa26f0f1c1c45135808e1c42161c2ff05850b1617f82c488c3120c230445d8906117220dc48508351076242841c883f121420f4373862e0dca1bbc31706ed0dc618b8370a077103481d4e75860a39d219cc31b0671442e0e9910a9d270c1474944f5864213d2870c51f21c10e1618f8384a18b160c86250b1863e42c2899c4c9213542be17f90aea16f0c7c85b50a9862a42a2856c31b215941fe18d907e866f134419b5077860a41da81cc31f20710cd618d833486630c6c198438b863e0e2a2c9c1d50b250a36183828c85230c1c1484293860e0a4a1f9c32107e50b5e18282d685a30c1416842cf860a) (ReplayFast.packedGroup 6 0xda294ec03703b548be262909aa43f0aec87051c78af245c60668250a28f16ec3bc8750a267014c2728340a11f010c26a921ea10b0eec8984d7589aa44d26b6c2d705f530a62bc8250917b45bc309472f819a03ca37bc5790b211b9e34986888d7f17dc8e391448d3b19ac185467da2de1852306d23100d9127e06783f4893719bc8e6445f8c12057c16a43ef85d60b944f543e78cca17c48b843a180ba451a196c2af05210c5e42c850285e30ae490442ef89d60d52163c695211d0ab62fe8464855713140ed42838a5e0e2208ac4c124de45e40ed406f80860124023802b0022003c00684a3097e129425384d709aa0cbc19684d1062e1014200806f022a33b463b8c47058e44cc35e87670506127c1d69084850744cc35d875b0d7a1d9c35c872f018248ec66a838908a60fbc20a835724de333208ac00d001e00ac18b8405080201bc08a8d91097e347c25281db0d761d6c251849b03b61ae433a86c10d161aec3ad83431ada0d5c20a86bd0ece1cbc06083ef08a60e2491d8d74822b0034007802b062e1014200806f022a3ab40b1c3ad0ace2e8a08ac00d001e00ac18b84bf03b61b043458695017201b4033800701c20184048406f8182129c25284bf09460c6481b8eab1b1e33ac141806e80e301d41d0809480df44cc35f86f70d821a7435c81c7018200ac18c81631dc20134038867300e601bc7868c2b185200ac007820d057208447e0816505de039c17881bb022a045c306819d0e020c420b1c00d22661afc37386c10d3a1ae439781c7018200ac18c81f104de07dc7c381170556039c15681b70cd205940b1830f0dfe1c043bc86f90b7618e42cd85970b320fbc35a851b08bd0c5e18b8e2080e30c6406280710ce50c5e62e84a5097e128c68183171c4636ac70383e7070d0fb60aa846c862f388c33e831720f21d8c91d43178742146c03a831924920ddc1e483eb07da0d546cf84df009e0c5c45e922e8cfb01d433e523b8a36159c91d524980ea146c924529b89be013c1a0525389be494a94cc4e12349432e26f85048937126c84642c784be099c64b8cbb04a20ae416390cb190949261d0827c8507071c015801104be099c13292991e863f047c3828304a23b84163804d1e1a49240ed50cb8a3a076c86590eca533097c1278f42a52f0ecc19351c58b66471237ac1df05e21bd435e46db85ee46aa11fc037006230e20adc20902b60b3a063c0c704b608fc36d81dea52b418c35d5293899600fc0ef52918cd20c34947d2850b7d1b6e36d86b8a33306dc8cc528d899600fc0ed528b89a61642944c11900d114062b38500a50f176c2c652858e061dfa941c6690b7e1dfc3818310a50319a4188527fa4ee0fe2925c4a5249549f625784a70a3149ee026811700c949e60268068a4ef004400f80a6a4eb138435d875b211949ce35c86c10d7619d4345875b06854296852853ea4a7013c92952718a7e48fc3b5526f89be4232853c0b9214d49b603390f90a0549ae353873d239149a62dc8504a0df1a54851400587960014837906aa4cf137c28152658a3a4982931c51b24c3130426f85670a0645a429f525fa0de09f292ec00d0db90d0e02784df0685477e33c91dea4b715dc87f507d8c1e41f292cc5d70a31495e019870f0e121a343ad8069054243ba92ac4ad0aa5494e1e58340a49b134c926525181fa403483dd07b0245493e0278068a49b154c925c4b30b154926039922aa3fb044c8fe5247801a00640795245849a092c2579243803207c2920c07301291a06340832686870d0c03383df0a0548fe36181daa47b14bc044820ca4770e4c29f52398a3e09f291bc0110e2148d60fb8134a46713148bd81dca46319e40ed522f8e2619da916c929053e24b2915c00b0d8148a627b805d03e141f626481df214a41f2913c017014d489608e8068867b137c19e52238172019a910c0790a3e0dda90fc3bb0e2148762bb8588a4370d8490cc4d10661485e2928552a42b13441b0907ea427010c3884337808e0cda29ec7670a7948461dd8334a41f15e41264aff85ba2bfa906c0730131482e15d92098a3a43b2903c6930d7948162bb919aa407193c900c1a5091d28ee51e8a3b05be29328ffc0b912bd47f62da82b6a3f7137c0278316a3f313ac1ab51f7835a069409e51f5819e03ca8f9cae9139e0a7458051f182c20bea8f7c57709e9472621b91c8a3db0ba43a451eb85fe17cc35b51e9a3d22c0416f8af4a3d30b8c1748b5ca3cf0b7c07f85a1046e0a5c13f87490dc61bea8f2c7030f21478e1f5836f23c311bc801517d8b0245f2120c59d046e0a6c12051df8076076209bc107026d47760af860908d1476e33885e4a3b319c48e651d783864756337848e8d331a6418851d3828617cc16151d185ea43d28e7c66f0aa20bd431651cd838212428e5c5a101fe0a028e4c0fd0b3610728e3c6eb0ea94716088842ea01b166c2df414f829e06027ebcd73073e3f241d9900c81af035c06981ae9aff35fc7eb51c38be211c487451c183760ba433282a3061946fe1828153035d46f60a982d4a37726245e083df175d4636823918c968303fc5a051b982fa419a8dbc04701e5462e17b918aa36b054c74951b3852e25c28d8c579231146be2bc858ea35b04cc10051ab838243ca8d4c1bd21a619ac36a86fb062143560a2847321a9469e269858aa34b))) (q (q (ReplayFast.packedGroup 6 0x4ee604293b8a79719a418653c9819e03ba9e3cd4f1f460e6c7c653c585be295a9e1c539206929962bc824e94b7296c5858b6305c229929e0c04f0ead4efe018868703b13b46027804d1da14ef65bc8bc1055228129bbc48526ed4eee5008433140d4ee6295820ca62b4c5458553ab89464eaa9dbc669037646329dac9a905da27ea5a7c0fd01f62d3a123c10d048d043e31a810e94bb0b6c17382e914b943be07e90eea7670aa415289cea7630a945a953af8cd219ac5e053ad96ea10cc5bd53ab894a1582576c59b15d94ea617492f6953306dc1739389232e05b2513ca2705d62a6252dca5b14920b7457d4a5b85ce0b6c52d53a785ce0ba451b53a58cb6194c326939aa74714a41c3407d80fa01ec0d753a1801a003c05a42c981aa0b24125539f80ae0d529cec23716814e6e27881f0a6e322ec45388ab101a21fc33084870b364dc29c8c2a127214e660e981d5115a4c4c43e537f855210e49bf53978642477448b539583420a3a9afc0fd0b3610e4153935ea72319849c8539388724d7a9c8c1b3087203849be43f187e211a29c7c59d257d4e363f082a110c14e2e17390d4a71306dc173830ca70f12bc2598560a70b06ec334843923da11ec174928f0dfa18e43b690f0a707121c8b085f726d54c7e0d9931f06194e060d0848ea6ff03840dd82eb08fe1d2498fc6ff0e021a84356931ea6fb03ec2ce8730a6f70a8c0b85379834210aa947c2a9251e4702357c47f0d5d4dde2cd91eaa6eb0384398537383a20754146531fa63e048a9b8d1eb0be60b949b7c7850c294db6242879d0be24dae3a1875489cf139c28c536980621a1c95c455d8abe15729b3ce0f07fe37da9b2c2a321dd4d8e072808f1a054d867be8f5f07663502877c1bb21dd4d7e0718730a1df037c17390eea6bb0104077463586420c74213410f821e10b22e2c5770b1d17062e286350b814d6e0aa8182a6b30b7c2f98614a6af47ac3c25355876a357299ec42d267a109a9a9c0e301c2289a9a8c5f1028a1abe30a86af02dd4d1e3bc876d268d41ee07081728e6341ec2df46bf89061afa208c73108214d3e0888292a69b03fc20e534b81c2038c52446bf86021afa96bd2d71d554d2602791fb25674acc0334c93992631da9a3c6130c7216fa9a2c0df02454d0e0cf8468a6830fac20e533f88722f0299ec10b07f14b6e00f815125b54cee0d382928cef019c2f58676a6731a8c96952d9a5b23a1a99bd12506c94bee02792fb24cd1836018860c8ee71dcc37e5051a0a2351c69e83991a7d4cd60af815707f14cce1fc842aa66300c495c804f0d0d4cbe0888290a65b10fc2f4532b806200dc622456f8ade1ad2340c03f0d0114f629e86bca6530684216532783421242986c0d5261940ae0db82eb0e9136068158d8107663f62992c7430df90b1e01b82c724814c8e01b82c7012d4c8662d825f192931e612f8c78823f037c08f4c9398ba097c64b4129825231620bac0e502e705cc0c68174831f00ec0ed412984be324a092c129031e049298fc19302dd4c7611a8268a637038c6e4531993fa2dc41548ba4a45b25b414d895c92e325c491682a1054e256a4b8c97102e20a6449d5317a62e05c457782a113b14c5e98b82a70536279a98bcb5b0532288a98ac9f7054e2e62928d2511cfa0e9c68e531382be0b5a04dc09b1d1a39f41cb8ea4a6230ebc687530f809a4be2362c6c50a0519ee224844b056d05360a6867a884b016c2128356a61b0b24128530b8d0a019a984c6610b7d4c1e2ce80fb0f114c162f886b6a25b11048965303805e319a980c0e302454bfe091819302d94bf683380eca5f743e4033409b813639e41ce8e7281370e641d78e8a812f026c0018096a5f300cc03390c3a1861c1297bc2a51ead49461d283ad1a1d0c5e18b83268c631dd42df457183a218c2063c571018d463621b9250a26f14a489b42478972091a189c4c7062542fe0de90be80b301648c64b3d88fe2cf2971c4e725c54aee01d92baa4df1304937523b898248ea8b0c14b22c11e76239879ca5bb132c97b410d821a4b72196c105065908fe01f823ea3a70b948e951cf8bfe473a8a5c1b7229546860e091a0a17b070c85e52f7807e0c9a97ac4c30e094bce83380f4a27b16cc89e52f189ce13a432e52ef8b3a09fa976c1c109154bae1328c76a5d3016c1a952e7834e06840c152e58a520e2a971c521099a12f2970c4ef06a94b7e02b81aea5bb07b414850bf861242fc3a652db81e6060a96ccf3504be37fa96bcf4304be388296ad17d04a14b4e0dd8122a5a3074418e84f721751fc63f787f109794b3e0db81bd0376248a965d2cb259b039407089cca59726a40718a3c9c170fac2398e0aa5930b6c16e8a44a58f08dc134455d8aba12f2962c379166e123c0cf81a308d6194c1eb52c38c9a194c31352c18cda178291bc3f5094e48da19cc4db06714afe3bc85bea57b15e42c552bb84ca077a38cc7190d814abe26d8049255d4ae601882aaa56f00c491fd23f0ec14ad6018804d246348c403452b38d1a1c6a908c4d500864842958c0430db9421e8438326a55f0d6c36e52ad854643be09186a30619216642c90eea557007c07652a9809a1d5a953c4d30c4a1bda952c0cd01d94a8e1e591328d2f1a5c04c508d89824232950c4e10a0548fe262923ea447013401683270e1e1a34911529f8676) (ReplayFast.packedGroup 6 0x51a497693c9183f0ff460f4beba8fe30b43408c19066e30ac2b38483090a2faca3f8c2d0d02306419b8c2b0ace10f42418bbaa9030d745fa8c1b009e0cfaa3fc681183251f602384d5076e1c42a3dc3ab184d51e61c686811832309c1d48d7518591a06a3c8c0709961a04a3bc3a7074a51dc5fc547997ea00cc243947928f6019c0268c0b28fa2fe41d3947ea8fb00cca3c947b00ce0134605848728fa51fe1f287270e124bd40fa8c2aa8fb0e941148c2ca8f7121c344868d0e521c3c1f290cf074e30b41148bf8a8f302e410f8bf8a8ef089c6165475a0ea01dc10381470ce551ce2dc8508a8e300b4033546f8e361b0c95c525789c20134383925720ba4692a36c5850b0e1572a35c3070b521972141c0890505381602e8e04a8d3070c24554678c9a0f62a32d04303e1381627b8354872f386c6fb83971c09518e2bf857b0cb9518626a8334a8bf362c6b284031af951761d892f4965f08dc597545b8aea15cc32e5459837a512aa2bc4d90b2151562ff82d68f3317c42388610815f02bc3cc5453838619bc22084908d3f133428c412381c210d4091869f0839514635586fd0611168e2d285a30979513e3148a978a8e2a5a159c2b3229d51362d3871d868a1e1c0d583d880e301c438e9248a897166c94146a3887a0d141b445118d464faa285c50b0a214cf62fe85f90ca2110c9608587267a0d2c85d45118a2242eaa24c66d0c4d511e2a09185012d50ee01290fe80db169c216406b80da0004035542f8ce21124244535780864bde26886dca3cf13cc32e51e5a5e21462811d1e928912db61e183bf16cb135436e4b5389b61b72589c44b09152b1e201902292e72c644af86db87be2c4a34dc4a30db911860e0848b089a02940e084610cde1b6c17c8551285e18b40c385fb0bf20544106858f03c608aa230c44b088202940e0848f0cbe19248ba869b12e60b64859822507860db4563898b08c22df4593c1bd061d118638086f9177211845b74ac782aa27a40c1910101d6129c36e4461977e17dc0a583eb08c125ce225844d178a0624099844d0b1a112c5be8b1d28924bda34dc44b088210c456381c122ea123c32f869b23d22d4c5938975130625cc4a882fd054a12142cd85f30ab247941854b53a3d2511c5494b27838245d4247865f07be2c9c5ba8ba9054a4b141858bb30dfa1db48e14b27890a166c8f68aaf16e62d74a1d855926ad2b1e0e09175091e192c32f844b088211340b88b6516f62f045638989176e2db40de855923ce0c3c5a986fb065a1b545935447a88e2bd458a855926ee1beaa24cb7d05b62dbaa23cb0112be06f4868544588e20fac80f5443820a04d234dcb79176a261c58c91ed1785039e01d81df0d36039aa20c1bd277550fe0ff81349fa33f7c2028fd0a86750cc1e9543d8aee0fcaa1dd2c516ee45ac8e18b7ca87312bc28c543789d61462a1ac471222550ce1ab805707ad50c62b18610a85f0be4a16c5510c5d50ae0238332a8530ba4332867d238135ce37f86fb0dca1ba46b9827ea84f07dc1495425855e4562a11c1c328431134a0fc671092148ae0e3804d245607625b0ca6316c20b945c9527b805e49ea02cc0d100b1501e2659406a7e714cc9f953df83724f7aa0ec5fd08d5077601881dca837132494e532f8b664cba8dac2f723695066a0c83a5075a34f2a0ccf65074e351a7adc3931eb5505e48283eb1221505688a840d07fe3842a09c1a708d14ffe9ff8daaa823199c8c64687898a013c343531f81c24c7a91cc0792471503e200840b203d33762018cdc812701cc0b38092a81b19e40ec540b87fe3a62949c04d009e38a28b2d29322ca4b72a04c4c5206d501e26384c31d51501626284c909963f92a01cf67080e3ddaa00cc5d198e101c66e53ff880e3a624f2c29f13c94ff66d181171cad1a1e018868703bd4fee1e690b8a7f3040409e53f787fe33729eccfe9205e0ffc81245838b064f629fac03b18a94fce26390c6a7e327f421c8ba4968f0a845a353ef85424df29f4c1bb05524faa9ddc66927d20c4206bc0d707e921de9dd8439086a2eda3edc7db10ed4c3e265930ea7db131416353eb8cd60c429c6c4cb0d011f6e3ed82a927194ee60dd81208ee30de41ea45698cd615a43b890d09f174ee41d183911f154ee67d2838f1f1d4e2618e831b06cd0d8e18e831b06c54bbe2f8814508f2117243bc8770ff51dce174877327113f5e26992bc965f0b848578b2f21a9196e0d381ab01160402295c65b0a5608349dc8081035d3f2e9778d7383260b0a1cfcd731fae0e7c1da83b11f951dce2408772a7d34a142e053e792fa0bb44ae53e580a607aa5b1c2e916c54f8e04784771aa144e623f9138a1df10dc87753e18aa218b2534c2e105c629a25b2c2e905c62d928f6c661037a0a948f6928520194f7e0dd81b312854f762908552a7b7372c787825f1c9d2d8e1718b62952f153425e4445888a2a5a9e9d3d313dd4f6606c83f8a45b48b49ebd3d712f60a9c49653d785460a9449d522d82e225741548926a36746cc916897aa36746cc152829f12b546ce8d98170a6534ca4248494b92960ba417589409297252c173896aa7ab067c24749798cd2199c4bc52ff8366037c97f5227801a489a9e9c2a716010c4e28e8312a7a3068414847dba71a0a7c3ed4877916e0a7443b53cf85c22d729e6c66b0619)) (q (ReplayFast.packedGroup 6 0x1bf2398c4d5242d0f3e1dc83ce8d53131495c9179219518f62f98661046e0a6c31e87850c2a16743ba86df258e102c984463d8dc61ba47e5463782aa07040c2438188e21d3a19ec47321aa1aa43a741918e861cda0aec15d090a120c1c0848703222f5c21e8baa8323057421883810c86121c0c8819b0c6e121419e843d0892112c5c58bdb14260aa450187310b7e2a0c06e877f038205540c2870317b20b649e6433d890e0e0419e8b7287e302941e3433d8c7a0cf4615815c867b057431e843f08820e0419e8643090e064431b866f0bfa47540cf83f10b1e134c3168baf27662a2a31ec3811751057619e89490c7a1c4c26b848b0912067c338921d02b92526546863d890e0e042418b8d0c7a064431b946925da122450a8a850ce219bc5f08bdf12922f8a546c381067a121c3898a8d099e2bf424581c3091219c41b58bb116e62ebc9bf89fe95fb0cf454684cf0702121c976836b14d92a36976871307020cf431e84870332064431b8485151a2bf45c58a8317ba4a1450994230b192bf619e85730aee15d4a09842a951b1c4c19e8beb0b1128761f08a8682bb11a4324848882b305740ac4a0381c210e4398494985520bac4a488bd2795252632181910c6e159c612438187020cf4302c6710cde16321c1c35b18590e062428a0315fa45ac4a48a0307062a3419e83810ca6123c0cf81c30c0a4314234857721fe00942ae84d7176d181632184830322066c31b8485172a4dd450e43818c0a280c1c18afd151a16d419e8489091e067c0d181a503860f5c1ec945b08a20c7c1a3835b176e2e542fe838108d250ec25e4b95890612145ca82a914392ede19e8483033618dc24284d3182a2edc9628b33172a4d9450e4bb7833618dc2428b2117024d94506460595fa0e0c501833d0c86064431b84850c0a135c2698bb7258a17f460a862d15162e025dbc3831406190c2418191033618dc2428c11166641a49c98a1c8c0b2bf4501833d090612145f68b95115622a43028bb70702123c2b984bd034613cc1ec4bed8c860e0c31b8a8d0b7e1dfc381819106212a36218848895170b649e584890dfe10c495f4949951a2a2c1f0894895fb0e0c19e85b50b192a2e241848515164b1453d4a8f82be18241694a218f1e1c0c187438394060cf41c1848920d2120c242844917da2884962914917962a3c23e80e115fa123c5ff819f231e03da57ec485151e288431e8199032218dc5f88afd05d62e5a1c1ca0323be45241c18488976f17f45d9d2010cb90e0e962863d0332064431b8485173e2edc537942314020384955838317654aae57e82eb16e94a161758afca3bf280c60847878b4e110c3c3515b8346123a612c311250a16f260bc4d30aa5305660b8c15074a309257ec47f15fa44e2501d15b14064b14244843d087e11048a484310c8606440cd86372556477c1f0931914d64dd44fe51df94e628148ef8b78a5572514497897523bf0384a41515b94064b14244843d087e456a60bc3a30752305a8adcba517820f844c44c2b887e30aa616c4d7066130ae2c6833c9407122421e84890862120c21f8441177a280c61582a916ed30ae2418bbd0c8606440cd86370e6203848a48a708e3b1934325871c82b305640144c27a83e169c9bc4c23a32e0c3260fc08f233130761e983d50cae06ac2174a4b87a60f543298a4a9837057c8ad4bb38c0a2eca5fbc671091d18163378604976712145dc4ba9890e12145d44605a7aa5072300c6010c0a12f21c1c483090a306c2288671091e07045d9898314de0e0c047847d17ee455c5ff4c1ba8462eda60cc0470db9304624184851765301e32b83cd085d300e21e8ba097f3003c9554bf589d216ac25e47298e520f8a5f5c67109111ca639487148e5b17f438fc66f0c551c4e3378488879f010c0534371879e4e7a19ec33d06e251dc60c4681871a0cc21b9c0b928e10dc619e837109aa30b41d48c2686e30cf41c6837124262fe21b8d47b067b2fd419e8c1106e2300c1b98c2b03fa301c13291df022e00bc034804d03f2302a1b9c33d18220dc46018117005e1a0460c83730e5a1a34361806b00d202e40268bf91816423c0f98c2d180e130495d433d867a07fc6158bf506e71a0460c848707c60f942b380b9183d0cf619e81f718150cf60ff8c2b0e4a19d419e8c1b0e561d7c396868d06e2300c5fa802f0d02306402684e100ce01a484680b9023230b45fc8c2306b6484219ec487090a0cf21b8c681183251e45f58c1d06e61c9424383e506e230b43408c19211e2fd405c8bf886e31a0460c9343185613445f58c1d28f2011c2438483090a146c1b8871f0e26520436e53438d023064a3c8beb183a0dcc3928487268630b42b383e2a6871a0460c947917d630741b98725090e423c5fc83e501722fd21b9c487090641e41b883730a3601d460fcc2d211e2fe25f5d4790d0230640238487184e51fc6168beb28561c4425384d11856159c1f187250cea4f24611934309ea307a9e4c48506b62fd48fd8c1a97d751fc5f583792791521633a91faa79330b461386811832011c243848526860cdc61585672792112c2208ba8a7934d0c21880dd0c86121c0c8819b0c6e4f248a48b8f142e19c45f2948385521cc29e4d3c901de032c07b8a8708fe2f9a9a1c48928d24bb4245864927924d0a5f5cc270d0230640238beb1846) (ReplayFast.packedGroup 6 0x18d43258490921310e44844d3f9ece0ffc7bb45558aaa0f4a3fdc31f1a7d1f963fd84350fc91fee21987fb0862454a546c5391519337e1cd8fa88ff710d43fd4cd7a64e10a2667c5f10cca185265fd39f1ab92bfe2d4828c94bb054c16748bb84ce385a45bd3791ebd22be57f8a5c915711542ad88e2914f0e34441c023002a029a432c031099249c2427c1f104011ef626f88588e8f0d8c18d831d0642213c4558747197e39dc43291c5118a0c6c18e8fc508321ef44418fd90d52228e152945891070c6c0ff81f9114e3d7a432c31b109e12e40138865049e3cb412f82371fba37c445d88828e8f0d8c455884f0972009c18f8321199e3a24748874710ca093c72282371192115474d474786c622ac18e8ccf1d0222dc457884f1146106415188a7054a07e43a38e9c914722ac72b83211d22101c4514ccf86c64e3446788d387c21ef245dc4b9004e12a400a8591236a03d245bc363109e12e4013831f0642335c66788b710ca093c64782371192115466f48b798de22ec6518363109e22dc647825f114522de1b1831d064247144628cd70972009c12882b9116d22ee1908cd706c6213c25c8027063a095c647824f04a2471415c88c5116f0fac46448af806600fc63748ab909e0c6c18e831f03fa07ec0f9821f044210644538f7d26c23dec7b592631ed1229e1518297054a1f9443282b311a5228e14a831d0642471415882af118a234c20c93b70fc921fe2ac883890c3430c03448338ca219242f2480d85321f8627293e48f73385c20390188eab19443144747898643f23a0c87b238a243220cc41911760c6c18f88a30dd715441de46b38862505220cc419101a0c6c18f88a30ab702941df4419883206d43dc441990fe106445b86610e82228c2ad88330606526445387550dd6474c11a879102861acc18f83210d4e1d1c45580fd01fe1f84430936d115e11943289424a6db20cc1818419116e526433087411146156c453879110fe050c35986a726da1d1c15c81610c1611e49b8536d8e8e22ac43f82e5083222dc45192c5115e22ce23c936e914f120c24388af258a229a43fc8b303661f8443f88ab1fd7041ca4e487f883222dc330855b10660c0ca4c8321063e21fc60d936d115d22ce3a08321063e21fc60d88af028a106445b8661293220cc181855b09061e4435986a70e8e4db4455474781f20c7419091c5293a218407d87e08e830c7c19085f32925156e419831d063e15542ad83d3114d1ace41980ab0f711066459949511561acc45784190f711ace33893d4883311e42f88145090606d441980ab0ab2198c451838d06060c7418f83210f3a0fac9b687470e861d0435986d705ca106486983df0da63faa451c8a311660f843dc51538a2e4e22180c0fb0602454c8d1549d863a0c84220842891930c7c190888318362322a4dd1c510d143a6333900c855b0c7c19082ac8e831d043c290e8a9330c74190859d0b3621848e288aa8d5f0394357549788921c4aa4ac5a7087e18d2a49c87f0be2306c457501ba036101c70c5491880a100c62a548f8386123a9ead3d521895236154944aa9170554862548988f611bc48b548798521e0406a80f6a6df17c43ce86610e824dbaa41c57f07e552068b3942b03052bfe1758a3a94bb28ec52e8afea6b706fc9ad547f9cfe51ee7b382651bf151e69038dab04ba3932a3bc2f3225539cea3b8d13007239caa3bc037007e3562290c5210a461972a1dc2611f6d4d2e2a78549097926c69a589b101ca2762a0ec66d0bd1504e06c9082a8071d9c2a049e793ce500c14e829916154df6085937ca80f195c32685e8a80b5014a038e7d098239ea4f5c9fb05c627aaa01c9d9052e27da9e6cfb71bd610347ca4b6785da2d9a9e4c64905a9279e57789e705462d229cfcbd71b094e4e1d38039064d4df62d3842a812b01d404a4e499b4e09747245379874a3df29bac4c309c20c5a9b3c781211101be199806f06614d3e2d9934e90b3216497a4be197c239fa934c4e124d14d1e08e924ea44b0134912534389ee07dc84481f0a57f518c1fc52ab89ae1642942c6752535481e903825f04ce3ca2903cdeb04b63722900c1c3020a0abc09e42b38b520aca870c4330b851b3e16e911c8a87150c36790e094ab12942598590947728ec52e8a6914a9477e2bb8590a33308dc78750a7894e154a80bd1b505a6180c2c84fd38cca051423c91989f97128c25785908c7b0b8c31e4f738b5217a27b6d4031bb530966128d91074a35923f4c8a3114200a23f3c7e90fce00a270ace1526f6284270ac2a505522742092c1250f0706ec3c14d3f871a0c6c5d4839e98570eac1d48d62984b0e9c1d68fe8982b14941c44c1193e22d1414c8b0297ff143428984bc97e31f6c45188eb11de21a43f481bb0cc24df25f6cf6d1a7a0e3c69f4be383a6073c1154afd874a2bf25f0cf3104be37e25efc4c7098640da5edc4c31d552f5e1ff8d7c976f00dc0ef920701212eae7af8f73080e374a25bc4b70956154a5d4c4b50952154a5cac4ad094a14625c6c04909b60cd25c5d20920ea1ae4a0d4b5389924294a0d4afd874e0e8c6c44a8d951a38547ed8407202d2a369b3840d08023f4a545c51d0a852a168c2920c8ce7072c0398672942b01245a94a1381720b1a4b4c9690e09280e01b90a69293105c8fd477f8cca0a943a486ff268e)))) (q (q (q (ReplayFast.packedGroup 6 0x5631a8747002a03bc224802711a62302077c31f063623aa063d49118ad009e18e80150636009c46740ad8b4237ea013c51706c9008e2d48290803b00cc4304015863a0c8400a83250cde007421e8cd6803b0c9406386eb1181005619280c70dd645ac1c080ad11ba00541b188c0802b031c40a8027003a008c00a87e701de038448d40ad864a1bac05680c722d620540a2838111be0ab448087d1004e00740118015063a0c7c1ea88390f8202a418181b511820d8c3f380fd24d50e060639049015b031c056831f0642221c60d88e286df0fac20e81930f2d0c961f68381064a12e4254858908320f2c25c84a90b1202b43e88635004e0c6c00a832106de116c2019029222603bc22588db11925114462445b8c6a009c00a8321203e40642078e1101de112c46d847f1021106618e832108310fb61c08325097212a42c4831d063e0c840e0848f0c9a0f4c1f683cb08333fd42018ffa87db031c05688dd22ea222a1c0c381064a12e42548589018e0c6c18f832129163f8c4558fd487030c9425c84a90b120e041f6831b06423f8c7ea8455103e11fc9cb43ed897212a42c480ad0636227444984711fc50e0625c84a90b1202b418d831d063e0c8460d8a4b21ee222a1b7c31d063e0c8420a8c1d1fd621b447e881727221fb2192c4b90952162418d831f1f9a12e42548589063e0c848038403063e403a129c59d053e16fa063c32506420c7c05680c7112e306c1c684b909520c6c129941722d616245d49025074a3f52129c0c706de094c47b436f864a031c190831f015a225c60d89110c6a12e4254836f07da505c1c0849b0b1240221f6c0c706420c7c0568897183647844884325818e0c8418f80ad112e306c488846f0fa218d44118145064a23dc1b787470702505c482845b0e8a233c39c844b23921fda1c0c43d119d0c960638321063e02b444b8c1b10460e34011831b002a0c7c19080a70f9a023c12994171ab60e3c6b74253863a0c7c1908c1c818f0e3425c84a906360c7c063858917520e7c12993c30426088c18e832104a60c94056889d272e0fac48691c50972009c1c08153049e0b3a1c0c31f0636229c1cf4253871a1fc423d84871051031e0638253044a085487a819f23a9094e063838d06360c7c1cf8023002a084c8c580a6818f0ab4056831b063e224c063839f04a6088c317432586360c7c19090031f9e0e6480e4253895212e42c740c788de02b425c8027063a0c84112822704420c941f580c7111e4714129432586360c7c19090031f9e0e6c6bb40c788de02b418d831f07d6223c1c08f371f923e947458e73064a031a1c0c31d063e0c841b78c1d111502b619080ad07da11ec25c84a90962162418d831f201e3f8c1cd839928be089c81a40ad8fa20fb42f982ff063a0c84056948b0832238c2418555238a237c1c086f910fe239a2aac41907da02b4a4588e3097212c425485890fa218d418d832110d2167423288df1fd650d406e8bf088331064056c3ed015a12e425484b10b120ae4013831b002a0c8407a880505c61852232cdfb03220e021f6c0ad096220a41f688ef08330c6c18f855a87db12c418e8321083247144868485015a20a41f687d10fca0bfc18f84870e76245c3a786f9123e199c23287530aaa23f239dc4b1015a522c4144487a9165222232c2ff0cce307a20cc4b1015a20a4a4584b110f602b441487d1122e121c423841909060fb43f282ff0c6a1d4c39d8dfb121a1d1c21e88da87db0c7c19085ed0bee0fb448b44198ab2247a056c7d10962106423280ad090f199c48f4465863e0c842f685f708ca245a056c7d105fe12c43c784190ff61f9418e831f064202b447e92c5108e247c60e8901122e15643d6890c815b12c420c891f096210643ea84870fa212c420c87e505fe155c0a181b5015a1e243a087ff11b60d8e22583628ff70c7c19084730ff6245a20cc47f08311fee86284650fb7067c86d4419897212a4258858905ca058415c831b0642106430ac2fb221910662f987d10cc20b9430a878d0d5a037489084188f1f12c43c785f30fb623ba3c7c4b10f1e1fc623e847f11dd1e3e25887d10fb623bc33082e50c2a1e3c381914b08311f6e3ed84b10ff51f6e0b0888289630ab425847c98b361eb69b5874e896b06ec9f544b18f9219bc18e831f22d61bac24784190346070c1ea8e810962205c1ee87ac8963106416e84770fa218d425c84a9096a12c43ed8e010fe224243f64e018cd23802740c7d10cd218d4013801d0046005440a87e708e60b74700c2a9263d1f6e20c82dd036e1f44334814b063a0c848e28feb0fb60c3438086ad0df205bc8b080e10fd921fe333831d064221fc3a9859b0b3a526c46f4c1f8aae4e0a3e4c7d11222199c8b5881f0dd6238c23e814308321f2416e8c1e9bf70fac9a646eb86360c7c375491b863a0c7c1908e01079637ea3e8c31b063e1f44475c3bd044e0efa3e8c91b11d60f843e84909863e0c848f147e5863a0c842cd87e492031214241890091e7067c9e4486d863a0c8443691c511e51d0618e832101fa03ec3a047e58b3a1d0231ac4310c6a1f942189468903710047e747e5886212e425484b509621f943f8881b23b2242240dc7e5103612d425884a909721fc4013831b002a0c8407780e1207637cc6f7c3fd1bdd39161758fd28c6b0c7419084290342) (ReplayFast.packedGroup 6 0x10dc8f640c383aa074c0a082cf0332065437e876d0df61b5413a8665045a07fc1868303046608c435b84e304f20b8c2d0859b0b3e186c06181cd057a32248d2929503b1073642e87d71131030e0ea81cf18ca39048d286c7057a030c0e641d98cca00c40ec81db05d2132430942e38df61b540ca830d046207540e98141059e1f1444682e3120509e637d86d5032a0c341188077046607540e98141059e1ba40e781d1269e09e43cf87b50f660b7c0a382bd0fe239043f68c8884f307540e8934f0df61b540ca830d04660c0c33281990d6e138c0e98141059e1ba40e7831d10e622543d3859d04f20b7c7208c891e4a1fc40189232863b1bec36a8195061a08c40ea81d302820b3c1ef82e311021a8c44442e385be0af46448f250172159c69782271e4d09d60ea81d30f6e22c413a8141059e21f40a1814b101622b43fd91a084eb08b413a88b10cc60c342ac87b7015609cc18181d503a20b8c42f934f0fae0abc45488b50fbe12142cd80fd0f110b8e426822d04ea22c433187b704e60b8c40582ed0d5d0b8e0ea86190ff621f41718237191202e469742758f6e0c740dc880b0fbe186415782b510fa217c426863d116908b625d81d5039e12ac116881484e717b42f885f3273108b640f822d061a07540e881d30cca186c40887b110a6215c0de8b27090a156438086fb0daa09cc0a08275059e0a343dc884a84e70c343d880ab060607540e882730f860672408c4bb03aa073c2558810902f1ba42ac85f3058647ac10286130a6e15b2116c1d503a2074c9a78817104608b40a082cf1052216c43c889b0fcb0b6c3f2482983aa07449a78817104608b40c684bb039e12ac332861b061e1bec40882758daa07540e98141059e0c3418187b11092215c42590d30ab217cc15e86b70e9a09d4787482383aa073c0e8881f0c3630346048c0f180a09c412b8848903f07540e7885b0dd64112116c81703aa07449a7830d0606074c40f885b123a1f4c43c85590cd606f414b93eb0e021bec400822d0d6e0b6c2f682d11135207e40b81d503a24d3c25d81cf0956186c40f81b722961c0437d86d5102209ca116c30d060607540e881d3052e3c3c75c8ee904ee08b40ce4273861a0c0c0ea87b11092215c0558559033a08cc13b82731e1d207e40b861b0cca07540e8934f061a073c37590450f62212442b8803164e156430c86fb100247ac425461b85d2186a40bc4bb03aa073c2558815909a20462c89044900b1bec18683030ab219ac35b88010b421f12400c6fb0daa1c0418180ab037a1d3413dc27b03391ffe0e08bf68ff702943fbc3e111411f3616187cd05891fc618681d5039e07140e881d3046e3b947208eb11e4a0b0c644820503ce4ae401894750d711fb6018922a8fcb0a5c8cc461b8c36186417482eb10051f5e0ea81d105622bfa3eac72124711f460ea81d103a60b44167865126751f36102856c8f8703e414547c18b1e18ba3dcc59523d51ebe6d482591c9519f60e781d10cf91eb615f827704f21e223c7c7b70f6a0b743d54749837a4faa3a3d34f08a11d063e587b70f561f4c3da911d08fe45bc9ac473ba1fe03da319c44923b1186e426885b05be212a30ac3db07c21f0a2adc1910e9d11962d08464861b156c186863310010c3641580e5106220ac17381b7108219ac39d830d0df61ba42ad872d105e050c30d82c30bda1852396c1d503a60bd473a461b906220ac420866b0ab607540e88237105a19bc30a8651052603e40d0810509221f5c21893648c2b20c441582e7036e2104335873b061a1c0435691210c36156c30a866f044a189a30dc55b0c2a18bc2a8883708ee1cb441f455b8c2a210441888450ab620040db82eb1056186c38086ad0e8e20fc18f882f05f61d0406e85548e8f20c40db861b0dfa1db4359c2eb0d651d064189121090211e441b883f258a20ec1ef87ae8ab7156c415873b9062074415182a5052e1f5c42182b31059156e42288410ab6088c39d86fd0eda211430c882f108217cc41882df0cd6009400981c12386184c41f853902aa20dc0c1846101e51cee42288310c3220bc16f869d1081156e4188619105e0b7c34e855b0c3220bc2f9883105be19ac45e46158c2a1bae25d84ab0b211ace23c8cce8c3720c417481d503a21d248e08295052e1f5c88d882c8c3307540e982f314b9185642086150c66200430c86230c3519f615a86358a2e080230dc82b106219ac24884310c361f5c9b280fd106a10f441e461b897612aca10858e8c3318cc42087af1002186c41886190cd62c9c38086ad03aa074c73a882f028606dc2a88be3011a05b407091d70fad18ce42082f90c6615440528be28c671ebc30dc3e1106d186641881d503a60b6473a882f05b620aa30ac1d503a6067ca2a882f034220c4420866b03a2070c0e087d710020b7436786ff0dc2038441582a3258e20b49a7828b056220f487788428ab7073c0e985330a7208ac05288368aab07540e78511a40e39c218fc15f063d133630d86330c3112e607080e3148112c62e485d30cb912a620784071ee9121e27084c50a09116e88a86b30f711076332867d06151066111818487db455c09b438185d22a021b1c21105ad0c9620483fd1fa90c861728b0e863f07540e9860905ad0c760db81b50f6d0c6e1f082ad87b624ca077c4cd0aa5009e0dd851125a5)) (q (ReplayFast.packedGroup 6 0x40600a81008053005401444bd802a12f239dc1c316251cc6061872d05f22022367c025002603ca117c1d503a208bc42f46c785b251e2322d20328b5190602e93428c37110ca2642e38cd20b8a123c4bb048d17d622592008b3f132c5ed4555898a4aea1e7c07f079d126e21f8c2688af0edc39844538cca1dca18ec47926a10c0614d938e85c70aa487742bf836644e2123c5ad048d09e6332928e84ef0a9c9c2422d85b629a20f4c1b727150526220849a818705248b580c2829305243d580c3097612ac41083e11026203c2a8942f0f8105260a481d503a6030c73a87b50f961edc36786fb061a19ac3c7855903d2050c3cf87b101ca08b4118c025002603d2116c6e9061a0c0c0ea81cf03a2074c6dd8bfb1b7e36c46cd8de718a60afc262804d0f9a1ada0f4c1490f6207a425d81d5004a073c255801301ea03946df8d9b04ae15549ed85d90b1d07a60a481d503a6030c73a878e82930c340a48279036a02ac061866f03aa074c73a830303a207a49a7822d04ee22544878903028617f4242862b05c619fc37d823085c707540e884bb095603e414985a90b1d09de0ea81d1269e0c340da80ab0186074c73a8303097600942ac866b21a21bec0ae86d521a61d3413b867f0282050c39d889084ef0c342ac81d503a24d3c137830301f20a2c14985950d6e09dc0ea81cf057e39040ff8f2519124a6494a92b884ef07540e980c31cea223407e87dd22122202116c1d503a207a49a7830d029209e40da80ab018619bc0e98e750606120c0a2822d0ab219ac86887010df6067407c82930b2a1adc2fb888d01fa1f748348880845b0c3405581d503a208b4118cb27061219a414a8aff123108b60ea81d1269e240c241830d06061c040ce80f901fa0a2c15787f483d3052413c81d503a6030c73a81e9045a08c444a8873123217dc334829f0b3a2c9c6b9823710ad08c60a2848308a60c340da80ab03aa074c0618e75060612ec01285590cd6434438086fb033a1b543a6823110ba200413b86b71e46115c1fc8f1e84630c342ac90d10df61b543a690d30dd219ac24180ab018619bc18185f7215e1adc3d688750b3621bc244843d10c508b60f4814904f208b40ae830d036a09e486886fb0cd61564061866f060608c448988710b3a1adc2f683e10c5a15444704231818619bc25d84ab0bfa163c315422d818621cc48c8669053e167459386ff0ef216fc218871283d3030c0f4866f09760094244848f089210fc0cf873b118d07a60f4830d029209e40da80ab018619bc1818483028a08b48688701033a508c2448449087e2d3c3f1422d844e09e406193e30aa223920f4c149018608140f48231121d07a60a4822d028605740f44231845a050c0da848303d221cc5978856845b030c10281d503a639d444a8891090605140f442058cde42d20f4c1b504f20c348688701284602ac181819d05c60c342ac81b504f2434437d86d50e9a02ac11887030cd607540e980c31cea182c18181cf038a1f743ec87a1040a20040f487ad0f22390479383e10bea08b2171c0c301f603f4437843f0e25052613c81b5061a02ac061866f03aa074c73a819511620b8c113862d230e17b42fe88ad0906052442f831d116a508c3ef884d08e60c0218ec8ad09060c342ac830309760094333859d260e2cec3c487df115203e42209332829307540e8934f02921f5c146832d11521df445a82950fbe10dc87442e38186073c0e9822b0aa21fda13cc1d503a6030c73a8278857b123c140c1a1052509e613c887d05ce212a13cc2dd05c2213213ac25b1b5908be88d87de845b132484e414981860c3418181d503a2067407c8148832b21f40a1880a8293461c14941478bae0802061c1d503a608b414a81ff018622e448e87d30cd606f4188815d07be235c47d86a3028e226c16882cf0fa217b40a0880510f1051e061822d03fe24743e988b9061a156433581bd07be23ec46b86a312160f8447692c5122a05740558303029617dc59d8279055e21e2061c22d04ea030c0db81bd03761eac3d48619055e0ad43da87b30f6218f43e740c383aa074c06185ed0be217cc1688891112a1ed41f083df110a4b1444440c384ea1994116829506221bec0ff830d060612ec25580c3055e0ad430d858b028e08bc0a481950f9d08be18681d103a63bdc1178ec682931bec332830d0606052448c81958b3a304c35b41498df61994186830302ba1adc400859d0b420c7448341478dfa1db433288730c26159c7e040c384ea1994116829506221bec0ff830d0186051c0a481950ab209e618680ab052a0c44380830304f205741ef82b1033a1f64431886b01f203f43c3886e832b1fd40ca887284f30c3405586fb0e020c0c0ea81d102ba0f7c35b819d0b2a03e4149887510c621ac2cd86a310dd052618681d503a21f2c3d98559269e1f443eb87c50f6a4ddc3e7414784ea199411682950622030c380814702921ea43cf86fb0dd21c043568275045a07fc30d87b10fe21ed418f86190f8e1eac0ecc4792345052618886fb061a0c0c0ae88010d6d051e18683030c8a15643e587f5015603ec0ce40c38df61ba437f86e504ea08b40ff8295061a07540e781d30326050416780c30c82156444a87cb0f4e1fd416f81470292065443982810fe208bc71987ed190106560ea81d1269e1f5c481891910ae) (ReplayFast.packedGroup 6 0x8bc8d4423d8c320c7c331823b038a079c0a380c305b208f4139880b036a1aba11ec30d0ab2030c16c869d047a190c400423d81860b6434e86fb0e0205740de8663061a15640558303033a1adc07d80ff0be223fc3f985a7088e0ad48ed423b839a071400481e701860b641868303123221d42ac823b047a226418f8913090622d4396866b0d3a248437d8801260908f60e6800910ea24640e281e70c2a030c16c8225044622d434e86fb0dd2451448983e106f223a211dc30d001224642ac81cd10ea07140a3861501860b640c98199028208f445a866b0d3a1bfc37d86e5065a241c11d8899046e09fc2ca844511a1125e347920c865b0c3418181d503a6168435b939d0bda0b5c44c423d90ea0adc11c889904770c7c30c8913028a209211cc1d50e8107360e28009061a079c05586150792030c16c830303aa07449a787d7039a246448388b50ab212140de866b0d3a46a438086fb0472067416086b70b2a0cb428487f8847307440ea934f0fae241c07c80fd05160abc3fc41cd84de030c16c830d0fae073448c88b5063e1864396869d2352244c4128921045f1c0423c814507c217c437c9194838b00240ea81d1052a071457f911b0ff20a8c45a41c5838a0a64151885e838b00240e282390cfa08bc44f42398fbe0a5c3ec422f852e218a0e2c875052e22d2005c5a70bc900260048295054a0a6c153822e80130c340f380ab028e1854061863503fe089411187a90ada002411d823d0cce0c342ac81d5038a07440e984ff09fa08e42db8f051b0a40bc79d8ed9009a002a004c30d0ab2030c16c87a5217e08ec004823d8172363a004c49d092e00240e785bf0172347a11dcced0ace33aa11cc23b009a08e211dc30d060607540e781c503a2074c7578eb71c5e3b8c1198c0b0a3a4ae436b86b90ade191a11cc1d5039e07140e985bf1c9a347c7568e3d001700b4039851d00164a6411c823b0d61002e3659063001608f425045bfa57200c435c86c10d76417434585058eb64a6413785048adb030c16c87a7116219a459386ff0ef215b446586a30866240a2b6c1d5039e07440e98f0519c240bc79d8ed91d4216fc264851d009a15b23d4c0c305b207540e884310f5222c43348b2728b21bfc4818779269e094c43947a98cce1ea444f844b0b6a07540e882b70fbe4d3c0dc935f11511ea633384310b6a030c16c81d503a206f434e94590dfe1a843bc85bf04a616543d482b7269e0a4c3f780f926011ea6157844b10c51bae07e92ac8d7f342c05c8c628c6b051c0f380c30446352405c8caa8b7b074c77741e783aa07440f386350f9e1afc3d9934f051a446c3e285950f5210dc15387eb0b791afe37587c70f9618d43e78667061a156406182d90536167435f87b501860b6430c872d0f6e1eac3e985f108f21072375c6350f9e079c0a381d503a20c7c3da87bb03ce18d43e7831f0f6a1efc21881d503a21ea437582a70f6616f414685950fd7030c17c87b704f21f4a3dfc14703aa07443df87a90dd60a9c3d9934f0f8a10dc7bf47bf828e07540e887bba2361ecc14d8741846e3c6a375c237028e07543d482991e3518d60f381cf03a218d43dd45bd8f56051c01280130f5203b406f8dda83cf1f2c06182d9052a1edc34e86ff0e021bf437287790d5a1db40f387cf0fae0ad43d987a90b7a1ed418f872d05e61f1c3e987ab03b305140ec45bd8f52051c0ea8025002608dc120c0f32635079e3db866b052a0c340a380c30dd60abc3d9859d0e821f4c17a87b5046e09040f381d5039e16f47269369192d1d06061863d0f6a0c7c17987c70d661eaa375c5b50f6e030c0ea81d10f520adc9a787c50b3610dc1718279102a1eaa255ce13207637ca1bcc3790785051e06181cf03a212ac37586230912176c0a344ab897612ac2c746158e82185445847418f7e1d0430a81bd11ea232c1ee88e5002600943f580f51042030c16c84bb09561cec3fa8509120610f4389891d0b222cf23f5c0c305b20704230848b0fea10f428489028f7f185442b47418f96185630a87eb0f7e1eec3a087d323ae1c4c8ea94970f5210c421e81b10f9e1edca4687c48e831d04a1787ce8e831edc3a087ab08c21ea497681bb055210e421e944b0f891d063db86630c16030c16c816122961d0437e831f0eda470c3e347eb87be230c40f88fb0cc6229406182d9037a2c9c37f87790e761fac411843108722fac47c4823904650bc47c4823855207540e8944b11e2094c9a7886a903f475c38991d5292e1fac218843d036223e4452948d11e11c8e91090790e45205617c87d2902710dc2cd82a72611141628291fd00d1204618f872d12292026267859080b7016c96f48058f86060a3fdc1bf220a06023fbc251208916ae0598028866b134402183b906ba0cd2213c427227a16ac12747f18cae19342f1450981c60a8c21a80fd26720c22283c04723e9124e28484930a0d1fb601792888ab713bc8f340ad8ab602b200ac01526951f8e00a8a968fbb00545ff47d1802a513a300c0150c011f3600a8bf482b300540ac47c3802a4642285c0150a151f0600a933c8b4700542d147b9802a45723d6c01528d91e8600a93f88cb7005432d479f802a464a2aec0150ab91e3e00a92e28f1300548b64571802a15c23c3c015219104fe00a813e831700540c54773802a42ea084c0150211))) (q (q (ReplayFast.packedGroup 6 0xe9c6a14815860a06ba408c04125e51b1627086c52531203e262803125f5202e25184af0b11201e28f80790796497c95142efa4ba0bba401c04f009a3b0a400cf551a760ecc7a347fd81fe26d23fcc78b051d1fd63c591588fe7011c5b247ef8f160a4a3f5d353134203944db47e989964fcc75647e7a8b6163a3d2c2d70c061e92303c6030c0e1f723efd41321111f6630182d68a63194429847d79e1a48e480947d38b4617823e7c38f1ae114c6298878a8f9b182498947cb8b4a07c23e3d45b234d1f161be83d68f7f4d9c84147bb80b60d5a3dbc01f01691ed6921824e8f671944165828e8e6339743988dd8804342ac01047b1881e3a9a3d5c40f08511ea62918603097916be8bf85af09791e9e4ae8927053a256a3d2c60709791e8e206840b1fc51e462ad83548f1716c42d684bc8c0318043a0c15908d514b6296865c8e63097c78c45cb8b96175432e472d8b9e177c32e46f396860a6c5bd46b1823a1ac2378cf571f8216e47db46efa0763ec42078de28ddb168c2f146eb825a04c40d746d789f21dca35ac5a90bc51ac608b8de28d5f480c8be82890a4212f2351c6510c92178a124c24909791a76a2d84bc8d1f39941e58e62862f130c18b467d809a13849364647819a00a2321c4d723bd18d631a892701ca248a31ac0e101c6250230dc61b1a3a130468d461b898a13246c6461992de262414f89748c2f0a7c0b8461584ca3a822f2cb91053a2d622dec023052213a428c42a18d060a844ff45b78992388a04ac037012916865b983df16f115be8be824e8adb14b41c545698c1e15022a1c51d0a8513fe300846a89fb055c0144087810e0e22272c1a322c513361838105035d12ee0e19054894302e465d410f8f9a043a24ec61722821e5a24dc47f0999074e01983a703a5114e00f80f2888f4bcc0bb81ae888b10b403690c08853387470884031bf1109e04281ae823f06dc151811e87df0ad409d4379835e1f0c97e436f8b4e110c2f4411b86de046c08e81191b31046e631811b18910dbe9fe8c6e86c750e42c4431f836e0b746119120861b06dc173945103d10b0e01b80351b31024e01783ab0172024a13ec49904f90a8615087e084ff05945db427b89ca1ad2139c5d70b1909b635d875b24cd090628784bc847b12bc2c7423b87664e3211cc0b9264508de0189278846324a414b892c845f0d8c17d41e7882e42a20e9c0b912d1042e0858a76839b01343f641c584460f0a0cdc1bb0dd5065670a8b8713e20a9c581414b87f215dc2fc862a828f0ccc198800d09460d520a0c0a50311042e9e28a5e81ff0fbc4d382df135101463c686f90f161ce41b74025854a14e42294021884e042c214401b8ab215a2004c0090f62002400d830d0156185406182d910b60be417a884d1006212c0de88570ab219ac88e83e10e021bec38188510daa15443a6822300420de442a40218bee009200dc0090f62006c0048615071a0c3405583c901860b6442b884d0ab2198c0de90d10e021bec38186f90daa434c3a6802105e6212c2f98025258a2152012c30d060607540e8848302961adc0ce81d30b2a03e414988488043182c06182fb10060ae418f86d32286215200dc00910a20f8442b400983ce006c0108821036a0734439823b038a00240a386150792030c16c81d511620c2437f87010dc21be401285bd0e82225418f872d121e24747229143011e1b4a012c82101860b640ea8025039e004c0ff82b50fea03b406f8c9325ae124c3b086c3257209b2010c1cd003621cc11d81c5028e030c0ea802500260bcc44a823704720ad412087f4803707340a380c303aa03fc00d866b0cc6217c45c823705f2202c11880e51b91006e07f80c3061a088c1128559047607340e281e7028e1854012801b0042004c028885f02820f843f44141846e0ae4061814105f219b40ca880b033206d445685f70335050611b82b901860bec45c85f30282066c0a583791159066e18680ab01860b6418182c30dda1bc437786f30dca1b5c3a681d30336190c13f41d384f61e420a0c1b908c21f7a028c0ff01860c3411182250ab208ec0e681c503ce02ac0a3861505b20c0c0de869d235242fc38086fb0dfa1ba43b6814103a608bc3d1887907c2219c1bc88710906052c0ce8051102d08be06180ff028e079c0e2823b044a0b6434e86fb0dd21bfc37082230c2a07540128013046e45141f0822f06f208e415a82410fe508be06182d9046e009400d8021002608e415a87e701c609a20e9c0c305b20be43368807228a066440e4141838a030c16c869d0df61ba438086ad03ce06f415c8225039a051c0b082fb0cda05040cc90d510e105060a180c305b208dc16185ed0c4d03fe0618225047607140f3814705b203fc17a87310cda21f434e8141112206662fe862682831c0435681b501860b6486a40ff861a156411d81cd038a079c05580c305b20c0c0ea81d3028222e443c889b037a19ac34e861910221c0437d882709060514400819d0d6e03ec07f85ed0ffa242c16b82b5088e437a0a0c23b018605043ff82fa828308ec0e681c503ce18541e481d503a60c7c30c822f047a050416b85ed0ca606644568145101506660cc8663061a156406182d9060612ec012869d0df61adc2d0827311fe0cb61fc849a84e7051440c861b101d08be06182d9061a217c43888070d3a) (ReplayFast.packedGroup 6 0xfa442990ff01a60a4c2ca85cf1f7a0e444fc45cf947622bc07f8123160d118e58d81ff03ee089410a8221044e15342a38463085219bc220881d0c55118e58d804b0186118c2ef85cf10c6194c32a87730bfa13e42148a4b8842232a231cb1b08c610a236bc62b0ca61b5a40ec5fd2905118e49080c3056e0c1c3c58293269e06840d5881d01ae118c38f47db85a21f6c1674a0f8b3e13147f34a0b93162f0c1ef8bb093ff262c1f08bc292fb25f41ef8b9293f7339c6c580b927264aa476549f99ce24e347ca491f9d4e247c73f49f585a20b3c324819f092125be05c8d0c92d3518c880494b958e3f9a192c3251295258e58e847f147d209e4138b7c90bf33746634325864a217c7ee495b9f6e10247ca45af837e248a215c1070856192c2d7414ba246052a4a1c45f0b06250a4a5d0291fc60ffc80f494385a20b3c2bf93348b5f194432b85ae924324842c14923831243cc8b8492188be1e0248fc4031d31247683287e09237099c6de8dff1c0e201c6db491987363a3a043c525010d205640a824e859b0224166820c8f131e24881491782e2274c1548b04922b39ac1328de492272a4455d82a7137523be477853e9223436466283b51871243e5b88ba5054a2c42470c04d09c22382486c0510f31242e0e194429213040402f49078f16453a482cb7112fe2e945cf8847162120b614f8aea8de71bcc4824427970e20b458140818102109a482c17115d20a7c5804903819a4b52480c5a7265908c611887a691ff35241d38f6688cb2bac57b8b211646119459448fd9a3e45946b248fb84ce375241dd1f3107627bc14c8b4291f30a0c82848f78a3a234a478c3b3198120f647893b3107a05c247ac94b27ce250a3e7c8990f9d20be4178c3491e34f4c5bd48efa1220c9a476c1ab103923ae04181ae91d3412c6a58f93076a3e3a473c033007e318a472cf6122ca3962471ce4f22ca3d1a470d0fb0a05237e93b935c91bb028404e87b891b701f405348d79a7e3dfa469c4c9214a077a467c8cf1931234605c8d48919f02e469d48cba8c60fca464cc9704ae31da10dc7d904360b4a463c20b0979231600683568a7b14f40ed424984923d6c7b248c39ebe4e3472b48c19e8e4e3472747fd898e074a07fc0ff0ffa27ec16e89ec917b283c45cc93107be282a279ce0509e522d602392f29147228c7bf48b1808e1e823ddc4eb0f75158632e92f10ac122b62b3849289e74cbc1a892e909e60a42455c19f22ed22a63c5828c914f00cc01e8c509013011c97b434b869613d22e3c5d10b8e1e1ca2d8808914b035416a48a3a8763a82450c7ab04a1227e12790ab26f922762ae83d2913322645be82ed14bd206e6de8e3d04be3b9a255d03b0956102c6f744aba076206c255489b9be238242018e128ddf1bbc7c64875a3ba21d244cc2e905ce29da3e6c7cd04222a3a44bd1e920462c7244acdb504be3ad2449cafd18563f841d68d5e91234ffc73f488f92ee0f7c5bf488d911a10cc21a89f8911b2e5c21c89f491170eb475248898cea44ca443cdbb1b62377c4038de0910b039407189ac87030e045818a4105d62ca2441c5671cf51f4e2a387d28a231b1c288438187022e241768a6087030b9c1c0488190a239b2298c6570a6120d61c6938c8f57034441a4659a0ce03ca327c6590c9e17a2214d1130f5610a243fc6711ee521f66eb8e5b04be3c5a43dc4c522f6076a43cc61f0b21205606a80d1102a093243ac9e905f50c769ef831c90e71644296d38728b514a6294852c90e315b4972946a90df21bc1f083db12c521be4b383dd1659121e91f848690db295460b486b85524dea295c3d507a6068c0d5852a863b037c18e4869860e16a4290486789464952376c66d0dd9218e336862a8fa715343e948618c1e05aca2345e18ca219242f0485f8806406242ec4c526451ec61758b5c8f471e8c8b287b11b551f4e33687d290b715741ec485788c60efa42ac78b0f71214e25990a690a32144133825b1b892146792825f1bcd09fe133827e908f10cc451405188e201423cac1a30f291f060dd8846824706cc09142538cd2094a285c50b0f810b2e2c082ca909b0024014484b806625a2424c153202d211e219944a824703f4091433d85c20cf23cfc1d50f3d210e6a083951ed50e3e1338dda84930e941c78f6e82af055c12447a39fba1e8c6fc483f908637342008f5c906f20fc41b48459b66097c759484387fe10346e84841851e4dcc08447f98ff20744145439187560e8c6a5434d87220d323d5c4050f563f5241fc3a307523d92236d10108d91ee69b987b8907b0a8c50346f38de60a5c9d8482d854a0a6c5a24817902e20b41d58d3c907747cc14b82a313c120e67aa83a51e8d0926061824905a920de7c083a51ec120d606a81ae90633d7c8568dd2905f326c1d98ca8905b205c7b0482b96222e945b48ba70c7a2d32124c20b04920b4a190c32115e520a61168b66904f0b745b74085810a0832412c59b21c11f3e51f8b0105d62c721a6c34d15e21f3a2d7c5af0cb91dfe0dd82e90efd1f4e2d187d30c3a1972165c2cb0499208ea2d919a9043194c316481f8cd20c2a300c4cd261a446a278d20309e114260238b6c88cf06ec284434d95e2357a1a5c34b069a18020acc15908cd20760d3808b0211206616a81570ade0b421c8c3ab07220e8c6ac48178746)) (q (ReplayFast.packedGroup 6 0x2c4c52d84a08d5f0d94100912509ee1abc25e83cd1626296c49148bb82e20f843e1488792260aa44db485d947a0aa44d147c396160aa44ec47ab8442052c156866f06c208040f78856855b0884156844b087a2724078814b042a089c284851121563db22bdc36524520802284c0f102e225e43638f6d1286296c5d88af8855b112c4e4814b087a15342a3866f0e220d6c1b0800d001e004410081f1274a480c278856f0bfa41141c483d317510a4e3d5824a845b3edc45d8ea0829700240698227044a052c0e0822d076e413c976814120b2061c0238b6d0f860d6c0fb805e845b052c112822701a635d40c4414b845a15440a582150442089411382930f9e25a47de8faf080a37aa149c0d3045a0edc0a582270a1108b60a581a5a29a034a0a5c21504420894113800901a6135414a81a5071a0edc2a8854906561cec07882ad06b6112421e867b0f1623b40fb8293124221744cb80f111ea08b448d857b02961b4c1ef83cb1362367a42ec0f102e21b1c40c8887168610145c7481982e203c442e8a0f08fe0bac9658e1c855b03c4244848b0c92067c16a8321132a37aa0d2c215044a089c06984d5052a20641ad8361089210f433d844b163607dc0d2845727ba0f4c5d482ad0702265e4ca8886834b00242a3866f0f1606924cac4a10c6925e60b886c7141e2e4c0478cf707c226c2156c997132a0ab49b183dd14390ab6156897913392ea60b8886f17272ea4590499da7be4d7a40cd4690e26214c06984d50aa64f7422b8215044208945c9867110d2267440c824d226a14445ac4b9381a61c4c10a8221044a0adc0fb886389aa154c42991350e22218c0088b9311570944455848a9727144483b8b9306423eda5d8c3e1175327443e08b02971f32c405c8d4c87ab0f4c1ea864d22b522e645c83e107ba2f9a5a1cd51017232d2543c3e107ba2f9c54382eb171d22e65e983df178d223e4478b84855b0ab449c431b863622e2536ce99080236aa40cc523060a41dc40c8307050a1482250c4a11aad157e1eb83d50abe0d5a4cec44916860f5a4ccc94514e60f7c5364997932e0f841ee8be4932f26741ed8996932b26541f083dd17b126564cc83db13292e5e2008fae96b321bc5ac4af995f24b245834a0f948a268c3e08a3c89ff127c0aa84fe8b3f283c2cf8e7e9727217c0b84b7f860a092a3e2c02901621f125b9cdf504be3cba576c1a3092116762ce8aec96df0f341df4b3d967a06225b3cbf307be2fa2295d23d0a552d7e30e862123c92426484802888df11bc5358473174111be237847d14e11ede3bd92f30f6e03d25aec44b06cd2d6658f8b2507be25825a7c7cf112e2d360e091749247248c7ca40858382061c87980849687068ca0f494ba78e252c7ca4b3d81e6032c0c34b3b806600f46244b2f813a02840144a3b8c422896296858e94372bd458082dd147d13fe880849f095e13fa4f6c1330e5d27ae1908943085122be92587ef056d06060d481a30301209e50d893d07be28923d8c45301e6042406682928217042c41387b105720b94085482996f22f0c1758a728293052473f45ab93d60b6c17489ec86430c8451d88af10510c864578321147502c605885aa85c32c0c53082e116bd295e16d8a569627091473a4a9796e20b9c53546ef89561bba069c0d3152e2bf62ed8bea952f034c2c680d30c422a5c2444af182ca369a54bc0d3152e1632563cd5f19f210146ad4a9781a6134c8d7862103ee2a5ca478746952f07dc06986210a8e134c8d7822501860a060c5848f050219ea547d45d19e51d1e3a382b6950313c43f14a698f9e27e24fdca75086629ba4b4c9431242225c2888d5723fe32ea4adc6d714b9252e9cf83ff0736401a491ccdf1aad24664ff8ba68f471e8c58c4863a69e2484841485d961e2ce43e089dc8d8f249c4ae87c112c9114e00784528af7341c05c8c60829731ac05c8d128293246468f40d3844a034c0ff8215064a0dfc4a181490bc2218c1b588968293089c11281f70af6034c19282151242052c0c482b7037e061c0aa849f09ea05242308852829741649a782930c96052a2bdc85d01a60854112832506fe250c52d8225042a0c94490837f04421f3c2a8857b0d8e1e8e4af83e1162115ee078812f091903fe0788325279a250c49086c7147603fc47a857b0f4603840478cfc90bf10cc21c89d490bb034c231c1ff06d50dfe4ad8fbc81a707fc0fb8221044a089c069846306fe177c8a4437f831204cc8278161056e114418381c123424d3c8338583124603cc015916b06fd118e112822701a607fc0fb82210892118a42bc0c30a9a1dcc31546d7a27e164c2e7c58123790696061854d0dad052e0c480c3019e052c24f910102aa12bc25388530afe061c27f9155034a42e44b44463831204cc827905902c20adc183843d0382468406b906701e600ac8b5848f0c960a4c491837f90a60e3448f8a0f03b64e34360870d13f6359442f894b01722172069cb1b08c6034c224821504420894214892106fe14444b1457b947622bc23f8b0e81a7118c58d82150442089421489210a22034c225896306ff1f3c7de40d3844a085458d84291242118c1108227009607dc14a82b7269e0dfc1f983f50af6034c149437f844a085421489211286030c11082270b9e153c2a488570f160dfc32ac1090525173e9a785110852) (ReplayFast.packedGroup 6 0x128c11e469797be3f9c2608fe88c9f185c6324647a79e297a30bcc7704b6325a301d0f900d5179614b82a516b5174e585857b8c2e2bba2b9c8511c9222022b8c5711ac236341d78d868ae315c47f283b1206115c61da83b31fbd15be25784a70a32213a2a7c3a104011526755852d898a130475644ff9d4a386c12f8f3c89fb06ac06d80b087330ebc1cc8e02804344f401042bd83ee0af21c8cb7f0add0d1e0bc80ec85af05c45268a45148e19842cd890c855b4b3c4d4428193ca27ca0f6c4051eb900561128014835b192407a80cb05ad056e310861d0a8e134c3fa89070af22a020a5c44f0b1902ee0de869901750526167815b09f9050642e8170827f03a40c340b38ce211242f4408b8166379a00ac015011604f62a8814b15fa1632059cd9b1b76314c67b84c51425022e00a814b10da188424480150296176c069924d09aa46bc310854703ee00241404015827e04f419583b70a92154400a8221044e0854059858d0e76022a059c4d50012145c05985a3251615e414580fe827b00540a081490279050600a80090a2e193ca0380b30fa621b209fc141027e06b42a8858c835b050409f80150293493431084888283145c00a836a827f088400a80b328d2022a059c5170bcd00560048141002a08841b082012406134c1138215016615442a3861d0c421c440c584f1001a12f49cd857927020a3a059d20309a6163452a886d2516115c2e9832b0af2191429680b3055a4e9200ac0090282005427f84d30442089c10a858d0b1e15442a385730af2438c09f828d089603c44e48817035a052452c8a6114a61f9452041ad91ca3d4447d8e58827f134c2c785790ae6163431081f9240619141b2857b14760f34284804b055900562698221044e145c22185d3002a08041b2857b03da06b41a38869072204fc5b7945a8a1303c43bd9159274913fe0a0822720b2002400a84f5a2d6163200ac2210a2e110c2e985c904020d942bd81ed068e0a3c434813f0af20052255ce59271a3d820a0c4490281127e1308f6685df0d6c177437986f2179210dc603043511b621884aa86930aa43e040b381660d22166c52f059911963388900888f0754323442d8082111a1fdc0c30fa105062258221011503fe100922906d1022e09e80ff076e0cac1dd84d5028200242a88549042a052c97680f1071e05c4244848b0c9619240cf81a103460b5404583210de20d740fc842d10aa27243d540ff828204f42a88227042a4bb407f43bf89fe129c880438f82ae4a94822437d82ae164c822437985522d1a156c78b051505260a4816b02d233d2123c24f114a09320a4cdcb1ea2059c69d4141827a05241db832b06b60eec2a880090442052c901843d07aa05048db80f1003203240e0904f06f105060a0815702e2091c40c88cf0d8d091e0b8922d0f860f7c48b41498442089c0a480d3027a0e3421e80f12342127c123837d055a23921bed22d11fa02e463b9165198d091e12383599f060ab68268f66848f0ab44fc4149848e034c09e8551071a0854113822102ae0d644e488e3031205221acc0d303f20854004854f0a921e2c1ac828c848f0884069843d048e04f21acc9210851091e113854f0a9200242bd8365060e14243c5810d06b20054123837d077d0c1e051804a851723b414740d5849e093406a90f4810f021c4758c1483db07e499b414f80721a5c9c9413d8296088409e814f044e41648944187a40615c20a7c22708da0e3c0a783fb10a604f48d087a9030e35d422984f5182a235c69f8bed087a11920c3c3fb10a6053c3d49171044e04f42368171071e422418391a1038200248279059030e419c1458151010e07b4014804717da2e4a3d4c227235604f232dce5f271a3d9a1c7c46d071d149e443817088db04f41fd8853029e41148b88153044e07040c3414f827a089c0c0815707f6214c0e08637221e053c60a83f9071e3db426a93dd07ae2d621c7c171245a1f0c1f0819482af0e3c0ab8e7104c636aa1c7cf57071e397a1fdd16b02790e463c584bd0aba143c0f7834709f10ab6130891e845307e41b542198f520b520abc26504c237aa0a4c32112863db209ec221029204f4078814b055a214c0048215044e055c26a835b08ae22741148f5711ea2a1c1c0415782ae23fc0ab80f1245a22ec4f583911229055e1c089f882930884156814904320854429836b09aa154c3888011115505261568515242e055c0a5813d044e07e4077852710c6052449189f882af04f415689c902ae052c429886704021ed410c4229832a48b445d86af25d6098c132896e82af052c42988670a2a03bc291852702ae41dc1908f5682af093c0ab824c8433052c822821502e227d410c414991ea0e045f688bb04c2052210cc3210de104f62fa844b03860ab44298009029604ec85e879523ee04f486f9067049e41a432482d306420fec0f182290432078490b865a87f71e548fb813b20ce214c12790df027a002482281710de2145407792170a4e11b41fd82270cb6011c4a589f8855b0ab438947ab90be283c6a08f4f02ca374a357ce07072a340a284c50f03de0802156c44b01e2052c10a82210f560ab4284851112423db2284c2ad0f56089c10a844b029610f428442ad8f56112c078814b00120ab421e866f032a48b445d8221044e08542a6854707c21444357850f097a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27ac7118a59052a13543578e070a4a115c11286ed02ae05c42dc8e1725721aec3ad86c10d161ae433a84c5005a02e41a1860d1bfe044c1ad883c8d5f38845408dab25721b0434a852d1a060db43574a8193d60884711407580ea00b405c827d261529665208dda94af49a487c922493d738842968d0313d636ac523d2b914771aec3ad89f293d738842968d031482083c6de89eb1bfe4abc2b38a3a93d7013c47f452d8a5a27ac7104a4183f607dc48d8daa9477385c7108ddb0276179c2dc811d144514b6021852d2422388c109821f1b7a36ac28e8865071a0cca296ce21147637fc1ad8e17044e087c6d5852d2572246c35d875b28e607dc6ed4a3b9c4209b410f8daa90974be4003884a943b461484b4a1b942a36aa507c04f006222ec0ed87570d5209b40dc86b90cce4634a4249f5a71a36aa357c08d1c0e1abc04a80b918b927ce2628567075a41c45a949eb8ace423c711491b9b6e01344f5891b1a0527ae6db84e113d6388c95b908c93d736dc4f5908f1bf127ae9c689011a060e941138e2293cb095c36849b78352414c2af499d96220a8c4fe467780e619da384c1a90346060a1a0c13301e245ac943427da0f219d402783cb04fa0d02282c7070e1e1c2482e868d0a09197632586510cae19724add05b25311e8658782f9147908260f78906830b134c5af4139837e08240c282b5027206fc00482f328ee443c050810084130ad41044305974e2dc41748b10841308240c2905705e6256a104c1bf030a03ac10482b380121e820c2c009030a03a40a983050dd603ac05881bf05e643cc0c382b3136e267432993870b260b4a4dbc64904260b524cec2f30722084c52e418582a606fc1798184868f032c1a349978ace346a4cac25b22c9263601b924092f3147484f909692d3159c72d494b806e121a48bc15702e1120e7188e5d24ca394a17fc2ff09051f263258285072117de06980152299120e2fb84830f910b86170891714b20b6c520491785ba0b9c57b407781fa06cc239807701c2447a3eec7dd0d45236e098812d11b523ee26b92b08cf319041d045558aaa045c33c471d899e496233cc67900d516fe27084c5009a16fa368c8fb1c9a1b4475b871d1e86325c02689171a72246e05c9368922f23ec726871d1e861b4475b84e1192e089c95c8f450d761d6c8464915844a411238ec71d122a3cd2480c3a701724c3a38ec6d11d6e325c02688fb1c9a00c438e89011e62134448b80670d0a17ac33a86bb25463ce4a3e90391e8a506c69c49178e3a240479883371e76134464b88fb1c9a00c43688eb7017234e40ff8f1b244a1a1433a92a320723ce2480c8fb1202393248ac8fb1c9a2454798890192024e3248ac71d09a20d7460c490187463cfa38ec8fb1c9a372401d86d11d6e07fc78d8c97022e0994a0682368da3325c38e81f70da23c6a38ec71d03f23d0c69c82270ace3d1238ec71d03f23d0c47d8e4d03ee3c6c64b92b90d821aec386875b120234e42498223208a1f0a136c4c504da4ae2489c2b923e11e26262804f11751c7608981f91e86074447d8e4d03ee3c6c64b803125721b04345924f1e6a01749148641074204148ac80150ca21b4469c822304263ca438e82d1064202743c446d1817223ec72681f91e864ae4360870d0d164cc479a86d11e760474035490183f23d0c47d8e4d098a51cc79d86d124ce3cd2368c8fb1c9a07e47a184c50c820e841ad86d080cb1b9c03248ff8172433447ec6e728e123ee0fe8f43192e08847a2821f1a7207cc75b8869805a130405c886891db131c1d288ee8da34e4c79842e5877241fa04cc0730da21a4c3b3920901320b9454548eb8982140c8b4909691cb1e049a7465d8cba12c48cf818a918b51bc94d45278a4e244c15282a31389221e00a87428f3707f411547978bca2c923aac517233d1d0e2a8914c8e3b192c3aa469d814a0284388453d899214f22d0c3310666128c4624485847a136434e44598c5e18b411e84d90ee50e664b0898d1262119c4bb4397872e0e646f9839d1bd90b06a1382b6833b176c8d7414d910e32fa093ce5f0b723aaa062c8e50e3901de0a2879a80c716844ba40618552199c2cd84370ab202ac0dc830301fa12149f491a90dfe1c0437d86a10e72067435b8127239201dc22c80c505820184031814c8e6f10d46e9471d887a0d1438e8aed07b1065e2cd85f107d6472439b87390e861d440cb879691cb0d143268657087a4ca22b0c5290ac1081e28e8206873735247b3839b1ee10ebe1d78d7e91c70a741518aea86c7133c1b148218c9a208246bd3ab14490ebe1d793551fb522c609d81c311610ebe1d883af1b0522ee018923091572e8c4bf83df1739229653b847514d513f60d484fc910f2f5c6b244818762364223ac48108ea29c23dac4a3094e1ed2440cc730232369a277c4ef27f521b625990b090d3159c33e4677862a013c33b486398660eb464a47e58bae1f9240cc8191d41217e9c68cc6907f20fc5d5485d9d3a159c74f48558bfe19bc314484f8bce50742c84819a81639fa2adc55b06ad1fa650d86478c8e0b9c52b47e5a4fa466a34dc35306a2003434d47d3952e2c423e8cbe1074a1f067a28ead04be388a3d5c7e9218d1ea61b093568053074402e80288f17135c60c421981860862056c47301591b1e7b084a91ba91a6615c91c6847b) (ReplayFast.packedGroup 6 0x480c0d7487386d24ac2432cf471e9e0ffc7a64861809e007242cc25704ca371242bc2651be92156078863513062514705898481ab035473a4823801e41ca406c1a3246919669019247016a19623f3c2a927951f4e0da81b712ed1d7e4e8829713c51c6e4718c108e23058407886730deb1634038467382c2038444289d0892f19cc24b42438022090c42046b1a40621ca0e8c4d303a215e47eb84bd0c3a18842784683857243b2340c60b122516be5138a908a77103403842d5a406192c328865705aa240a1bbc26700761bd219ac25b2135019e82f85af0e5d01261bb8de703f20ddc6f387b11bba14ec0338de90092366c2648db118a600c40268681066a377c1098dbb0a3a076c3ab807580ea1ae4432867507ba44ca340cdb106ee379c3d88ddd18a601340248d9b0062019c6f484c91bc21a041ae8ddf25461c6c341868d0d8601a43f381de8d030ddc6f387b11bba4d5c29dccf718a601246cd80671bd2506c360869500ce37a40248d9b2146001c2648a0286ef01246cd8c53257201240338de918a6366c5238cf70ace13243d88ddd0d761d6c93792a11bbe36c4406835b11f601c2024c7b11bba136c02487110d02019c6f487b11bba314c3e9837706b6377c027926f0eb21d7c33a868b24a637841dc837319ed0dde0338de90ace1ec46ee81fb1b96314c260838d1bc61ac4a3987590ebe1d7483c868b0ece01ac05c8cf703e60ee46d88de11bca295c28d80030a7611c41bb47d38f6228546ee47b198a600cc0338de9219e1f4c6cd81fd1bce07cc6d892570f6120366f180671bd207dc6e5856728e51ff690188228fcf07fc0fc8dcb101a36c23e9c0671bd2131c94686c10e1a1c1403383a51bd11ec60fd8dca8d0307f46f3408ba3f6493c21b90ca80cf019c6f382211b36314c95c86c10e1a085411380150f621354340808a8f6333dc3d88ddc80cf019c1138cf680cf019c6ee83a703fa1f4a033c0151bca314c0fc8db1009a07f49088cf71b3600c405c83ab00ce1a24349898d042a36ea3f0c74308ad1f4e9c68d9a84ab098412a82631b2d1f2e4ee82eb13451f2617a8854824f049c750478389c2256a1bcc78325a50a061bc828114310f4e02688fe855b0f4c9ef82ac8f63130c9c947978842496a396c7ab06c215221e8c3d1078505ae3968de91a0205ac70d47358ece1d6c39a472d8e5a05a40b28d888e5b35540b38fba83eb07d4a07840520310aee15d854284f70c5413d42338ab208ca391c2b105961cb2376d1112581148625e87730a4218b2367c0730ff91abe1d686198752361a041c08301620e1a1f6c3930c31041e083807d07d918661d4900a8bd718dc8ce45dd97f2029a216d2030859051e1ad81468b9b0ed443045c78cde06620cdc551033516f632b87c88b734af4457431d85da0c722dbc4cf0b8d0a2e9b9828a8b471b3c3d84565898e23ba2b0c4d70fcd15369fb8ce08a8f215c317446d88da226a292c91d226514661f083dd17591176685938d1a79064622e8191239113ce279913c89cf19c42f4887f0f9513360238b4a8483145412044258cce198c5e243d3836606d40db892c85df362c03884051af906967538dab080a3a6200dc1bd0035066e00a81a505de45ac5358b71174619ac45f854d0a8e10942d1866d284627f41e985e908ca2c442188b9f01be066a212c227044a25fc2129319119d1096a119107088224121e9c2ef16e245ac53581b709f62e8c299801b157d0bbe8b587d2859b159c43242a18f2e2e12138c649045d07d6a07902880e331740fa8e2104e2385c5208ddb0bce04ec2dc811d140e09c4038836a83eb07d471180711bf20e94150427183ea388c0388df9074a09c471082a183fa27d2138c1f51c4601c46fc83a518ba10c415082c704e236aa163c04d0066131c97a84e10e0e4dd497c801d10b241742b281b927de4a62150c071271a37e20fac22103e909c60f98db683eb36ac0388df9044e4e341d38d0280e318642928c5d00e20d746ff804f06c2385c6ed811d059a36ac0fa85b7117507d60fa82271a0507d6292807106ba37fc6ed83611c2e31741668dab00624d1c2f586bb009e02e4a0d8e23044a055c9df40758062076c95486b907be2222038ca151b56149462e80711c2e01d42db86191bb604740fc92b51b6d01d60388beb0dd901c629281fd18ba1abc03883b91a0602e470e83b7071a36ac2db82c7264636f40b582111bd501c629284d1054217742e680751bfe0bbc1e484eb084a18646ed84cd18ba381c0fa85bd04e2340c01680b9059a01c411281570f4d0b360fe852484e34d5c29241f583f2149203ac6191bb61abc1c6852518ba134402781f51c0e01d49588d0283eb149462e86af0772340c05c83b71c46013c600947111fe1a142f58dbd0cea417435d941b1b5609c40fa8db684e344cc3f083c904e21b441668560854318646ed84cd0d5e149462e84d10a32139c27584ed1bfe36dc02786ed1c460a841dc8d03017251c42f586bb2836286a150cdff1c0e0f4c95183cb0e360a845d746ed8a4a3174268851909d637fc02786af071a48441db8d0300ea381a30cc1ff0a49133629281ff0a4a31746ed84e5220a4bdc0218d030172070ca1184cd0c311abe90c852480e301c4711439d88aa0e74391452d976a2e7c29c8bb88a4b31747108a811b56246c0e8852d1a06)) (q (ReplayFast.packedGroup 6 0x36849c68ac701723304a488cbc88df0b64312822303aa0bd4126821d112612dc8b584f9290e11bc4ce8b7088df11bc25544f9889210f41cc8195013a02e422e44b78c46523a217c2f5241d093684981d5844615e40ea84d705ea094412694870022007c2c79061085e0f0a24bc9b313520a944d144618a2e466a217c6230c3e51ac3d68870885b15e40ea913725ca135c2ae4419a0c2004492d4197801e4b6a0aec15d032d0fce0ae9146877f05743a8439782ba19fa1c5c15d0d4d0e260ae875286fb057435b43538c46187c5d9409b81360e5c1338f8a86a3111c420434d809a138428240b1878202c217fc12b025e10b217bc89714ba1f3a124c167092d06161ad9172814f029c312818501861e3a053c4b710ce029a0c2c1850c3a2222053c78f099e1a7c05384bc82731dec02b924680cf471c2bc905f00ce1cbc17b81390b19060e0aa81c10305086e133922e814f148c444407d814e04ac097807c82a3236c2ee41478e320772077c6750eb2432a005c43f0ce2002a074c039098e4a5a073c015041608aa069d1bf114102f668583ad1cb9027664d938d18c5020e0248b971f6d016e91b83f280af0e2c226844b08821184482805b0716112c226805708c245ac5ca80ef24320d8c612405b80ae020c0df80e9034e50fa02bc08300ae18dc111935a80af015c041838b08961104226916b08c206fc0b080090226016c069809d07ee035c1fa83f3287a06a40d580bd003e12cc2538697071220343f781470446087c10d851100e220ac073809a828f0e2c22081bf08c2112c02b916b089a020c02d814701a7020c0698225044e1fea04ec09d071645ac080c44d0b1902760a88113037e11848b5838b089a1104225808300ae016c00486970492028404e81012802224495a92351da9092610f8151837e11848b5838b089a1104225808300ae016c0a3c58d184a241202dcb8d22ce0ccc198806f229a409c0078011094a0e241fa805b0a5a51dc0a38ba3174e2e845d28b69084a158c23882fe828f0eb41c98d6e80b735ec8108cdb200a3fcc05c83cb0331015e1c5844b088211840df8057028e52041998331035205440aa800d094a0e242af405781060e2c220844d22d606fc02b818326b606a406b858d0851015e1c581bf091e19342208083089a45ac230824900b6015c0aa80d7069a0f5c829924b08510d361c5824900ae11040df805b02aa035c2258083089a45ac1a8880b085109261c5844b088211841a98357095a26dc074c1bf0832020e1c5808302aa05dc230844b285604b4220844d037e092448240b1873e2412041c1bf0716110422580830012118407480eb0dd60efc226942b026604b42478b950c9211a448280b10493224c043834c8163087c09f820081070024230838b088203a407586eb016245ac226858d089650ac09981bf01060924247864b120a0d340bf821f027e23741be886e849311841c580e901d61bac0048083094e11841c5844b285604cc220844d22d606fc24785530c9624141cf8249027e237437943bfa2020efc2598082871706fc24542ef88f64f0a0e2c87306cd066694d804f256502b6389866f033202b435187e4815b066405680090cde0714a4b85852562285436e800f00220bbc232925b0e2619742178529091e067c0d180f707161eb442d84b125a20802217c55107850bbe0cc81c50bb61c4a15ed18709f214820e2c199015a17142a880090cde1224a47848f0cba06842c78645038a23ec8b98451078600342178c0725c107162a881990cde02b4244858f0c8a208424781a1033e523c8b585c501ee0ab48e780090c1610f410e858f0af219741c681c5057a0ada0e2c2d90b1e15e4218828f139207140b8859d25221e845798b0725961dbc58441c58b1e15e432280f10e6221f42b385410ed21cac1f183c911ad06663378199091210f40e2881d0aa2189a0e2d16b23ae1544a1681c5079e0bba0ccc0ad0dba0044958916b23ae19bc177855103324b0c47742ef81e20bbc06d80b90c6a01c2351c36109110d5672f834f80e2097c368432f8992397a06dd0d700e102b64c6854b0cde135c31385ff0c5e4b0c888819909b60cbc19484d1094e12fc251800922d60e341118489291e123c1e1819f0342068c056834f06aa036c1e48781204e069417781db0d821aec395875b07ca02e486b8ceb13e6316a1a7c45105621a8a056c4310012093406d88cb015a324c17780b910a9036e1aa83d912360d3c06d87c486ab15b400b801f06aa23bc21740ad962a28fc58b8af5015a2ba24f1d2d719261aa496c41f583ea01c24c6d16b23ae03c24c2c94714f20f7c53e495b9a362bc47364107a406041a391d2030e45148690185208cbb480c32e4185a406061246dd20311b502069018080890b480c242455ba406156a46bd20311ad24769018a24916b480c45a4811a4062042149d2030525021e90180869237480c525442ba40610aa3dbd2030f6d240e90189029197480c4654561a40615822dbd2030b6d228690188a08f77480c3dd4529a40614a23e3d2030f8d1bae90186ea8f23480c3c845cba406172a489d2032085016e901805a8963480c25848efa4064afa06bd20301ad238e90192d480fb480c03e48cfa406519245fd20325e522be901906c9137480c8dc4787a4061e1a444d203210122169019066835f) (ReplayFast.packedGroup 6 0x328a04ac0a724fa16144294075812a074c7bd807526ae025416b82271ef90b5e7af81d31ef607f41d288c280eb074c7bd81fd05ae01d41728f5e80eb0b5c7be809504263bb428e81d31ef607f472b84c900620d740fc8f691da2076c3ab80751d750b969bc88c285af089c04ac2e5002a0b940e98f7b05ae395c6a081f91d76025448087e11ebd0b9616b8e571a82107c7be40959a820b5c72b80b9009a3dac42188fd01290b5e0e981fd1ef5074e0e98f7d0ace0b5c1728d41017212a2172c21f05af074c7be84fb05ca0dac8458e57148e4ae46a086bd0ece48ec16b42e583a63df484583e31cae00c452392b91a821b0435e870d0ece433c91d8f5f05ca3daa1f1c1d307c60e345c688b689533de42e6909487c70f8c50a8f5e87c7074c7be84c100664bd4385821f041e08746a08eed01323d3a0e9d0a1002a422c05c8221042a089472b8eed1e9e13149f681d300e609fc1c688308727165c2f7866106fa18c216bd0391ed507b636384a903d90b561ac89e5123d05fe01f8b3a807b00f401d930282ef03c40244159819a46da0a8cb0b13b20d2459a402f8086418419c802e827f092c2e7824e805f05648b3804302c6484c25290b102a200bc0bd817f04260b5c09f904500f6411409983d50cb104fe0bf81770dae27b439782d5027e453a16bc43d089611241ea8171063621bc447814786922c82017c1512426129c8b382230bd6058c90a908f242612fc0ac84a5044601c486b802f028d05460a8822305ad0546021815085af423c317815907c6484c25290b1097e459c90a81630862069406d80310a3610f4225844900e215fc1c9903508fe0b5a2bfca4d01c2277228dc07104ce15fc7e143e3a426129c93f4147a1620e4c80a8ead1f8633b481b900104ce051c92943938afe0f8c1f683930ace3a3c7f8826d19a90f8e1f190131d563ffc13383cb03be1ae483c82130fad0f8e2b383e30b1e146c747826d1fe1146e28d83cb1d0e099c469458f99aa0f2c66643e38ace0f8c39287270cea1d942c7929b247633522c7d23b1fe115fe7d48fc11f3e32ec1c983cb0ace157e394925288ef0e2c3a54159808605640a88159226a129c8b38477087a440223bd0dd13d1056611180c322ce010c23b855f244e49dc0ac87410afe10f487f455f844618da23bc2230c6e0f3a23ac475114a11e423b8ba688eb2e8423a8bbe8707099c038416386b645342af8163070640941ad806e8abf0d6c21085a08a5b00ec133907c8a3f0724586416386b62e341c1916706620ccc037921b094600341ab84210a3e34540b18e948a3f147c2968c3d0aa728eca0d452d948e35f228fcd79083e336218dc8bd0636285c1ee89388a0b2a1484b44cba4be4a6a22bc51f1b9a132c268845719ea37543d492b11ba6145c3898071243a0ff46e844cb88ae33d428f8dcd211e3764282851f1b9a14b426b84cb1b32375c6ec856708ae33d46288213044600c46dc815711ed14b622b8cf50a3e3734909851f1b9a375c22b8cf5077214b2265c55f08af314422b8dd90996107c6cc44cb8996154a22bc51f1b9a132c6eb80b903fa366400a81f90e8636bc22b804d1b9e51c41ca86e70129132e26583ab1ba9132e2c78d99098a132c6ec8a13042a36e22c7c4cb04423762265c0b9005a159c52384c11b3219f4265451f8a3e37646288215044e08846dc8cf503a6366228fc3230a660e9428f8dd703fa4e346cc455f843e33d2265c1f31b5d074e03984cb03a5154e0fe8dd68a3f376428f8dcd074a159c0f98daf114e4dd228fcdcd074a366496e870f0d86147a296cdd9071a373c1e1852d0eca1d6c6ec8c510ace130410992a11b7236bc16681f31b3114b62b384c1213114a63108bb28413002425184ad0411148e05c89908a3f36649468dcc8a0b0ea46ea44f9a4a60f2c3ea8714859b147c1c982cc81df03bc4a444b7807200cc01f8c30885f10bc0688caa885f318c9758c48885b10b421789aa89570d7c38e441f8172132494e87570d82001c837436f81fa4d020d9c1b3054e4d12154ca6106de12dc4d684ab14f629ac2fa8a53086612ac53d82a906de19a425b89ad128e06f418886ff0ef229ac22587390b36170c20f84fb253d12de1b784ab069229ea154ca6106de0aa44d684b714d512ae2558a6a8973181c87544ab818a26121b7ca7f284626b453e836f0562294c07d894714d612e421a8a7b018a12aa25cc29514c2508c4d684b9004d0dbe53f8a6b0a2e1124a1189ad14c219c41b7887f14f6294c14e89ad01e212e439b44b7853e17d452944ab87be29e2237c3f7265e42aa217c0e101ca273a216c0e101c628fa1e6c01504550bfe0688ea680f701ec17f845280fb010403e88de850b00c49fa424d8142012a0ead48f08a1037e202807081a3099403840b1808203340c392a48047037c1738048802f18940ea8579049a005c230836a802f093400b8587085e15e42d482f504a20344158802303f2213a00bc42f235e1364267801706a60a241428200802f18940ea8223002e15e498683f701ee0bd4128801f085a02c200bc5b306a6093489e90830f0215e406c83f922760f3430f86230f22005c9d186250b1e135c849424d885e11bc15782f50c4a09340ea8223043a1e048e384b7112612ac4bf44b7843a18940ea82f50446224c1268781238e0b6421e83990957))) (q (q (ReplayFast.packedGroup 6 0x19f4a118471036e4eb44fd82eb0506173c4c1428385061e720dbc1b7128a297c53a8a6f23da28fa0dbc1b70f3a195c3a58b7b13121c0c33282eb164d19f6220912d0c96457a32bc7cf116506de5ba81b705d6170a31bc057063518c626986b08c4f417c02b872e8c4b12cc122820c874f0e9c911428192e24c5c1ef828089bf138426f8ed28c431324a044619935e298c5448349150513a6274869e8c0f18646c640f5819a46dc02b80f48bdf179c0b845e389c223aa2efc02f06c90efe3bc83be8b4724442f142df96c60b7a0bdd2ed02f601042ef8057056e015c247864b03ee168a2efc5df02f6123a2f2c64b091d15362a68cc68bc731044788ce48bbb3e4476085bf1959039e073829085bf2c2c16f8afa8bb3437c46745d3874a4dd21b7cebf06de32aa2d6ceb91ea632644348f5486df3e244348f8685db32647a58ee91ea613e47a441f5864a1fcc0fa41d985da076213dc43506dd07260e4827a895713ac2554285807e0a12121c01f048516860dd87e684130abc1044459839625e20e7c1cf08b1142632b8508863b058418e415d88e20572242c1cf0909130e26190868af727947b34077886a01da2a3c03311d905260618148893b010446d435580e21b4412c8354881b103470c8df508063832206cfd1081e406a1fdc9691cb90f366a489e51a3d0e4670785671c190afe8a582eb232e0afa199c2350f990a6e14d82a8831b0f9c0c6849c86370a84a1789fc854327c45088931063627f40628a0d108e274214dc0f10bb90a0e992914a8417046422b42038406112410585e7226204ec8ec887f0552125433984568417145c101c203087e0ccc0088331094e43fc90c8c2d0ce2178c2d487f1171a50ac0b185b5034a0e444f18b108407486461685e6833b135c0ce415b80ea103422b40eb84ca09843d840138ffe004a06ad31510d627641528a22802703ac009804700820f1c00a883c80270a54265815b03f2004c075922d1392065499783e1262a21ac4ec8a23108e287a009c01302b607e414a80f101aa453c073d11b0b5a45c206ac4cb2366035407382030535039e07382a5052e0f845ab40d5a36605c42e980d501cf0f8421340d5853e0f84575401382b607e42658295008e010406a822504220bd42c680f101ce1bcc009820b08de112c192420b852a082c3ec401382b6132c06a8041008e089410882f501e2039c37985150a1e0a5400985930f4a082e0d3912881cf16342fa8c25121d03560ad84cb052a011c02081e101ce03c410580d5042a23a206ac22b079a0a84433927d04120352105c0e702b607e42658295008207840098283229e082432586510cae16b43fe83fb0542082c12087ce854308ac1e6869e850746cc14183e105372d24585829b17310a0e1f082038bca15ea073c15b03f2132c14a804103c2004c15480f105061f4c48783cd01ce14541018907084e0a848d9866b21a61b5437d830f05ce20b40b8415b899617640ad85ef02b6132c0ca428395a22ac41528a9482b717642d0810501d6181c14a81e1040207bc2658047008200442fa81c302b618842c6821510a60a0c22f86270b1a1f3c4914283852a0c843fb8a3f0c4a257a0adc04700820784009866f02b608ac1028283073d056e0ad85468c4f021c141822a8b43132c02081e10c0e03c48d0883d0b42011c020883d002a0e7a312c08f1aad181e11285d90996011c02088930c0d18862c6804700823092303c1950bdf17d448745d9852a078410092290996011c4e48b5d0de5132e26585018ce211342f7408584220212265d1d9096f508c078449598221c6c3af443b93660a8c5334417a41a1a0454543b78c8a4a2a1a2c6710d690cfe21f87be835710fc8ec406d8ca21ecc481828e80574e843db400396122c3c9778a3c8003409c01585b5096e181c3c59061071a00040168037000631bc0368345231e06aa036c001006e00b42da90270c0e12dc3c5802b20c20e340018c6f00da06ae63683fd18e1000e01b802d096e0f2419b835b18e631a426f906b0e2a19d43908759000651f463a84c10a01000e1e48c6b249248e463a821518c100063039027096e00ac830838d0f160f2400185b5035630c4000833706b6346c688929b0cea1d6486584950c36132c1db8d12800312dc81386070f1606ac68b8001068a463c68a83fd1a31000681384b70c0e06ac68b8c310f1600ac83083c9000216d468883690bb2342c08e806d1a2a105c19f87170e7e10ea036d18f00da47ba0d5c78b005641841e480310c42189461e918f23de0d14036c06d03561dc2312c0310792188461f83fd18811886018878b0b6a0cdc1ad8c431876131482046078c0e00c40168d1e8c3f04ac09781ae8c0f311c01b8c768bdf452407844b7896e08fc633802d1a1d1436419850d21d517ae16991828b6f03c48b58a548b4b128c25785a5109d143628685b68587115c161803b1a151776339804885af0b5c7c145cf837a170a013c0fd004d0cf65d0833d173d17162eb912e8b8719945108cce8b430a0c1e6459d89ae17122c8c6f10bce245a1bdc37b1139163e02493db04ca0964720457f8af2005c2c845298bae0d8490c871d015a202a28dc61d0a5112a60c4911705510566099815887c703c4216845685cb0f6c4c042d793ca3a9a0e9c64b0ca2195c8de88e2814f098c038407580ea) (ReplayFast.packedGroup 6 0x2344b7802d1cc60d6c08b402d811a01e40328c650ace13044b7802c822f01942b3898680f3009c738402d805a4bea035c4db183101960328e6d00d63efc26a8f91271a0e8c7dc406b996e15ac0358065040232dc762804d022e39b4264803103b61b04345807907720f3c017817b1f661fb4024407987da019473684c900d632dc01881db0d7a1d9c7d390990d7241e476292a907be48e41098ef480d732dc2b5821300ca39b42648cb70062076c35e87670d821a2c35c856b022e3bd483c8cb703ee3d4c2bf8fa707da01e491c909904fa0f7c2b28f9b00d60d6c08e8fb28aff07dc7a98cb707720f3c01780571f66047418d83a91f7115ae0328e6d083e354a08bc0651f220e942b54065996e087c6a980b903f63d4c0328113022e48b4265804880cb15fc65b821f1aa602e401684d51f7e07cc1078ec51dea013403290cc8aff15fc1108fbe8aff3e440f98cb7098e3b141d3821f1aa515ae9c68e6c8acb0f241e58e051f35121637885ee88eb39b47df8d53083e32da18bc0170b190a0e2b2824989320c5a0ead19f090903d602380f4820b16342fb408f907a15fc379829500ae1f3c08282a513122f1453a81bd22961c043568249174a0754047424980ae29d42c590d5177904162bf810505062622082c2950de615fc02b87cf0ad6257c58e8057020a11fc2388a71258a2662082c669037a0c3c37e876d0df61b54878863b020a192ca474105820a0a440f2874d1525075602b810508ea523ca3481d50c96193428c844107420a3c1ec83f70491023e047817301ba242a141c1bd00ae2f141418a750cca0c3c37e876d0b122e942c586b31779162e96291ba8b130f845e0457fa3ae20f22b5c2a50f4515161f0819a8a7b114c32c453b836a06f452f4529895e07bc2c944d5910e135400a87f3142a14ec37b80150fe6285409e822502ae14a229dc015044a0954294d2110312257c3e7896316850c5609e820084ab04f418a8255044a163a12ec58f04ab095422b826704ba38fa1d8c0150a52391c00a83b10e86390a1d8c19b044e0ec46844529842a089417b8e4085ff0bfc7c1439b827a45341cd450794da3a8220cc4191d4113f6216804889d74e9c2d7405985ee1f3c44b8059237d133e7528d19076639e2255c87f0b5209048ed44978cfe460a1a5c4c120e214f2067c0cf069643fa235c0470a0d11a631288c704a1094e40f86ff0ef2094a230c461075a0eac7c044619a8e0ea46a1443b8912122c3259394883314ec73f4401a282333a1eec7af1cb90f0613282571b8d0c5626a801518310c1e93392fb0eb20f7494242c380ea115c2008f76854f038c03842a1976613bc235429d80e2099c63b4297852e28f44d1829d14710a5e15089a9052e2692150c2a30532293a0a0c141092e0a9c21d4273832a48b41f080d48483009c389824083cf002495e924b03cd09062e8858c83931224245864b27a102663d68786812b162c190857505a5009e0fe87e50bae009c2c6916b089603c2013c4cf004e002425587e5013209042bc81c90a5202542eb830709fa0f642c690b3104109061bd8240849306a40d190db08d107b60f6845683cf22a44e441c98bae481201ec03d1b39043e62a825f1915009e3f2802706be0d842eb84cf012a224c08781c903ce48742c4924b0aea42c4234819f0352519c24741e7821e02541b08027112610f48b5866f24ee123c92d819f08c203dc43641c98eaa42da087c35f07aa02662eb84cf0c0a2472013c5d709f602641398431087a112c8b582a105520ab4070802727762e14a088b80804f2f445e58027170d02662eb844b0329014e029810f002a32a404c836106be1c0c64d8c9d098e0924383870b0cea1d9c0fc8c7b254644cc64f83c90a8a31fc28e8a8b0392182c2b585c48133043c00a870300ea0264087835d193a014c8988457002a32a40fc81fd18f6318c264818f0d7219d485481e7082a10646504249a5ba1ada087c053185a0254381809983fa0272029c05301321e2c22b8ca50a52102c03a40998d8e1ad2029c4cf071a0054654805309d60d7464d86c70782026464c821d0139026661a80e90e1600e4263809918fe442c2bc8c87132a1c3a029c0150dba326c1b0832b00ea3294029810f0816115a087cca519520e340fe8c630992043c1dc86d7193d043e65280c300ea133c1e1822b0a5e0224087918f0491014e36e8c9b06c201d4652805308ae1334124c3fd1941014e267857f190e329464e8315071a02fc0fc8c7b00a60374111821d042230d4161824918fd1b7600a83230db91c5663f870f841e318a381cca90752329236ec6c7078d1b5e1118213193231fc296860f0576150c22b86998d32321a363c38d043e027235bc1fd18c51ad604a81fd193630d4654823b18c5041e0e18441020d1ac610e8c7686a71eb41a946a781e226c422b45f7885a01c2283c05720bd13362838057099904f609e85f68a33146445546a38c161bd223bc0b708ed1a06268835d286d17ee2fd85f90fb9018617180608cff0bd474945df8bbe0da233ec43f17d504de0e18441026d0d8e00a809f0785025600a809506c617462e885d7091102562a880948caf136437b41d5a65e07548a7829108a206845fb41d58c9616a40ea42bf828a0afa141cb7b05d629d20dbc67d036e2ee45be9423178a262c4238b1c836f)) (q (ReplayFast.packedGroup 6 0xbc90d861b2262409c0b182c50752181c13c8d67060e3102162c4d5067200bc90d861b0942071400b860b02c644c426184bd05ca361c1628c408987409c67d811519fd12f626a8339005e486c30d84a1038a005c3058405097235e46988c3d04be0b1616281dc8973080c2ce44a1805e135489884a11a3233bc68e83a9040610142ce8d1489430e1489883ad0406128405c8c71189210142ce8c6c89430eb490d84a11d46159c4c844a1875a080c90d91311322159c6d384050b3a3a521c2c4d5226236a475283ab080a080c2ce8e9684c745ac0e24099a1620e1425684a5233e2954205809881d703ac2508e5904c639aa250c26704ca3d42075cdf31b4a03ac22b432d89fe0eb4172cd3319fa097c68c42bd8f9e02ba142c0e5009105fe41082bc807b05fc142803c85a3146417288aa820f088c09e88210446041c168916b24ee16f42ff866f17650b462ff821305a1041e8b58107044604f41029277185207dc9a782b70b0a0cb20bbc7e9015d0026004817686a700241a94469801211a204cc009013111f600485fa88cf00244844465801214321bdc00906f5116600484b8888b002459742bd80120af2215c0090a41102e004865c87db002432a43dd801222c21e7c0090b710f06004842a8777002429843a380121fd21bfc00910090dbe00487e2863f0024285430980121eb20c5c00903150b3e00487728213002408442a1801212f213cc5670d5d077e99581de82db03d4822400b82da002a13bc73107820f72101c5db04050716616818f889216320c2c0b90aa905de26991a70aba146a061c0450c4d024613b8091195a01940bb818f197102460618065038a02446328185043e0eb461b418f874a0244632821f031d07160488c6504ee01942b382211971063e61b8039098614741078c80830b07cc1078c7d0bc632020bbc09104423192048c27700ca02440bb84d51972084c2a98c36812302440bbccad271a0e8c65a40918122030e26a8cb88123320428e80911976019426285670a7e1dac36181c524c2063c0218caf009206140614091875232d203cc3a5098500de2a984d5006e02342628cb901720714306936926621b0408980071f3a1a54048835b02c201e408c8176838b131495c929d186d030e3c580c3019f05ec39d80f08187421406184d72072011c3c581c5019e09e47dd8fb507fa3eb213cc78b0186135c81c8047038a033c13c8fa31f4a0ff47d0427980ca030c26b9039008e1e2c0e280cf210a087c01682cf04f2159c0a182cd04260a8477886bb0eb651ca167cc991e960b341098ee8858b159c35e87350d750a86032878b0186135c81c8041038a033c13c821f257200b213cccb3196a0ff46584277848232ea106c59b08664a420a1c4c5098239ba095c1b90a76015c4f740af81e213f2040c4350f2501ee5bc814317862c640578a05010201ec15182e90d4e119c0958bb51eae05b6120846482872de48b580af140a01ec58c82a30d4d02bea118081815e020403d93bd0d4d02be58c8b79130e2f0403d8847217a2ed2040c057277a2f0403d8a05267e45ac5e1807508a22de404082e916310206502807b103e06ec94182530df61bf431c8b510daa1db4878932f08f611c40f28ba317764b145d680af158901ee5bc80810ce201ec502844d22bd01ee03d808105b22c640a18467087e2ed20a1c07b05b20a54040812b14e619c409e8b19061a119c5dd8bb50b4e0dbc5e185c70bfa12342c3819f03420a84222412b85b2015c5028b791632119c0d58bb481032f040408bc30cc22c6403d82d9052a2334095805705e628145bc8b6b01c64cfc0dd85a104ee17cc13c837927761dfc37d85990b2e064c26086e908b20b12095c08117822c6403d82d9052a29cc0728b7905f6207c18686ff17761b84199826881032c6403d813d052a45ac53980e505ea2de45b593af02860c7c54c847d011a2e8c05683c680f701ec53980570101028e09e862e810328145bc8b1901c601ec53980a3009205ec04040a385d245ac5e14081837601ec53991a122d62eec5e184710b8501ee58c807b05ce2de203dcb1901ca058409e804901e204cc03d808d03f608ac040804706fe058458c80e5009203c40978133056a12342c6408181e204bc0958081130e22fc82f81a9056a12848cf858d1d26083203dcb1902c2039402480f1022601ec1e783ba80f72c640b080e5009203c44c381b5025e1dec14a807b102201f40518213088e06a41678b6b028605b435586fd06122de21e7cc3703f604f46aa84c11a1a4ad40fb8d22877707fc032436f837619943058829061e1c043568a7306de11fc83d436f837619943058829061e1bfc3508a73130e02e41b78bc117d619f42188bb501c203f49dc436fa6fe29ca1b4c241040109f61b78d48822f159c2e940799a9e3ed45238cb2805b01e408b802d0091045e08b878b1ce100b6735802d081639a208bc369022e0194260802d1cd231944b7856704fa393c08e860328e509f608b806506d23434632886904f90da608b802d06d2010c73480c31cd60eec738903908160ff40248e67019f15dc06743bb89ae39c213ec1f71c49045e1208e70805b31940168d0d005e0e341dd83b91cde09f41ad8361022e019213ec02d1a1a23ec73841178ace3994731868f0abd00b6016807989aa39ba016c07918ca) (ReplayFast.packedGroup 6 0x2c2403b81710cce166c001805722d62734587888d00a317c4238815d00a250c2001ca3d160a2c04585895d018a2c1c03b81710b36199c1f08b03258a2c24219847307d602cc834844b23ae181458780030be2014437c86111842158c1c440b3960a2c04585895d018a2c1c1f08b03258a2c241f5847300ee05c42198145036a166c4e692cd01fa09ec0c8873d0c7e1a941c580b7024101de585895d160a0f8458192c516122c040628b070892508c31994970996273451e82ad161e4b2c07e81450be210d43ce8bfd08ee01da051c22f05a5012e26880b2803f004405180110cda11f4315401184821c4c2c3801f059e508c12980110bb6112421f80b3103a07b41b481ef1075007e025801f00c60c24258404ba846094c008858722d619b431680170e2617242ed844909620d4c111821106d213c485c80b300960f141f1839f05161252059c0ad0661004610e8011142a00542c385850cda461c0fd85e9255e05fa008c66d043a004400f862d03f643aa008c21d0b0e161433685c90856004431684f103b9004610e866d0b0e16142e4842b0bb6094c8b586530bfe18742fe942302d60044059881d063e20ec1f140b38ca619b42ff85db0b0e08742c285c9085645ac129861d0bfa508c0b5801103da02cc41d416b8bb6172447183f903da103410f81f3051a279c14b856702d5094e8b584b682ff07cc0bf425185b60b9c15189a68057068c015424b96ce267a004c00900c501b6324806c848f05ec81e412b837a04aa029c1ff00a507d625281f480fb05ec03e424580ae1272118c3b11c9502161098084844f0b6417b42198ca61192036c65300d9080e4648caa82bb19840ae41f589660dea0efc0150291077611083148293006c0a48671089a45243e781dc829316340a441d187ee22420a4c0630a6605244af8b1d0f462c040de92c5162e11c45a783e68293006c0a481d1113211340eec225015d07463ff8149827a077404781d1178a0ba40a441dd80f61094031813d0a662df44ba812b07c22dc49628b7708e21e643c686ad03ba226486a8a5e83bb015c41e8f8283a3135409e808f044a4ea44ff82210cb505261128f5680c704f40a4801512e607448dd858d044a282c9d4806283a300540a494230ffe19c426586310bed06060b8896512ba0d2449341498aa20054168807a80b30524190401b803e060400a81dd00b204f41129045042a13ec299807b16022a4c4af81d1003507760fe8181802a08940c0821500b2007c09e848503a301ec4af854505ed0606110813d003e016448a40879aba39dc7ec894b1d91007e389858d048204f4a038671076d00462d88011003e07bc3dc4059844204f40438181049e092c532857d03be00548ed81dd10a608540e8838d044a13540d4819f21be01644e488c083bb077c0438181049e12bc09e81dd038617620e8c4a7095e07420efc0870302093c2be84af14ca04f40ef41dd810e06041278a650b0207d4855916b015a07720fac853044a1c7a0efc01523b61a7c10041d1842a089410c4181819a04f4043818103a204ec00c90ab03e249149d284af042a154411282470c9211643e389c9058507460c081f903020064043813d09ce033409e801502760044a3090ab139220fa0c0c01500222d94066813d010e42ac100824108b5034e30a80d11b45021e00a813d03be21fc0fa80870386070410180d3042a08948a6892103b9034e2bc91a703a212b41b74087827a077c43f808709a646ba043c48d010e080c14381f503be214c069813d044a1f3c2c840d381a608941138180810f04f425d8203050e07d40ef887f044a021c42985f90e3d021e1138225042a0334128845f010e04f441e807507364fc2101c13d03be08020fac713027a077c43f8fd7091204f40fa84f30fbe1efc8418b37048a0fe20fac3f703e9077e09e84ab0d3e04f427681c883bb03c422d41c58f4e08c4151829912d906660168e6082cb0a7c12940e18aea21e2065c057088e21340658d6c806f1354898802f2436058c19c80370c36059468d8d691886181c67f804f04c60aa407088ba82cb44c426a802f2436058c19c8199006e059481381c503ba30ec08a8c3083bb186c30581dd1a22159c937830728061d720eec5670c164ae48bc834a82cb186c8138d1d1a0235ac6c68c451aaa099c93981dc806f0664830800f038a182c19c8163005e135489881df040600dc0488c5b18ea098c0b284c506ee0aa415c8395045614ac669852f070d00de10181df03320ce4616816309aa44c405c8385006e13143ab9331000e09fc6fe420383be066419c816324361354898806519d2387c7548ffd0172099c02793be83bf066419c921b005e44c41d681df04c60aa44ad841f2231077e1d685670a46159c26083ad040606640e2860b0672135c898809104c61504154876b02ca1b0c6248335235e313a0ccc339243644c425081df03320eb413182a90aa6107c671816718b106660ef83390942071400b9131005e409c61681632436135417280b90332387c81882c51e810b960ef84d52262339462d83ab0972101466d4199817206647998ff91bfa0b161d5825f12c1066616c880f0d0e06649a4827707b610541cc82af0cf5077e19c84a1038a005c898802f204e058c90d84d50c360b146808d6b1b1a311469b825f24e6077a162c4d50672)))) (q (q (q (ReplayFast.packedGroup 6 0x1405692b10946027c1358104813f1104a47864d2865017601783b9000a010c8b980ad071a282c04f80af01be015c22082130d360fdc06d805d01f5037e04f802f000a010c8b980a50bed02be2888972813f00bc0568005141600a40bd821302b21f6c085810900bb11fc4cc4029800a010c8b9802900ba05b44b9405d82ae25ca014c02f0772001402180ad07aa027c052820100ba13dc01481f1074216cc1218351026e042c0574005a11e00bc1dc821f0446084c194869d01be0d6c1b0838d015a0f542258449087a00140a28143005a019401892b9098a1ae436086bd0d7619d434587670eb60d0c7ce923b1f2d050e125838d02ce183c7fe90111e160f2c30c81430da5059e1c681670372071c74684f91d09071e01892b9098a1ae436086bb20ea19d483c868b0eb60d0c7f7921f24423ccc22a83f71fe506e671d8f031e020f2c4624191838e072c71d414581220e340b38cd3028a332a0b3c60f049505161e5861902d2050c3698c4d068232120a1c2b905ba2d82002c145028633946648c710ace00120a1c143032105167fb900b1e0e201c0fb8eda8287059c13688c507be4cc2084c3b9211e050a06fc02f06521a7404f82130446087c1ad836107720e3484780ad0896112421e80df0212050e016809100ca3bcc7d282cd1f750426078858d02ae000c3e5886b1f05037e1ea869d04260424078858d02ae0c8400187cb01be250c4358f768213010c847802d01220194176803102860aac14086b90d821aec08483bb0cea1a2c3ad828f0f720d0c05892bd07ee037c7cc40fb9e1240cc7fd84f9201d01860308a0916fa03ec07ed423011d03ee07d8b7d00c2282402b898b00f61d2437f8739141627fca118ba7178a4b145df90bd177210cc1f5859b08360cec0db40fb96fa262c03d82950e922c7448c87010d5a2df40308a0900ae29dc50592c503d22efa030c06116fa0a8c58e406194160514030843101f6476453b40fb80f6262c5be8ac901fa05141588b5501f61d2437d81b905fa02ac13d8396828b2f1421c806081fb018421892ed1416246453b898b00f62df43a486fb0daa0bf40dc92c5177e051456480ab04660e5c0f280fb01fa2d549978bb884f705145df92c507c22e9a030c06100f62df4335812501c62c72030cb7d163a262c03d87490e021ab437f86a1017209ec16c92ff14ee1ffc030427b82260184135c7ff0579018658e898b00f619ac3a486ff178a0c045aa8ac90ab21bec36a874d03ca236446a806117724d3c11a932f0ef21b8407185c10b7e09aa125c24b04fe09ec413427f92fa2e6a13dc34913362fbc1ef8bdc84932f5403b89931172015c18d80c506922f32019c3a5006609242a3426398e6159c63a411583823eaa002c26d022a0014668425385ae03d417f424584b61b4210dc6e7012d085e1088d9483df034475641dd80221bb20eac64503aa007ca2b40b3816604ea0dac617012106ce472908283233a0c71b84f91d1505fe4dd8057145505d6690825f19e1059e7fc8fed059a3bfa08bc3ad143a433206cc1f1208e456204ecf631cb63e1411d8d4480cf0d9c03d405382fa14f201cc81709aa118201ac3b500690026004821100a500260048c350446014a004c11700ce318c0048c9b09aa32a463f851d0072329c2b38b52806b059c01a920c80cf0874029ccab0012326c26a8ca900ce327c6528091007202740ba84570a5a318c029821718fd014e0048c9b09aa32a4652809100ce327c0298ca70982183c01c82bb0a860e7464382b91942036461441758012326c26a803900ce02746548053194e130464f8ca50122183c1098c7f05761a642a1409d878644c425440678122329401c800919361354654809d08ae011c0ba83b9186a045c65384c10ace15a43b1876b20ea1b0c6558067190e482c19a871482eb002464d91311955027604e8ca7022f014c655409d812232940b4800919361354654860f007213042b3809d077230d401a85690a0a1dac63f86c3041e086c631409d855245ac5e940798c4e080a01cc009193613543814009995600e465484d30036102c0ef8011194a00242018577194100e601c821f11ce084c63f851d00f100e61918533105e02740f9832303fa080410f8c7b194e30d464d8039022d01e6655805300f2329a0b5c16b017221a42b385cd1d7905ae0f98d3b0a6613ec2d6415d816604860999468816f00442f340b3a17a015ca1180b30976006c883942b0de61f3c4829419044620e2059d423217a50ac122948f0cde077c449890480ef01dc8b582a9016e2e040908b87016610dc07e815d0e7a1a940d9800282bb04845c380b7170202cc03b859b23920fa40ae80f704f62e0a0aec19f23aa01da059c31b00ee44245b8407792ee01dc15486370372048405b8b87171219845c0935f00050146330859b00a101de5b88121170e02dc5c08433171211fc0b086610e22163422585f519c22d1421380b300ed0486a178b70816f02dc447402b818a00aa05bc0c516e102ce21985b517120aa4806877d0eea1ddc1c080030b1a1ccc371876d093603946708413058e472a015c15f0386015c09b802b115d01de5c48b8700ae0aa423f807712ee223c05c80c5170220943be86ad00060e040ba4077970a199ca118b868007257458583df1616257458283e116022c0c06292c5160e) (ReplayFast.packedGroup 6 0x446c379821d041e088410f81130b1a089c34b8f951006200400e415183fa0904099911b089a0574379838d0cb5051e6a48f891ece08ec72f414580ae04c445a4095a57a02520a1c62701f50416001858d020a3e1a09bc3831d55048e00180bb03fe33b4756903703ee16fc771411191a20e62085c0b904c501765f5805c814b008c00a80a522920f1c8d081830c92133443a4109a50e1522083c44910fd04160688eaa820315ec73f40fba08a000a07bc9e51f11036e7378f55018f099402440bb83de3e22057c023031d02b6011810081570974001409f86aa000a04dc1c106fd015602a81f08133026412c82651c8d02666e182571b49023e5708ae3155218f454e408d91220e0c886407f82ae000a037c0230b19018e0318023127a18d407886a3285e24ba031c023127a000c49682e9011a01bc03f8063126e11c420e8295245a0cfc0e24063804624f403f81ab00c50236011893d0be601bc4954063927601fc037892b1272000c31e892900c6031449740638c161634031808d05de0c6a046c0a5010b05540e08111035e060c0cb8139016901fe037892b0be601fc49682fd1272198c49a80850a720c6c3ff893b0b36023449b92c5126648b42ab83bf011d023623884010e9d021649a809900de24ac2f9807f125a0bf449c86631276166c3098785011a0df2037c07f12722d3418d853908f6021449b83db00de24cc1f5892f018a24d2042c15305e6276c042845e813318cc497408d8ab2249203fc92d05d2000a037c9390cc606344964003800601bc046807f1492008c59f8099285e4dfc0b84099811a01bc39d89d8811f166c219930880ff023403f863302e2031402b806f02a101fe037809902e2023c02b808d00fe06f43e192ed087a083459a40998c660232047c08f00de2cb2047c07f0046023c1ef8b3e811f2d640378b4d05bd0236037807a80ff259c037c08d00fe05c40378002811b01fc0b8942f12bd01fe03f895f00fe023c2da808d08960602047c07f011a10f44af408d80fe008c4b592ed1282000c9bf9469124d01fe1f0809b011e01fc046800280ff000c03f809b258a0264011809f0e76275c3e589a313aa22cc4ee409f8692291459c82bf1665026e04c83df16561b6c39d80030692274a04cc02307be026436d8b31087a000c9768a4328d24dfc4e9409987c20314047cb11258a2c5c001802300c201fc3e78a3f08f2173a046c06f02e201fc33583df07c2008c59487a3163e0aa41c080c522962c8437f86fd0ef21db42cd849b0866159c2dd406fa85e508c03f83e10046273c5888a3f00c201bc15f8b1680ff1ffc02b866b05fa0f7c1f0817100fe023c976808d086210f42b385630132166c1a4802313ba274c96283f30be2275a04cc17113aa21aca20408f86362c7c0628146811b05c402b866b00464bb4218843d011a27744e989d5258a166c48689d6811b05c433593e90dfa1db41a4802316722cac9628799166501fe0b880570cd60f8401189cf162225cc047806127d24bb496286fd162e1db403f85670f3101fe218944102e101be962942f0db5016e0ae80f08097095c9c687891e5500de26783b52621008e01180ad2166007c01191d50346475c38980ad071a19bc8b580f1009601242a883bd078e081431688210c5e46040e7807f0ada0f643fe8a5b12360e440788049006e000c2068da104c2016c22b403781e2012401b8457081a368402dc0c7271a16fc0fb8db2806f05044358251006d012e011942d0046473c3378023015a007c025808d0e26475c8b592cb0c6a26c407891d5034606841c6860b00b612fc2a584d9077a08143168821230e0db403f856d0bda0f6448d806f241e026414881e50fd619ac15685590e9a1b6436a86f90df60c44593814110d609440b4837513ad026613785ed25960bf44d8866b0c6a03c414a87490df61fac36a8559015646a4119837d0176013401e84e303d61b2c364905d0e1a1d9c35c83271516076c73e406f85820a3c4e481ec80b7007c11e82cf27c1012e1c6819b078d008e0118712806f0b744e540238046027c8eb804b0672001401b8163243645ac078805b136201c202dc0f107c209e431a8c5b1b5237f431093c0809745ac8eb80f10046027c02585c7112649dc10f84290b060fd43e8843d0f45012e011809f009645ac8eb80f10046027c337848f1126067c0d1821f01ee088c04c882101360f5c437404b9126009c8eb804b0046027c8b592770f2e496c2ef8107107a20da025c04b013e008c0578892809745aca1180f1013e00442e3843f0892012c037805b00f610b41c8402381b6008c057c223003d008e06d809f0cde02bc8b582a90fa601dc93b903d063619cc0ca845701be088c37f829b00461a8417080810f92041c59040dfa5024fac5e840dba3aa06c48b582a9013e036c008942f0cfa51242e385ff16d20cf458840dba3aa070c8b580f1055219cc03b831b0342067c0d88431013e065422b80df01b603dc10285c707d2005c16085950846048c9418bca81b701dc60180da81bf0c34239896119fa02e462b40db931e2f245e78847164502bea2990691209027e00a866f23ae123c0cf916b042a089487a817680bb2e649628b9107be25ea017ce291c5a49bc7154029910639f2002c2230086001497b8005142a00bc0528029163600bc1dc805d014a)) (q (ReplayFast.packedGroup 6 0x4b1ca148ad9153a11ec2388acf15ba088c96280848107023c4e1860b01062b8421c80030b1a04cc071807100023eda041c0a11466023c4e186710112000c07180832399022604789c30006038c1518089086a002c56c40a1811e270c03d937f285e2b82047c08f153a17d403d408fa8462b8414f860b00ae28cc81586fd0eda1bfc372807b04de000c04786b315ba18240af802b15b22d0411a80a2812f2aa44a680a1012e2aac554802301a628a402b89b915422ab497680a5086210f455380511549034e06c80d31371036639d8aa081a7008c5568a9f012e4dfc55540a187c22a8a04bd42f1541022603a800108ad020e2ed800100e101e600188a3000201fa035c08303f60e0c283405587c20c6a027d47f01a20ecc68f402180420d840ff804f00a701ac09d404f8042145c0fc804f0446087412081ff06c20d74001805300aa07244e4405584820084027821d03fe07e4108801506ba002402a80791c624a4c47f8e5c80f3107c7c44055808e013c111821d048207fc31383cc80a7000c217805300aa018c05c8d4900db000c06a89c901a20f7c1378d050a4a3442035c05710460f72027c1ff00420d8412081fd00fe03ec066804f0f2a46da027c4d100420d7402781f9002a1e6c0ff824103fa01fc07d806b01120d8c89a406b819a011c23380f2809f087c0ff824101b201fa022c2eb08fe170a010c24103fe01ec404804f02760114035805513de19ac031812b142a01fc16c830f0dfe1b9404f82350042002c2558a0113c220ec5a0406b901228542178002808b0084027880903fe04ec022807480b714e40304055823a082a010ca1503fe202402780030042014e069807480432854404809f009e1a04010813b10ed013e0ff8027101207f403f82110196000c05d842f000a07e490c804f01a2014c7178d1f1c7a02e486686e724f5014e6c9821707a633ba027c38d000a397c1978eef14263522022c51703fe12ac41d40138a9a206445d92b5009e3b4a000c01308620374011850103be1634000844b087a03c41f880450382123c325865f0046000c4498077063609240ca81bb01be0de409282e90dfe03e408886e1263a0b02000c02303be004c0008053078e016a029c0230a02163410f8b1b01b1000601185010b1a077c00980011126011610f817b01b1000602b80130046077c1f8831b00ee06ec0008501032a037c37f86e1086203740e0848f0cbe0de407c858d00061144210835900da08d4182826880270004002816306b6135460c84a302720d5c22080f1236e0f0c0e083711109000602a80f10002011410e800f843e0522000c05501e2003c17c8013250e07dc0ff817d02c201541128211044601ac02380f5236e014c06483c900da16d40008079012e03f48198ffb0d52028207ec3ab07523642050c88b1b15025e04b862101ce08e435d875b0d7219d46c888ad1ffe44cc6944097a526025c6c88d1b1a0e499468840978172086c1b94079988e33ac67684c10aa6159c1d6850518c101b62f282c080d7003c17c8013250e07dc0ff8225044610c406e806b0b46217c63b406b8f560a540358571006e16fc5078ed2806f133c01b84811cf901ae14a87ab00d64e340368fe680d738bc73f8eab058e3ab2009c00f05e605e40be82f900aa089411180dd00f20da4120858d1f96471c48984530b6a17240f888410026011c0354079801e058402a82230006028402380f504a6014c03c83cd07920eac05c80970d221c9c1f240e78c42076a050c00f044a088c0a38055002647d4001862705a9003e09680030142411407a80cd00aa039c0ef800f03f203f409f82130c4e004c0a341519a92196c1d98f88827f1e6c09f81d311b9003e096800301424114100852901ea033402a81df09ba05441c7935d001e08aa0a8c12d0006028482280f503be13741008529019a02c60c3822b0c4e003e006800f08d207c2050c12d00aa037412085b701e2114c923916b0b1a3f2c0ef85b50b920da40f880a106a203d4058801300d70024a0c806a8143037442080a10026011c115918300121f34035838d11f101ae04e806b1ca61ef4728412d868203f48b580fd02f6015409680470293070459e412d81fa05ec0ff812c828b39c40a1c5bf1d8d04b609e812d11d227e2096c13d025904ce57182e9157104c68d58896825b224c1b283c7060903f602a80f081cf45ac07840cb80460522036ca0f271a3f1a035d405013a4e345078f5880ab112c09980030196011c0358c19066e45cc07a81450946411410081a9025a04cc02b805500da008c11740cb81ce07e422680ca81b3088c02081428197039c0f980ad004603f411284dd0446167c099814702ba0e3410880570ef6208c073812d0266044c00182fb0de6082403680cb01b20a24101810113ca00740278e8681b304cc06c915905424c3437581f5274103f602b802302ba0e3453440e782a2054c1208133025a039c226927d0b26453c325865109d203f417a862881fb05440a9844d24fa164c0fe8241026604c402b87cf02ba189c1c6865b13f218049d092c501fa06dc5bb4153818646b2073c0e7227d05460998151040204cc88d820f043a054c00480910de6007c1134153889a015c0998151043a083c110821f2236044c00186f302a639d4323806510063d544008f47098200720a9c13302a2) (ReplayFast.packedGroup 6 0x75c81380e70d761d6c360868b000e01540fb82b70b6a01c424384930ace3b8a038c071205a33ac0e68ee0800f00342358019055e044c02a821103ee04f4006802103ae409c8a880e70d721b0483a868b004601dc15c8071010a021c5c58207188e361400387ec810f34b42a98f0c810b33b411b8ee280ef0bec0df829280ab0b6400c800d02b2015415a82af0896015c21880710006039453a8a5102ca297a02ac019027a00340ac821103ee015403b82b6810333fc20f8e1e80ef0034137802103ae409c07386c10d2a1ae482e807100ce363c675903301263c32033c0670aa601da02ac13d001a00840ac85b50e461124040802303ae409c07386c10d2a01c4030807b085a048c0b0853900a902060b184ef0785015602a8d8f241a3c3203bcc47253234aa033cced25323b8a02ac4df10f500660eb800d003203d403f40198006003411280f50042075c21780bb01a235245238f86802f46bc00f86f6801b005c09e81f703fe006400680cd048e015485586cd029a4f6411d803e80ab003400b80cd048e07fc0fb813d05620abc07884f5007e30949c6404d83ae02440a28064801b006402690ab001a000c377826708d9013600680030032013400b82b100dd01361c193cc807f3f9c66385bf1d9d00660068017003200e601192868033075c000813d03fe50140fb8003070602440248ec7009a038c45d40178032003400b80390d9a003400b8001095613d201cc00d002e033400c916b03be000c0eb807900aa00fc94686c1007207e409f8077042609840a84039801a033400c916b03be075c10084dd0a5202c2013c431004e01e200cc019001a019c36680390032019c36680cd03ae08049148001049e179c1b3877b0add00e60fc800300aa00fc0eb800100361eac03c81db0d8201dc13080091d7e196c95a838d0226237c01c40778d16024476392251ead019e00c80010101015624f8f948033003400bc00300aa115c1338f4703ae103c07540138ace0d2a006c0170026164c25782c9215644fc36680010006006c0eb800d03fe501406685bd052a037416c8235004a0bcc078877b0226187c87380a906d60d5c03382690dbe1b5411992b50a99004e00682b1055e005c00080f105e613d400c400d801a07e400b846f04820004192400d80260c5c00b8627001a075c100852903e2005c000807705e6020625d80f080ef005c00080198f020c92009c0170002006c0eb8019048207e428b85130f5612ac2c9913f215612cc313800d05e603c408983c123f2004a01dceeb1eca2e2c69e4019802e00042f384ab0d99005e04080170b1a02140fb8081042207fc03b8579002e4a9c2da82b10baa299490790ab0596227c00c82b906d6156c0338061010e088c01d4087951a4e3201dc1d7007a50140ed86b920ea020c043803b24123be477d8c8301de3bf2042c223010201dc120836b01024a9c1088077002e16340eb803d048250140ed86b920ea04ec43f920f10760ae40ad8eeb1eca482469e40778102005c94380768107358461c85bf1a4901de111807701024a9c04240778446020400b808902964a9c01381d7007a50140ed86bb0eb61af43b38003010601dc24985030b6a126406a88930a7e3d92044c081254e009c03d800300ee020e0eb8857013902061118081027a02140408cc703fe3f9c2df81f71d9d0206040801501060216449938c810751ec001408183ae000c06880cb01763d9c11d8d4880ef159c7b28df71ac60614662405d8b3a0044321403b9bee3f94766803b090d015613080c680a3075c42c887c808b012412f8eb0804b00944a78ab9008a0094028843125da28ac55c8023157a198c02a89bb0872017455b831d00050156012873b155d01460128aaf1572253c02880c500ed01460128aaf00462af455c8ab500aa28ac0bf87ff014a2aec0288ab680ab009455c894f00aa2adc962807787be2aca02ac02500462af423f8ab500aa1e741f584110e890156012807700aa05fa03bc0e3000501560728002808b0f8403b402b8b520ac4086824308890096042802510d6000c04084b50dfe1de40158023008a24fc51a8a37102628b451880c507be28ba022c023004a000c04292ed0b1a0004153402b80060214012886b010212d438086ad004600ac4ab8ae507c207645688adf258a0f7c569402b80460094001808105c600ac4ac8adb15920314041402ba6fe009604280810112009415689a10a4e018c4e292810dfa008c3b689c700aa1acc4e092c507be26fa012c089004a1cec5164025804a008c39d8060804b02043358089004613ac0018045054a0c2c37e876d0dfe1b9401286b3011e2b3455f85f5153618f404b802b15960ccc5a0408f811e1cec4a8408f810219ac152830b0dfa1db4359808f0e760f7c560408fa58a254c4238ac3018a2b5a022c023010a02044ab8a3515ca06f41f08ad107be2b4c962804515bd022602b8003010a020429380630e921bf43b68023138e0ba44de808907c218da044c023138e020405291c3138102163ff942f145a020404481bd285e008c00193a721a21c0435686ff0d420214072847f02e605bc0c980b92846047c4de4089a85e2542042c023285e0182041c3df15a90206040802315c502064aa81bd011e270c0508a3301060b641798097000617cc15191c10dfe1a8437080e30102))) (q (q (ReplayFast.packedGroup 6 0x19d4349929b1d0a3a0c6cf8e35006a344202ad03f03f6000c02a8511215601aa02ac0070446084402a80070a924b5c3e08c931a3e206c2b3811680ab42ac2834043800e010c02c802c808b001ca029251008901460038d1b18e638ac1e98e388067159c0194045808a01440038d1b18e60e9c715404d800e0132028c5670505013668e8c751c5a0e9c73e4045800e319c7138e7b10d2343a01fc007204e0d6c131804b1a3a36a40c88e3b04623a1401f80448097001c2b38d1b000e31cc71c929311fd011605f8676807f001c085403b817200ea01ec007006204646774031800e220408c80311b5100ee00386b0806321a46c9401b800e3a8200bc0b900c5004e0e181ad0921003602d807a800f0034001800703ae005c009904504820132009c003001a005c01880010036004c00381d7044600f4120809d04ae0152018c00703ae0d541208050802f004c0068003000e075c00b80ab0002006c018809104c20022018c03f03ae001c82280ab09f60804262803125721ae436086bb0cea1a2c3ad808b0076096c12b8f4910ca19048c7403b8062075c27d820125721ae433a86c10d16131435d875b01161c340039045015600ec1308f1d219e3c9a01dc0071e263c4432083ff231e3c5200bc0170002006c00684c50026000c0038223047e0aac360870d0076002412b8c8b10c60c9a01dc003001a004c00b80010036088c11f82ab0d7a1d9c360870d0d2a0844262804504ae205c11f81d70e0a1174775803b082e3d92022c00d002613ec0eb8201002e000400d8223047e0aac35d875b008a16d405b86a9092608a4003867900c23ccc795853927190116006801309f6075c10080170002088c11f82ab0d821c342628007008a0dac00180010036001c41e86790226224c025403d800e075c1e680f70476040200bc003001a005c00982230079005e00b800700120994627403d83ae00f415586c10e1a000c00b81d7007a1314003804504ca02645478dc0808b3c4440b83268027003400180070042004c022804d80ca098412d8f16808b000c0038021001a004c028804d09ae011c00081d7001a00840228200809b001c4f28f868027075c00680210402004c0eb80070006411426b80ab008e00040108067003e0132033c1d7000e000c82284d70156163411e919f22d603c43bd83a303e100fe003807504c2095c7904013801a000c00381d700260024464825704ca01746468c4f0002323c1fe8c908027004c023800103ae003401082010006088c01f84d7008b011405b804da846169452a924708a6062c1a881f0808b001c2c691890c4645ac2848644807f075c0038255079a291c07b401784ae097c22b401383ae001c0018255001a09dc95c86bb0eb6004c2da88ac8027075c003800306aa095413b92b90d761d6c018858d0c16004a006c1f703fe000c003800d007e019c0228091002e096c03e883519150116001800703ae01142b9806500fa096c1c6938d1e5d0116022807d071a16fc9c6804c808b01140014067844600fa02acd351e5e08ec7a0404d8006001c2ee825b1d6500fe00681f703fe04f401f85a3271a330c09e85a3271a020c2a98cc4807f07fc0fb800d007e04f42b8938d0106107c7f2403f83fe07dc006803f000204f402685bf00aa1024693823b1db901560ff813d001a07dc2df8083083e3b32026c13d075e01349c68fd8809b4e342df8ec8807f04f40018007007e019c026823b00ed0136003810e807f08fc09e81d7280a000c00381db0d821c3401f85bf108a05d49c6945d065900fe0038b730ae24e32006c00d03ee07fc01f8055009a033c3c54055844600fe00681ff03ee00fc02684d7027a001c0eb805501e216dc22988492305015609e800703ae0ad409780572312467c45a88230aea06a42f5404d8006001c4288017008b16fc003804504ce09d2022c007008900fe00684d7027a001c01f9131008e038402691b701e216dc064817d1136062c02a85cb058101561e8853c809b00fc023800d226204f415a812f00ae163445f877b1046188c05a83d10ac100fe0fb81ff027a000c003804d007e01540338071283601de617825f186501c6262927480cf001c9904055800e31e4625404d83ee07fc09e8003009a001c040825f1a6a107c7a0404d827a000c00385bf02ea291c44a403f800e04a200cc02304e2457a00bc0070122099c12d8c4e801b000c00c81f703fe001c0eb804d000604f40ff8017001a000411f81f701ce1b043868055007e4e34204813d0ae2168c2df8ede80ab04f43108ce11b0a3f7402a83b31b0216fc76b405599c21c147ee4017800600640fb81ff000e075c00b804d844601540da40178006006409e81ff03ee001c0eb801708ea050c0da4019800e091200bc1ff03ee005c023800700320134033801700024bb2033c347000207fc076822f019219442f082c0809b000409e82f903ba44445fc83ed056d00660908017800600361a780078032003400b800d000e010c0eb8019009a189c03f404d803200340038043004207dc313804c8033088c003c0070af20044006401789ae005a008d2ab00224622003c007001a008400c81f701ea01360018383009901560a18064800f003407a8055003207dc0068021027a075c81380e70d721b0482e868b000e09bc0338070800f006409e800d0042) (ReplayFast.packedGroup 6 0x112007d423001e008400480cb04821eac00280150002437c08984bb01660044379838d0049003e00a80010012032c00284bb001d0056002813b09ca002405681c31216027c09a8815020615ba008c1c3217a1eea007c07b0de6019a002c13d03fe0012004c73b001200440078015048200640fe80fb03f2033400d8213027e4d7200dc0030e76003c0088517002a0024120801903fa01044ef80fb019a1454287822b08a611a200cc00f0482002400881fd00fd002600c800900024bb4078401980120004a344009843a003c1208003001e004428b8021002a1eac05d842f0422088c0fc8009009e51fc00c93d700c60d7c05c806c8033044c09d801d06be0162004c009008a014c02186cf009900460ff800f8022003c00a8449003600142f394070ce20752008c00f002a006c00f80050032080400880010bce114c7e5924703e216a41a8804706d5004600a800f002200b2019c049007a101c01f401180360014055844307ee01fc2bc801100a900b600180150036001403f80ab0af20804007801f0032086402d8033005a16ac8de92ab06ce449c126879f245100ce0488065007a00cc06d402da76a0ba417389b48033508c007c015003600d400c802d03c2003a016c015000a00648b5801b005a4bb400c402d8862163403c4019802a00d400d80050006006401689df0282078c0f981c90002008c0f380a7050900b600c821f002a00140f980230b1a09f2014c00900ca34ec0b58f548033005400180350036001401480d50282277c1398019086201bc03c401986d60064016832b05ce22341c7805d210500a603386a6800f001c0144069800e098a016c0070059019e00383fa80c7001c20c405f800e25a202dc00702350166003929280ab001c6d04053800e3942028c0071cb101360038d0a8097001c7274045800e3972021c0071c6101060038e5e807f001c733403d800e066201ac44b06d60014029401b8046087400d8449000a00d400d403b800e002472d8e5d1c62342c4b484c1022d00e600380091cb601d472980ef1ca9006e10882230006001401c8001089610f42c68105006e000405d835b0036159c06a403986d6000c111800501fe12ec01d8039008e189c21d403ba36210ea01cc0070236049c05d8a230076265a01bc00703a2027a01ac10701fd00c60038c311a3634740198d0e805f001c08d86bf00c5009600380091ca62184728401b800e396c05e84828033001c42e400583f6001200bc0010311001600c87ff000e008c00b8019000a16347388023112e04c40bd8114802f005c00d843f0bb6000400c81fb0446001c0c181c10e12035c0d2401b8032476400bc007000a01ec00b82b704de07dc0fd8019052a008c03082230422006c0128431000204241818559204e060c27a87470b061bd47558c771c5e3ab468f8e3d1d321e0c29a8073063203041c9851e8037001c011801703ee0adc0fd8019000a0bcc0d9858d10ee3a8200cc01701e2001c002807b03f6005c2168da90ace369a00bc007000a01ec0fd80232846163401b8eaa8027001c9284005805e00e40038003005e004c0fb81fb000a000433d826f0446084c00b851112424ffa009c1fb000e000c01780010032004c92881f700360f1c0184013805e0004009835b03ee00d419592e70e12017c04d4035805e004c8b59287005e11240018019005e0004009843d054e00d201bc5671d5900d6031863707c2288c50f884713ed00c6071831a805f4bb4009401980ae004a00bc007280a319c73d8e2700521b12009c01703f6004c0018223007200140008511087a0fdc046401783f607dc0098001002e409ca0280188037001ca0290271892364c6d48da719de36741a680e8802f001c00180130002409c00b81f706b600b400d819d0e5a04dc14e80310ace00bc0718d9310d233ba017c007252601a4470868d0ec200ba018c0071d59006e00980030002005c0578510802f07ec00b94050026000481381f7003301140264017802e004c00081fb033a10f41fb80070349005e0fd80030026005c10880230002409c94380071a3e2f843e0881b003203a4305870705f641d41784017800e07ec0018013000207dc00b80af1a3e4b5c3e08c9310d202e431a8d92802f001c009844f02260d6c001800103f6409c0fb82110036005c01884d70c4624741e4803518ea317c6188c61075a138402588ea8063001c000872d1a3e1f04649881b007e045a00bc0070002052c17d8d1f0f82324c40d82b915cd004e00b80130082189c01180170026084c11181fb08c61dec021401388c6005c023862703f6004c00b800301e204bca1180310c5e208c45a919f0352125a018c007005a23d42c68d1f0172193a00dc00700a23aa2009c023002e03c400b801301ea0daa009c46305f6084400b80470025005e00b84628033001c5f087c1006e0c4c40d4017802e00640fb802309ae122c5f581a1079d005e00381fb003600b400b82130c5e0c8424588f30911005e003800303f6006c016829d045a00640fb803d0062005a00dc01903f607dc1118211003500f60038d1e8037001c68f803b000e006c68f803d00aa33b462f826318c20eb42f1403b8076018a02ac00711023a7200cc00700aa135c87283ef03f6006401680230129006602a90e507de46c400c4035800e4a4c03486850d12)) (q (ReplayFast.packedGroup 4 0x15c00680291132191c8e890df00024412006c007000a002c02b81e100120034379890b000212ea006c1c3089a04ec41182b28017001c10e80050012002c006916b07c500360048005000e0874001800b03fa07cc107821f044200a444b800d1131002e41d883d003e002a006c1c114ba030c895400b83fa07cc1a2865715fd001e00780050012008c03080cb001620f4008800900f6008c03080050196003c005883d008a14dc29a800d000e088c108804d0086004c02980410f1600ba005c0070012032c0118061001e0014255883b0022002400280070016003c255883b00f6008c03080cb008a14dc00a8535001a088c108804d0026010a00ac5b500a600842f3854f00ba00e2009c07301d2053c383816120ea1a0c17d4007800a10c4003807900de00240028007004e10c403c80010156008c007800b07ee1bdc15e801700261ed41004013801200ac44b8032800f000c00080090196008c03d800f000a001c01080130b1a20f402f80ba8027001c0108211044600240658023001e001401d883b068a135c52a87ff01c21bdc3fc81a7045d001e10882230012032c00780050026001c41e8053009a010c0228073098e053c0b083e2800f000411180090196004c03d8005001600dc12094050062001c03480b91095004602580510c1e) (ReplayFast.packedGroup 0 0x3820f043e088410e80050012000c0f981fd0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28481 : (runProg 6 (evenMask 217) (s28481,get4 s28481 0) p28481).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [30] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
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
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h40 h42 h58 h68 h84 h86 h88 h90 h104 h106 h110 h112
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s28481 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4130 u87 87),(R Z7796 u58 58),(R u1 Z3 1)⟩,⟨(R u84 (R Z1020 u68 68) 84),(R Z5015 u36 36),(R u84 (R Z1020 u68 68) 84),(R u84 (R Z1020 u68 68) 84)⟩,⟨(R u42 Z2140 42),(R Z6166 u58 58),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u127 Z3162 127),Z7146,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4474 u36 36),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1366,Z5164,Z1366,Z1366⟩,⟨Z2368,(R Z6782 u68 68),Z2368,Z2368⟩,⟨Z3326,Z7260,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z539 79),Z4676,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5532 u36 36) u90 90) u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2669 u20 20),Z6899,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3618,Z7459,Z3618,Z3618⟩⟩,⟨⟨Z718,(R (R Z4860 u36 36) u72 72),Z718,Z718⟩,⟨Z1911,(R Z5719 u96 96),Z1911,Z1911⟩,⟨(R u113 Z2956 113),Z7028,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3866,(R Z7683 u110 110),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4178 u120 120),Z7840,(R u65 Z29 65)⟩,⟨(R u88 (R u86 Z1115 86) 88),Z5045,(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨Z2217,(R Z6685 u58 58),Z2217,Z2217⟩,⟨Z3214,(R Z7171 u58 58),Z3214,Z3214⟩⟩,⟨⟨(R u86 Z290 86),(R Z4518 u96 96),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1404,(R (R Z5444 u36 36) u87 87),Z1404,Z1404⟩,⟨(R u49 Z2524 49),(R Z6823 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3434,(R Z7286 u58 58),Z3434,Z3434⟩⟩,⟨⟨Z587,Z4730,Z587,Z587⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5553 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2727 113),Z6919,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3665,Z7583,Z3665,Z3665⟩⟩,⟨⟨(R u79 Z743 79),(R Z4906 u87 87),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1934,(R Z5756 u36 36),Z1934,Z1934⟩,⟨(R u63 Z3037 63),Z7047,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3899,Z7706,Z3899,Z3899⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4358 u87 87) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1261,(R Z5106 u90 90),Z1261,Z1261⟩,⟨(R u112 Z2275 112),(R (R Z6727 u68 68) u110 110),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u63 Z3241 63),Z7216,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4556 u36 36),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1467,(R (R Z5465 u36 36) u87 87),Z1467,Z1467⟩,⟨(R u49 Z2542 49),(R (R Z6844 u68 68) u110 110),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3495,Z7343,Z3495,Z3495⟩⟩,⟨⟨Z618,(R (R Z4754 u72 72) u90 90),Z618,Z618⟩,⟨(R Z1788 u36 36),(R Z5586 u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2777 u22 22),Z6977,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3733,Z7630,Z3733,Z3733⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z4961 u87 87),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R Z1973 u104 104),(R (R Z5786 u36 36) u120 120),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z3095 u58 58),Z7097,(R Z3095 u58 58),(R Z3095 u58 58)⟩,⟨(R Z4016 u72 72),(R Z7731 u58 58),(R Z4016 u72 72),(R Z4016 u72 72)⟩⟩⟩,⟨⟨⟨Z146,(R Z4428 u96 96),Z146,Z146⟩,⟨Z1299,(R Z5139 u96 96),Z1299,Z1299⟩,⟨Z2321,(R Z6749 u68 68),Z2321,Z2321⟩,⟨(R u63 Z3265 63),Z7238,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u42 Z472 42),Z4602,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1506,(R (R Z5506 u87 87) u120 120),Z1506,Z1506⟩,⟨(R u49 Z2598 49),(R (R Z6877 u58 58) u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3566,(R Z7396 u58 58),Z3566,Z3566⟩⟩,⟨⟨Z671,(R (R Z4817 u72 72) u90 90),Z671,Z671⟩,⟨Z1858,(R Z5655 u96 96),Z1858,Z1858⟩,⟨(R (R Z2855 u87 87) u120 120),Z6998,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3800,(R Z7648 u110 110),Z3800,Z3800⟩⟩,⟨⟨(R u86 (R u84 Z902 84) 86),(R Z4981 u36 36),(R u86 (R u84 Z902 84) 86),(R u86 (R u84 Z902 84) 86)⟩,⟨(R u40 Z2046 40),Z5830,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z3118,Z7120,Z3118,Z3118⟩,⟨(R Z4080 u96 96),(R Z7764 u110 110),(R Z4080 u96 96),(R Z4080 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4142,(R Z7811 u58 58),(R u1 Z11 1)⟩,⟨(R u86 Z1057 86),(R Z5020 u36 36),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u42 Z2147 42),Z6251,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u127 Z3166 127),Z7158,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4482,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1382,Z5170,Z1382,Z1382⟩,⟨(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112),(R Z6807 u68 68),(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112)⟩,⟨Z3353,Z7267,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z550 79),Z4688,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1627 u24 24),(R (R Z5537 u90 90) u96 96),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6904,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3633,(R (R Z7485 u58 58) u110 110),Z3633,Z3633⟩⟩,⟨⟨(R Z722 u110 110),(R (R Z4866 u36 36) u72 72),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1922,(R Z5724 u96 96),Z1922,Z1922⟩,⟨(R Z3012 u106 106),(R Z7032 u110 110),(R Z3012 u106 106),(R Z3012 u106 106)⟩,⟨Z3875,(R Z7687 u58 58),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4188,(R (R Z7845 u58 58) u110 110),(R u65 Z34 65)⟩,⟨(R u86 Z1121 86),(R Z5090 u87 87),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R Z2237 u111 111),(R Z6705 u58 58),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3225,Z7179,Z3225,Z3225⟩⟩,⟨⟨Z300,(R Z4530 u96 96),Z300,Z300⟩,⟨Z1413,(R (R Z5451 u87 87) u120 120),Z1413,Z1413⟩,⟨(R u113 Z2528 113),(R Z6827 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3451,Z7290,Z3451,Z3451⟩⟩,⟨⟨Z591,(R Z4738 u72 72),Z591,Z591⟩,⟨Z1750,(R Z5558 u90 90),Z1750,Z1750⟩,⟨(R u113 Z2738 113),Z6929,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3691,(R Z7587 u58 58),Z3691,Z3691⟩⟩,⟨⟨(R u79 Z748 79),(R Z4910 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u40 Z1938 40),(R Z5762 u36 36),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u127 Z3051 127),Z7051,(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨(R Z3974 u72 72),(R Z7711 u58 58),(R Z3974 u72 72),(R Z3974 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4370 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1280,(R (R Z5112 u90 90) u120 120),Z1280,Z1280⟩,⟨(R u112 Z2285 112),(R Z6731 u68 68),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u127 Z3248 127),Z7224,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4572 u36 36),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1479,(R (R Z5472 u36 36) u87 87),Z1479,Z1479⟩,⟨(R u49 Z2548 49),(R (R Z6852 u68 68) u110 110),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3501,Z7357,Z3501,Z3501⟩⟩,⟨⟨(R u15 Z632 15),(R Z4762 u72 72),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1798,(R (R Z5605 u96 96) u120 120),Z1798,Z1798⟩,⟨(R u86 Z2789 86),(R Z6981 u58 58),(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3739,Z7634,Z3739,Z3739⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4966 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1977,Z5802,Z1977,Z1977⟩,⟨Z3100,(R Z7106 u58 58),Z3100,Z3100⟩,⟨(R Z4032 u72 72),(R Z7744 u110 110),(R Z4032 u72 72),(R Z4032 u72 72)⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4436,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1311 u58 58),(R Z5147 u96 96),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z6755 u68 68),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨(R u63 Z3271 63),Z7243,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z486,Z4614,Z486,Z486⟩,⟨Z1513,(R (R Z5511 u36 36) u90 90),Z1513,Z1513⟩,⟨(R u113 Z2622 113),(R Z6881 u68 68),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3589,Z7423,Z3589,Z3589⟩⟩,⟨⟨Z690,(R (R Z4824 u72 72) u90 90),Z690,Z690⟩,⟨(R (R Z1869 u68 68) u104 104),(R Z5663 u36 36),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R Z2881 u24 24),Z7006,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3816,Z7655,Z3816,Z3816⟩⟩,⟨⟨Z935,Z4989,Z935,Z935⟩,⟨Z2083,Z5837,Z2083,Z2083⟩,⟨Z3122,Z7126,Z3122,Z3122⟩,⟨Z4088,(R Z7768 u58 58),Z4088,Z4088⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4152 u36 36),Z7815,(R u65 Z21 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),Z5027,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R (R u42 Z2159 42) u58 58),(R Z6491 u58 58),(R (R u42 Z2159 42) u58 58),(R (R u42 Z2159 42) u58 58)⟩,⟨(R Z3198 u58 58),(R Z7162 u58 58),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R Z268 u22 22),Z4494,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1392,(R (R (R Z5420 u87 87) u90 90) u96 96),Z1392,Z1392⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),(R (R Z6814 u68 68) u110 110),(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨Z3373,Z7278,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z557 79),(R Z4700 u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1631 u24 24),(R (R Z5542 u36 36) u90 90),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2687,Z6908,Z2687,Z2687⟩,⟨Z3642,Z7568,Z3642,Z3642⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4873 u72 72) u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u40 Z1926 40),(R Z5730 u96 96),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z7036 u58 58),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,⟨Z3880,Z7694,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4326 u87 87) u96 96),(R Z7849 u110 110),(R u1 Z38 1)⟩,⟨(R Z1153 u24 24),(R Z5096 u87 87),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2242,(R Z6714 u68 68),Z2242,Z2242⟩,⟨(R Z3229 u110 110),Z7190,(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4542 u96 96) u120 120),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u84 Z1429 84),(R (R Z5455 u87 87) u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2532 113),(R Z6833 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3460,Z7321,Z3460,Z3460⟩⟩,⟨⟨Z604,(R Z4742 u72 72),Z604,Z604⟩,⟨(R Z1759 u106 106),(R Z5565 u90 90),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2750,Z6965,Z2750,Z2750⟩,⟨Z3710,(R Z7596 u58 58),Z3710,Z3710⟩⟩,⟨⟨Z758,(R Z4918 u120 120),Z758,Z758⟩,⟨Z1942,(R Z5767 u36 36),Z1942,Z1942⟩,⟨(R u127 Z3062 127),Z7057,(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨(R (R Z3994 u72 72) u90 90),(R Z7723 u110 110),(R (R Z3994 u72 72) u90 90),(R (R Z3994 u72 72) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4386 u90 90),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1286 u90 90),(R Z5117 u36 36),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2292 u106 106),(R Z6736 u68 68),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u127 Z3253 127),Z7228,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4582 u36 36),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1495,(R Z5479 u87 87),Z1495,Z1495⟩,⟨(R u113 Z2570 113),(R (R Z6859 u68 68) u110 110),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3521,Z7365,Z3521,Z3521⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4803 u36 36) u72 72) u87 87),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1812,(R (R Z5614 u36 36) u120 120),Z1812,Z1812⟩,⟨(R u86 Z2799 86),(R Z6988 u110 110),(R u86 Z2799 86),(R u86 Z2799 86)⟩,⟨Z3765,(R Z7639 u110 110),Z3765,Z3765⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4970 u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2019,(R Z5814 u120 120),Z2019,Z2019⟩,⟨Z3108,Z7112,Z3108,Z3108⟩,⟨(R Z4044 u72 72),Z7756,(R Z4044 u72 72),(R Z4044 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4450,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1343,(R Z5152 u36 36),Z1343,Z1343⟩,⟨(R u42 Z2354 42),(R (R Z6760 u68 68) u110 110),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R Z7247 u58 58),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4626,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R Z1525 u22 22),(R Z5519 u90 90),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2633 113),Z6885,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3595,Z7439,Z3595,Z3595⟩⟩,⟨⟨Z695,(R Z4836 u72 72),Z695,Z695⟩,⟨Z1892,(R (R Z5708 u36 36) u96 96),Z1892,Z1892⟩,⟨(R u49 Z2932 49),(R Z7012 u110 110),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3832,(R Z7666 u58 58),Z3832,Z3832⟩⟩,⟨⟨(R Z969 u87 87),(R Z5003 u96 96),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2121,Z5862,Z2121,Z2121⟩,⟨(R u63 Z3127 63),Z7132,(R u63 Z3127 63),(R u63 Z3127 63)⟩,⟨Z4100,(R Z7775 u58 58),Z4100,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4166,(R Z7836 u58 58),(R u65 Z25 65)⟩,⟨(R u86 Z1109 86),Z5034,(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨Z2209,(R Z6567 u58 58),Z2209,Z2209⟩,⟨(R Z3202 u58 58),(R Z7167 u110 110),(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R Z272 u22 22),Z4506,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1397,(R (R Z5430 u87 87) u90 90),Z1397,Z1397⟩,⟨(R u49 Z2514 49),(R Z6818 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3397,(R Z7282 u58 58),Z3397,Z3397⟩⟩,⟨⟨Z580,(R Z4722 u120 120),Z580,Z580⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5548 u36 36) u90 90) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2694 u120 120),(R Z6913 u110 110),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3649,Z7576,Z3649,Z3649⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4891 u72 72) u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1930,(R (R Z5750 u96 96) u120 120),Z1930,Z1930⟩,⟨(R u63 Z3023 63),Z7041,(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z3884,Z7699,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4336 u87 87),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1238,(R Z5102 u90 90),Z1238,Z1238⟩,⟨(R u42 Z2258 42),(R Z6721 u68 68),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u63 Z3237 63),Z7199,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4550 u96 96),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1447,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1447,Z1447⟩,⟨(R u113 Z2537 113),(R Z6837 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3488,Z7332,Z3488,Z3488⟩⟩,⟨⟨Z614,(R (R Z4748 u72 72) u120 120),Z614,Z614⟩,⟨(R Z1763 u106 106),(R Z5576 u90 90),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2767,(R Z6970 u58 58),Z2767,Z2767⟩,⟨Z3719,(R Z7611 u58 58),Z3719,Z3719⟩⟩,⟨⟨(R u15 Z763 15),(R Z4954 u87 87),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1957,(R Z5778 u36 36),Z1957,Z1957⟩,⟨Z3091,Z7070,Z3091,Z3091⟩,⟨(R (R Z4008 u72 72) u96 96),(R Z7727 u110 110),(R (R Z4008 u72 72) u96 96),(R (R Z4008 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4416 u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1291,Z5129,Z1291,Z1291⟩,⟨Z2314,(R Z6745 u68 68),Z2314,Z2314⟩,⟨(R u127 Z3259 127),(R Z7234 u110 110),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4587 u36 36),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1500,(R (R Z5496 u87 87) u120 120),Z1500,Z1500⟩,⟨(R u113 Z2576 113),(R Z6871 u68 68),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3542,(R Z7391 u58 58),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4812 u72 72) u87 87),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1817,Z5630,Z1817,Z1817⟩,⟨(R u63 Z2815 63),Z6993,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3793,Z7643,Z3793,Z3793⟩⟩,⟨⟨(R (R Z885 u20 20) u22 22),(R (R Z4976 u90 90) u120 120),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z5825 u120 120),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z3112,Z7116,Z3112,Z3112⟩,⟨Z4070,Z7760,Z4070,Z4070⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4466,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1356,Z5157,Z1356,Z1356⟩,⟨Z2358,(R Z6766 u68 68),Z2358,Z2358⟩,⟨Z3320,(R Z7253 u110 110),Z3320,Z3320⟩⟩,⟨⟨Z512,Z4642,Z512,Z512⟩,⟨(R u86 Z1546 86),(R Z5526 u90 90),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2645,Z6891,Z2645,Z2645⟩,⟨Z3613,Z7444,Z3613,Z3613⟩⟩,⟨⟨Z703,(R (R (R Z4856 u72 72) u96 96) u120 120),Z703,Z703⟩,⟨Z1899,(R (R (R Z5714 u36 36) u96 96) u120 120),Z1899,Z1899⟩,⟨(R u113 Z2947 113),Z7024,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3860,(R Z7678 u110 110),Z3860,Z3860⟩⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),(R Z5010 u96 96),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z2134 u106 106),(R Z6099 u58 58),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3151 127),(R Z7136 u58 58),(R u127 Z3151 127),(R u127 Z3151 127)⟩,⟨Z4114,(R Z7792 u110 110),Z4114,Z4114⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4134 u90 90),(R Z7804 u110 110),(R u1 Z4 1)⟩,⟨Z1023,(R Z5016 u36 36),Z1023,Z1023⟩,⟨(R u42 Z2141 42),(R Z6167 u58 58),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u127 Z3163 127),(R Z7148 u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4476 u36 36),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1369,Z5166,Z1369,Z1369⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6783 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3328,(R Z7261 u110 110),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z543 79),(R Z4682 u120 120),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5533 u90 90) u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6900 u58 58),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3619,Z7466,Z3619,Z3619⟩⟩,⟨⟨(R Z719 u110 110),(R (R Z4862 u36 36) u72 72),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1912,(R Z5720 u96 96),Z1912,Z1912⟩,⟨(R u113 Z2958 113),Z7029,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3868,(R (R Z7684 u58 58) u110 110),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4180 u120 120),(R Z7841 u58 58),(R u65 Z30 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z5054 u120 120),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2218,(R Z6687 u58 58),Z2218,Z2218⟩,⟨Z3216,(R Z7172 u58 58),Z3216,Z3216⟩⟩,⟨⟨(R u86 Z292 86),(R Z4520 u96 96),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1406,(R Z5445 u87 87),Z1406,Z1406⟩,⟨(R u113 Z2525 113),(R Z6824 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3437,(R Z7287 u110 110),Z3437,Z3437⟩⟩,⟨⟨Z588,(R Z4733 u72 72),Z588,Z588⟩,⟨Z1712,(R Z5554 u90 90),Z1712,Z1712⟩,⟨(R u113 Z2731 113),Z6921,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3668,(R Z7584 u110 110),Z3668,Z3668⟩⟩,⟨⟨(R u79 Z744 79),(R Z4907 u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u40 Z1935 40),(R (R Z5758 u36 36) u120 120),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u127 Z3045 127),Z7048,(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3923,Z7707,Z3923,Z3923⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4362 u87 87),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1273,(R Z5107 u90 90),Z1273,Z1273⟩,⟨Z2276,(R Z6728 u68 68),Z2276,Z2276⟩,⟨(R u63 Z3242 63),Z7217,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4558 u36 36),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1470,(R (R Z5468 u36 36) u87 87),Z1470,Z1470⟩,⟨(R u49 Z2544 49),(R Z6845 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3496,Z7344,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4757 u72 72) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1789 u36 36),(R (R Z5598 u36 36) u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2778 u22 22),(R Z6978 u110 110),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3735,(R Z7631 u58 58),Z3735,Z3735⟩⟩,⟨⟨(R u112 (R u79 Z791 79) 112),(R (R Z4963 u87 87) u120 120),(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨(R (R Z1974 u104 104) u110 110),(R (R Z5787 u36 36) u120 120),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z3096,(R Z7103 u110 110),Z3096,Z3096⟩,⟨(R Z4018 u72 72),(R Z7732 u58 58),(R Z4018 u72 72),(R Z4018 u72 72)⟩⟩⟩,⟨⟨⟨Z152,(R Z4430 u36 36),Z152,Z152⟩,⟨Z1300,(R Z5140 u96 96),Z1300,Z1300⟩,⟨Z2338,(R Z6752 u68 68),Z2338,Z2338⟩,⟨(R u63 Z3266 63),Z7239,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u42 Z475 42),Z4604,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1507,(R (R Z5507 u87 87) u120 120),Z1507,Z1507⟩,⟨(R u49 Z2609 49),(R (R Z6878 u68 68) u110 110),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3572,(R Z7397 u58 58),Z3572,Z3572⟩⟩,⟨⟨Z676,(R (R Z4818 u72 72) u90 90),Z676,Z676⟩,⟨(R (R Z1866 u68 68) u104 104),(R (R Z5660 u96 96) u120 120),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u40 Z2862 40),Z6999,(R u40 Z2862 40),(R u40 Z2862 40)⟩,⟨Z3810,Z7649,Z3810,Z3810⟩⟩,⟨⟨(R u86 (R u84 Z903 84) 86),Z4982,(R u86 (R u84 Z903 84) 86),(R u86 (R u84 Z903 84) 86)⟩,⟨(R (R u40 (R Z2051 u36 36) 40) u48 48),Z5831,(R (R u40 (R Z2051 u36 36) 40) u48 48),(R (R u40 (R Z2051 u36 36) 40) u48 48)⟩,⟨Z3119,Z7123,Z3119,Z3119⟩,⟨(R Z4082 u36 36),(R (R Z7765 u58 58) u110 110),(R Z4082 u36 36),(R Z4082 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4146 u96 96),(R Z7812 u110 110),(R u1 Z18 1)⟩,⟨(R u86 Z1058 86),Z5021,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u42 Z2149 42),(R Z6291 u58 58),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨Z3177,(R Z7159 u110 110),Z3177,Z3177⟩⟩,⟨⟨Z244,Z4484,Z244,Z244⟩,⟨Z1388,Z5178,Z1388,Z1388⟩,⟨(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112),(R Z6808 u68 68),(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112)⟩,⟨Z3357,(R Z7268 u110 110),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z551 79),Z4690,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1628 u24 24),(R (R (R Z5539 u90 90) u96 96) u120 120),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2681,Z6905,Z2681,Z2681⟩,⟨Z3635,Z7486,Z3635,Z3635⟩⟩,⟨⟨(R Z723 u110 110),(R (R Z4867 u36 36) u72 72),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1923,(R Z5726 u96 96),Z1923,Z1923⟩,⟨(R Z3013 u90 90),(R (R Z7033 u58 58) u110 110),(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨Z3876,Z7689,Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4314 u87 87) u90 90),Z7846,Z35⟩,⟨(R u86 Z1127 86),(R (R Z5091 u87 87) u96 96),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R Z2238 u111 111),(R Z6707 u58 58),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3226 u110 110),Z7185,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4532 u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1415 u20 20),(R Z5452 u87 87),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u113 Z2529 113),(R (R Z6828 u58 58) u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3452,(R Z7291 u58 58),Z3452,Z3452⟩⟩,⟨⟨Z594,(R Z4739 u72 72),Z594,Z594⟩,⟨Z1751,(R Z5560 u90 90),Z1751,Z1751⟩,⟨(R u113 Z2739 113),(R Z6931 u58 58),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3694,Z7588,Z3694,Z3694⟩⟩,⟨⟨(R u79 Z751 79),(R Z4911 u36 36),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 Z1939 40),(R Z5763 u36 36),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u127 Z3056 127),(R Z7052 u58 58),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨(R Z3978 u72 72),(R Z7719 u110 110),(R Z3978 u72 72),(R Z3978 u72 72)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4374 u90 90),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R Z1282 u90 90),(R Z5113 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u112 Z2286 112),(R Z6732 u68 68),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u127 Z3249 127),Z7225,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4578 u36 36) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1480,(R Z5475 u87 87),Z1480,Z1480⟩,⟨(R u49 Z2551 49),(R Z6854 u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3505,(R Z7358 u110 110),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z634 15),(R Z4767 u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1799,(R Z5606 u96 96),Z1799,Z1799⟩,⟨Z2796,Z6982,Z2796,Z2796⟩,⟨Z3741,Z7635,Z3741,Z3741⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4967 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 Z1978 40),Z5805,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z3101,Z7107,Z3101,Z3101⟩,⟨(R (R Z4038 u72 72) u120 120),Z7746,(R (R Z4038 u72 72) u120 120),(R (R Z4038 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4438,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z1312 u58 58),(R Z5148 u36 36),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z6756 u68 68),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R u63 Z3273 63),(R Z7244 u110 110),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z496,Z4616,Z496,Z496⟩,⟨Z1516,(R Z5512 u90 90),Z1516,Z1516⟩,⟨(R u113 Z2623 113),(R (R Z6882 u58 58) u68 68),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3591,Z7424,Z3591,Z3591⟩⟩,⟨⟨Z691,(R (R Z4825 u72 72) u90 90),Z691,Z691⟩,⟨(R (R Z1870 u68 68) u104 104),(R (R Z5669 u36 36) u120 120),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨Z2912,Z7007,Z2912,Z2912⟩,⟨Z3817,Z7662,Z3817,Z3817⟩⟩,⟨⟨(R Z941 u20 20),(R Z4991 u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u42 Z2084 42),(R Z5854 u120 120),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z3123,(R Z7127 u58 58),Z3123,Z3123⟩,⟨Z4090,Z7770,Z4090,Z4090⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4154,(R Z7816 u58 58),(R u65 Z22 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z5030,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R (R u42 Z2162 42) u58 58),(R Z6531 u58 58),(R (R u42 Z2162 42) u58 58),(R (R u42 Z2162 42) u58 58)⟩,⟨(R Z3199 u58 58),(R Z7163 u110 110),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨Z269,Z4496,Z269,Z269⟩,⟨Z1393,(R (R (R Z5421 u36 36) u87 87) u90 90),Z1393,Z1393⟩,⟨(R u49 Z2509 49),(R Z6815 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3375,(R Z7279 u110 110),Z3375,Z3375⟩⟩,⟨⟨Z565,Z4702,Z565,Z565⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5543 u36 36) u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u84 Z2688 84),Z6909,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3644,Z7569,Z3644,Z3644⟩⟩,⟨⟨(R u15 Z731 15),(R Z4875 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u40 Z1927 40),(R Z5731 u96 96),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R (R Z3017 u90 90) u106 106),Z7037,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,⟨Z3881,Z7695,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4328 u87 87) u96 96),(R (R Z7850 u58 58) u110 110),(R u1 Z39 1)⟩,⟨(R Z1154 u24 24),(R (R Z5099 u87 87) u120 120),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u42 Z2245 42),(R Z6718 u68 68),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u63 Z3232 63),Z7191,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4544 u96 96) u120 120),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1430,(R (R Z5456 u87 87) u96 96),Z1430,Z1430⟩,⟨(R u113 Z2534 113),(R Z6834 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3462,Z7322,Z3462,Z3462⟩⟩,⟨⟨Z607,(R Z4743 u72 72),Z607,Z607⟩,⟨(R Z1760 u106 106),(R Z5572 u90 90),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2753,(R Z6967 u110 110),Z2753,Z2753⟩,⟨Z3713,Z7603,Z3713,Z3713⟩⟩,⟨⟨(R u15 Z759 15),Z4919,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1943,(R Z5774 u36 36),Z1943,Z1943⟩,⟨(R u127 Z3063 127),Z7058,(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨(R Z3998 u72 72),Z7724,(R Z3998 u72 72),(R Z3998 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4398 u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1287,Z5118,Z1287,Z1287⟩,⟨Z2295,(R Z6737 u68 68),Z2295,Z2295⟩,⟨(R u127 Z3254 127),Z7229,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4584 u36 36),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1496,(R Z5486 u87 87),Z1496,Z1496⟩,⟨(R u113 Z2572 113),(R Z6861 u68 68),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3524,(R Z7369 u58 58),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4808 u72 72) u87 87),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1813,(R Z5615 u36 36),Z1813,Z1813⟩,⟨(R Z2800 u120 120),Z6989,(R Z2800 u120 120),(R Z2800 u120 120)⟩,⟨Z3767,Z7640,Z3767,Z3767⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4971 u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5815 u120 120),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z3109,Z7113,Z3109,Z3109⟩,⟨(R Z4046 u72 72),Z7757,(R Z4046 u72 72),(R Z4046 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4458 u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1349,(R (R Z5154 u36 36) u120 120),Z1349,Z1349⟩,⟨(R u42 Z2355 42),(R Z6761 u68 68),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3317,Z7249,Z3317,Z3317⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4628,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R u86 Z1534 86),(R (R Z5521 u90 90) u96 96),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2634 113),Z6888,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3596,(R Z7440 u110 110),Z3596,Z3596⟩⟩,⟨⟨Z696,(R (R Z4839 u36 36) u72 72),Z696,Z696⟩,⟨Z1893,(R (R Z5709 u36 36) u96 96),Z1893,Z1893⟩,⟨(R u113 Z2940 113),Z7014,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3854,Z7673,Z3854,Z3854⟩⟩,⟨⟨(R u88 (R u84 Z997 84) 88),(R Z5004 u96 96),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R Z2130 u106 106),(R Z5872 u120 120),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3128 63),(R Z7133 u110 110),(R u63 Z3128 63),(R u63 Z3128 63)⟩,⟨Z4102,Z7785,Z4102,Z4102⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4168,(R Z7837 u110 110),(R u65 Z26 65)⟩,⟨(R u86 Z1110 86),Z5035,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2210,(R Z6599 u58 58),Z2210,Z2210⟩,⟨(R Z3203 u58 58),(R Z7168 u110 110),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R Z273 u22 22),Z4510,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1398,(R Z5434 u87 87),Z1398,Z1398⟩,⟨(R u49 Z2515 49),(R Z6819 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3417,(R Z7283 u110 110),Z3417,Z3417⟩⟩,⟨⟨Z581,(R Z4724 u120 120),Z581,Z581⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5549 u36 36) u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2706 49),Z6914,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3651,(R Z7577 u58 58),Z3651,Z3651⟩⟩,⟨⟨(R u15 Z737 15),(R Z4893 u72 72),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1931,(R (R Z5751 u96 96) u120 120),Z1931,Z1931⟩,⟨(R u63 Z3024 63),Z7042,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3885,Z7702,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4338 u87 87),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1239,(R Z5103 u90 90),Z1239,Z1239⟩,⟨(R (R Z2267 u36 36) u48 48),(R Z6722 u68 68),(R (R Z2267 u36 36) u48 48),(R (R Z2267 u36 36) u48 48)⟩,⟨(R u63 Z3238 63),Z7200,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4552 u96 96),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1452,(R (R Z5462 u87 87) u96 96),Z1452,Z1452⟩,⟨(R u113 Z2538 113),(R (R Z6838 u58 58) u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3489,Z7338,Z3489,Z3489⟩⟩,⟨⟨(R Z615 u68 68),(R Z4749 u72 72),(R Z615 u68 68),(R Z615 u68 68)⟩,⟨Z1765,(R Z5579 u90 90),Z1765,Z1765⟩,⟨Z2774,Z6971,Z2774,Z2774⟩,⟨Z3722,(R Z7626 u58 58),Z3722,Z3722⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4955 u87 87) u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1969,(R (R Z5780 u36 36) u120 120),Z1969,Z1969⟩,⟨(R Z3092 u58 58),Z7071,(R Z3092 u58 58),(R Z3092 u58 58)⟩,⟨(R (R Z4010 u36 36) u72 72),(R Z7728 u110 110),(R (R Z4010 u36 36) u72 72),(R (R Z4010 u36 36) u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4418 u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1293,(R Z5135 u120 120),Z1293,Z1293⟩,⟨Z2317,(R Z6746 u68 68),Z2317,Z2317⟩,⟨(R u127 Z3261 127),Z7235,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z455,(R Z4588 u36 36),Z455,Z455⟩,⟨Z1501,(R Z5498 u87 87),Z1501,Z1501⟩,⟨(R u113 Z2577 113),(R Z6872 u68 68),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3553,(R Z7392 u110 110),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4813 u72 72) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1846,(R Z5650 u120 120),Z1846,Z1846⟩,⟨(R u63 Z2826 63),Z6995,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3794,Z7644,Z3794,Z3794⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R Z4977 u90 90),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u40 Z2033 40),Z5826,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z3113,(R Z7117 u58 58),Z3113,Z3113⟩,⟨Z4072,Z7761,Z4072,Z4072⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4468,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1361,Z5159,Z1361,Z1361⟩,⟨(R u42 Z2365 42),(R Z6767 u68 68),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨Z3321,Z7254,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z518 15),Z4646,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5529 u90 90) u120 120),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2647,Z6892,Z2647,Z2647⟩,⟨Z3614,Z7447,Z3614,Z3614⟩⟩,⟨⟨Z708,(R (R Z4857 u72 72) u96 96),Z708,Z708⟩,⟨Z1900,(R (R Z5715 u36 36) u96 96),Z1900,Z1900⟩,⟨(R u113 Z2952 113),Z7025,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3861,Z7679,Z3861,Z3861⟩⟩,⟨⟨(R u88 (R u84 Z1007 84) 88),(R Z5011 u96 96),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z2135,Z6127,Z2135,Z2135⟩,⟨(R u127 Z3152 127),Z7139,(R u127 Z3152 127),(R u127 Z3152 127)⟩,⟨Z4116,(R (R Z7793 u58 58) u110 110),Z4116,Z4116⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4136 u90 90),Z7806,(R u1 Z7 1)⟩,⟨Z1038,(R (R Z5018 u36 36) u120 120),Z1038,Z1038⟩,⟨(R u42 Z2143 42),Z6191,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u127 Z3164 127),Z7150,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4478,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1371,Z5167,Z1371,Z1371⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6792 u58 58) u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3351,Z7263,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z544 79),(R Z4684 u120 120),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5534 u90 90) u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6901,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3620,(R Z7482 u58 58),Z3620,Z3620⟩⟩,⟨⟨(R Z720 u110 110),(R (R Z4863 u36 36) u72 72),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1919,(R (R Z5722 u96 96) u120 120),Z1919,Z1919⟩,⟨Z2992,(R Z7030 u58 58),Z2992,Z2992⟩,⟨Z3873,Z7685,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4182,(R Z7842 u58 58),(R u65 Z31 65)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z5055 u120 120),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2224,(R Z6695 u110 110),Z2224,Z2224⟩,⟨Z3221,Z7177,Z3221,Z3221⟩⟩,⟨⟨(R u86 Z293 86),(R Z4522 u96 96),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1407,(R Z5448 u87 87),Z1407,Z1407⟩,⟨(R u113 Z2526 113),(R (R Z6825 u68 68) u110 110),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3439,(R Z7288 u110 110),Z3439,Z3439⟩⟩,⟨⟨Z589,(R (R Z4736 u72 72) u87 87),Z589,Z589⟩,⟨(R u42 Z1729 42),(R (R Z5556 u90 90) u120 120),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u113 Z2732 113),Z6922,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3689,Z7585,Z3689,Z3689⟩⟩,⟨⟨(R u79 Z745 79),Z4908,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u40 Z1936 40),(R Z5759 u36 36),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u127 Z3049 127),(R Z7049 u110 110),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨(R Z3931 u96 96),(R Z7708 u110 110),(R Z3931 u96 96),(R Z3931 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4366 u87 87),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1274,(R Z5109 u90 90),Z1274,Z1274⟩,⟨Z2277,(R Z6729 u68 68),Z2277,Z2277⟩,⟨(R u63 Z3244 63),Z7222,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4568 u36 36),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1471,(R (R (R Z5470 u36 36) u87 87) u120 120),Z1471,Z1471⟩,⟨(R u49 Z2545 49),(R Z6846 u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3498,Z7350,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4758 u36 36) u72 72),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1796,(R Z5599 u96 96),Z1796,Z1796⟩,⟨(R Z2779 u22 22),Z6979,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3737,(R Z7632 u58 58),Z3737,Z3737⟩⟩,⟨⟨Z811,(R Z4964 u87 87),Z811,Z811⟩,⟨(R Z1975 u110 110),(R Z5788 u36 36),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z3097 u58 58),Z7104,(R Z3097 u58 58),(R Z3097 u58 58)⟩,⟨(R Z4026 u72 72),Z7736,(R Z4026 u72 72),(R Z4026 u72 72)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4432 u36 36),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1302,(R (R Z5145 u96 96) u120 120),Z1302,Z1302⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z6753 u68 68),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R u63 Z3268 63),Z7240,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u42 Z478 42),(R Z4610 u120 120),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1510,(R Z5508 u87 87),Z1510,Z1510⟩,⟨(R u49 Z2610 49),(R (R Z6879 u68 68) u110 110),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3575,Z7412,Z3575,Z3575⟩⟩,⟨⟨Z688,(R (R Z4820 u72 72) u90 90),Z688,Z688⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z5661 u96 96),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2870,(R Z7000 u58 58),Z2870,Z2870⟩,⟨Z3811,Z7650,Z3811,Z3811⟩⟩,⟨⟨Z917,Z4983,Z917,Z917⟩,⟨(R (R u40 (R Z2052 u36 36) 40) u48 48),(R Z5835 u120 120),(R (R u40 (R Z2052 u36 36) 40) u48 48),(R (R u40 (R Z2052 u36 36) 40) u48 48)⟩,⟨Z3120,(R Z7124 u110 110),Z3120,Z3120⟩,⟨(R Z4084 u36 36),Z7766,(R Z4084 u36 36),(R Z4084 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4148 u96 96),(R Z7813 u110 110),(R u65 Z19 65)⟩,⟨(R Z1075 u87 87),Z5023,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u42 Z2151 42),Z6407,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3192,Z7160,Z3192,Z3192⟩⟩,⟨⟨Z247,Z4490,Z247,Z247⟩,⟨Z1389,(R Z5180 u120 120),Z1389,Z1389⟩,⟨(R u112 (R (R Z2503 u110 110) u111 111) 112),(R Z6812 u68 68),(R u112 (R (R Z2503 u110 110) u111 111) 112),(R u112 (R (R Z2503 u110 110) u111 111) 112)⟩,⟨Z3359,Z7270,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z555 79),Z4692,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1629,(R (R Z5540 u90 90) u96 96),Z1629,Z1629⟩,⟨(R u84 Z2682 84),Z6906,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3639,(R Z7487 u58 58),Z3639,Z3639⟩⟩,⟨⟨(R u15 Z726 15),(R Z4870 u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1924,(R Z5727 u96 96),Z1924,Z1924⟩,⟨(R (R Z3014 u90 90) u106 106),Z7034,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,⟨Z3878,Z7692,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4318 u87 87),(R Z7847 u58 58),(R u1 Z36 1)⟩,⟨Z1141,(R (R Z5092 u36 36) u87 87),Z1141,Z1141⟩,⟨(R Z2240 u111 111),(R Z6711 u58 58),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3227 u110 110),Z7186,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4534 u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1418 u20 20),(R Z5453 u87 87),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u113 Z2530 113),(R Z6829 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3456,(R Z7292 u58 58),Z3456,Z3456⟩⟩,⟨⟨Z595,(R (R Z4740 u72 72) u96 96),Z595,Z595⟩,⟨Z1754,(R (R Z5563 u90 90) u120 120),Z1754,Z1754⟩,⟨(R u113 Z2743 113),(R Z6945 u58 58),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3696,Z7592,Z3696,Z3696⟩⟩,⟨⟨(R u79 Z752 79),Z4912,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u40 Z1940 40),(R (R Z5765 u36 36) u120 120),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u127 Z3057 127),Z7055,(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨(R Z3980 u72 72),Z7721,(R Z3980 u72 72),(R Z3980 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4378 u90 90) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1283 u90 90),(R Z5114 u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u112 Z2287 112),(R Z6733 u68 68),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u127 Z3250 127),(R Z7226 u58 58),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4579 u36 36) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1491,(R Z5476 u87 87),Z1491,Z1491⟩,⟨(R u113 Z2568 113),(R (R Z6855 u58 58) u68 68),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3506,Z7360,Z3506,Z3506⟩⟩,⟨⟨Z643,(R (R Z4801 u72 72) u87 87),Z643,Z643⟩,⟨Z1800,(R Z5608 u36 36),Z1800,Z1800⟩,⟨(R u86 Z2797 86),Z6986,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3756,Z7637,Z3756,Z3756⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4968 u90 90) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2015,Z5806,Z2015,Z2015⟩,⟨Z3105,Z7108,Z3105,Z3105⟩,⟨(R (R Z4040 u72 72) u120 120),(R Z7747 u58 58),(R (R Z4040 u72 72) u120 120),(R (R Z4040 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z4440,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R Z1314 u58 58),(R Z5149 u36 36),(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨(R Z2347 u111 111),(R Z6758 u68 68),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3291 127),Z7245,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z506 u90 90),Z4618,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1519,(R Z5515 u90 90),Z1519,Z1519⟩,⟨(R u113 Z2624 113),(R (R Z6883 u58 58) u68 68),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3593,Z7429,Z3593,Z3593⟩⟩,⟨⟨Z692,(R (R Z4827 u72 72) u96 96),Z692,Z692⟩,⟨Z1871,(R Z5670 u36 36),Z1871,Z1871⟩,⟨(R u49 Z2927 49),(R Z7008 u58 58),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3823,(R Z7663 u110 110),Z3823,Z3823⟩⟩,⟨⟨(R u84 Z951 84),Z5001,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u42 Z2090 42),Z5855,(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨Z3124,Z7129,Z3124,Z3124⟩,⟨Z4092,(R Z7772 u110 110),Z4092,Z4092⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4156,(R Z7817 u58 58),(R u65 Z23 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z5031,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2189,(R Z6555 u110 110),Z2189,Z2189⟩,⟨(R Z3200 u58 58),Z7165,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4502 u120 120),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1394,(R (R Z5422 u87 87) u90 90),Z1394,Z1394⟩,⟨(R u49 Z2510 49),(R Z6816 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3378,Z7280,Z3378,Z3378⟩⟩,⟨⟨Z567,Z4706,Z567,Z567⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5545 u36 36) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u84 Z2689 84),Z6911,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3645,Z7572,Z3645,Z3645⟩⟩,⟨⟨(R u15 Z732 15),(R Z4877 u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u40 Z1928 40),(R Z5738 u96 96),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z3018,Z7038,Z3018,Z3018⟩,⟨Z3882,(R Z7696 u58 58),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4330 u36 36) u87 87),(R (R Z7851 u58 58) u110 110),(R u1 Z40 1)⟩,⟨Z1235,(R Z5100 u87 87),Z1235,Z1235⟩,⟨(R u42 Z2246 42),(R Z6719 u68 68),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u63 Z3233 63),Z7193,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4546 u96 96),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u84 Z1440 84),(R (R Z5458 u87 87) u96 96),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2535 113),(R (R Z6835 u68 68) u110 110),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3465,Z7330,Z3465,Z3465⟩⟩,⟨⟨(R Z612 u68 68),(R Z4745 u72 72),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1761,(R (R Z5574 u90 90) u120 120),Z1761,Z1761⟩,⟨Z2755,Z6968,Z2755,Z2755⟩,⟨Z3716,(R Z7604 u58 58),Z3716,Z3716⟩⟩,⟨⟨(R u15 Z760 15),Z4920,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1944,(R (R Z5776 u36 36) u120 120),Z1944,Z1944⟩,⟨Z3071,Z7066,Z3071,Z3071⟩,⟨(R Z4002 u72 72),Z7725,(R Z4002 u72 72),(R Z4002 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4402 u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1289,(R Z5127 u96 96),Z1289,Z1289⟩,⟨Z2300,(R Z6738 u68 68),Z2300,Z2300⟩,⟨(R u127 Z3256 127),Z7232,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4585 u36 36),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1497,(R Z5487 u87 87),Z1497,Z1497⟩,⟨(R u113 Z2573 113),(R (R Z6862 u58 58) u68 68),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3536,(R Z7387 u58 58),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4810 u72 72) u87 87) u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1814,(R Z5616 u36 36),Z1814,Z1814⟩,⟨Z2806,Z6990,Z2806,Z2806⟩,⟨Z3773,Z7641,Z3773,Z3773⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4973 u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z2025 u104 104) u111 111),Z5816,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z3110,(R Z7114 u110 110),Z3110,Z3110⟩,⟨(R Z4048 u72 72),(R Z7758 u58 58),(R Z4048 u72 72),(R Z4048 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4462,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1350,(R Z5155 u36 36),Z1350,Z1350⟩,⟨Z2356,(R Z6762 u68 68),Z2356,Z2356⟩,⟨Z3318,Z7251,Z3318,Z3318⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4638 u120 120),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u86 Z1535 86),(R (R Z5522 u36 36) u90 90),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2635 113),Z6889,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3601,Z7441,Z3601,Z3601⟩⟩,⟨⟨Z697,(R (R (R Z4849 u36 36) u72 72) u96 96),Z697,Z697⟩,⟨Z1894,(R (R Z5711 u36 36) u96 96),Z1894,Z1894⟩,⟨(R u113 Z2943 113),(R Z7015 u58 58),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3858,(R Z7674 u110 110),Z3858,Z3858⟩⟩,⟨⟨(R u84 Z1000 84),(R Z5006 u96 96),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z2131 u106 106),(R (R Z6027 u58 58) u68 68),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3137 63),Z7134,(R u63 Z3137 63),(R u63 Z3137 63)⟩,⟨(R Z4110 u120 120),(R Z7786 u58 58),(R Z4110 u120 120),(R Z4110 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4170,(R Z7838 u110 110),(R u65 Z27 65)⟩,⟨(R u88 (R u86 Z1113 86) 88),Z5042,(R u88 (R u86 Z1113 86) 88),(R u88 (R u86 Z1113 86) 88)⟩,⟨Z2212,(R Z6627 u58 58),Z2212,Z2212⟩,⟨Z3208,(R (R Z7169 u58 58) u110 110),Z3208,Z3208⟩⟩,⟨⟨(R u86 Z281 86),Z4512,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1400,(R (R Z5440 u87 87) u120 120),Z1400,Z1400⟩,⟨(R u49 Z2516 49),(R Z6820 u68 68),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3418,Z7284,Z3418,Z3418⟩⟩,⟨⟨Z585,(R Z4726 u120 120),Z585,Z585⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5550 u36 36) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2707 49),Z6915,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3661,Z7578,Z3661,Z3661⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4901 u72 72) u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1932,(R Z5753 u36 36),Z1932,Z1932⟩,⟨(R u63 Z3025 63),Z7043,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3886,Z7703,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4346 u87 87),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1245,(R (R Z5104 u90 90) u96 96),Z1245,Z1245⟩,⟨(R u112 Z2273 112),(R Z6725 u68 68),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u63 Z3239 63),(R Z7201 u58 58),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z406,(R Z4553 u36 36),Z406,Z406⟩,⟨Z1464,(R (R Z5463 u87 87) u96 96),Z1464,Z1464⟩,⟨(R u113 Z2540 113),(R Z6842 u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3491,(R Z7339 u110 110),Z3491,Z3491⟩⟩,⟨⟨(R Z616 u68 68),(R Z4750 u72 72),(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R Z1786 u36 36),(R (R Z5584 u90 90) u120 120),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2775 u22 22),Z6972,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3724,(R Z7628 u110 110),Z3724,Z3724⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4956 u36 36) u87 87),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z5781 u36 36),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R Z3093 u58 58),(R Z7081 u58 58),(R Z3093 u58 58),(R Z3093 u58 58)⟩,⟨(R (R Z4012 u36 36) u72 72),(R (R Z7729 u58 58) u110 110),(R (R Z4012 u36 36) u72 72),(R (R Z4012 u36 36) u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4422,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1294,Z5137,Z1294,Z1294⟩,⟨Z2318,(R (R Z6747 u58 58) u68 68),Z2318,Z2318⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7236,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z459,Z4592,Z459,Z459⟩,⟨Z1503,(R (R Z5500 u87 87) u120 120),Z1503,Z1503⟩,⟨Z2593,(R (R Z6873 u58 58) u68 68),Z2593,Z2593⟩,⟨Z3555,(R Z7393 u110 110),Z3555,Z3555⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4815 u72 72) u90 90) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1847,(R (R Z5653 u36 36) u96 96),Z1847,Z1847⟩,⟨(R u127 Z2846 127),Z6996,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3795,Z7646,Z3795,Z3795⟩⟩,⟨⟨(R Z888 u20 20),(R Z4978 u90 90),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u40 Z2034 40),Z5827,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z3114,Z7118,Z3114,Z3114⟩,⟨Z4074,(R Z7762 u58 58),Z4074,Z4074⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4470 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1363,(R Z5162 u120 120),Z1363,Z1363⟩,⟨(R u42 Z2366 42),(R Z6768 u68 68),(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨Z3322,Z7255,Z3322,Z3322⟩⟩,⟨⟨(R u15 Z519 15),Z4648,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5530 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2652,(R Z6897 u110 110),Z2652,Z2652⟩,⟨Z3615,Z7450,Z3615,Z3615⟩⟩,⟨⟨Z709,(R (R Z4858 u72 72) u96 96),Z709,Z709⟩,⟨Z1901,(R (R Z5716 u36 36) u96 96),Z1901,Z1901⟩,⟨(R u113 Z2953 113),(R Z7026 u58 58),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3863,Z7680,Z3863,Z3863⟩⟩,⟨⟨(R u88 (R u84 Z1009 84) 88),(R Z5012 u36 36),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R u42 Z2137 42),Z6149,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u127 Z3153 127),Z7143,(R u127 Z3153 127),(R u127 Z3153 127)⟩,⟨Z4118,Z7794,Z4118,Z4118⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4138,(R Z7807 u58 58),(R u1 Z8 1)⟩,⟨(R Z1048 u22 22),(R Z5019 u36 36),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u42 Z2145 42),(R Z6231 u58 58),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u127 Z3165 127),(R Z7151 u58 58),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4480,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1381,(R Z5169 u120 120),Z1381,Z1381⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6806 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3352,(R Z7264 u58 58),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z545 79),Z4686,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5536 u90 90) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6902,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3632,(R Z7483 u110 110),Z3632,Z3632⟩⟩,⟨⟨(R Z721 u110 110),(R (R (R Z4865 u36 36) u72 72) u120 120),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1920,(R Z5723 u96 96),Z1920,Z1920⟩,⟨Z3002,(R Z7031 u110 110),Z3002,Z3002⟩,⟨Z3874,(R Z7686 u58 58),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4186,(R Z7844 u110 110),(R u65 Z32 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z5088 u87 87) u90 90),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R Z2236 u111 111),(R (R Z6699 u58 58) u110 110),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3224 u110 110),Z7178,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4524 u96 96),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1410,(R Z5449 u87 87),Z1410,Z1410⟩,⟨(R u113 Z2527 113),(R Z6826 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3445,(R (R Z7289 u58 58) u110 110),Z3445,Z3445⟩⟩,⟨⟨Z590,(R (R Z4737 u72 72) u90 90),Z590,Z590⟩,⟨(R Z1735 u36 36),(R Z5557 u90 90),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2733 113),(R Z6928 u110 110),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3690,Z7586,Z3690,Z3690⟩⟩,⟨⟨(R u79 Z747 79),Z4909,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u40 Z1937 40),(R Z5760 u36 36),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u127 Z3050 127),Z7050,(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨(R Z3963 u120 120),Z7709,(R Z3963 u120 120),(R Z3963 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4368 u87 87),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1277,(R Z5110 u90 90),Z1277,Z1277⟩,⟨Z2278,(R (R Z6730 u58 58) u68 68),Z2278,Z2278⟩,⟨(R u63 Z3247 63),(R Z7223 u110 110),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4570 u36 36),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1478,(R (R Z5471 u36 36) u87 87),Z1478,Z1478⟩,⟨(R u49 Z2547 49),(R (R Z6847 u58 58) u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3500,(R Z7352 u58 58),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z630 15),(R Z4759 u72 72),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1797,(R Z5600 u96 96),Z1797,Z1797⟩,⟨(R u86 Z2788 86),Z6980,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3738,Z7633,Z3738,Z3738⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4965 u87 87),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1976 u104 104) u110 110),Z5795,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z3099,Z7105,Z3099,Z3099⟩,⟨(R Z4030 u72 72),(R Z7740 u58 58),(R Z4030 u72 72),(R Z4030 u72 72)⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4434,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1305,(R Z5146 u96 96),Z1305,Z1305⟩,⟨(R (R Z2343 u110 110) u111 111),(R Z6754 u68 68),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨(R u63 Z3269 63),Z7242,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z480,(R Z4612 u120 120),Z480,Z480⟩,⟨Z1512,(R (R Z5510 u90 90) u96 96),Z1512,Z1512⟩,⟨(R u113 Z2621 113),(R (R (R Z6880 u58 58) u68 68) u110 110),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3585,(R Z7422 u58 58),Z3585,Z3585⟩⟩,⟨⟨Z689,(R (R (R Z4823 u72 72) u90 90) u120 120),Z689,Z689⟩,⟨(R Z1868 u68 68),(R Z5662 u96 96),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u40 Z2871 40),(R Z7005 u110 110),(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3813,(R Z7651 u58 58),Z3813,Z3813⟩⟩,⟨⟨Z934,(R Z4988 u120 120),Z934,Z934⟩,⟨(R u40 (R Z2053 u36 36) 40),(R Z5836 u120 120),(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,⟨Z3121,Z7125,Z3121,Z3121⟩,⟨Z4086,(R Z7767 u58 58),Z4086,Z4086⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4150 u36 36),(R (R Z7814 u58 58) u110 110),(R u65 Z20 65)⟩,⟨(R u88 (R u86 Z1103 86) 88),(R Z5026 u120 120),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R u42 Z2154 42),Z6451,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z3197,Z7161,Z3197,Z3197⟩⟩,⟨⟨Z262,Z4492,Z262,Z262⟩,⟨Z1390,Z5181,Z1390,Z1390⟩,⟨(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112),(R Z6813 u68 68),(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112)⟩,⟨Z3372,(R Z7271 u58 58),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z556 79),(R Z4698 u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1630 u24 24),(R (R Z5541 u90 90) u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u84 Z2683 84),Z6907,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3641,Z7567,Z3641,Z3641⟩⟩,⟨⟨(R u15 Z727 15),(R Z4871 u72 72),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u40 Z1925 40),(R (R Z5729 u96 96) u120 120),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z7035 u58 58),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,⟨Z3879,(R Z7693 u110 110),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4322 u87 87),(R Z7848 u58 58),(R u1 Z37 1)⟩,⟨Z1142,(R Z5094 u87 87),Z1142,Z1142⟩,⟨(R Z2241 u111 111),(R Z6713 u68 68),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3228 u110 110),(R Z7187 u58 58),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4536 u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u84 Z1428 84),(R (R (R Z5454 u36 36) u87 87) u96 96),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2531 113),(R Z6830 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3458,(R Z7306 u58 58),Z3458,Z3458⟩⟩,⟨⟨Z603,(R (R Z4741 u36 36) u72 72),Z603,Z603⟩,⟨Z1757,(R Z5564 u90 90),Z1757,Z1757⟩,⟨(R u113 Z2745 113),Z6960,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3697,Z7594,Z3697,Z3697⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4913,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1941,(R Z5766 u36 36),Z1941,Z1941⟩,⟨(R u127 Z3061 127),Z7056,(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨(R (R Z3990 u72 72) u87 87),(R Z7722 u58 58),(R (R Z3990 u72 72) u87 87),(R (R Z3990 u72 72) u87 87)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4384 u36 36) u90 90),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1285 u90 90),(R Z5116 u96 96),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2288,(R Z6735 u68 68),Z2288,Z2288⟩,⟨(R u127 Z3252 127),Z7227,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4580 u36 36) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1494,(R (R Z5478 u87 87) u120 120),Z1494,Z1494⟩,⟨(R u113 Z2569 113),(R Z6858 u68 68),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3517,(R Z7361 u58 58),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4802 u72 72) u87 87) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1809,(R Z5611 u36 36),Z1809,Z1809⟩,⟨(R u86 Z2798 86),Z6987,(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3763,Z7638,Z3763,Z3763⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z4969 u36 36) u90 90),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2016,Z5809,Z2016,Z2016⟩,⟨Z3107,Z7110,Z3107,Z3107⟩,⟨(R Z4042 u72 72),(R Z7755 u110 110),(R Z4042 u72 72),(R Z4042 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4446,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1341,(R Z5151 u36 36),Z1341,Z1341⟩,⟨(R u42 Z2353 42),(R Z6759 u68 68),(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7246,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R Z507 u106 106),Z4620,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R Z1521 u22 22),(R (R Z5518 u90 90) u120 120),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u113 Z2632 113),Z6884,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3594,(R Z7433 u58 58),Z3594,Z3594⟩⟩,⟨⟨Z694,(R (R Z4828 u36 36) u72 72),Z694,Z694⟩,⟨Z1873,(R Z5671 u36 36),Z1873,Z1873⟩,⟨(R u49 Z2930 49),Z7010,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3830,Z7665,Z3830,Z3830⟩⟩,⟨⟨(R u84 Z952 84),(R (R Z5002 u36 36) u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2109,(R Z5861 u120 120),Z2109,Z2109⟩,⟨(R u63 Z3125 63),Z7131,(R u63 Z3125 63),(R u63 Z3125 63)⟩,⟨Z4098,Z7774,Z4098,Z4098⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4160,Z7835,(R u65 Z24 65)⟩,⟨(R u86 Z1108 86),(R Z5033 u120 120),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2191,Z6563,Z2191,Z2191⟩,⟨Z3201,(R Z7166 u58 58),Z3201,Z3201⟩⟩,⟨⟨(R Z271 u22 22),(R Z4504 u120 120),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1395,(R (R Z5429 u87 87) u90 90),Z1395,Z1395⟩,⟨(R u49 Z2512 49),(R (R Z6817 u58 58) u68 68),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3380,Z7281,Z3380,Z3380⟩⟩,⟨⟨Z579,Z4708,Z579,Z579⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5546 u36 36) u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u84 Z2693 84),Z6912,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3647,Z7575,Z3647,Z3647⟩⟩,⟨⟨(R u15 Z733 15),(R Z4881 u72 72),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1929,(R Z5741 u96 96),Z1929,Z1929⟩,⟨(R u63 Z3019 63),Z7040,(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3883,Z7697,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4334 u87 87),(R Z7852 u58 58),(R u1 Z41 1)⟩,⟨Z1236,(R Z5101 u87 87),Z1236,Z1236⟩,⟨Z2252,(R Z6720 u68 68),Z2252,Z2252⟩,⟨(R u63 Z3235 63),(R Z7198 u110 110),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u40 Z360 40),(R Z4548 u96 96),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R Z5459 u87 87) u96 96),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u113 Z2536 113),(R Z6836 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3467,(R Z7331 u58 58),Z3467,Z3467⟩⟩,⟨⟨(R Z613 u68 68),(R Z4746 u72 72),(R Z613 u68 68),(R Z613 u68 68)⟩,⟨(R Z1762 u106 106),(R Z5575 u90 90),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2764,Z6969,Z2764,Z2764⟩,⟨Z3718,(R Z7608 u110 110),Z3718,Z3718⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4952 u87 87) u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1956,(R Z5777 u36 36),Z1956,Z1956⟩,⟨Z3079,(R Z7067 u58 58),Z3079,Z3079⟩,⟨(R (R Z4006 u72 72) u96 96),(R Z7726 u58 58),(R (R Z4006 u72 72) u96 96),(R (R Z4006 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4410 u90 90) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1290,(R Z5128 u36 36),Z1290,Z1290⟩,⟨Z2301,(R (R Z6744 u68 68) u110 110),Z2301,Z2301⟩,⟨(R u127 Z3257 127),Z7233,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4586 u36 36),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1499,(R Z5494 u87 87),Z1499,Z1499⟩,⟨(R u113 Z2575 113),(R Z6869 u68 68),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3540,Z7390,Z3540,Z3540⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4811 u72 72) u87 87),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1815,Z5623,Z1815,Z1815⟩,⟨(R u63 Z2814 63),(R Z6991 u58 58),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3774,(R Z7642 u58 58),Z3774,Z3774⟩⟩,⟨⟨Z864,(R Z4974 u90 90),Z864,Z864⟩,⟨(R (R Z2027 u104 104) u111 111),Z5823,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z3111,Z7115,Z3111,Z3111⟩,⟨(R Z4062 u87 87),(R Z7759 u110 110),(R Z4062 u87 87),(R Z4062 u87 87)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4464,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1355,(R Z5156 u36 36),Z1355,Z1355⟩,⟨Z2357,(R (R Z6763 u58 58) u68 68),Z2357,Z2357⟩,⟨Z3319,Z7252,Z3319,Z3319⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z4640 u120 120),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1536,(R Z5523 u90 90),Z1536,Z1536⟩,⟨(R u113 Z2636 113),Z6890,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3602,(R Z7443 u58 58),Z3602,Z3602⟩⟩,⟨⟨Z702,(R (R Z4850 u72 72) u96 96),Z702,Z702⟩,⟨Z1896,(R (R Z5712 u36 36) u96 96),Z1896,Z1896⟩,⟨(R u113 Z2946 113),(R Z7023 u110 110),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3859,(R Z7677 u58 58),Z3859,Z3859⟩⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),(R (R Z5009 u96 96) u120 120),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z2133 u106 106),(R Z6087 u110 110),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3140 63),Z7135,(R u63 Z3140 63),(R u63 Z3140 63)⟩,⟨(R Z4112 u120 120),(R Z7791 u110 110),(R Z4112 u120 120),(R Z4112 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4172,(R (R Z7839 u58 58) u110 110),(R u65 Z28 65)⟩,⟨(R u88 (R u86 Z1114 86) 88),(R Z5044 u120 120),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨Z2214,(R Z6671 u58 58),Z2214,Z2214⟩,⟨Z3210,Z7170,Z3210,Z3210⟩⟩,⟨⟨(R u86 Z283 86),(R (R Z4514 u36 36) u96 96),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1401,(R (R Z5443 u87 87) u96 96),Z1401,Z1401⟩,⟨(R u49 Z2518 49),(R Z6821 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3432,Z7285,Z3432,Z3432⟩⟩,⟨⟨Z586,(R Z4728 u120 120),Z586,Z586⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5551 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2719 49),(R Z6916 u58 58),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3663,Z7582,Z3663,Z3663⟩⟩,⟨⟨(R u79 Z742 79),(R Z4903 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1933,(R Z5755 u36 36),Z1933,Z1933⟩,⟨(R u63 Z3030 63),Z7044,(R u63 Z3030 63),(R u63 Z3030 63)⟩,⟨(R Z3895 u72 72),(R Z7704 u58 58),(R Z3895 u72 72),(R Z3895 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4350 u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1260,(R (R Z5105 u36 36) u90 90),Z1260,Z1260⟩,⟨(R u112 Z2274 112),(R Z6726 u68 68),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u63 Z3240 63),Z7215,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4554 u36 36),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1465,(R (R Z5464 u36 36) u87 87),Z1465,Z1465⟩,⟨Z2541,(R Z6843 u68 68),Z2541,Z2541⟩,⟨Z3493,(R Z7342 u58 58),Z3493,Z3493⟩⟩,⟨⟨(R Z617 u68 68),(R (R Z4753 u72 72) u87 87),(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R Z1787 u36 36),(R (R Z5585 u90 90) u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2776 u22 22),Z6974,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3729,(R (R Z7629 u58 58) u110 110),Z3729,Z3729⟩⟩,⟨⟨(R u79 Z785 79),(R Z4958 u87 87),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z5782 u36 36),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R Z3094 u58 58),Z7096,(R Z3094 u58 58),(R Z3094 u58 58)⟩,⟨(R Z4014 u72 72),Z7730,(R Z4014 u72 72),(R Z4014 u72 72)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4426 u96 96),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1296,(R (R Z5138 u36 36) u96 96),Z1296,Z1296⟩,⟨Z2319,(R Z6748 u68 68),Z2319,Z2319⟩,⟨Z3264,(R Z7237 u58 58),Z3264,Z3264⟩⟩,⟨⟨Z471,Z4600,Z471,Z471⟩,⟨Z1504,(R Z5501 u87 87),Z1504,Z1504⟩,⟨(R u49 Z2597 49),(R (R Z6874 u68 68) u110 110),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3563,(R (R Z7394 u58 58) u110 110),Z3563,Z3563⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4816 u36 36) u72 72) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1852,(R Z5654 u96 96),Z1852,Z1852⟩,⟨(R u127 Z2849 127),(R Z6997 u110 110),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3799,Z7647,Z3799,Z3799⟩⟩,⟨⟨(R Z889 u22 22),(R Z4980 u96 96),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u40 Z2040 40),(R Z5829 u120 120),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3116,Z7119,Z3116,Z3116⟩,⟨(R Z4078 u96 96),(R Z7763 u110 110),(R Z4078 u96 96),(R Z4078 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4472 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1364,Z5163,Z1364,Z1364⟩,⟨(R u42 Z2367 42),(R Z6781 u68 68),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3325,(R Z7256 u58 58),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z531 15),Z4674,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5531 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2658,Z6898,Z2658,Z2658⟩,⟨Z3616,(R Z7457 u110 110),Z3616,Z3616⟩⟩,⟨⟨Z714,(R (R Z4859 u36 36) u72 72),Z714,Z714⟩,⟨Z1906,(R Z5717 u96 96),Z1906,Z1906⟩,⟨(R u113 Z2955 113),(R Z7027 u110 110),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3864,(R Z7681 u58 58),Z3864,Z3864⟩⟩,⟨⟨(R u88 (R u84 Z1014 84) 88),(R Z5013 u36 36),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u42 Z2138 42),(R Z6155 u110 110),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u127 Z3154 127),(R Z7144 u58 58),(R u127 Z3154 127),(R u127 Z3154 127)⟩,⟨Z4120,(R Z7795 u58 58),Z4120,Z4120⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28481 ok28481)
