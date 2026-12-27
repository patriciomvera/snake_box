import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s27996 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 108859436351524) (lf 57349)) (node (lf 12282290311) (lf 819734300642869264) (lf 12282290311) (lf 12282290311)) (node (lf 120410416439435) (lf 9150666023434607001652) (lf 120410416439435) (lf 120410416439435)) (node (lf 7852679219) (lf 122608834625604) (lf 7852679219) (lf 7852679219))) (node (node (lf 11476770955) (lf 107212584779800) (lf 1062950674377506872) (lf 11476770955)) (node (lf 63225878470707) (lf 1008889885857513496) (lf 63225878470707) (lf 63225878470707)) (node (lf 1843415) (lf 9150512912042392404040) (lf 1843415) (lf 1843415)) (node (lf 2072701) (lf 129749620129800) (lf 2072701) (lf 2072701))) (node (node (lf 1237015) (lf 837765199141748782) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 819740898383806492) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925351) (lf 129749620613128) (lf 1925351) (lf 1925351)) (node (lf 3285391) (lf 747674508521160716) (lf 3285391) (lf 3285391))) (node (node (lf 270351) (lf 927851487487967304) (lf 270351) (lf 270351)) (node (lf 103916399665309) (lf 131948912050220) (lf 103916399665309) (lf 103916399665309)) (node (lf 7315742795) (lf 12818350116) (lf 7315742795) (lf 7315742795)) (node (lf 3506491) (lf 1062947375842476052) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597575) (lf 107212852977692) (lf 7305757421183091310630) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 819734301314039824) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7315431437) (lf 8265105215404137693238) (lf 7315431437) (lf 7315431437)) (node (lf 8121147495) (lf 14966227012) (lf 8121147495) (lf 8121147495))) (node (node (lf 702640716170477700) (lf 878301993364799516) (lf 909830486607085628) (lf 702640716170477700)) (node (lf 33538930286643) (lf 8855256894083166552088) (lf 33538930286643) (lf 33538930286643)) (node (lf 16711753881) (lf 8265123242996786741326) (lf 16711753881) (lf 16711753881)) (node (lf 16980484285) (lf 891813885987192840) (lf 16980484285) (lf 16980484285))) (node (node (lf 1253401) (lf 1135002774548742190) (lf 1253401) (lf 1253401)) (node (lf 136901614297269) (lf 1116978477548437532) (lf 136901614297269) (lf 136901614297269)) (node (lf 7315693637) (lf 860290892316508172) (lf 7315693637) (lf 7315693637)) (node (lf 3277077) (lf 7305739392490930634764) (lf 3277077) (lf 3277077))) (node (node (lf 1564827) (lf 1008919577168183374) (lf 1564827) (lf 1564827)) (node (lf 1564847) (lf 1117015860944044076) (lf 1564847) (lf 1564847)) (node (lf 68727060930605) (lf 7785406500) (lf 68727060930605) (lf 68727060930605)) (node (lf 3260743) (lf 129749620391956) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630814725) (lf 810737552788455440) (lf 828755797709619242) (lf 4630814725)) (node (lf 59927477723173) (lf 8265042144118633463824) (lf 59927477723173) (lf 59927477723173)) (node (lf 647185) (lf 9298059835337991585850) (lf 647185) (lf 647185)) (node (lf 66528440295481) (lf 12818743378) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 9731956871) (lf 1134996726765027356) (lf 8707908146763358076998) (lf 9731956871)) (node (lf 33538661720085) (lf 8855337958876459368472) (lf 33538661720085) (lf 33538661720085)) (node (lf 1794205) (lf 9298276037806919712880) (lf 1794205) (lf 1794205)) (node (lf 2105535) (lf 7785185288) (lf 2105535) (lf 2105535))) (node (node (lf 6107127827) (lf 927848737836482614) (lf 6107127827) (lf 6107127827)) (node (lf 138001394393267) (lf 9298167905236374257692) (lf 138001394393267) (lf 138001394393267)) (node (lf 15638257831) (lf 14965571604) (lf 15638257831) (lf 15638257831)) (node (lf 3522847) (lf 8707754992490189996044) (lf 3522847) (lf 3522847))) (node (node (lf 4362346513) (lf 1135026965952036954) (lf 4362346513) (lf 4362346513)) (node (lf 98531217821735768226848834) (lf 9298059828740921819182) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7584210991) (lf 1062954526560845862) (lf 7584210991) (lf 7584210991)) (node (lf 3359067) (lf 93463052107812) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13745036271621) (lf 1080953530431176720) (lf 846774594265645106) (lf 13745036271621)) (node (lf 11745452175) (lf 9298167898639304491024) (lf 11745452175) (lf 11745452175)) (node (lf 7584096273) (lf 1080977167783411776) (lf 7584096273) (lf 7584096273)) (node (lf 8389615723) (lf 97859890479112) (lf 8389615723) (lf 8389615723))) (node (node (lf 1812111379) (lf 113260637044780) (lf 1812111379) (lf 1812111379)) (node (lf 65424633258023) (lf 85766202294300) (lf 65424633258023) (lf 65424633258023)) (node (lf 1843297) (lf 6375637000) (lf 1843297) (lf 1843297)) (node (lf 8658034785) (lf 1044912086343385100) (lf 8658034785) (lf 8658034785))) (node (node (lf 33537051025429) (lf 1008913531397734458) (lf 33537051025429) (lf 33537051025429)) (node (lf 33539064504365) (lf 100059853537324) (lf 33539064504365) (lf 33539064504365)) (node (lf 132506789404873) (lf 127550328922132) (lf 132506789404873) (lf 132506789404873)) (node (lf 3359023) (lf 846767993437601812) (lf 3359023) (lf 3359023))) (node (node (lf 1400995) (lf 7379382255796850196496) (lf 1400995) (lf 1400995)) (node (lf 57729259987013) (lf 1008905279020466228) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584211049) (lf 105015709040696) (lf 7584211049) (lf 7584211049)) (node (lf 3309929) (lf 101160573141028) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 155655) (lf 3219847) (lf 1062977062656868388) (lf 155655)) (node (lf 1515687) (lf 1008885487811002384) (lf 1515687) (lf 1515687)) (node (lf 1053955576127045770) (lf 900819985864589366) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846315699) (lf 122609103093828) (lf 16846315699) (lf 16846315699))) (node (node (lf 11476885643) (lf 963877532842246168) (lf 8707773031077955321912) (lf 11476885643)) (node (lf 100617462112403) (lf 783709902341521432) (lf 100617462112403) (lf 100617462112403)) (node (lf 15101255881) (lf 8855401035659521736776) (lf 15101255881) (lf 15101255881)) (node (lf 14020102025499227619436) (lf 91264968343560) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 3691175943) (lf 900815593925050414) (lf 3691175943) (lf 3691175943)) (node (lf 35737953558581) (lf 8855256896282189807644) (lf 35737953558581) (lf 35737953558581)) (node (lf 1990891) (lf 14966226952) (lf 1990891) (lf 1990891)) (node (lf 3178761) (lf 6936741460621285212172) (lf 3178761) (lf 3178761))) (node (node (lf 516123) (lf 1008916278633300040) (lf 516123) (lf 516123)) (node (lf 103916332548252) (lf 981894675969933356) (lf 103916332548252) (lf 103916332548252)) (node (lf 16846266603) (lf 122608834625572) (lf 16846266603) (lf 16846266603)) (node (lf 3440961) (lf 909828284765110292) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335443) (lf 107214597963811) (lf 846767997195878438) (lf 1335443)) (node (lf 837765199679471754) (lf 837748699823554576) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 61028197556295) (lf 9150593966940080570422) (lf 61028197556295) (lf 61028197556295)) (node (lf 16712130803) (lf 1044943978019749958) (lf 16712130803) (lf 16712130803))) (node (node (lf 85771370446980) (lf 107212853215260) (lf 909835981346619460) (lf 85771370446980)) (node (lf 33538661834789) (lf 8264979098121896673304) (lf 33538661834789) (lf 33538661834789)) (node (lf 67626072694811) (lf 9150666037728258162766) (lf 67626072694811) (lf 67626072694811)) (node (lf 1056879) (lf 103358656905224) (lf 1056879) (lf 1056879))) (node (node (lf 31338296188949) (lf 927840490224205876) (lf 31338296188949) (lf 31338296188949)) (node (lf 16711622837) (lf 8043681221830785957916) (lf 16711622837) (lf 16711622837)) (node (lf 6778560549) (lf 122604942295052) (lf 6778560549) (lf 6778560549)) (node (lf 3424537) (lf 8707691942095406694412) (lf 3424537) (lf 3424537))) (node (node (lf 1826967) (lf 1117005970372755534) (lf 1826967) (lf 1826967)) (node (lf 11806492703664705601568) (lf 1135043453861691436) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 110016824881924623630630956) (lf 860285396503117862) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3211601) (lf 1062960569982205972) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1543577607) (lf 878304191582781456) (lf 846770196219133994) (lf 1543577607)) (node (lf 11068532865973856059428) (lf 7896134284241535614992) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 7584096335) (lf 9150593969139103825978) (lf 7584096335) (lf 7584096335)) (node (lf 13872528070710259515448) (lf 1062977070374420584) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 11745222791) (lf 98966985670700) (lf 11745222791) (lf 11745222791)) (node (lf 103916265447603) (lf 8855364980474223640600) (lf 103916265447603) (lf 103916265447603)) (node (lf 16980385949) (lf 14965792804) (lf 16980385949) (lf 16980385949)) (node (lf 2023663) (lf 108859436351496) (lf 2023663) (lf 2023663))) (node (node (lf 10537361555) (lf 1008913531129298998) (lf 10537361555) (lf 10537361555)) (node (lf 138001260109995) (lf 819750793317302316) (lf 138001260109995) (lf 138001260109995)) (node (lf 16577781927) (lf 105015708942356) (lf 16577781927) (lf 16577781927)) (node (lf 3260709) (lf 1062926485658894348) (lf 3260709) (lf 3260709))) (node (node (lf 10805813393) (lf 1117015863829921888) (lf 10805813393) (lf 10805813393)) (node (lf 118211393167559) (lf 6863008549512073887796) (lf 118211393167559) (lf 118211393167559)) (node (lf 110620845065368920025317422) (lf 860285396771553322) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3408225) (lf 1062942977795899428) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9740205138888510980100) (lf 1134996725959720976) (lf 909824989048946738) (lf 9740205138888510980100)) (node (lf 96218744414351) (lf 6641530511643681980440) (lf 96218744414351) (lf 96218744414351)) (node (lf 12470512451469747699730) (lf 1008926169741606976) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8255266875) (lf 127550328307720) (lf 8255266875) (lf 8255266875))) (node (node (lf 5570453523) (lf 123156241842220) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407757334) (lf 1080949679992438812) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 17248821409) (lf 122607894986760) (lf 17248821409) (lf 17248821409)) (node (lf 8657838145) (lf 765688905285795852) (lf 8657838145) (lf 8657838145))) (node (node (lf 10478020867438799962124) (lf 109962102112320) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 68723570860077) (lf 1080963973643681836) (lf 68723570860077) (lf 68723570860077)) (node (lf 136905372803301) (lf 12818743316) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522863) (lf 828755793682972692) (lf 3522863) (lf 3522863))) (node (node (lf 10773132750418740527108) (lf 8855121781696298680336) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729259986953) (lf 7600959377255090946100) (lf 57729259986953) (lf 57729259986953)) (node (lf 13577380161132323242088) (lf 122607895199800) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3375473) (lf 103358656905252) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1106053) (lf 3506557) (lf 6789167522324991524902) (lf 1106053)) (node (lf 1400875) (lf 7379481334988652527632) (lf 1400875) (lf 1400875)) (node (lf 893003) (lf 1080963973643763766) (lf 893003) (lf 893003)) (node (lf 68727597867109) (lf 127556167467076) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 24740152582155) (lf 1116982327987077144) (lf 909830483788464188) (lf 24740152582155)) (node (lf 102816619585683) (lf 7379508360984463310872) (lf 102816619585683) (lf 102816619585683)) (node (lf 1843401) (lf 8855446071655795523656) (lf 1843401) (lf 1843401)) (node (lf 14020088513050675347516) (lf 93463052107784) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12282175639) (lf 963865988708352046) (lf 12282175639) (lf 12282175639)) (node (lf 66524816023607) (lf 8264979100320919928860) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990819) (lf 105012755988492) (lf 1990819) (lf 1990819)) (node (lf 3326217) (lf 8560054939110678544396) (lf 3326217) (lf 3326217))) (node (node (lf 86441664369572614215221262) (lf 1080973869248479299) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 138551150149788) (lf 1135017065582231596) (lf 138551150149788) (lf 138551150149788)) (node (lf 16040943787) (lf 12818464804) (lf 16040943787) (lf 16040943787)) (node (lf 3547567) (lf 909830483788398612) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 734170311808974864) (lf 1062940778772971558) (lf 872488965)) (node (lf 8633913991695749628042) (lf 900799095143661584) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1071978770998051014) (lf 1008908577555349562) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577880279) (lf 122608835002438) (lf 16577880279) (lf 16577880279))) (node (node (lf 3154255887) (lf 927848736091652124) (lf 108859436351556) (lf 3154255887)) (node (lf 64324987412517) (lf 981868287690801176) (lf 64324987412517) (lf 64324987412517)) (node (lf 16846119115) (lf 9150593984532266614870) (lf 16846119115) (lf 16846119115)) (node (lf 974959) (lf 1044938474622779400) (lf 974959) (lf 974959))) (node (node (lf 10330428900450345598984) (lf 1008913530995081268) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 33539064487979) (lf 9298059818845317169180) (lf 33539064487979) (lf 33539064487979)) (node (lf 7449944167) (lf 76972189958156) (lf 7449944167) (lf 7449944167)) (node (lf 3440925) (lf 8560136003903971360780) (lf 3440925) (lf 3440925))) (node (node (lf 1318945) (lf 1008923975214694486) (lf 1318945) (lf 1318945)) (node (lf 581699) (lf 8264952088618760306734) (lf 581699) (lf 581699)) (node (lf 1135039063399416036) (lf 1004406082137194534) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3195219) (lf 129750157590548) (lf 3195219) (lf 3195219)))) (node (node (node (lf 4765048839) (lf 900827137522073616) (lf 8560181056392919564330) (lf 4765048839)) (node (lf 25841409253391) (lf 9298086833846011674640) (lf 25841409253391) (lf 25841409253391)) (node (lf 925769) (lf 927851479636181056) (lf 925769) (lf 925769)) (node (lf 16712130793) (lf 76968229961736) (lf 16712130793) (lf 16712130793))) (node (node (lf 1140973577) (lf 100060054863916) (lf 1140973577) (lf 1140973577)) (node (lf 12349513906) (lf 8855419023669752184856) (lf 12349513906) (lf 12349513906)) (node (lf 794719) (lf 12818571332) (lf 794719) (lf 794719)) (node (lf 1958079) (lf 129750157590536) (lf 1958079) (lf 1958079))) (node (node (lf 12550627475) (lf 1135007172595253302) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150620029082) (lf 819754091852234796) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66528037642343) (lf 12818350100) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211559) (lf 103358119837716) (lf 3211559) (lf 3211559))) (node (node (lf 15100813457) (lf 1117024662070427760) (lf 15100813457) (lf 15100813457)) (node (lf 118211393151111) (lf 9150404814656219037748) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943823) (lf 105014769909802) (lf 16040943823) (lf 16040943823)) (node (lf 3539297) (lf 97861098684452) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1138699) (lf 83567380365336) (lf 7305757431078695960632) (lf 1138699)) (node (lf 1433745) (lf 8264843990133075312664) (lf 1433745) (lf 1433745)) (node (lf 47834326425623) (lf 1080987063388209216) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980599003) (lf 93461307228168) (lf 16980599003) (lf 16980599003))) (node (node (lf 29138736029715) (lf 136350381572140) (lf 29138736029715) (lf 29138736029715)) (node (lf 101717107859607) (lf 8264925057125391384604) (lf 101717107859607) (lf 101717107859607)) (node (lf 843843) (lf 108864469516296) (lf 843843) (lf 843843)) (node (lf 17249018097) (lf 891789696731217932) (lf 17249018097) (lf 17249018097))) (node (node (lf 10537361549) (lf 119857706909760) (lf 10537361549) (lf 10537361549)) (node (lf 68723839311925) (lf 900822184887795756) (lf 68723839311925) (lf 68723839311925)) (node (lf 15638241481) (lf 122606686879780) (lf 15638241481) (lf 15638241481)) (node (lf 3359031) (lf 1062942977795899412) (lf 3359031) (lf 3359031))) (node (node (lf 1368103) (lf 6862891436130552741904) (lf 1368103) (lf 1368103)) (node (lf 7047028745) (lf 9150485879449511854132) (lf 7047028745) (lf 7047028745)) (node (lf 141303419347177) (lf 103360468910140) (lf 141303419347177) (lf 141303419347177)) (node (lf 3178869) (lf 103361878130724) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 801732000922091558) (lf 1597573)) (node (lf 32438613270539) (lf 7379508356586416799760) (lf 32438613270539) (lf 32438613270539)) (node (lf 7315480589) (lf 8855337975369133785142) (lf 7315480589) (lf 7315480589)) (node (lf 13724936101522781798452) (lf 129749620613188) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 24740957888517) (lf 89620667007004) (lf 8560181066288524214332) (lf 24740957888517)) (node (lf 8929043885775664726162) (lf 819738699360550936) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1646745) (lf 9298239987019668127816) (lf 1646745) (lf 1646745)) (node (lf 16980598973) (lf 846774590507466760) (lf 16980598973) (lf 16980598973))) (node (node (lf 12282159239) (lf 1080959579020197934) (lf 12282159239) (lf 12282159239)) (node (lf 66524279119897) (lf 900805692213428252) (lf 66524279119897) (lf 66524279119897)) (node (lf 7852597349) (lf 860280996711710732) (lf 7852597349) (lf 7852597349)) (node (lf 3457297) (lf 8560090967907697573900) (lf 3457297) (lf 3457297))) (node (node (lf 1564833) (lf 1135017070347386952) (lf 1564833) (lf 1564833)) (node (lf 516151) (lf 1080981565829988396) (lf 516151) (lf 516151)) (node (lf 9224444023324234301610) (lf 129755190755364) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3293509) (lf 103361878130708) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1409392645) (lf 89619861700624) (lf 801734199945347114) (lf 1409392645)) (node (lf 33538124898317) (lf 1116971880478670864) (lf 33538124898317) (lf 33538124898317)) (node (lf 8781650092016033906830) (lf 8043681238323460374586) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577650871) (lf 111063493148746) (lf 16577650871) (lf 16577650871))) (node (node (lf 3154239495) (lf 1008913529384468508) (lf 129749620506692) (lf 3154239495)) (node (lf 64325524332597) (lf 7600959361861928157208) (lf 64325524332597) (lf 64325524332597)) (node (lf 1843419) (lf 9150666044325327929434) (lf 1843419) (lf 1843419)) (node (lf 2105595) (lf 111055641018376) (lf 2105595) (lf 2105595))) (node (node (lf 1269787) (lf 1135014320561684532) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 8265123215508996046876) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6912794663) (lf 1062926485121916940) (lf 6912794663) (lf 6912794663)) (node (lf 3408159) (lf 76971317428236) (lf 3408159) (lf 3408159))) (node (node (lf 6509830173) (lf 1008926174237950042) (lf 6509830173) (lf 6509830173)) (node (lf 1663171) (lf 1116988373153087534) (lf 1663171) (lf 1663171)) (node (lf 138554573168868) (lf 105014501195814) (lf 138554573168868) (lf 138554573168868)) (node (lf 3359063) (lf 1044926379994693668) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13355901063) (lf 963877532305375248) (lf 6936804531906789441586) (lf 13355901063)) (node (lf 11142328850567594852390) (lf 8265123208911926280208) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 925713) (lf 1080973869248479296) (lf 925713) (lf 925713)) (node (lf 16712016057) (lf 76970377445384) (lf 16712016057) (lf 16712016057))) (node (node (lf 10805715085) (lf 10939269164) (lf 10805715085) (lf 10805715085)) (node (lf 31339772796967) (lf 9150666008041444212760) (lf 31339772796967) (lf 31339772796967)) (node (lf 1843423) (lf 122604941836296) (lf 1843423) (lf 1843423)) (node (lf 8658067569) (lf 828739301008375820) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698373275) (lf 900827140340645946) (lf 14698373275) (lf 14698373275)) (node (lf 35738222026805) (lf 1008905279020367916) (lf 35738222026805) (lf 35738222026805)) (node (lf 13282196222757368004680) (lf 122609103093780) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3162411) (lf 127550328438804) (lf 3162411) (lf 3162411))) (node (node (lf 319523) (lf 5756068777307456864272) (lf 319523) (lf 319523)) (node (lf 8486466154191170060422) (lf 8855274923874838855732) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040714415) (lf 105015306502194) (lf 16040714415) (lf 16040714415)) (node (lf 3309923) (lf 97864319909924) (lf 3309923) (lf 3309923)))) (node (node (node (lf 5033287691) (lf 878300893584719896) (lf 891813885987291192) (lf 5033287691)) (node (lf 16107552912) (lf 819738698689380376) (lf 16107552912) (lf 16107552912)) (node (lf 14430036119) (lf 1135039055815114816) (lf 14430036119) (lf 14430036119)) (node (lf 16846250203) (lf 4563697672) (lf 16846250203) (lf 16846250203))) (node (node (lf 10182836931263069331474) (lf 138551552344108) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 135801968418967) (lf 7379508363183486566428) (lf 135801968418967) (lf 135801968418967)) (node (lf 1925349) (lf 12818464776) (lf 1925349) (lf 1925349)) (node (lf 3162371) (lf 1062926485121433612) (lf 3162371) (lf 3162371))) (node (node (lf 12684894365) (lf 136350381572160) (lf 12684894365) (lf 12684894365)) (node (lf 33538661785629) (lf 1135009369000722476) (lf 33538661785629) (lf 33538661785629)) (node (lf 16712016073) (lf 105015708942372) (lf 16712016073) (lf 16712016073)) (node (lf 3359035) (lf 97861098684436) (lf 3359035) (lf 3359035))) (node (node (lf 10847144912193109418018) (lf 8264843985735028801552) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 6107553867) (lf 8265123228703135580212) (lf 6107553867) (lf 6107553867)) (node (lf 1153054011731837160) (lf 105015977869372) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3252619) (lf 129749620391972) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 155653) (lf 3506553) (lf 1044946171204288548) (lf 155653)) (node (lf 15503646887) (lf 79169132527632) (lf 15503646887) (lf 15503646887)) (node (lf 129206509461643) (lf 837769590544482358) (lf 129206509461643) (lf 129206509461643)) (node (lf 7986896979) (lf 111055641018431) (lf 7986896979) (lf 7986896979))) (node (node (lf 13624254603) (lf 900827138058944536) (lf 101162854940728) (lf 13624254603)) (node (lf 92487031301390908245950482) (lf 1080947480969183256) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1761481) (lf 9298086864632337252424) (lf 1761481) (lf 1761481)) (node (lf 68727732084845) (lf 7784923144) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1677910035) (lf 878304193596047406) (lf 1677910035) (lf 1677910035)) (node (lf 9076653869361651826838) (lf 7379517370382741323804) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990887) (lf 129757338238984) (lf 1990887) (lf 1990887)) (node (lf 3293443) (lf 8707610877302113878028) (lf 3293443) (lf 3293443))) (node (node (lf 778273) (lf 963880284506996808) (lf 778273) (lf 778273)) (node (lf 139100906021045) (lf 136347495432236) (lf 139100906021045) (lf 139100906021045)) (node (lf 7315742763) (lf 6375899172) (lf 7315742763) (lf 7315742763)) (node (lf 3350935) (lf 97864319909908) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 89620667195420) (lf 7453331373773036159014) (lf 1204363)) (node (lf 90068884532266470469812234) (lf 7379517363785671557136) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1695823) (lf 8855401025763917086774) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 1004413780866187334) (lf 8121147479) (lf 8121147479))) (node (node (lf 702640716170477700) (lf 837759151358033948) (lf 8707908141265799938108) (lf 702640716170477700)) (node (lf 31339638579237) (lf 9150404799263056248856) (lf 31339638579237) (lf 31339638579237)) (node (lf 1117015867253129368) (lf 8855446074954330406990) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 1153060609606910140) (lf 1044936275599491080) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 13745439023113) (lf 98966985769012) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416639129) (lf 1134992876326354972) (lf 12416639129) (lf 12416639129)) (node (lf 7315693605) (lf 846753702135431180) (lf 7315693605) (lf 7315693605)) (node (lf 3293461) (lf 7453313345080875483148) (lf 3293461) (lf 3293461))) (node (node (lf 1826971) (lf 1008919579315667022) (lf 1826971) (lf 1826971)) (node (lf 11806208975238779568160) (lf 1135030259721961516) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7584194605) (lf 14966226980) (lf 7584194605) (lf 7584194605)) (node (lf 3293511) (lf 7785185300) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1147013) (lf 878300893047848976) (lf 846770192997908522) (lf 1147013)) (node (lf 59926403915789) (lf 8855337954478412857360) (lf 59926403915789) (lf 59926403915789)) (node (lf 6510207049) (lf 8265123232001670463546) (lf 6510207049) (lf 6510207049)) (node (lf 70926621122665) (lf 7785406546) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 13892722831) (lf 1135014318951071772) (lf 1044943972986585158) (lf 13892722831)) (node (lf 64325524299813) (lf 9150485864056349065240) (lf 64325524299813) (lf 64325524299813)) (node (lf 16980336797) (lf 12818571272) (lf 16980336797) (lf 16980336797)) (node (lf 2056439) (lf 108857154650120) (lf 2056439) (lf 2056439))) (node (node (lf 3959644171) (lf 963877534855512118) (lf 3959644171) (lf 3959644171)) (node (lf 103916399583387) (lf 9150666010240467468316) (lf 103916399583387) (lf 103916399583387)) (node (lf 16040911047) (lf 105014500835348) (lf 16040911047) (lf 16040911047)) (node (lf 3178789) (lf 8560199054298754662412) (lf 3178789) (lf 3178789))) (node (node (lf 6509830161) (lf 1080987063388209187) (lf 6509830161) (lf 6509830161)) (node (lf 98530627489893313900199942) (lf 8855446057362144362542) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449960527) (lf 1062972118746890278) (lf 7449960527) (lf 7449960527)) (node (lf 3490139) (lf 891806189405683748) (lf 3490139) (lf 3490139)))) (node (node (node (lf 40133852274697) (lf 1080971122617221136) (lf 909824986230325298) (lf 40133852274697)) (node (lf 16040452267) (lf 9150666003643397701648) (lf 16040452267) (lf 16040452267)) (node (lf 12396716473472877395984) (lf 1117005965339246656) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 8389615707) (lf 101158828015624) (lf 8389615707) (lf 8389615707))) (node (node (lf 3422724115) (lf 117658683621420) (lf 3422724115) (lf 3422724115)) (node (lf 65424633159703) (lf 900805692213264412) (lf 65424633159703) (lf 65424633159703)) (node (lf 1585337444088922144) (lf 14965571592) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8658034753) (lf 1062926485121302540) (lf 8658034753) (lf 8658034753))) (node (node (lf 33537050976269) (lf 1080966176089964602) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064504349) (lf 900819985864507436) (lf 33539064504349) (lf 33539064504349)) (node (lf 16175145191) (lf 129755190755348) (lf 16175145191) (lf 16175145191)) (node (lf 3408175) (lf 91264028819476) (lf 3408175) (lf 3408175))) (node (node (lf 1466531) (lf 7600743184681767469072) (lf 1466531) (lf 1466531)) (node (lf 40136939708425) (lf 1080962874132135988) (lf 40136939708425) (lf 40136939708425)) (node (lf 70926084186217) (lf 122607895085112) (lf 70926084186217) (lf 70926084186217)) (node (lf 3244397) (lf 1044936275599491108) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 286727) (lf 3375485) (lf 127551134302244) (lf 286727)) (node (lf 1908903) (lf 1080943082922672144) (lf 1908903) (lf 1908903)) (node (lf 1053962173196812426) (lf 927841584031465526) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 137455464243378) (lf 12818464836) (lf 137455464243378) (lf 137455464243378))) (node (node (lf 13624369291) (lf 981891931351760920) (lf 8707908139066776682552) (lf 13624369291)) (node (lf 133602945179827) (lf 7379481339386699038744) (lf 133602945179827) (lf 133602945179827)) (node (lf 16711950551) (lf 8265123239698251857992) (lf 16711950551) (lf 16711950551)) (node (lf 114852675792889672658419772) (lf 91267250044936) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5838921751) (lf 900827139535339566) (lf 5838921751) (lf 5838921751)) (node (lf 31339772813337) (lf 9150404801462079504412) (lf 31339772813337) (lf 31339772813337)) (node (lf 1925315) (lf 105012755857420) (lf 1925315) (lf 1925315)) (node (lf 3211529) (lf 765688907030675468) (lf 3211529) (lf 3211529))) (node (node (lf 516119) (lf 1008916280780783688) (lf 516119) (lf 516119)) (node (lf 138551150198964) (lf 1008916274136809516) (lf 138551150198964) (lf 138551150198964)) (node (lf 15906726091) (lf 111063492804644) (lf 15906726091) (lf 15906726091)) (node (lf 3473729) (lf 1062950674377408532) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597587) (lf 117660831105059) (lf 909818389160558630) (lf 1597587)) (node (lf 1053944579064422562) (lf 7379535378184181071888) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 43435743043599) (lf 9298167919530025418806) (lf 43435743043599) (lf 43435743043599)) (node (lf 16712130791) (lf 1044943972181205062) (lf 16712130791) (lf 16712130791))) (node (node (lf 85771571798148) (lf 900809546141335580) (lf 108857154650180) (lf 85771571798148)) (node (lf 33538661834773) (lf 900803493190172696) (lf 33538661834773) (lf 33538661834773)) (node (lf 12765696389844703002698) (lf 8265123247394833252438) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1056863) (lf 891816085010481160) (lf 1056863) (lf 1056863))) (node (node (lf 31337759285257) (lf 927848737702264884) (lf 31337759285257) (lf 31337759285257)) (node (lf 16711622809) (lf 8265042150715703230492) (lf 16711622809) (lf 16711622809)) (node (lf 15906709733) (lf 891789698409218060) (lf 15906709733) (lf 15906709733)) (node (lf 3490073) (lf 828739305035202572) (lf 3490073) (lf 3490073))) (node (node (lf 1564815) (lf 1135020366734786638) (lf 1564815) (lf 1564815)) (node (lf 11806492703664705568800) (lf 6862999539014284247086) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 139104396091627) (lf 860288695038050342) (lf 139104396091627) (lf 139104396091627)) (node (lf 3293521) (lf 111058459639828) (lf 3293521) (lf 3293521)))) (node (node (node (lf 2617319431) (lf 89619861864464) (lf 891806189405896746) (lf 2617319431)) (node (lf 11068532865973856059404) (lf 8265069165716397735952) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 6510206993) (lf 9298167921729048674362) (lf 6510206993) (lf 6510206993)) (node (lf 13872496543863466164280) (lf 127556167565416) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 13892706439) (lf 98960543219756) (lf 13892706439) (lf 13892706439)) (node (lf 103366442524850) (lf 9150512885654113337368) (lf 103366442524850) (lf 103366442524850)) (node (lf 2072733) (lf 12818571300) (lf 2072733) (lf 2072733)) (node (lf 2023647) (lf 129749620506632) (lf 2023647) (lf 2023647))) (node (node (lf 10537361547) (lf 1080971125167358006) (lf 10537361547) (lf 10537361547)) (node (lf 138001260109979) (lf 837765192095219756) (lf 138001260109979) (lf 138001260109979)) (node (lf 15503777959) (lf 122607894986772) (lf 15503777959) (lf 15503777959)) (node (lf 3309861) (lf 93461307228180) (lf 3309861) (lf 3309861))) (node (node (lf 15100813469) (lf 1117015865977405536) (lf 15100813469) (lf 15100813469)) (node (lf 127007486189767) (lf 819754092523339828) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175194347) (lf 846770194809847850) (lf 16175194347) (lf 16175194347)) (node (lf 3440993) (lf 93466273333284) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9740205143286557491204) (lf 1135014318145765392) (lf 8707908135768241799218) (lf 9740205143286557491204)) (node (lf 131403384971431) (lf 6715317487938654404632) (lf 131403384971431) (lf 131403384971431)) (node (lf 12470512453668770955282) (lf 1080983764853276736) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8255135803) (lf 129749619998728) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013723795) (lf 123158389325868) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 1116978477548273692) (lf 101717107957927) (lf 101717107957927)) (node (lf 843877) (lf 12818350088) (lf 843877) (lf 843877)) (node (lf 17249050873) (lf 828739301008506892) (lf 17249050873) (lf 17249050873))) (node (node (lf 10478020865789331144716) (lf 109964249595968) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 68723570860061) (lf 1116992771199516716) (lf 68723570860061) (lf 68723570860061)) (node (lf 132506789388489) (lf 7785406484) (lf 132506789388489) (lf 132506789388489)) (node (lf 3162419) (lf 846770192460890132) (lf 3162419) (lf 3162419))) (node (node (lf 10773348923200854310916) (lf 9150269686876188377104) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7047028805) (lf 8043681235024925491252) (lf 7047028805) (lf 7047028805)) (node (lf 132507192107241) (lf 105015709433912) (lf 132507192107241) (lf 132507192107241)) (node (lf 3457393) (lf 909830483788398628) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 6936741474914936373286) (lf 1138821)) (node (lf 32438747504683) (lf 9150368766067990708240) (lf 32438747504683) (lf 32438747504683)) (node (lf 614413) (lf 1116992771199598646) (lf 614413) (lf 614413)) (node (lf 68727597867061) (lf 127550328922180) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 24740957921293) (lf 1116999920173121560) (lf 1044938474622844988) (lf 24740957921293)) (node (lf 133603213631667) (lf 8264952076524132401176) (lf 133603213631667) (lf 133603213631667)) (node (lf 2040033) (lf 9150593976835685220424) (lf 2040033) (lf 2040033)) (node (lf 14020102025498824900668) (lf 891806189405683720) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 14429659287) (lf 981891932828155950) (lf 14429659287) (lf 14429659287)) (node (lf 66524279136281) (lf 8855274910680699322396) (lf 66524279136281) (lf 66524279136281)) (node (lf 8929278100447367282850) (lf 76972189581324) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375377) (lf 8707628891700623392780) (lf 3375377) (lf 3375377))) (node (node (lf 1319067) (lf 1080973874818842696) (lf 1319067) (lf 1319067)) (node (lf 1564735) (lf 1008919572671741996) (lf 1564735) (lf 1564735)) (node (lf 16846250187) (lf 6376013860) (lf 16846250187) (lf 16846250187)) (node (lf 3178821) (lf 103359596429332) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409359877) (lf 878285499884830736) (lf 1062940779310055462) (lf 1409359877)) (node (lf 33538124898341) (lf 927820693310537744) (lf 33538124898341) (lf 33538124898341)) (node (lf 999912930287337614) (lf 1080966172667019322) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577880247) (lf 111057050419274) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301739535) (lf 963877533110681628) (lf 1044946171204288580) (lf 5301739535)) (node (lf 64324987412501) (lf 1008889885857677336) (lf 64324987412501) (lf 64324987412501)) (node (lf 14698504347) (lf 9298167937122211463254) (lf 14698504347) (lf 14698504347)) (node (lf 974943) (lf 1062952873400696840) (lf 974943) (lf 974943))) (node (node (lf 12416393367) (lf 1080962877555081268) (lf 12416393367) (lf 12416393367)) (node (lf 32439015923739) (lf 8265069172313467502620) (lf 32439015923739) (lf 32439015923739)) (node (lf 7986815079) (lf 1044912086343999500) (lf 7986815079) (lf 7986815079)) (node (lf 3490077) (lf 8707709956493916209164) (lf 3490077) (lf 3490077))) (node (node (lf 2214830105) (lf 1008923977362178134) (lf 2214830105) (lf 2214830105)) (node (lf 614467) (lf 7379535394676855488558) (lf 614467) (lf 614467)) (node (lf 131957302051044) (lf 105014501081126) (lf 131957302051044) (lf 131957302051044)) (node (lf 3277139) (lf 765703198936973348) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11208351879) (lf 927820693310300176) (lf 8707755008982864412714) (lf 11208351879)) (node (lf 61026049810471) (lf 8043744265628499492880) (lf 61026049810471) (lf 61026049810471)) (node (lf 598033) (lf 963880277192015936) (lf 598033) (lf 598033)) (node (lf 16712130745) (lf 765688905285599240) (lf 16712130745) (lf 16712130745))) (node (node (lf 1140957193) (lf 107214597963820) (lf 1140957193) (lf 1140957193)) (node (lf 12617949362) (lf 8855446045267516456984) (lf 12617949362) (lf 12617949362)) (node (lf 778331) (lf 122608834625599) (lf 778331) (lf 778331)) (node (lf 9445859000902036996286) (lf 76968230027276) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698111123) (lf 102265520652346) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150619963546) (lf 837768490630152236) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66528037642313) (lf 6375899156) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260711) (lf 4563697684) (lf 3260711) (lf 3260711))) (node (node (lf 1008894837687255184) (lf 1135039058432458864) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 8486466157489772093634) (lf 837768491032854580) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040943791) (lf 860288695843356722) (lf 16040943791) (lf 16040943791)) (node (lf 3162467) (lf 891810587452260388) (lf 3162467) (lf 3162467)))) (node (node (node (lf 2885787659) (lf 107212584615960) (lf 7453331383668640809016) (lf 2885787659)) (node (lf 1974447) (lf 8855139800492854706200) (lf 1974447) (lf 1974447)) (node (lf 12618104422856248672278) (lf 1117015860944044096) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980598971) (lf 97859890610184) (lf 16980598971) (lf 16980598971))) (node (node (lf 29139004497941) (lf 136347495456812) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802102669463) (lf 6715425576528734748700) (lf 135802102669463) (lf 135802102669463)) (node (lf 843811) (lf 108858027065352) (lf 843811) (lf 843811)) (node (lf 17249018081) (lf 909804095509135372) (lf 17249018081) (lf 17249018081))) (node (node (lf 12684861595) (lf 123156241842240) (lf 12684861595) (lf 12684861595)) (node (lf 35738221912093) (lf 1008908577555300396) (lf 35738221912093) (lf 35738221912093)) (node (lf 136905372803273) (lf 105014769303588) (lf 136905372803273) (lf 136905372803273)) (node (lf 3424567) (lf 93466273333268) (lf 3424567) (lf 3424567))) (node (node (lf 30239724199943) (lf 702640711002193936) (lf 30239724199943) (lf 30239724199943)) (node (lf 15638012103) (lf 9298059832039456702516) (lf 15638012103) (lf 15638012103)) (node (lf 16175177961) (lf 122608163520572) (lf 16175177961) (lf 16175177961)) (node (lf 3277173) (lf 108856349327396) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1138823) (lf 3441023) (lf 6936804525309719674918) (lf 1138823)) (node (lf 58827831877675) (lf 8264952072126085890064) (lf 58827831877675) (lf 58827831877675)) (node (lf 892997) (lf 9150485880549023481910) (lf 892997) (lf 892997)) (node (lf 13724936103172250566708) (lf 129757338239044) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 3020136461) (lf 783715955829489692) (lf 8707755018878469062716) (lf 3020136461)) (node (lf 8929061900174174208146) (lf 7379517368183718068248) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 2039961) (lf 9298276015816687157320) (lf 2039961) (lf 2039961)) (node (lf 17249050861) (lf 97864319909896) (lf 17249050861) (lf 17249050861))) (node (node (lf 14429642887) (lf 1080971124630487086) (lf 14429642887) (lf 14429642887)) (node (lf 66524816023577) (lf 963856087936139292) (lf 66524816023577) (lf 66524816023577)) (node (lf 7047258181) (lf 765688908842614796) (lf 7047258181) (lf 7047258181)) (node (lf 3490065) (lf 801717707270930444) (lf 3490065) (lf 3490065))) (node (node (lf 1826977) (lf 963883583041880142) (lf 1826977) (lf 1826977)) (node (lf 516143) (lf 1135024762163740716) (lf 516143) (lf 516143)) (node (lf 1941613) (lf 129749620613156) (lf 1941613) (lf 1941613)) (node (lf 3342661) (lf 111055641018388) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483134469) (lf 107212047745040) (lf 6936804527508742930474) (lf 2483134469)) (node (lf 59927477723179) (lf 1134986279256588304) (lf 59927477723179) (lf 59927477723179)) (node (lf 647241) (lf 8265042167208377647162) (lf 647241) (lf 647241)) (node (lf 9150697582724241866934) (lf 127556167467090) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5301723143) (lf 1080953531236483100) (lf 1062977062656868420) (lf 5301723143)) (node (lf 31339638464533) (lf 7896107267041817853976) (lf 31339638464533) (lf 31339638464533)) (node (lf 16980386011) (lf 9150666047623862812768) (lf 16980386011) (lf 16980386011)) (node (lf 2105591) (lf 5503483912) (lf 2105591) (lf 2105591))) (node (node (lf 3959660571) (lf 100066497396790) (lf 3959660571) (lf 3959660571)) (node (lf 94905178124558541550600218) (lf 9150566931048665137180) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16040927463) (lf 105012756643852) (lf 16040927463) (lf 16040927463)) (node (lf 3440927) (lf 1044912086343778316) (lf 3440927) (lf 3440927))) (node (node (lf 2214797329) (lf 1008926176385433690) (lf 2214797329) (lf 2214797329)) (node (lf 11953940559313576148996) (lf 7600959373956556062766) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1957999) (lf 122606687240230) (lf 1957999) (lf 1957999)) (node (lf 3424599) (lf 1062940778772611108) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13356032135) (lf 981874338628845584) (lf 828760195756130354) (lf 13356032135)) (node (lf 11142328850567594852366) (lf 9150566924451595370512) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7584096329) (lf 1117002666804314176) (lf 7584096329) (lf 7584096329)) (node (lf 1153058410315186360) (lf 891789696731021320) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 87970662170764) (lf 4496818220) (lf 87970662170764) (lf 87970662170764)) (node (lf 31339772796951) (lf 9298239960631389061144) (lf 31339772796951) (lf 31339772796951)) (node (lf 1827035) (lf 12817956872) (lf 1827035) (lf 1827035)) (node (lf 8658067553) (lf 846753699786293260) (lf 8658067553) (lf 8658067553))) (node (node (lf 8043618171440365453450) (lf 927843788759089210) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738222026797) (lf 1080962874132037676) (lf 35738222026797) (lf 35738222026797)) (node (lf 13282196226605860044872) (lf 6376013844) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3375405) (lf 129749620129812) (lf 3375405) (lf 3375405))) (node (node (lf 352291) (lf 6641512492847125954576) (lf 352291) (lf 352291)) (node (lf 8486466157489704943750) (lf 9297996781644673400884) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8855513644349823500462) (lf 1062954527366152242) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3342691) (lf 846777889042399268) (lf 3342691) (lf 3342691)))) (node (node (node (lf 2885902347) (lf 819744752580083736) (lf 909828284765208632) (lf 2885902347)) (node (lf 1466419) (lf 83567179038744) (lf 1466419) (lf 1466419)) (node (lf 16577650839) (lf 8043708267617806041160) (lf 16577650839) (lf 16577650839)) (node (lf 16846250171) (lf 108856349065224) (lf 16846250171) (lf 16846250171))) (node (node (lf 10182836929063844724740) (lf 810743601377476654) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 135801968320663) (lf 8264952078723155656732) (lf 135801968320663) (lf 135801968320663)) (node (lf 1990885) (lf 6376013832) (lf 1990885) (lf 1990885)) (node (lf 3187075) (lf 76973598867468) (lf 3187075) (lf 3187075))) (node (node (lf 12684861581) (lf 136352529055808) (lf 12684861581) (lf 12684861581)) (node (lf 68723570810925) (lf 109955995140140) (lf 68723570810925) (lf 68723570810925)) (node (lf 9150666052579048063176) (lf 122607894986788) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3391803) (lf 891810587452260372) (lf 3391803) (lf 3391803))) (node (node (lf 10847144907794593103878) (lf 9150287701274697891856) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7181393995) (lf 8855446060660679245876) (lf 7181393995) (lf 7181393995)) (node (lf 1990771) (lf 122608163913788) (lf 1990771) (lf 1990771)) (node (lf 3375481) (lf 7785185316) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 286725) (lf 3539321) (lf 1062960569982205988) (lf 286725)) (node (lf 127005875364007) (lf 900799095143497744) (lf 127005875364007) (lf 127005875364007)) (node (lf 1053962173398212802) (lf 8043618185729653817398) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7718199347) (lf 111063492804676) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476787339) (lf 927848735823216664) (lf 8560181064089500958776) (lf 11476787339)) (node (lf 92487031319405306755432466) (lf 1116976278525018136) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 2040023) (lf 8043744296414825070664) (lf 2040023) (lf 2040023)) (node (lf 70926889558125) (lf 846767993437601800) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 3691192343) (lf 95668450885678) (lf 3691192343) (lf 3691192343)) (node (lf 9076653868811560468630) (lf 7896026204447548293148) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892547) (lf 12818743304) (lf 1892547) (lf 1892547)) (node (lf 3326211) (lf 6567806579146423091212) (lf 3326211) (lf 3326211))) (node (node (lf 221207) (lf 981894680869027912) (lf 221207) (lf 221207)) (node (lf 139100906021021) (lf 138546787123244) (lf 139100906021021) (lf 139100906021021)) (node (lf 7181262891) (lf 14965833764) (lf 7181262891) (lf 7181262891)) (node (lf 3375425) (lf 846777889042399252) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335435) (lf 10939293740) (lf 8560136018197622521894) (lf 1335435)) (node (lf 102816082649227) (lf 7896026197850478526480) (lf 102816082649227) (lf 102816082649227)) (node (lf 5302214727) (lf 8265123229802647207990) (lf 5302214727) (lf 5302214727)) (node (lf 8121147447) (lf 108858027163718) (lf 8121147447) (lf 8121147447))) (node (node (lf 79174300680324) (lf 878304192388087836) (lf 1044938475428446268) (lf 79174300680324)) (node (lf 31339638579221) (lf 837753097870065688) (lf 31339638579221) (lf 31339638579221)) (node (lf 1794139) (lf 9150593980134220103758) (lf 1794139) (lf 1794139)) (node (lf 1056891) (lf 1062950674377408520) (lf 1056891) (lf 1056891))) (node (node (lf 31337759301641) (lf 107214463828020) (lf 31337759301641) (lf 31337759301641)) (node (lf 16711622839) (lf 7600959364060951412764) (lf 16711622839) (lf 16711622839)) (node (lf 7852564549) (lf 105012756250636) (lf 7852564549) (lf 7852564549)) (node (lf 3326229) (lf 828739302753501196) (lf 3326229) (lf 3326229))) (node (node (lf 1237135) (lf 1080977171206242382) (lf 1237135) (lf 1237135)) (node (lf 11806492703664705601592) (lf 1117024657037197356) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8389501029) (lf 860280998456541222) (lf 8389501029) (lf 8389501029)) (node (lf 3342663) (lf 108857154650132) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1105927) (lf 878301992559493136) (lf 8560136020396645777450) (lf 1105927)) (node (lf 59927477723149) (lf 9150485859658302554128) (lf 59927477723149) (lf 59927477723149)) (node (lf 7583948873) (lf 9150566947541339553850) (lf 7583948873) (lf 7583948873)) (node (lf 66528306077753) (lf 14966227026) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 11745222795) (lf 95668450738220) (lf 11745222795) (lf 11745222795)) (node (lf 64325524299797) (lf 9298059816646293913624) (lf 64325524299797) (lf 64325524299797)) (node (lf 2072801) (lf 105012756471820) (lf 2072801) (lf 2072801)) (node (lf 2056431) (lf 1044943972181000200) (lf 2056431) (lf 2056431))) (node (node (lf 6107127819) (lf 981891933365026870) (lf 6107127819) (lf 6107127819)) (node (lf 138001394393243) (lf 9298239962830412316700) (lf 138001394393243) (lf 138001394393243)) (node (lf 16040911015) (lf 105014769303572) (lf 16040911015) (lf 16040911015)) (node (lf 3195173) (lf 8707773006888699510796) (lf 3195173) (lf 3195173))) (node (node (lf 6510092321) (lf 1080987066810892384) (lf 6510092321) (lf 6510092321)) (node (lf 98531217785703672605851654) (lf 9150593962542034059310) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449960495) (lf 105014501474342) (lf 7449960495) (lf 7449960495)) (node (lf 3318163) (lf 93463991631908) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9739988966106397196292) (lf 1116982327450206224) (lf 97864320057394) (lf 9739988966106397196292)) (node (lf 16040452263) (lf 9298239956233342550032) (lf 16040452263) (lf 16040452263)) (node (lf 12470512453668972421186) (lf 1008923970718318656) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8389615675) (lf 103358119706632) (lf 8389615675) (lf 8389615675))) (node (node (lf 5570207763) (lf 117660831105068) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730989123407855654) (lf 963856087935975452) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2105569) (lf 105014500835336) (lf 2105569) (lf 2105569)) (node (lf 8657969249) (lf 76973598736396) (lf 8657969249) (lf 8657969249))) (node (node (lf 85835946946058649289785356) (lf 1116999922454822970) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723570860085) (lf 963870381587218476) (lf 68723570860085) (lf 68723570860085)) (node (lf 16712016103) (lf 129749620613140) (lf 16712016103) (lf 16712016103)) (node (lf 3457327) (lf 1062940778772611092) (lf 3457327) (lf 3457327))) (node (node (lf 29140078338053) (lf 7895891089861657165840) (lf 29140078338053) (lf 29140078338053)) (node (lf 7047028807) (lf 1116991671687970868) (lf 7047028807) (lf 7047028807)) (node (lf 7584194665) (lf 1004411580903374904) (lf 7584194665) (lf 7584194665)) (node (lf 3211631) (lf 1062950674377408548) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 286739) (lf 3391869) (lf 129750157590564) (lf 286739)) (node (lf 1908921) (lf 1116971880478507024) (lf 1908921) (lf 1908921)) (node (lf 8634058124478159274122) (lf 981884780365217846) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727597867123) (lf 6376013892) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13624500363) (lf 1008913529116033048) (lf 1062950674914705464) (lf 13624500363)) (node (lf 102816485367955) (lf 6715425574329711493144) (lf 102816485367955) (lf 102816485367955)) (node (lf 15101255833) (lf 8855419050058031251528) (lf 15101255833) (lf 15101255833)) (node (lf 14020102025499227619388) (lf 828755793682972680) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10268893331) (lf 927837191689322542) (lf 10268893331) (lf 10268893331)) (node (lf 66524279136309) (lf 837755296893321244) (lf 66524279136309) (lf 66524279136309)) (node (lf 1925283) (lf 76972189450252) (lf 1925283) (lf 1925283)) (node (lf 3260681) (lf 7305676342096147333132) (lf 3260681) (lf 3260681))) (node (node (lf 778263) (lf 1080973869248479267) (lf 778263) (lf 778263)) (node (lf 1135011022429913244) (lf 1080973869248479276) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 15906726059) (lf 111057050353700) (lf 15906726059) (lf 15906726059)) (node (lf 3506497) (lf 101162854842388) (lf 3506497) (lf 3506497)))) (node (node (node (lf 7158066364012550996100) (lf 119859854393379) (lf 1062940778772856870) (lf 7158066364012550996100)) (node (lf 1053937981793255562) (lf 9150422809263519252496) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 131405532717255) (lf 9150666024534118629430) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712130775) (lf 1062972120894373958) (lf 16712130775) (lf 16712130775))) (node (node (lf 1171471) (lf 900827138327379996) (lf 1044943972181000260) (lf 1171471)) (node (lf 64325524299827) (lf 927825091357048856) (lf 64325524299827) (lf 64325524299827)) (node (lf 12765696389844703002650) (lf 8855419057754612645974) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1007735) (lf 909830483788398600) (lf 1007735) (lf 1007735))) (node (node (lf 31338296188937) (lf 963877534721294388) (lf 31338296188937) (lf 31338296188937)) (node (lf 1116994424628740248) (lf 8855337961075482624028) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 15839592677) (lf 909804096918732812) (lf 15839592677) (lf 15839592677)) (node (lf 3375389) (lf 846753700323491852) (lf 3375389) (lf 3375389))) (node (node (lf 1826959) (lf 1135020368882270286) (lf 1826959) (lf 1826959)) (node (lf 1597507) (lf 810743594733699118) (lf 1597507) (lf 1597507)) (node (lf 139104396091621) (lf 1004403883113906214) (lf 139104396091621) (lf 139104396091621)) (node (lf 3342673) (lf 1062977062656868372) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4764803079) (lf 107212047908880) (lf 1044928579018194986) (lf 4764803079)) (node (lf 11068532865973856010252) (lf 8855364976076177129488) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 7583948817) (lf 9150666026733141884986) (lf 7583948817) (lf 7583948817)) (node (lf 13872528070710259417144) (lf 129755190820972) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 13892968591) (lf 107214463729708) (lf 13892968591) (lf 13892968591)) (node (lf 103366442524850) (lf 8265105198911463276568) (lf 103366442524850) (lf 103366442524850)) (node (lf 138553499271324) (lf 122606687084582) (lf 138553499271324) (lf 138553499271324)) (node (lf 2023615) (lf 1062977062656868360) (lf 2023615) (lf 2023615))) (node (node (lf 12550643867) (lf 1116992774085738550) (lf 12550643867) (lf 12550643867)) (node (lf 7010609527555859234970) (lf 95661806960684) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9076870068535266164902) (lf 105015977410580) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326245) (lf 97859890610196) (lf 3326245) (lf 3326245))) (node (node (lf 10805780625) (lf 1135030262339436640) (lf 10805780625) (lf 10805780625)) (node (lf 113812943986823) (lf 7379517383576880857140) (lf 113812943986823) (lf 113812943986823)) (node (lf 16175194343) (lf 105014769516586) (lf 16175194343) (lf 16175194343)) (node (lf 3490145) (lf 828760191729549348) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9740205143287027277830) (lf 878287699444989976) (lf 1044932977870307378) (lf 9740205143287027277830)) (node (lf 131403384971407) (lf 702645109048705048) (lf 131403384971407) (lf 131403384971407)) (node (lf 1761367) (lf 1117012562409111616) (lf 1761367) (lf 1761367)) (node (lf 16980599027) (lf 7784792072) (lf 16980599027) (lf 16980599027))) (node (node (lf 12013756563) (lf 131952334995500) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957911) (lf 1134992876326191132) (lf 101717107957911) (lf 101717107957911)) (node (lf 876647) (lf 6375899144) (lf 876647) (lf 876647)) (node (lf 17249050865) (lf 846753699786424332) (lf 17249050865) (lf 17249050865))) (node (node (lf 10478020867438799912972) (lf 113260637044800) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 35738221977645) (lf 1135007169977434156) (lf 35738221977645) (lf 35738221977645)) (node (lf 16175145189) (lf 14966226964) (lf 16175145189) (lf 16175145189)) (node (lf 3277107) (lf 93463052107796) (lf 3277107) (lf 3277107))) (node (node (lf 10773348927598900822020) (lf 702640709660016656) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4899512329) (lf 8265042163909842763828) (lf 4899512329) (lf 4899512329)) (node (lf 16175194349) (lf 122607895478328) (lf 16175194349) (lf 16175194349)) (node (lf 3482023) (lf 1044938474622779428) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 8707628905994274553894) (lf 1204357)) (node (lf 25841543503883) (lf 6715425569931664982032) (lf 25841543503883) (lf 25841543503883)) (node (lf 7315480645) (lf 7600959378354602573878) (lf 7315480645) (lf 7315480645)) (node (lf 13724936103172250681444) (lf 127558314950724) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1946296333) (lf 1134996726496591896) (lf 1062952873400762428) (lf 1946296333)) (node (lf 6863008549520194945170) (lf 8855247886883911794712) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1843353) (lf 9298167929425630068808) (lf 1843353) (lf 1843353)) (node (lf 16980599021) (lf 1044928579017981960) (lf 16980599021) (lf 16980599021))) (node (node (lf 12282159251) (lf 1008901984982138926) (lf 12282159251) (lf 12282159251)) (node (lf 35737953542169) (lf 9150422815860589019164) (lf 35737953542169) (lf 35737953542169)) (node (lf 1876069) (lf 122604942032908) (lf 1876069) (lf 1876069)) (node (lf 3408145) (lf 765688910251900940) (lf 3408145) (lf 3408145))) (node (node (lf 1319063) (lf 1117002671837872200) (lf 1319063) (lf 1319063)) (node (lf 532543) (lf 1080977167783411756) (lf 532543) (lf 532543)) (node (lf 16846250155) (lf 14965948452) (lf 16846250155) (lf 16846250155)) (node (lf 3195205) (lf 1044938474622779412) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483101701) (lf 734172510832263184) (lf 6789203553321033809962) (lf 2483101701)) (node (lf 24741897609229) (lf 1008885487811166224) (lf 24741897609229) (lf 24741897609229)) (node (lf 1071978770998050958) (lf 1116994970222854202) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577781975) (lf 1044946171204460618) (lf 16577781975) (lf 16577781975))) (node (node (lf 3154239499) (lf 981891931620196380) (lf 1062960569982206020) (lf 3154239499)) (node (lf 33538930286629) (lf 1080947480969347096) (lf 33538930286629) (lf 33538930286629)) (node (lf 138003407790235) (lf 8855446081551400173658) (lf 138003407790235) (lf 138003407790235)) (node (lf 974911) (lf 103361878130696) (lf 974911) (lf 974911))) (node (node (lf 12416458905) (lf 1080971125033140276) (lf 12416458905) (lf 12416458905)) (node (lf 67623924949035) (lf 8855364982673246896156) (lf 67623924949035) (lf 67623924949035)) (node (lf 7047274567) (lf 1044957718492545036) (lf 7047274567) (lf 7047274567)) (node (lf 3522845) (lf 846753703544717324) (lf 3522845) (lf 3522845))) (node (node (lf 2214830097) (lf 1080981571400237142) (lf 2214830097) (lf 2214830097)) (node (lf 680003) (lf 900815587818078254) (lf 680003) (lf 680003)) (node (lf 138554573168874) (lf 122606687125542) (lf 138554573168874) (lf 138554573168874)) (node (lf 3293523) (lf 846767993437601828) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13355835527) (lf 927831143100301328) (lf 8707908131370195288106) (lf 13355835527)) (node (lf 61026049777679) (lf 8265105194513416765456) (lf 61026049777679) (lf 61026049777679)) (node (lf 925793) (lf 981894675969933376) (lf 925793) (lf 925793)) (node (lf 17249018089) (lf 828739301008310280) (lf 17249018089) (lf 17249018089))) (node (node (lf 10035172900632860393480) (lf 102265520603180) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 12617973941) (lf 9150593950447406153752) (lf 12617973941) (lf 12617973941)) (node (lf 778327) (lf 12818571346) (lf 778327) (lf 778327)) (node (lf 2105473) (lf 747674506507747340) (lf 2105473) (lf 2105473))) (node (node (lf 12550627467) (lf 900822190994817082) (lf 12550627467) (lf 12550627467)) (node (lf 9224227823600260169882) (lf 98960341893164) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 108807751488355205487820872) (lf 14965833748) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3309863) (lf 108856349065236) (lf 3309863) (lf 3309863))) (node (node (lf 1335331) (lf 1135043456478969976) (lf 1335331) (lf 1335331)) (node (lf 7896134315035445444742) (lf 7379535397975390371892) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040911055) (lf 860290894866645042) (lf 16040911055) (lf 16040911055)) (node (lf 3195235) (lf 1044932977064558628) (lf 3195235) (lf 3195235)))) (node (node (node (lf 5033271307) (lf 783715955561054232) (lf 8707709980683172020280) (lf 5033271307)) (node (lf 16174669969) (lf 9150287705672744402968) (lf 16174669969) (lf 16174669969)) (node (lf 12618104422856248573974) (lf 1135030259721961536) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846315739) (lf 101158828146696) (lf 16846315739) (lf 16846315739))) (node (node (lf 29138736029701) (lf 136352529055788) (lf 29138736029701) (lf 29138736029701)) (node (lf 100617327796375) (lf 6862999529118679597084) (lf 100617327796375) (lf 100617327796375)) (node (lf 106994141370981130044981282) (lf 122608834625544) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17248952545) (lf 76971317166092) (lf 17248952545) (lf 17248952545))) (node (node (lf 103914654638221) (lf 123158389325888) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723839311917) (lf 1080966172666970156) (lf 68723839311917) (lf 68723839311917)) (node (lf 16712081641) (lf 122606955348004) (lf 16712081641) (lf 16712081641)) (node (lf 3506487) (lf 828760191729549332) (lf 3506487) (lf 3506487))) (node (node (lf 56628540203047) (lf 7379400270195359711248) (lf 56628540203047) (lf 56628540203047)) (node (lf 15570903238) (lf 8265069185507607035956) (lf 15570903238) (lf 15570903238)) (node (lf 17248952557) (lf 103360469024828) (lf 17248952557) (lf 17248952557)) (node (lf 3309941) (lf 111055641018404) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 8707691956389057855526) (lf 1204359)) (node (lf 58827831894059) (lf 8855247882485865283600) (lf 58827831894059) (lf 58827831894059)) (node (lf 565261) (lf 9298059833138968330294) (lf 565261) (lf 565261)) (node (lf 2023543) (lf 12818743364) (lf 2023543) (lf 2023543))) (node (node (lf 86321394720907) (lf 810737553593761820) (lf 8560199080687033729084) (lf 86321394720907)) (node (lf 8929061901273685835922) (lf 7600878297068635340824) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16711950537) (lf 8043744299713359953998) (lf 16711950537) (lf 16711950537)) (node (lf 141304224653501) (lf 846777889042399240) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14429905047) (lf 1116988376039227438) (lf 14429905047) (lf 14429905047)) (node (lf 12416639157) (lf 1008892084880932892) (lf 12416639157) (lf 12416639157)) (node (lf 7047258149) (lf 860285394758287372) (lf 7047258149) (lf 7047258149)) (node (lf 3178773) (lf 6936804511016068513804) (lf 3178773) (lf 3178773))) (node (node (lf 1269911) (lf 981897979403911246) (lf 1269911) (lf 1269911)) (node (lf 1564859) (lf 1008926169741606956) (lf 1564859) (lf 1564859)) (node (lf 8389501035) (lf 129757338239012) (lf 8389501035) (lf 8389501035)) (node (lf 3162439) (lf 5503483924) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483200005) (lf 783715955024183312) (lf 828755794488393770) (lf 2483200005)) (node (lf 59926403964941) (lf 7600959357463881646096) (lf 59926403964941) (lf 59926403964941)) (node (lf 794703) (lf 8855337977568157040698) (lf 794703) (lf 794703)) (node (lf 2039929) (lf 127550328922194) (lf 2039929) (lf 2039929))) (node (node (lf 5301985295) (lf 1116982328255512604) (lf 127551134302276) (lf 5301985295)) (node (lf 64325255864357) (lf 8043681219631762702360) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101288605) (lf 9298240000213807661152) (lf 15101288605) (lf 15101288605)) (node (lf 2105583) (lf 127550328700936) (lf 2105583) (lf 2105583))) (node (node (lf 6107144219) (lf 107214598045750) (lf 6107144219) (lf 6107144219)) (node (lf 103916399648939) (lf 8855446047466539712540) (lf 103916399648939) (lf 103916399648939)) (node (lf 16577798375) (lf 122604942688268) (lf 16577798375) (lf 16577798375)) (node (lf 3473695) (lf 1062926485121695756) (lf 3473695) (lf 3473695))) (node (node (lf 4362346521) (lf 1117012567442522202) (lf 4362346521) (lf 4362346521)) (node (lf 1630279) (lf 8265042160611307880494) (lf 1630279) (lf 1630279)) (node (lf 7584211051) (lf 1044940128051331110) (lf 7584211051) (lf 7584211051)) (node (lf 3490135) (lf 828755793682972708) (lf 3490135) (lf 3490135)))) (node (node (node (lf 891803995751956615) (lf 1008895936393117712) (lf 8560136024794692288562) (lf 891803995751956615)) (node (lf 11142328850567594819598) (lf 8855446040869469945872) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6510157841) (lf 1135017065582231616) (lf 6510157841) (lf 6510157841)) (node (lf 2056315) (lf 1062926485121237000) (lf 2056315) (lf 2056315))) (node (node (lf 1204243) (lf 109962102112300) (lf 1204243) (lf 1204243)) (node (lf 31339772698647) (lf 810733698323677212) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827031) (lf 14965440520) (lf 1827031) (lf 1827031)) (node (lf 8658067521) (lf 76970377510924) (lf 8658067521) (lf 8658067521))) (node (node (lf 1286173) (lf 981891933633462330) (lf 1286173) (lf 1286173)) (node (lf 35738222026781) (lf 1135006070465789996) (lf 35738222026781) (lf 35738222026781)) (node (lf 13282196226605860028488) (lf 14965948436) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3391789) (lf 7784923156) (lf 3391789) (lf 3391789))) (node (node (lf 417827) (lf 6715299469142098378768) (lf 417827) (lf 417827)) (node (lf 1646665) (lf 900818886352961588) (lf 1646665) (lf 1646665)) (node (lf 1974385) (lf 105015306780722) (lf 1974385) (lf 1974385)) (node (lf 3178857) (lf 101159633616932) (lf 3178857) (lf 3178857)))) (node (node (node (lf 9597722763) (lf 878301993096364056) (lf 101160573239352) (lf 9597722763)) (node (lf 32439284441139) (lf 900803493190008856) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804116066455) (lf 8265069196502723313736) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846119099) (lf 5503221768) (lf 16846119099) (lf 16846119099))) (node (node (lf 10182836931262867980292) (lf 878300895061114926) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 7010591510958326464662) (lf 8855247889082935050268) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1876163) (lf 127556167467016) (lf 1876163) (lf 1876163)) (node (lf 3195139) (lf 6272640659568023879692) (lf 3195139) (lf 3195139))) (node (node (lf 846764701413228684) (lf 138549404860480) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 68723570810909) (lf 117653516058668) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925227) (lf 105015977410596) (lf 1925227) (lf 1925227)) (node (lf 3440955) (lf 909824986230177812) (lf 3440955) (lf 3440955))) (node (node (lf 10847144912192639614982) (lf 9297861653864642740240) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 50033081278475) (lf 9150593965840568942644) (lf 50033081278475) (lf 50033081278475)) (node (lf 8255348851) (lf 108864469516356) (lf 8255348851) (lf 8255348851)) (node (lf 3408249) (lf 1044943972181000228) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 90119) (lf 3187075) (lf 129749620506660) (lf 90119)) (node (lf 8486322024707295297670) (lf 927820693310373904) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 981897982089117834) (lf 8264979114614571089974) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577880243) (lf 111057050353732) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624270987) (lf 963859940656201752) (lf 8707755016679445807160) (lf 13624270987)) (node (lf 102816619602099) (lf 1134990677302935576) (lf 102816619602099) (lf 102816619602099)) (node (lf 1761433) (lf 8265105225299742343240) (lf 1761433) (lf 1761433)) (node (lf 68727329366077) (lf 91264028819464) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5838675991) (lf 95662008434734) (lf 5838675991) (lf 5838675991)) (node (lf 1515577) (lf 8264961085922410414108) (lf 1515577) (lf 1515577)) (node (lf 1892515) (lf 7785406472) (lf 1892515) (lf 1892515)) (node (lf 3350935) (lf 6789167508031340363788) (lf 3350935) (lf 3350935))) (node (node (lf 221199) (lf 981894683016511560) (lf 221199) (lf 221199)) (node (lf 139100905971869) (lf 927851479636181036) (lf 139100905971869) (lf 139100905971869)) (node (lf 16040960235) (lf 108864469516324) (lf 16040960235) (lf 16040960235)) (node (lf 3408193) (lf 101159633616916) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597579) (lf 95668450910254) (lf 8707709970787567370278) (lf 1597579)) (node (lf 129205167055019) (lf 9150404794865009737744) (lf 129205167055019) (lf 129205167055019)) (node (lf 5302181903) (lf 8855446061760190873654) (lf 5302181903) (lf 5302181903)) (node (lf 7986667575) (lf 122608834723910) (lf 7986667575) (lf 7986667575))) (node (node (lf 85771571798154) (lf 89620667170844) (lf 1062952873937961020) (lf 85771571798154)) (node (lf 64325255864371) (lf 7379535382582227583000) (lf 64325255864371) (lf 64325255864371)) (node (lf 50033349713947) (lf 9298167932724164952142) (lf 50033349713947) (lf 50033349713947)) (node (lf 1056887) (lf 101162854842376) (lf 1056887) (lf 1056887))) (node (node (lf 18143619751945) (lf 900827139937992756) (lf 18143619751945) (lf 18143619751945)) (node (lf 12416622745) (lf 7896107269240841109532) (lf 12416622745) (lf 12416622745)) (node (lf 7852564517) (lf 76972189843468) (lf 7852564517) (lf 7852564517)) (node (lf 3375385) (lf 8560117989505461846028) (lf 3375385) (lf 3375385))) (node (node (lf 1564823) (lf 1080977173353726030) (lf 1564823) (lf 1564823)) (node (lf 96718788228421268288241696) (lf 1135039055815114796) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8389500973) (lf 1004396186532397094) (lf 8389500973) (lf 8389500973)) (node (lf 3178833) (lf 108859436351508) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1006706695) (lf 837759150552727568) (lf 8707709972986590625834) (lf 1006706695)) (node (lf 11068316684945203691532) (lf 9298059812248247402512) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 5302198289) (lf 8855446063959214129210) (lf 5302198289) (lf 5302198289)) (node (lf 113643749955258445950943288) (lf 1062977062656868447) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 13892706443) (lf 95662008287276) (lf 13892706443) (lf 13892706443)) (node (lf 64324987297813) (lf 8265069170114444247064) (lf 64324987297813) (lf 64324987297813)) (node (lf 1843357) (lf 12818571284) (lf 1843357) (lf 1843357)) (node (lf 2056383) (lf 1062958370958917640) (lf 2056383) (lf 2056383))) (node (node (lf 6107389979) (lf 1008906383028650038) (lf 6107389979) (lf 6107389979)) (node (lf 102816351084699) (lf 810743593928343596) (lf 102816351084699) (lf 102816351084699)) (node (lf 16577781959) (lf 105015306240020) (lf 16577781959) (lf 16577781959)) (node (lf 3227941) (lf 8707908114877520871436) (lf 3227941) (lf 3227941))) (node (node (lf 10805813401) (lf 1080987068958376032) (lf 10805813401) (lf 10805813401)) (node (lf 98531217821732469624815622) (lf 9150666020136072118318) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449731119) (lf 122606687518758) (lf 7449731119) (lf 7449731119)) (node (lf 3375457) (lf 1044928579017981988) (lf 3375457) (lf 3375457)))) (node (node (node (lf 79791760533807327459983364) (lf 1116999919636250640) (lf 891810590539431986) (lf 79791760533807327459983364)) (node (lf 16040452239) (lf 702645107706527768) (lf 16040452239) (lf 16040452239)) (node (lf 12470404365078690807826) (lf 1117010363385823296) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8255332411) (lf 4563566600) (lf 8255332411) (lf 8255332411))) (node (node (lf 3422740499) (lf 119857706909740) (lf 3422740499) (lf 3422740499)) (node (lf 93696104730989123407855638) (lf 1008892084880769052) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843361) (lf 122606686879752) (lf 1843361) (lf 1843361)) (node (lf 8657969217) (lf 747674506507878412) (lf 8657969217) (lf 8657969217))) (node (node (lf 10478020867438799962132) (lf 1135009371618508858) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 33539064438813) (lf 1008906378532012076) (lf 33539064438813) (lf 33539064438813)) (node (lf 15638257865) (lf 129757338238996) (lf 15638257865) (lf 15638257865)) (node (lf 3506479) (lf 91267250044948) (lf 3506479) (lf 3506479))) (node (node (lf 55528894341157) (lf 8264825971336519286800) (lf 55528894341157) (lf 55528894341157)) (node (lf 4899528713) (lf 1135006070465888308) (lf 4899528713) (lf 4899528713)) (node (lf 8657969257) (lf 105015709155384) (lf 8657969257) (lf 8657969257)) (node (lf 3285391) (lf 101162854842404) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 6567806593440074252326) (lf 77978150488493595035746308)) (node (lf 15570763942) (lf 1134986279256424464) (lf 15570763942) (lf 15570763942)) (node (lf 614469) (lf 1008906378532094006) (lf 614469) (lf 614469)) (node (lf 66528306159669) (lf 14965948484) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1155085) (lf 1080971123154092056) (lf 891816085010546748) (lf 1155085)) (node (lf 133603213615283) (lf 810731500105793560) (lf 133603213615283) (lf 133603213615283)) (node (lf 16711868617) (lf 9150566955237920948296) (lf 16711868617) (lf 16711868617)) (node (lf 14020102025499227553852) (lf 846770192460890120) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 10268893319) (lf 927848737299611694) (lf 10268893319) (lf 10268893319)) (node (lf 35737953558553) (lf 7379535384781250838556) (lf 35737953558553) (lf 35737953558553)) (node (lf 1990851) (lf 122604941901836) (lf 1990851) (lf 1990851)) (node (lf 3293449) (lf 7453250294686092181516) (lf 3293449) (lf 3293449))) (node (node (lf 778255) (lf 1080973872671359048) (lf 778255) (lf 778255)) (node (lf 138551150198940) (lf 1117002666804314156) (lf 138551150198940) (lf 138551150198940)) (node (lf 16040943819) (lf 122609103093796) (lf 16040943819) (lf 16040943819)) (node (lf 3522881) (lf 103358656905236) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1089541) (lf 138549404860483) (lf 91267250290726) (lf 1089541)) (node (lf 1053944578863022218) (lf 9297996761853464100880) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 113813078204559) (lf 900822184887844922) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712130743) (lf 108864469893190) (lf 16712130743) (lf 16712130743))) (node (node (lf 1140973579) (lf 927831143905607708) (lf 1062958370958917700) (lf 1140973579)) (node (lf 29140480991253) (lf 963853888912883736) (lf 29140480991253) (lf 29140480991253)) (node (lf 12765696389844702937114) (lf 8855446079352376918102) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1007727) (lf 103359596429320) (lf 1007727) (lf 1007727))) (node (node (lf 10330428900450345598996) (lf 1008905283517022260) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1531963) (lf 9150485866255372320796) (lf 1531963) (lf 1531963)) (node (lf 1892455) (lf 105012756365324) (lf 1892455) (lf 1892455)) (node (lf 3391773) (lf 7453331359479384997900) (lf 3391773) (lf 3391773))) (node (node (lf 8191210140627507527822) (lf 981902379597906006) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 565315) (lf 7379508373079091216430) (lf 565315) (lf 565315)) (node (lf 1135039063399416036) (lf 860290894061338662) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3162451) (lf 127551134302228) (lf 3162451) (lf 3162451)))) (node (node (node (lf 2617368583) (lf 900799095143686160) (lf 1062942977796112426) (lf 2617368583)) (node (lf 1433647) (lf 9150512881256066826256) (lf 1433647) (lf 1433647)) (node (lf 794697) (lf 9298239979323086733370) (lf 794697) (lf 794697)) (node (lf 13872528070710125199416) (lf 76967156219912) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1187857) (lf 100066497314860) (lf 1187857) (lf 1187857)) (node (lf 103366442524850) (lf 8265123213309972791320) (lf 103366442524850) (lf 103366442524850)) (node (lf 1826911) (lf 105014501302310) (lf 1826911) (lf 1826911)) (node (lf 1958111) (lf 127551134302216) (lf 1958111) (lf 1958111))) (node (node (lf 14698127515) (lf 1116999922186387510) (lf 14698127515) (lf 14698127515)) (node (lf 9224227824150620029098) (lf 900815587817930796) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1908841) (lf 122608163454996) (lf 1908841) (lf 1908841)) (node (lf 3162407) (lf 101158828146708) (lf 3162407) (lf 3162407))) (node (node (lf 15100813465) (lf 1135030264486920288) (lf 15100813465) (lf 15100813465)) (node (lf 127008023109831) (lf 8855256909476329340980) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194319) (lf 122606955561002) (lf 16175194319) (lf 16175194319)) (node (lf 3514795) (lf 846774590507466788) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740205143287027277828) (lf 89620398571544) (lf 846777889579302968) (lf 9740205143287027277828)) (node (lf 8781505959233624260750) (lf 7379400274593406222360) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426781003847) (lf 1135026961187029056) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980599019) (lf 91262015537160) (lf 16980599019) (lf 16980599019))) (node (node (lf 97866870866067) (lf 131954482479148) (lf 97866870866067) (lf 97866870866067)) (node (lf 135802102669491) (lf 7379481341585722294300) (lf 135802102669491) (lf 135802102669491)) (node (lf 942183) (lf 14965833736) (lf 942183) (lf 942183)) (node (lf 17249050849) (lf 76970377641996) (lf 17249050849) (lf 17249050849))) (node (node (lf 103914386186381) (lf 113262784528448) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738221977629) (lf 102258876825644) (lf 35738221977629) (lf 35738221977629)) (node (lf 16712016101) (lf 105014500835364) (lf 16712016101) (lf 16712016101)) (node (lf 3309875) (lf 891806189405683732) (lf 3309875) (lf 3309875))) (node (node (lf 88255274414894044026257412) (lf 6641530507245635469328) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729259970569) (lf 8855337974269622157364) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175194345) (lf 105015977476156) (lf 16175194345) (lf 16175194345)) (node (lf 3539313) (lf 1062952873400696868) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 6936777503711955402790) (lf 1335429)) (node (lf 58827026571307) (lf 810727102059282448) (lf 58827026571307) (lf 58827026571307)) (node (lf 5033730061) (lf 8265042165009354391606) (lf 5033730061) (lf 5033730061)) (node (lf 13724918087124272316468) (lf 129755190755396) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 3020038157) (lf 1135014318682636312) (lf 103361878196284) (lf 3020038157)) (node (lf 8929061901273753084066) (lf 9150395792063801491480) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 2040009) (lf 9150666034429723279432) (lf 2040009) (lf 2040009)) (node (lf 139105067180221) (lf 1062942977795899400) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14429642899) (lf 1008913530592428078) (lf 14429642899) (lf 14429642899)) (node (lf 66524816023605) (lf 9297996768450533867548) (lf 66524816023605) (lf 66524816023605)) (node (lf 7315726437) (lf 860278797688422412) (lf 7315726437) (lf 7315726437)) (node (lf 3440913) (lf 6936777489418304241676) (lf 3440913) (lf 3440913))) (node (node (lf 1319055) (lf 1135017068199903304) (lf 1319055) (lf 1319055)) (node (lf 516155) (lf 1008923970718318636) (lf 516155) (lf 516155)) (node (lf 15772246187) (lf 127556167467044) (lf 15772246187) (lf 15772246187)) (node (lf 3260741) (lf 1062952873400696852) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630585349) (lf 878287698908119056) (lf 6936777505910978658346) (lf 4630585349)) (node (lf 59926403964965) (lf 1080943082922835984) (lf 59926403964965) (lf 59926403964965)) (node (lf 1071978770998018190) (lf 1135009369000771642) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577781943) (lf 1044957722653294666) (lf 16577781943) (lf 16577781943))) (node (node (lf 5301723147) (lf 1008895937198424092) (lf 127550328815684) (lf 5301723147)) (node (lf 33538930286613) (lf 1116976278525181976) (lf 33538930286613) (lf 33538930286613)) (node (lf 1126021967331803290) (lf 9150593986731289870426) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 115457138689183988937637950) (lf 108856349327368) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 101165808427158) (lf 1135006073083625524) (lf 101165808427158) (lf 101165808427158)) (node (lf 94902964506261946789871642) (lf 9150512887853136592924) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7047274535) (lf 1062954524816015372) (lf 7047274535) (lf 7047274535)) (node (lf 3359007) (lf 909804095509397516) (lf 3359007) (lf 3359007))) (node (node (lf 4362346525) (lf 1117010368419266646) (lf 4362346525) (lf 4362346525)) (node (lf 1630403) (lf 1008901980485582894) (lf 1630403) (lf 1630403)) (node (lf 138554371817700) (lf 1004413778718703654) (lf 138554371817700) (lf 138554371817700)) (node (lf 3342675) (lf 91264028819492) (lf 3342675) (lf 3342675)))) (node (node (node (lf 11208417415) (lf 927848735286345744) (lf 1062942978333311018) (lf 11208417415)) (node (lf 11142112669538808283150) (lf 8855401004873196158992) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 794641) (lf 1008916274136809536) (lf 794641) (lf 794641)) (node (lf 17249018041) (lf 846753699786227720) (lf 17249018041) (lf 17249018041))) (node (node (lf 9731956877) (lf 102259078152236) (lf 9731956877) (lf 9731956877)) (node (lf 1499191) (lf 9298167903037351002136) (lf 1499191) (lf 1499191)) (node (lf 778319) (lf 127556167467103) (lf 778319) (lf 778319)) (node (lf 8658067577) (lf 801717702841499660) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698111115) (lf 900822184887869498) (lf 14698111115) (lf 14698111115)) (node (lf 1548349) (lf 900818886352863276) (lf 1548349) (lf 1548349)) (node (lf 13282160193960349040712) (lf 122608834625556) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3326247) (lf 111055640756244) (lf 3326247) (lf 3326247))) (node (node (lf 303139) (lf 1135043458626453624) (lf 303139) (lf 303139)) (node (lf 8486430125394151096454) (lf 8264979113515059462196) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911023) (lf 105015306387506) (lf 16040911023) (lf 16040911023)) (node (lf 3260771) (lf 1062947375842476068) (lf 3260771) (lf 3260771)))) (node (node (node (lf 2885804043) (lf 878297595049787416) (lf 846777892800528440) (lf 2885804043)) (node (lf 1974417) (lf 810731499300421656) (lf 1974417) (lf 1974417)) (node (lf 16577650887) (lf 1117024657037197376) (lf 16577650887) (lf 16577650887)) (node (lf 16846315707) (lf 103358119837704) (lf 16846315707) (lf 16846315707))) (node (node (lf 10182728842672787832836) (lf 138549404860460) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 135801968418983) (lf 810733699129049116) (lf 135801968418983) (lf 135801968418983)) (node (lf 1892581) (lf 122609103093768) (lf 1892581) (lf 1892581)) (node (lf 1157563659344281824) (lf 1044912086343516172) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 10805813389) (lf 131954482479168) (lf 10805813389) (lf 10805813389)) (node (lf 68723839311901) (lf 1116994970222805036) (lf 68723839311901) (lf 68723839311901)) (node (lf 16175145161) (lf 105015306240036) (lf 16175145161) (lf 16175145161)) (node (lf 3522871) (lf 846774590507466772) (lf 3522871) (lf 3522871))) (node (node (lf 10846928735012479320070) (lf 7600761199080276983824) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1663051) (lf 8855364995867386429492) (lf 1663051) (lf 1663051)) (node (lf 17248952553) (lf 1044940129527726140) (lf 17248952553) (lf 17248952553)) (node (lf 3342709) (lf 127550328700964) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 1335431) (lf 3539327) (lf 846767993974652966) (lf 1335431)) (node (lf 58827026554891) (lf 9150395787665754980368) (lf 58827026554891) (lf 58827026554891)) (node (lf 892941) (lf 9150512902146787754038) (lf 892941) (lf 892941)) (node (lf 8121147507) (lf 7785406532) (lf 8121147507) (lf 8121147507))) (node (node (lf 86321394720901) (lf 878300893853155356) (lf 8707773033276978577468) (lf 86321394720901)) (node (lf 1482805) (lf 8264961083723387158552) (lf 1482805) (lf 1482805)) (node (lf 16711950489) (lf 8265105228598277226574) (lf 16711950489) (lf 16711950489)) (node (lf 17249050813) (lf 101159633616904) (lf 17249050813) (lf 17249050813))) (node (node (lf 7896026202252887867526) (lf 1116999921649516590) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107974297) (lf 1080949679992602652) (lf 101717107974297) (lf 101717107974297)) (node (lf 7852630117) (lf 801717705861644300) (lf 7852630117) (lf 7852630117)) (node (lf 3195157) (lf 828739301813977100) (lf 3195157) (lf 3195157))) (node (node (lf 1269903) (lf 981897981551394894) (lf 1269903) (lf 1269903)) (node (lf 1564855) (lf 1080987063388209196) (lf 1564855) (lf 1564855)) (node (lf 8389533805) (lf 12818743332) (lf 8389533805) (lf 8389533805)) (node (lf 3211591) (lf 127550328700948) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630683653) (lf 878297594512916496) (lf 8707691958588081111082) (lf 4630683653)) (node (lf 33538124849165) (lf 8043681215233716191248) (lf 33538124849165) (lf 33538124849165)) (node (lf 925775) (lf 9150485882748046737466) (lf 925775) (lf 925775)) (node (lf 66528440393833) (lf 129749620613202) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 9731956875) (lf 1116999920441557020) (lf 129750157590596) (lf 9731956875)) (node (lf 64325255864341) (lf 8265042148516679974936) (lf 64325255864341) (lf 64325255864341)) (node (lf 2072795) (lf 9298276029010826690656) (lf 2072795) (lf 2072795)) (node (lf 2105567) (lf 129749620391944) (lf 2105567) (lf 2105567))) (node (node (lf 3959644179) (lf 900827140072210486) (lf 3959644179) (lf 3959644179)) (node (lf 103916399648923) (lf 9150593952646429409308) (lf 103916399648923) (lf 103916399648923)) (node (lf 15638257863) (lf 12818087956) (lf 15638257863) (lf 15638257863)) (node (lf 3490079) (lf 76973599129612) (lf 3490079) (lf 3490079))) (node (node (lf 6509830169) (lf 1135026963804553306) (lf 6509830169) (lf 6509830169)) (node (lf 47834058006599) (lf 9150485876150976970798) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584211047) (lf 1044957720237375526) (lf 7584211047) (lf 7584211047)) (node (lf 3539287) (lf 846770192460890148) (lf 3539287) (lf 3539287)))) (node (node (node (lf 40133852209159) (lf 1008913528579162128) (lf 8707709977384637136946) (lf 40133852209159)) (node (lf 11745452199) (lf 9150593946049359642640) (lf 11745452199) (lf 11745452199)) (node (lf 7583899665) (lf 1008919572671742016) (lf 7583899665) (lf 7583899665)) (node (lf 8389615731) (lf 2416082952) (lf 8389615731) (lf 8389615731))) (node (node (lf 1543675923) (lf 109964249595948) (lf 1543675923) (lf 1543675923)) (node (lf 30239992635415) (lf 837755296490553372) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827023) (lf 12818087944) (lf 1827023) (lf 1827023)) (node (lf 8658034801) (lf 909804095509004300) (lf 8658034801) (lf 8658034801))) (node (node (lf 15944730714125) (lf 1008908582051905594) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723839311931) (lf 837769590141796396) (lf 68723839311931) (lf 68723839311931)) (node (lf 136905372803303) (lf 127556167467028) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457325) (lf 801731996492808212) (lf 3457325) (lf 3457325))) (node (node (lf 1368227) (lf 684626312492679184) (lf 1368227) (lf 1368227)) (node (lf 4899528773) (lf 981883680853590068) (lf 4899528773) (lf 4899528773)) (node (lf 62129856946281) (lf 860290895269298232) (lf 62129856946281) (lf 62129856946281)) (node (lf 3211625) (lf 891813885987192868) (lf 3211625) (lf 3211625)))) (node (node (node (lf 10403029131) (lf 89620398735384) (lf 1044936275599589432) (lf 10403029131)) (node (lf 32439284424723) (lf 981868287690637336) (lf 32439284424723) (lf 32439284424723)) (node (lf 1108007568553853078) (lf 8855365006862502707272) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9298289549712696230074) (lf 127550328438792) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10182836931263069331460) (lf 878301994572759086) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 9076653869361651925158) (lf 9297969746852769595420) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1876131) (lf 127550328922120) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 6936723446222775697420) (lf 3219847) (lf 3219847))) (node (node (lf 270363) (lf 138551552344128) (lf 270363) (lf 270363)) (node (lf 68723570745373) (lf 123151745286188) (lf 68723570745373) (lf 68723570745373)) (node (lf 7449976939) (lf 122608163455012) (lf 7449976939) (lf 7449976939)) (node (lf 3473723) (lf 1044932977064558612) (lf 3473723) (lf 3473723))) (node (node (lf 12282355879) (lf 810727101253910544) (lf 12282355879) (lf 12282355879)) (node (lf 129207314800843) (lf 9298167918430513791028) (lf 129207314800843) (lf 129207314800843)) (node (lf 7852679251) (lf 108858027065412) (lf 7852679251) (lf 7852679251)) (node (lf 3424633) (lf 1062958370958917668) (lf 3424633) (lf 3424633)))))))
set_option maxRecDepth 524288 in
private def p27996 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7be0eb81ee850b07741424791872a43121d3c395074d0e961ca83a487470e541d14469876a11a21e1c3b107850f161d883c488cb0ed42324467876a119a257c4d3095d12ae26984aa8e771e4439d478f8f221e3a3bbc7910eed1da63c8876883231f3c0c847338f9e1cca3c1c7cf0f851c6e3e7871a8e571f3c395400f8f06003a3a6c7830e991c463c187108e071f1438147ab8f8a1eaa3dac7c50f691fae3f687ea8ecb1fb43b2475f8fda1d7a3ddc8010f751fce407880c8ef7203c3bd475d901e1d723ebc8170fad1c1640b87048f83205c3e047b9902e1ee23bcc8170ef11dc640b87708fcf1f9c3f945c9901217223d4c8090f511f4e40387d28df3201c37c47af900e1eba35bc81f0d6d1f9640c86b68fb7207435b47d990361ada3ebc8150d6d17263f285c889eb1f5c27a47d58faa13d23e9c7d309e91d063ed84f48e7f1f6427a41918e7e064239ec73d03211cee3a081908e6f1cec0c847058e6e0642007c705001d1c0e381800e8dfb1bf400746f98df2003a19bc397066d0ce61cb833886770e5c19d44ad89a612b2239c4d508e511d626a847488d70ed423544e389a2138a8b4c1e122d145860e29160a2b70e748ad4c3583c230d28a6c39d2299447e374911e880f0ee420351258772449288ec3972239449e1dc912684df0e84137443989be10e2114c1e1045108b60f0822c84570784115440d87721032202c3b9080910ce26f84328863137c218443789be10da17fc39f05fd0c0e1cf8302860b0e7c1824355873a0d521a7c39d069d0d361ce834c840f077c103422f83c208ba14ac1e305290a660f1829887b30edc1ec447f89ba11fa17ec39f05f90c061cf8300853b078c14e429783c60a5a14dc1e3053508c60f0823087b70edc1ed43d7876e0f5a1e9c3b707a50f561db83d488130ee4204440b8772102a25bc4db096d45961db916495470784551510b873e442a8bcc12f0f961ca640087288e731ce40c85177807e0eea7f0cfe1007e039407e9175a2820eea8b9c0e522a91dd63ba87bd8f9e1ef23b9c8010ee545c60a6817ca2df185c8b6c3bb0f321fd28b5c0e322a945a61308085045915062a485410cb5459e2d585ad0a25459602d854b07b5458e0f186730cda0a72064c0c9018a00b21ddc3af0775458626886e909c5457e0db835d0276059a39ac7910e69454e0e29152a2bb073409b515b8ce60d3a8acc5cd0b96144a8abc39f02220bf23ffc8010ffd45561d7803f01f645041dd4b7796ee2c8458a835b15d5454e26886e909c644841d44c358772165c2894b77986a2e0c1ae8b7686a30e741a851518326067409b45458a921514369428383ba0a0a8a7c1c7026d30d61b38373186945363398350a2331bb488c514b8a6a01342ac914980d6451e3f0870f8f8a1c3a5f2c0b104b90d4e1ce835297a30e7433983529547165c046822e952f1b5c309868c8baf146c2ac45d38bae174c2894a8f87de146c1dd4a8d95462a345478bcb06362f42547c30f06262f92546caa3152e2a341888a8e8f331f143cc514581ca00f4163910521fe03ea391c7c50e45450e2fb85ef0da545063cd87258f061c9289fc4f909f619fa21ac4d9018610d289ec5c1073602c412d513b8dba0e9a3b5c8070ed544e62d1859f174544de0e691358186036a899d1330a4e148c85f51339ff2147c7fd42e787320b9a898c70b0f29447e1ca911e880f020c203512f89ba045c0168149035d44b63c28761902e1d820d5c1990356036a895c7c90e5f203c39751298cde19b428940ab8b1e176a053c0a7002602aa893c083081143ae26f80cd21d54496041840aa24714ac2c585b2a2431e343e6c7cf0f99447e0e283aaa23b19ac0a38338a2370e7433d91198b961b4a88bc4db073a19f436951158566038c07e51138a3a07b2888c1eb221f01a4876c7450e17202438547df8f260eea37fc7950dfe1f7c87647f98ce61b4a3f1c7f90fc5443634386188e031c043f98618a21718e408e8300a21317c42f586d2a20f039407e51058a4e0b1c0f75103837206442718737102e1f1a880c0fd21ff1d24390c7e70e4143f6083862321f704c487cc64d0e561f3c40150f78732041431282e90c9a43d63b888170ff543ce32890f18caa1b4a877c3b90b2e023420450ed89de1562873c0050006439a872c08104be08b23a7d0e50e9d43ae2ec8434a1d3137c2ec8438a1cf180414147a382220c7c09b475789be10d2383c7070ead1e763aa87c50f451bee37d879ca1cb201c3ee4759900e1d623d9c7010f65438e29a83c4a1c31bfc3ef476d8e021db23cfc6ff0f3d1d4640487508e33201c3a745b98fda1c6208bc117023600b22dac5b909f216d286fc119022a00b286ec10f021a00b21d4c39507512ade04980d495472a8c55b8319061a2a6255bcaa318260c2c55b4aa3862e0c2418a8aa2a1b70bac19641eb83ae07aa869c1df0a060a4c10342a18542434c86a50d79e2e3bb41588f34a1a7435c7f882a320c10a8686982b905420ad47ec50d98d821ae40a68350a1af0a9c15e8fcea1ab4344869d0d3055a0b0c7e650d39fce0aa482d50d19fb641641589076a19f324422b8a42a19b113c229843b1495432e18a8317112543262288455087e31f2863c05300ae06ba01cc039218e00c401a8ed2a18f00e472f803b1c9d00e60198039007a3942862c1c5074d) (q (ReplayFast.packedGroup 6 0x2a3414f861701f61b5c40c52698d020e3a933c5ff1b7149963f185a8a4bb35bc120823324b9498e63b831318211da63b486b6954b0e741d08aa51512084c53d5261873a0e8492c525f97060c3c5b5525d9b823694927c39d074246d2546cd6f151a36a492782af1a85496e1ce838aa4b30204114525781f643fc3e752558c7a0cb21e3c04d078d493e9278db2a4a700f4928c0fb21fe07b2927c529008207b43a5879919ca0fb4926c041243d492e29f83d8a4932f34548830f17b9491692481ec951b0e741cf829501ba350c6e282c7007a149c0f6874b0e921c8c3f380fb248a048431e832d151a36aa924c6170fce1d22923cdc10486345a922c39d073e0a5c2fd86171b89490e3ba8474a4830dc4404523f872e19943eb523d8ee21e1291dd23b247a31f42268a40a47b11842248a3ca477290c63f844b1921471630491c4a473285c22b8be08d1f19943475237807a07a291ac095036a05a227ac7b309e948ce311810708e948c601a8527057a48be035922da1da07b2915c3bd2453153c1fa5227817e03040165183a3060eaa912c13b0cca0ce2911c1070c4611ca910c27b05a5487e29483ba8eef1ddc3e85219a1be00b41448300a273486489c8b9ea43b06e409e912ba256138a90dc313020a18941745219a272169c65e5217823a11fa90ac1bf02614846311864896cb04140838b64a41f168c2cf8ba8a3f3168c56d51d9829a0e040be51cf837a0dc436e8315074d463636e86632319472e1ce814d035d460606585cf23b1434e0a683529973018c8e84bc7a1a6473a509c4c914262f1c8fc4c4d83fe09ba5e3ca130992472c65d8ba5241e030c1388bc7242631dc04e81c523be296c6269181098632e28e5c27108aa13245d092110186284c909808f013a168c8e58a5b23bf08b42e891dea427072489a521189924844652c43f1949484622a920f8992284c654ccbb087a32a2906c5d9019a10da8f5c10b23d5482e1ad8213233948262bd820ea40f0cec90283a8a303084c1ad866b028e460419d92058ef61e1a901c0810ebd472e6398cbb17422f143ad8c488ebf1634116475b8b820d6c109824b0eb61d7c3b0878b04b606048c3519b997611446494a1384ee284a87bd12d04b5296e1c291ca945b07148c04a13a4064814509843d149d284e9019205147209cc37685cf142617e42bb844f1489284e2e781c5142628342cd85ab21ee28b4109835b23021e343c387830eba092c20984c314b619ac8cd520588ae480a87bc673070a43da901c4c904e6297c6398453192615dc90184411949480e2648bc5016207045d086ed0b9e17e42cd85ab012e480c9008c490ce643de0a68bd122d243dc116520184260d6c900520386ae0e1462482132403092c3ad875f0ec21e2c12d86a9075147fe8ff8a5f194a111c64951ffa3fe293c2218a44a3ff11742258c80a3fb10f422b844f147947e68fc8a5f08aa298a8fdc14d229947e622b8459197545a60cf916906a547a619d91e902d147de02581fca3eb03cc0d98166a3e7198c34747318e6205b28f8c11505f947be13e911ca3db084c89e51eb8c4e0b9a0a9c153035d1cd639a8168a3d31ccc3c051e7a1c21e528d3d1a70755471e1ce91c6a3cb0dcc8ea51e38e5247863c483aaa3bf165c3ab51dd8a8e0f628edc2770b6947661e68436a3af1e0c25751d5875205a48e9c7330f1946be8d783baa36f181c31d512f813e44ba0a5c13b236d05260a4814b005946de1b591b6a3a3041409851cf85ea0a628e6c1af05ea09ba8e5c14d17a1472631886d2a38f19dc1a891c58c0e1b4a8e1c5c704b547062ac91bfa1c21d128dec67b06a546ee37c874303dd46e609d835d02d1464e1bb9192a36f199419d51b58b1a08aa8d9c6dd231b0ea4600c68f17fb1fcc3c34bf184260cea50fd1b317fa2fc46008277143e114c8c64bf1a3662ff4248845117e146ce22a8c0104ee115c50f51b18aee2f9238bc1310e521c5a8d7c74d0f3546b60d28136a35719ac1fc84aea3530e9c8d3c72b0261469686f8302a34719f425b51a18c4e042c23a519f82220c02398c7310e5204ba39ac735102546760a3866b067546163b08779230a096a8cdc147095d46660888302a32f08b41aa5195820e04c28c9c6dd075146462a583d8a31f067c06d518d89222fc28c5c663095d46263c18810a28b1fa43b08779228a096a8c3c6e707514616357833aa3071c6c3c6424d875209343af878aa3031ba41d4512ba25605a28bfc13d02d145f600d822ea2f704ec0b4516f810602a28a5c6a507511fbe3c787ee8e571cac3c65145830e0cea89dc5c704b944663928740a22b1ecc3cb44ad8cc612b2889c7f30fc944463f9868ea20b0f6c1fa5103810a43de0468756a1cb06443ed50e38b9e10da862c52522dd2f962e785f8956f1b6c2714a8f8fe61a4a3efc5250fbd207e2689102903b0fa48a5481b806a444240cc31321ed205e0da8ab6902b00dc547480f8cde4462406c39b17c920261ca913a900f075c8a248018762438a3f6c03d22091f3e0eb91128f8b00fc88a47c383c243920f4c1d703d10eae1ca83aa84b70e6c12d422383b6088a110c1db04410f061d883c0878f0ec41e342e987320ba20fec1d903f907e60ec81f883f707640fd41f783b207da12ec39b04b9095e1cd825685cb0e641724259873609620f6c1d703d9) (ReplayFast.packedGroup 6 0xa5414b801501ba008c2fe839d02f60e222fecd9f1b22360469f803f0bf635f41628cd70bfa39346cc4cd78d0218643fa80a90e46057488345fd807e0e741628687221a2f6c5f387f506ba37122ebc71903f504a603c81290a4a3602094cd9f00f301e429485271c3901e62eb8e110252335c69d8e110bae04a466b8d0b1a5e03946628041073a0e7c16385ff03da01e43a587490e461f9c07d80fd0c2e18640d985fc99af341467c8e3b1c960b1c0728cd7008207b403c874b0e4603ec0958cfc9ac7005401180a499f301041068d63058e07b43a58723014e057488380ff1bce04ac67c50fd803602926b1c04124fe358c0f6874b0e4603f46f5c15d014d358e15d8dea9a0b34146af4d49841a3522682d25d19b7106c6b141299c22336c08490fd019e384402082bb03da1d2c3a487230e1e1f9c94881290212010406782bb03da1d2c38792911a09300e00a8023015104a61ce839f19f203942ff910701f6185c30c81290bfb0c4c18d85fd06d6300a2fec27b073a0e7c189831b180604ec0b4872d0ef20ce491285fd0c3143f670885d70082336c87e82c703da1d2c3cc83bb24da0fb467c526d858e07b43a187af01ca01e42ff84d508d143f6067810921fa341203cc2c700f1336e067810919b643f602583ed24e138462eb8e111aa249f4936407983da17fc07283b5021207641c987430e961d243d787230fce11a4235910701f6185c30c8623020e198c09e81b30dae193487e880300961e0c0c886f900f212ba948c04b0256019293ec2c71c3949b601e810919d6083402581ed1bc21d2c0958e2f0e1e114c032525d874217cc13c510d8bfe4432667cccf0fed393627d85090b6d39061ce83a124d938e6025806a8baf497471c8041075e042429b839f19b6012c1f788150f261e6c3ca87190e221d3487081fd00d61f3c2eb830d02420a7c31e832d1a9138e692e8e39151301043e7874b0f322a2271cd25d0082042429b839d073e0e8414f82c705820a5414b80dd004617ec28482311a7637447208df91c7207ac11b838b0d42393271cc3af021207643a187af0fa611ac2c18585094a393468b8e38a4bb497470e82c71aa1497692e927d0f9d4976675874521c21d2c38781090a6e0e84025803507e24972947c39d074216349365289809a4a22946c069228e155a945cd25046a3732944c425078933c629a8556821304241058cf0a50f30241898c5aa50b1424118527f81ca390293dc0e51b2149e631e8616a4e701cc03a8dcd24ae3812938c037077644c4034526f86260c6c5b04dd38a0216da6a1c39d073e0e841158d43045136a6387927a99e333c46c3cd870a3a146c6c04d879c2214a46cb4cf18212374c6c38cf11b523842714c7730e6d36a60208da924e638a26fec5010b5d33c60848d871ba649bc6fe83af008207b43a58799102a374c6c3804103da1d2c3cc8da919e20f841dd4dfda4fe1d1487081091b5237f429a927924e21562941c4f70a0216ca93cd279021149be0848da924de04246c38dd324ee3872940c5570bba16d293fc1ed24fb00d46754d879b02361c6cb52678b16449a6c3cda91b0e337c29a804d07c20ebc40a87930df60f143ca90e10f361c4401b9266a4e707b43a5879924e60eea93dc04d00d549ce1f18cfc9c5f00f4095922e9ba70a7c9398dd324f638726e9c29f24e636a41cf8dd31b2e361c6bb83e11c5e35e466f8037009a367c30082ad1afa496c34083bb0f361e5c38887e700d618548fec12124a938be1538d9e9ba7374c0208da91c5e392c29a83e11a0a01348fe83ba9ba70a7c93982b1057a08246e9527b9b020ac46eb52798c8a08246f05277808246bc0f65275883639326edc41b1bb549ce1ce839f07420a5c14a8503003a081a937d26f1bfa49c61f48ceaa4df36a41f083ef19e149b60408230a4d746bc0f552698f320eea933c069089a155a92ec0690aae033c2ee8278a4af0e741d092478b2e023411851fd873e1e6c3ca87110e9a438403587cf0ab2048414f83190c7a0cb46f551bfa37e155a8e0c5830fa5371639180fc9b831ecc3d04dbd8a3a47043e74db989ae02f40c84db393ba0c444ef4daf8e061d2a6d5d1fd219a31f42208a409b530e7c1d08da58a96016c1034d6f807a0aec09592569a87140400d82069a2f162c89241098212350a672c01b0145333e3a681ec951b14d41e041099b72333c3a1876b0e921f9c546829f1ade00f43a5872301fa03ec6728dc5021206dc546829f24ce186430b83770dba0c6c6d783a71b561e2416487731b52486c1414ce5a4d635ba667cccf1ade075c3f68dc4999f35bc1ce925d248e36bc6d28237046a370468b8bb98d422a960bd838e903317cc2da41099ade20646de851d151a0a7c0848d43007a07bc3a587991b662a261f583ba920f0574934421986d62dba084cd431b7235bc01e92471b4a49746d788191b7a14740eb8a8d053e333c1c983a119ca07b43a1876b154a0b246e28da924ce0a141418333066a0864109821b120e0c9c19487d30df22a245dc85310a66011c08481270c864392552c20f1033069c0cc8d431032491c6d2820d19ca04dc6d5812b1549491e6b79261249e491a40ccd6f103249ae2938dc4903337146b78a8d053e350c01e81ef0e921f9c3a587231b720e7c933861910322d826dcc0e51b7120666b7803d0a9e))) (q (q (ReplayFast.packedGroup 6 0x126037806b036a01240238def08e939867208d0f007e13ac1f583bb0f361d347304cd3807e0eec3c9876b01c60a0c90d9154999b137426f8cd322ca333291bc4dd09be36ec8b28e269cc307b47304ce789ba137c67a916519cd36b626e84df1bca45946d6522f8d42133287bc7190e11398626e84df21ed359e040822c8f8716343e147a58e221e926acc035009648ba687ce611a1e48dc6b38d5509b6345c2078d58a46f398468784db09be104491b524189b6137c2035237880e35628e0c1db0a2e470290bc31523cf04bc39583a6a3ab09dc05351918bfe185a730ce61083e359a716c4dd09be14dc29a8e2c9037012c40d4e619b2239820f7c23f058607ba8c7c4251c2145e68f383ba9c5b38b48b28dc2a1ef14dc29a90e79ae245946c44e73838a1ba41d5912122c138de0258e369cc3356420b8d549c47137426f85370a6a36dc8b28e229c97146c1f785589c930fbc0354e4189ba137c29b85351c7736d48b28e009c6f034c9384e1589ba137c6e391651c6107be28e803b03dd241e29489069c23014429c83c49bf3136c8838619085705742154def8f761cda6f3c107037e1b6c8bc84e29ba7012c37c47018e021e5a238ce1508e2103c71b4d3589ee374a238c4db09be11c42038d34881b136c26f808d0b2e1032238c4711b223922238c4211c2910ae34084cc885311c4237842b0852439205dc455159102de05b80bb0df1377e19e838a9bb70cf41c44dd986020c0c1458dd58406144a6e8c0bd238537268a080f69b8b02f42e390f69b3f1b9c1d24d99838a1ba433183712482365e5fe868c9a33180407183bb0f261e6c3cb876b0e4a34626c8c4db09be362e2c584049b0f1b6c3494d7d8c46041c371831b07561e2439487bb0ffe04c46bcc47507d219326bbc67d02b20d4a6b9c5250fe21fd43b5879921ce0eea6a6c05b232135261c1914c8ff31bb43fc4d4786460c0a6a2c193231d34fe139822c9a7708d474b4d379a6e0ac41598e5e9a6f39841638e729a5f14fc1eb4cfd847e33f2692c509045d348619e8aa29a3b1b242fc4d11867a08ba685c51d03d533f61608163220207ba67cc58b0811332e2cb840a826b04d409981ae979714dc02581fa979314d41f4804d07892eae29a83e925111d0629b91f68e0f1c1c3a04a898c72485a483c04103dd17f601d80351cb103a607482a9050a33e40f741f58ea21d1207dc00f00f233f4483852900820b4c6658bcb01f637545d58ddd03da1d2c3a487230fce37546a381f51bb2441c2ff8d1083eb0e745a940fb8a5201041d7839d01f635a46fc80e303da1d0c3a5874d0e461e6407e83bb03ea2f4c1bb8bdb098a113c5eb41f582ba17f419881f51ba103ee084839d073e03ec6a692611a8a2a241988d5f17920b646a440fb8c0214a40208109073e038c68581ed0e861d2c3a4876b0e461f9c14180fb0c2e0b64090863d065a377a685c0e30c0214a40208d2503d92f2e6658529008234746858d21179634ec07181ef0c0234963a1874b0e921dac3918d198fce0a143e28d1186d6186266dc529177301040f64907801e01e45dc8d1d1a1634ec30082af01c6241a5dcc00f19fa01e45dc8cda9a0b04a43244bb9873a2ee266dccdb1996376c93a80e31a09332e6658d47058e377267ec00f00f2375c6928d5119fa038c1578e1d1a0b18044834cfd9bae04246a88cfd05b23784157803d1bde34140f685231c2e4a3c6e68233246d34166eb8d5101c60abc01e839f0e961d2439187e701f604841698e1d065a149c300927899fb00f415780e31c3a149c30081ed050633e63b58742920f00f4293890703d9337e8c98cd78e0a1e12140c1b723a907e614081f8920f0e743a587490e461f9c07e89070c312a262948a8899970ac41578d68975b14a402081ea83eb04240ec839d07420a041ae8bad03ea07cc3a086f90afa01c41184bcb8466090468c924f1a6d2eae11992611b912bce1af8b5482531e3c402400f80f235dc6c08d11025235e400782d31a7e35f415580e31b020ebc084839d073e0e849308d7306622eac5e481f5041a361c6cb8cdf07de20548aa879502424384196863d0ab12a963718649100a1e3c1d5476f8dc60eaa027c37716f1003e03c8d771b0234fc0078d110ede1fd46cf86010566013a3b7c7231b3e0e743e2815d0711003e688839d053e34fc6cf80e3007e180402787f50e4603f40ae800f071d013e292839d0c321a04552400f9b3e1804292803f01c60a7c1ab83af1a22332c08483930d02186493087f10fea1fdc6b9876b0e460a0c14280fd01f6041419981b3001e1c143968168801f076403b804f001d17f61ce839f17922f2c1ae8af2825334fc6bb8d1102523642252c7070f3504a615280e302120b6430282830ede1ed423584a50836103c6cc8d171b1501e603c8d9f00f236442ff81291a2217f414f8d8119f234fc1ce839f053a005406e8023007e34bc66b8d991a2e129423587b70e4a33f266bc0791b2217fc0948d110bfa0a7c6c08cf91a7e0e741cf829d002a03740118d050c321a048868cd69a5f103c6c54d05807e1fd43918cfd81fa05740544cf99b2217fc14f83af0a1213ec7208d73083636646828cfd0c321fc43d7846b094a44946c5858519f1341693d8d3e99fb1a047264cf9821207643e985371b2e17cc2d94cd7954a35f22fec39d073e) (ReplayFast.packedGroup 6 0x497a984c86f10e6144a47ac8f111ea144a475c8e911d6144a983c28b06011a9e188927a8c9f1b14364877323d609ec305464b8c9e1a9c3255305813636d2981c1b913e54c06503844314094bfe3e587c90ffe1fcc32486ad152d4bf604d921ca5f7021411651f38f92026c397917aa227444c8f952f986ea0c6c40452e78ffe1fcc973416b813605aa973c61325cd4bde54484a2951f1b5c8e783710c262a3a97ad2f506360c5c53b52f594f60c645aa52f381ca33f2978c7f323e54a561949294a5df0c7497252ed867a08aa975c09515c54b96143910aa56b04741824fd39cc23b141f48d369cc339847e992e520151e963d280689a6f34dc95a52e99f5e0fac7d152e78d161ab43244d878fe6361a972c2b3058e3f52616c31b061e30b2971c1c91c294b861bb8790a5bf0c7416a52dd850e352296dc19d06091c2e08282e68dfb01a438586fca2f706e41b3917aa5b30efc31184748ffb1fcc3fe4fd39cc23d62762cec51fa54b5e8b283f497fb20245fe91f2a45b0de458f416b81e605aa032d22d00c94b5636886cf0d920c141a381aea5a71894189864ca5a303b40d752cf81864b3a547ca8f0f0d4b3e03f80831c2a4aac21952cd81ca11a2965c1f503d94b2608e8302a58f116c50445d78bae1d0a962c03500763972828c3e320a1430676690bb07c64302932d2650e8d4aa607692a8a5870ddc4044735827a1cd48f94d379a6e39b41578e9aa5830cf4168416b82d605fc0b64167830a059a95fc77305cd4af623f84a2a57705ec1c851a9956a0c6463b4c6b963e190c6355001837a46a27e9d0011eaa0acc7e950059ff23be420b9004a4eb49d47fc841d1df13186638843d18c14ae60ac8354a1f3189487c8cb8a56f14dc5e5874f8e9e155a95acd371d054a5e37181bd252d4ace526843d14b94ac61d392af82521932956cec91d9e0f8476052ab80b211e41ec52a9867e0a6a953c7290ee61ffc173812f05661922952c6d70c261922948c625020a4392672c01119c92dae9488b6b06122e0a7efcfdd1fbe39d2951c4a51b594a8633187d6a53f01fc0b780a8a53b074c0d7529b9d060f8c8005299971e0c6c5bd5297a43648f41d34fdf87c63f7a53cc31114f14a5635e86c90ade196a949c0331cf14a46186831716c14a3e1df8474a51305ec05352818996029a890c3e907de42ba3c8d16122421e42398c0f303661cc293fc1ff0605351e0ff8d46a4f718943264b798c260c5c83b4b6f96de0dc41ac8b7896df2dbc1b28b84a4f349e47fa84191ddd49e621084151de549d620d841f1ddd49b601b83ef21ef012c5e590f700d1204630080e305090a0e07182828fbf0ebc3ef46058dba2042074c60501d139060e08e40a21b0b148864e2f857638ba5e3c057178d32e60dd8cb8a38314ec8e04e2d81da38b2930c1b909c51f6601e87d89b5b146c6d647f9873a1fe26dcc39b1b7146ae0a391aaa15b04648565225806a342a6a3c1111a8d17f602085fca3270dac91250e3836e464a40ac3af10291fb60eb87ec8f231ba43c84dbf8186438a299c5331b7d49760f181e124a30e2c1c8923b829a0d5291bc53b0a7a1b4a173c62505cd46fe8df923aa4230aec15f8e82a2b31b24362860b22b1479628284fd0af5475e02c83d4a37f46fc8eb844708be328a8ebd1bf1496111452e51c18b0e14ac28951bf88ba116c2218a4ca373150c1eb510180aa06ba873c44f08a6114452e50ad84020c0a7fecc5f088e315a720c3a3225a203271dce411ffa38ec1f28ebc9ffb3ff4720c3ed1c813ff671d8eb69eff0f9c7fe4f7b8a6e07ea762cec505620abc7d34ec59ef60b1c8334e619cc241b41638f7e9cc30ac41578fae9c830fc41f390ac9c770fac1ef8ec49c5b068c0d08e23a38a0a6a70ac4df018606ba444c1bd025d221e44388890a2537e60db81c1037a27626f7c597011a130c2054dc78ba2144a6e1c1b90dd247926ddc08b0966102a0a9c4db02a5204633191f3231a20440bf91d69b6f04f40dc81689b6b06dc8dc4db186220c3c56a42838c020a0a6d6c3e122ed369e2248b869adf03949294cfd807a44040f64ce7a42233363dc87fa8fb30aec0f646438dc24872299cd0f015e36d41f085330a360eec3ca90e10f2e1f9c3cd87251b7601246e386431b861f641628db10d424a023ecc5ff09b237e2321cdbb015e36d41f085330a360eec3c98dc70bfe190c6db86fb076201242c087d3001610944004643815e0ec4024840d1b22369c8e08dc28bc7008c00a80a08a6701046b840af815e13ce26e84df21cd02be0578d0e81e3137426f8e3a815f03c467384f31ade02bc1048dac815f339c01a851d03da1d243f3874b0f32136426e9251024214cc1ee84a30c7a385405786168a670eec6da44f3858e3852278c51d057635bc0048e2e894f46fc0f640f7807a33f2078c0e5246d02be2ff9236809314dc29a8ce71a1e14d429b8e4107de00dc666853309d613bc26783bb0f261e6c3d787250e2248dc05780e508d203dc235813d009102be29b85351cc248dc72083ef006e13ac1dd87930f5e13bc078846b024e14d429b8e411c2a398407880af199a048c267853309de0fbc01b84eb07761e4c3d7923708d211d43df873b0f761e548708531094e12a471187d91b22190c71685e30ab902be1f7803709d60eec3c984f109e6011c37c80af24e1)) (q (ReplayFast.packedGroup 6 0x1154639519ba2be114422a8c56a2bf31642278c709893490c3854b43870e0b52367c4cb0d9d2ce61c3827104ee176c06184fb03920c7489a8d6714b62d0a588cb3916220d6c5734bc58dce17a204ccbc5174232ec59f8c490dce17a4109875b04b2092404c85371b79453637385e90fde461a865c37306ba2dd259cc37306ba2dca578cb1116722b9c9058af09bb30c749908dd89bab0c74990811d25924c1c6ea4c21a6c63082614cbbd042630ea554d15b257e45324a3c9471311059e3718aa90636059a610d34500b6432a603c195034a036a4a3c6e3138a4c344a346cf84ee09c42c385b30a561b3c0e68327041e4ac409b46cf8b0e09dc2d9852b252a09c42ed84c50b361b243678b030f121e343dd87cd16820fd41de83c922c22f145d08ad519762cfc658809b020e11d43ad8627189230a418e934296072cec5818307180e4d0c5bb8a2d230e32ea603cb0b271a28b41b9925f15092d063c687cd22c2466a581c3a307561b9c5a046cf898a2cec13882770b0e16cc2ed852b0d9e0fd41de83c90d421b8c16982d525be09ec18383ab0f121e343dd87730f9a138c5818a9f23d62b32581c70b24663082367c6cf098a09dc2c385b30b361a845814b2996522c3c577920b15c52c0e5818b09860e0b52554c7cd0e66138c554915f14e12c0e13882770bb6030c96f86e316760eac13b8b03160f1e3439987cd0f121ffc3718b0909c64e3c04d8b0696071b8c59d83ab0f121dcc13b80db03262f448a6821104f62c0c3c3875d0f1a1f343c487ff0dc6138c9c783730136092a367c58704ee16cc29582710bb61b3c183820f180e0fd41e691ab2689301e13b86cf06220c6c2628c0723571a8496f4c0795362a7c22d8aa08d9f03642c382711ace131459d82770b66176c06184fb0d421b3a584c6e309c62c1c6da8c0718764c346234b078dc62c1c595930d16791b3e37183ab0f1a1ccc3e687890ee6023c36292df09c60b4c13d86cf23560d4c09c816906e62d9c3858a8096072c24581845b23554e3e3718b6717164c345cf51ab94e21c2c5834b438d9e0b4a5a0cb4306e62e92581ca6f0e162c0a584ca730e162c2259dd35f037a06dc5384b37966e0d7c1bb8b10966f312c1ae8b4096172c2c1878a748d9f1b3c14e4b158f061ccc9c78b37162a46ac59d538f988a05a29c6cdb118514e2e22a8ca892f725ec449538993e228ea8c4c6dd06be46ac8c4868ea70b184c9c291cea70f112c62853858252192a514c05103f927c64f889f306d628a2968c6e325a105b6079816c93e30d7c1bb89f0a7071104651537d837a06cc4f942e982020ba29a0d37d155527ae9a089eb14720c644ef49eb862a0c5c4f55341943e285c18d89daa56304449b14db3850e4d041a84a278c4a0c449584a21944e36cc18d83131441289e51c89eb061e289a02ec3d100b94e060db93809ffb3ff451a538186de4ac2051c017004a028a9bfc3cd00b94df618c8bdca6f70a2c3054bd997b210f4227898094d729b41888a6aa6f324f4188887ca5a31b5c63a497b92f60c3c4a746cf8da21b3c07592d0a6ef1b8c1d3536d876e4db29bacb1d18620dac63a537386be2c3a9b8c54307b54dbe20b8fa09faf3d6c1598fd6a6db0ee49948afd818610ca1b1cafd17c630cc1b18b1ea6d71b843718c70a6d30ac47c04b33887e2cca958c6e325614876590921d18d94d9e060805ca6cb188c682526395420c4455a4c2d985a498a9b1c05726894d8662c8c9706362b02611c6230c4a308a9afc1c5037206fc536535da15a48628d4d1a917c54d6e63881bf15694d662a183d2a6af030408c805c8bb713dc2ed535598f22c7c1b58c329c2b056c70a50cb8d9211fa492cabf0636324a327d11d0c9e1df2440c8812196287c18d8878910324944bd8319110125ae4b5843b12dd4d4e55981b31639479e08391e6a6a30c6c18b8a90a65f0c5c60d416d86de4cbc8e9816c98c3318422a843f18bd4d3e295853aa69b1b4436286cf0d7a48dc29d85db89f2176a622c13d027631125ecc9a30876262a5bcc37116f12bf69a68afd06ba2f629a6c36f06b22c4a994c50526514d1636886c50d9e1af49a2534b8b1e102203ec07f00fa06ba9a4c05507ad4d1e2c8822ca68b15141035343850e35249a0c19d06014cfe008801b01514cf64ba843d12dd4cee14792b8a6731b5c271533786361e426bcc31b1af14c6e30986e12635207e09e881ea3e747cc27153358b2208aa999c7bd0f194a9e0828625254d24f6440831312794cc622e9300a65f06dc1b783a6a65b04e41aa500181e60dbc0b34d79820e188c0de86e306ee202480087890f761ffc6bc416783660e9c3c4878d0e521ccc0b3532b862a287a472c3b71512239256fcadf15ba0d745a94adf86de0d6456f52bf82aa08b239bd2bf0e6d4c9e99383049a0b0c6c8e786131a094ca628585daa64f06741aa53258b0e16c2991c14d07020a1c1a8532183be078c17f531f8b22359a98ec6c50d7a4c5c351416782ce04ba98dd2ff09c54c6636286bd070e1a8a29dc53b0af54c5e2c385b2a62b00d488792249b8f17546e35313851e0d42988cae906ee2e9a987c019004e02a2947c37d15c1042e085928ea3cf06f48f3530b863a07fc985530d8aa61a9a469c3b711ca2a2446951e781e60dbc8f3530b85160bfa937c6bd0d920ca432d525fa4de) (ReplayFast.packedGroup 6 0x4c2a385c3130e154c7633b933aa63300d43e752c98c724b228fdc38523f510a626b8428a39b0e848e6530d8d420b5285ac41f08223c8a79bd0b508363cda95fd2bf0836107c78f52bfa102107479452b184863ef294cc6e109c54a56208907a8fd731143f54f378822107c79b4f0b9e16090c11e8fc09e173c2c11b8eee988b4a546224c21a01230847a350b5a532104c20e90b4a5333cf42078f44a52b091411d82411dd131166228eed046e3c22622c243188949be7f68f31046a41120b3c451089e059a930c1310e560e8a779c40f1de546ae77382391f6545b68d58233047e3c2a30dc525007e45b430d4d738c0235cc30c51f3a3e647a292fc1d12269490e143915aa3e73ef411e8eea9b4f2e346d38b8aa3d714741f4804d176d47a67f28f29046a40fa622c23d048a3efa588cc45047a090c738497b962225ea2edc5db262d430e1f783e3218535f60de8d7ca37336c45c051ab9f8208e47774331847e08cc77e40e9866203a286ed0dd22b9241e4838529008246ba8aac0e50a4a45528afc5252015443e16a82eb05a51486290851b2011432628e85230a5242ea82ac6010c31411e3f38e958bfe18625b9c35d16e5263e4e2898908aa263a4e2c44f08a22712729c5d1224a2bf26dac43d18fd34ee7cf83ed1cd11dde3bb8e9107d63a523bbc3f10eed328e6518eb107d63aa2651c3f107da424a622ce53046e394254ec3111539308611a90549833397469d8e809817012c5db426b84d64d1a602c523176f00d488781ec815710b40554b9d9ff2413c119909496ef00fc8624b3b807a399a585c52303d92abe290913292f725ec58e4a999d1a08dc73a4783a07a08dc7ee46cf96522c645bd8367185d193e09d8213066d057e59d8b768133497c53d4015899609dc13886cf01320ca494a926f041615e424d86bd0d8a1a8c1c183570926057c8a980150c9e1cb68648c9102cf10ec651401582be454c0b387830276023c00a8db505021cb437387611841057e5bb84bf155e057a327c6bd0d921b14351838306ae4db46038a99060612fc8a9848505a2078c13d8dc708a2193a00ac0c301b200524a3c43f170d0266138827716164ca404c8327128e2e724bdcc3106ce2dfa4a3c4c504e209dc58593290132073424c933f064e04dc08993710222251c047934d1c7612fc4bd8c60973b0734603813692f72ca45ce81b712f62edc3738281188a0c446024bb7992e0c4460c4b9d95de2cb457190cb161d2ca6594837306ba2dc2594cae306b62c3a4a3c6c5263e45444a34b0b965212645854b7382760a0259cc1b7144d2c2e3678b0b165207340618015226d2ca613b827126da0262585c6c50d7a0e0c35147839876114462341679656114459e409982ce09c413b80c30bb603040d28783161609dc04c931c9617059c0d280c1018612443c14af18626302a53cd25f14f22a12535cf29082642224a3c38306a51e0e8dc84c50d924af2335d08b04863f8a257ca6b1615059e4a3915f208e02661c3838306ae09dc1388099097e0d5c1c1838716ee057c92184551671057e6348c31163a2edc5bf813d0cd6026c10991e8813309c41ee8277097e1b2459487850ef21e343c18733167602648a98af102ce46ac0af809b173a2dcc209866b095d46ae6da8169027a310a823c6cf160d2dde9af9352967331c49ad936b16712c0e79882431fd91fae7999047046a3fba04cc29f0b761b245818b770f0a1e1c3c591530ec21d743f58ba11976168c04c515f8922251a865c5a30eb536c68658ae906b62c4a535c31b14d530e6188831b154130a600b80250151251e61c84c504ee09c436789471532315c22a8c5895332c1c1ab8383070e454c99a8b2b19222e2c614809b0b463c4a4a3cc39098a09dc13886cf128e036c0e48b0715321b241ab838322a62ca43c2876108a230865e18c4719462e7c5a0c2131ba1251e26282770996251c8cd4b078d8a1af43514947898a09dc13886cf16761b1435e86c909461a8c1ab838322a62ca43c487ff128e082c10692c9160e2d024a3c6c50d7a1a8c25185d50ba21b242968dd5128e144c8d582c91842083a61cc27704e21b3c2628c391b6138560e281bd157d36c69a6808f0d8a1af436493190d464cfc1ab8383237238ec6308b290f1a1ccc8a98b2b1b6a30ea61cc0d90d9e4c6435e86c50d460e0c00a4a999532116c8af4b2996762c0c37183a8953f36c49c6831b153d005625f8014962b4a6453e49c9837a06dc537497b87461e343c28733162a1de43718b29050236d409e8c38802b1b442e885d5224a4b3c21980a92556005470a493d927a25ea327cc49195e309c623864f1969251e4a389c8a3571b14364860a98cf1b9c1d5493da6f20c6c49e42e58c4a0b92602c13d02763012622cc45165d3126613830f15a5304e10982589687077c107477787da4132367c77716861b3a59ccb81163e47cc6194aaf88aa457a54ccc7108a2315a367d1ab0b0e09dc2d9852b04e2176c3bb86cf041e4d14008801b00b602a41fa913503a2466a3bbc6cf04ee161c194820d063a0c9c3bb8b390b651dde18384c50d42466c1fa8483077a0b4c13d8a9918ee304c5908c7318ce1b943bb4a9998922ad45368a9915662abc36f8777a3d61ddc9304c49a56211546328c0f0c46041c62452b1a6d630449ad8c710e161ddc271524398ee)))) (q (q (q (ReplayFast.packedGroup 6 0x268463e8d270b3a059c20f91091c3114be24084bf090607bc0c784d10a5e32543188c910b5e167c70c4631831e0ee40f780e909661204709848309a214bc4c4859d19a213042428487099e173c38b85fb019e169623c842f2539167629e86310a2514be23384811c1a11943da85ff076a03a470984bf090612140f7818f09a2114c22887170af6270c2d78cbd0a5e38642d2859d0e7d1c5e23384b10902383423287b70e9a354c66880e91c2607bc1dc818f08c617c470c8ced0066387c6c145fba23e4af2231c5cf099e134491b86d30c6211dc2898dbf10b907be2c581ef07fe118c24084d709a212fc65385a71725118e2338e3f1c3214942fd83ed1a0107be2c5850101d2063c26984d103de391c2428481090615ec645845304ee29620f7c1ef09a61344240848308a2322a0f7c46709ae134c26784d1090232d4650841b083e334469384831c1a322c23284530f5e29643f88dbf221a11dc40784cc81d3119c26984cf09a2153c07485e5083607bc6688411083e381c6938e0d08c61c5c23b87a10b26163c36984e50f520f241ff8c8b08a629623d4c4831b551e8623c8cd1099e449c892842f096606bc0bb80a68e2f381c2cd84d509a21c5c89284bf097232cc34392891be11c5e26b84d509a214042c7871707fe0f6c64f84bd19c91c5e26984d509a232ac38b8cac88c7106c2f280cf09ae134423287b10f52390c23141ef81d2106c0f783e51bfd07be074841b1bfe03a4233841b151a1e843d98ce081d307bc3d580e908ce146471f85fba22a01046cd40e988ce14640c7841d081e03a42fd85191c6644540208d8c8bf7162c68b84bf0b6d03a62678d2d198a162c2d985b70dda1a0435086951a46344c07485fb0c0f17b436945fb8bf6181c6988d1f055a119430c87b50fe9344e3768cc5099e173436985470c6a344c21b8087097e102a689c4d709aa134420284bb193d03a61dc8c350a26346c0f18d131a3e34c4020823301d1341e2618d1699f7135c26984d509a232ac1e48ca08f5b173c21a47ab88ce360c67687ab26320b1c6a947ab9b26119a3d3c7a10f6611920f7c3eb1c85063e23384d709a235ac0c781ef1c32107c6938e0d08ca1edc3d887af0e9a1ea43f88d8319f6118c2d18d0683df1eb469387a71c1a360c2958e131be207bc6d087428f4f35ac6c187ad1a4e135c26886a10b6a17743d58d07012e118c6ad87a68f57177426b84d10e961eac23180d319d91eb66c1852b1c2635ac26b84d11bea37c4350817b251216d406785dd08c61eb43a68ced07220a7c98c4df59b060b0c6768d830a56384c98c8d938e86356e3d78ce09a0f1fb46a94cfb819e383488680a699c31194706471789ca17e20c7c18f08ce35ac28a8717222a00dc67047179b26063e683854f08ce35ac296841d0a2a010488a8cfb0b6a17746fa91af014e05746ad82c70082135c0c1818d031e13441dd879b0f2a1c943a687a922de1f6498c84630e2e03528d7c515008244546984df58bba145402084d709a2033c23187a90f2a0eea67dc6a10a2a010488a8df5058633ec8d793189a0f119c6b593a90a56341a8b7c2c70005341e683841b0a2a00dc8b753a999fe14546b58037222a38f28b7d16f222b0eec88a8464a2df38fc2958e3c9ad735ac8b783ed07d633fa8b7cd6b1c26390e1f88cec9ad714ac6b58e19083e10446938e071c1a11943d787f11c8644360bd8d53221a37c2721ce0d08ca1edc3a6852b1c32360c8b7802f1aa6387e1638b0a88cb17fc26984d508c936862ff84d309aa1ebc2324d6b8a560fb4683c41b1a01119e70f846707da341a233cd6b09a6135470f803f1c86039423387b30f2e0eec2948da0951b135c26a8a8ca2071bd45f2407b8eb201ec111813f0df11cde2e791030ebd037e07080df01c61cda923d335248e1d5a9d3c39f0c5e1b4a665c08d19954e9602d93a4a18f18b432d5051802e00940524fd1a18e081a7bccfd1058e0ac47bc504d87de4142825d04b209a0fa474852eb812e4baa9d2c54b07ad3f467a982b31fa14e8e8e28296a74319cc1aa539f83824e761ba83a8a73707041ad83a8a27702f489d5399863639ca314c62b0c52144a8b3c6f122ce18a432d53978c46193288fc1a5086d36e613c80cd0bb24df4875472b8e56319a254c31b223d11ce2e3839b09a61e243c687850f7636e43eb84a908e54e56012840a80df023c07d406d80de000403653938702434a9c8c5470da54e3e91b857aa71b077c137537d954609ba9bcc209026d015602a83d4a6eb07041d4476989ae0e6c2e3876904b94db60888136a413077c28384ff24114dae09483a4a6c74d8c5ab8b7b06e22e429b1d36317ba0dd45f9536386da0dec62e48df91ba237c016535f8cca05fa6fec4f71bf94abe11d8fec95e72d4c5798b5ca40f4abc1d55187836a0dfc04987349adf0dc436e8d97239d15ae2c984048ad31b1435c85f88ac315842b591288abf082418241818ad2157c894417f86b6084c37385c102fe096c0c08187240d05fe3b187610ef61e1419d817f230d03fe2b1856d225103e62948d6e800703fc00180f8a6b7075c02593539b5e07a25a2c35f16892cde59b9374a69f1b9436d8c78a21b147c8864bc781d62f1a290c5290a412abe2cd8aaea5a31b84968534d83764df299dc6df26d54ca62f5934ea60f18cc983530b8c66) (ReplayFast.packedGroup 6 0x107c85d48098b16102a3fac5650ade144a3f6c50d09fe16da3dbc7b71e3e103c79147b7883a104c83d47b59df208cc78947b38a0e13fc2bd47b1848a3baa04cca7901311eb67bc9065055e3e8a3d5c51b22bd1ea69078ba50b4e33022d7c50b09fa16ba3d3c50109f215ea3d0c1e127191c5e317830087430a2417e43939e16413c7fc82351e790cce6c087170f420ccc07d9273007635441c98dd71c3a0b1c3d5439382120e7c157839316a2076413f827d03e6232c9a94393873e0e845a3827d16910cce07d87a91bae0ccc0718d508667360401d9273073e0ccc468829f0f4d0cce3d48dd7053e1c5c6c08cd102120e4c1d0827f05b237846a880fb1c3a00f493987ed0e861eb43d883b3118e381492b8dcd064e0ca4199833504a6094443888f3037a1b8c94847b19b021e9e3d381088f5b04240ec83a111b62d340f986f88f53354470583b51b0201e401d9273053e1ea408447ab9c160ed46c0810900f200ec93987a981ca1e9e9ad8cea8e2f360408481d9073a0e843d38d5101f600f493987171696235c0f987a9053e07a43a186f901ca382a3d4c0fb0e2e35446c0839d24fa2d4a3d3c39d073e2d7c3d0c0fb0e2f360404782432516493c70b46b38a6e155a355c1bd0382279a33cc1db00e61be233ac455172518c62938ccf1d2918a629585f30b61182e36e831710121e2497387868baf17fc23545a58bae07aa2cec1b9225514ee29f83d288cf119c34543c188620f043ab452f82b219f41a8446790261e3c1d4416d862a05b2232cc4918e10f060cf842f096d063e18990f8831b30041d34183a72a144a094c43108661b240d2847e81d305648d140a38a5e135c26883c10252028c25f8ca6814714bc07484d509a2028c0c1859c814712140c780a30a5e120c09483c109a2063421883b708ca12fc4e6418d814603a40c784cf0d7a1b1436885cf271e14ea094c52f014603a426b84d309aa13446558ca10906121c2428c8b159e32dc0c687570b9e32d40948c68878314bc05180e9031e119c26984d10782120c2d28c8b090e12145678cb70c262fe4305818d89a2134c26b8ca101862964031818c8c17134426989b909ae32844dd86ab08661d5c23b86c50ba2371c6ea860b184a09ec96990f50e15169629783c10906135c26885a518fa14bc2fdc16704ee43322d2c18f014614bc1e0848309a216943ab843101860edc232898908a621722d2c18f01460f04241868101d2133c35e86c50da2173c242938f1c6a384c99284151c8d0f0626a84d10a5e0f042cec4d509a214bc05184d7193e321c2ce87570186114c52a459d89aa134426b8c9f0b9e1692297c4910a5d14ee71a840f1c2514be24080a30972134c26a8c8509aa134c26b8c9d08a2114c65687ad14a511962188757079e067c25b84638cea19e428943c38b9e1d5a1e0c0e90307126424b8acd196213542688c650d66060c355831b240d04a635981830d560c6c326812918cd07be0618436814703a423380a308ca15dc051846701d211940f78e0d0836448c71f41ef88ce03a4051846307ba07bc3d383c083df37fc0f78cf28783135c26a83c1078613ac000804d222a33b2232ce3d08c638ac1ee84d709aa33fc02684651b820f0a231c3dd07e633fc7098e3d03df00dc29291148147028c26b84d309aa07bc23184b9193a32142288453195a36fc529446389ae13542688c9f190e11442298caf1b7e29520f7c0a30772063c26b84cf09aa13440f784b1096614bc25c8c9f1362321c217842d08a62954231859d0a7616962288cae8a7703a429d8e128b3b14fc95581af039a128c31490f08a77134426a8c8708360fb468085f319fd118e2338cd108c600dc661452f8a020ffc1e941ef8146134c26a8c8508a2114c656827714a5028e1dc80e9031e134c26784d103de028c29785a5224a10142058025010e120c7098cd11a4e16742fd84370a76139c645845108a6107c65a8a591c3207248848695099917ee26984cf09a21af436285cf271e122c64584511969169605181ef0be114be05181ef0b4a14bc2f8c08b081506360c6831b18d1169626880a309ce134c0cb84d7194206542d2843719f6322c1f6847703de0ee4074818f090e12145678cb7031a0c4c18c8c251baa2fe20c6c6b30306063435590fa8b4b1b24216847e8a7711e421781ae8a5f119c05181ef224a102c043852f083a34c2297c41d0a4a133c6868cc5007e06bc88a847907be34aa051c4810145118e2928cd519860fb488a40a38e2e063c0f7852f09620ee424384850982120c25f853b0b4a118c66384cf083610746b28d0d221211dc2ce8dbf0145118e2d283b903de14bc2338717090e121424184bf08c614ec29284b1007e445420d841d07be0fb467980fb08ee133c8848d008b4b119c23180e90a5e14946b0803f222a0fb467f453b81d2063c26885af0c6214ec20d8e468a7715ec29d859d0b49118e24184c1090a121c38b852f096612c40f783b901d2063c71e85f108c615ec29d85a58a7e17ea231c3b90be233542678463019e16922f8c4d108ee167471283df131116962e785a50bf5118e66a84630be2106c71f4717831e03a40f7852f09620ee42678409224e009420d841d1a7234cc662859d221212fc2d74631938a2622297c4b103de0ee4074818f09ae133c26884810906384c668852f224e)) (q (ReplayFast.packedGroup 6 0x17c35a8627129e34c40df84d119a222a448f886701621c140a3896507020a1c070c31d059d017e36d84e30cc61f1c26883b7077210f44d48cd1123e0e6c006cd530fad00160df8d870db6001439487cb09c500160df8d870db6138414f83ad076e0ee402f8a891b0611fc25184c107ba138c3e587c70ffe1f04002861f0c42188c41589af001a192c3088103242a04bc01980e10e3a1c8437d87d30f2e0fec1dd83c72151038607e9107028212b2006c6230d5a06fc36d84e30f921fcc31f86890b4e2392002c1bf0db6138c3e587ff0f760edc54483b90c9a0384002800d03b20774416882b020e379c919921501fa1c7439086fb0f2e2f2440a83f920c640ac175907a81c31b6c0df84e30f961ffc32486110c1a19343e387c10f760eb40c486af0a62040c90a812f0066061491189af095a12ac07083fb223203f20c2c0330a620394883871d0df61ebc3e984690b862f249194103875a06140838103135e12b48c5846907f613d20c4c6db037e138c3e587ff0c9a19243e387c10f761f3426881890bae0ff4098818b020e17122ebc1bf0db6138c3e384d1025e379c0c585c5a54226ba0c4d223135e198c25681890fb50ff6019860d0f961eec3e683ad07720394883871d0e421bec3d787970bae11a440a866324661f6c0268bc91c060ff437c447f837e1b6c27083b71166128c0a2c4e30f961ffc914864c80bf24f40df86db09a20eb41db84e30f961f1c3ff805f0f82313c09888a1105204040c2818b020e040c2608943128a11fc331918b095a18743eb83fb0c061924326853108d2184427a405f837e1b6c268829f075a1dcc02f8603028a0414312870b25a6486c097864903ba038c28c8537009600cc883871d0e321dac3e984e31ef622943e385c5247d051636d805f0c061eec14f88a1098225140a280e5006603f438e86fb0f5e11a49199397087a2f22301c6030c1a19220a2c1bf0db6138c3e387c1076e0ee40978de7020206144a1918b090611fc1fc893f0d92250403184390186211202fc7730f7606fc14f83b72446017c09781051286120c7ce8fa507c624fa02fc1bf0db613441d6803309c61f1c3e88d9301c203f438e876b104236340a38145114a20a44a186f90906017c49f48a58c4a1c2c142864890430eb41dc80e90982229441088a10286374c90d4d938f8200cc1dc84ad1b1a03a426088a51166228491f864d0e161cec90d82550a62038c02381fb01fa1c8c3aa4d8d876e26bc4a2848325a6261c1f483ef2155361e44b89d7037e1b8427187d10f1e361a469c6230c4a234a459c3b70c4618944594d87895216ba6c1c31b0b5d36062ba820e9ad711844288d65876e0ee42248afd1301358637486dd139d356e1bb88d6933711244cd485988c221626a9c5bb086135460618438958f0e541cd8ac7122d34e607489609a67268c66889169a6310f44d44d2d887a2212695c4c7117d349e1bb91f523a6473a691c22d0699347e21e899a9a270dfc4754d0da6ee34061b988ea8d1b198c36e868c99ff48148c94cfb81260a020d1c1a30da533562498930945318bc17f497f829a0d324bbc1d7007601d48dd4975915224aa46dc28705fe0bf436188da92df14e4514496b8cb61b0c351484d804e142c1168a5a8b5f21342d788a9876e0ee457e45afa67a16bc262897e909b2b1c13c884d19da11044b745af915225dc2d78cfe915316bc4ba88a9076e0ee42248cd49153118442645af8b5e131c45445af9a021a0467d85af19da25aa680c68119f616bc67fc3b70772331c99e496b892225aa67dc15d077233ce9878f3699db0edc1dc8cc699ab2bf44b74ac799aa33444b78275087e25da154cac70551135e2d98f36891b134426a84d713462214246899a99d7252454489b29167228454488b299c3115c22089a299ab09cc4268cd112de11344bb4cd18bb20edc1dc80cd0871333e1db83b90b9e10e2663c5cf086133163628438998703348744717850e1c5a660d2c105a932f693c900499633e5c7f782c7214d0ab615682c305510ab66588f5d055a3d32658c2ab058a3f62656c69b0d2a1b4a653c35f0d1d1eb67bc87ac993b4b0c1bb8d870f0d161e2c385890da5313e082831324292d162948ca696274d545a28b1306ee313a5a2c35d16892f3e5e78c9d061e0c2c5f14403818e100a655d0c90a4314847fc85171fed329e020926a99432fec22b8a1c993b2a541848ab4979f2f3c55083151821321e87086b2990b107c7804c7d901e31f47a34c69883631a263ec80f08363cea634c4112165317e2208c5e817f030c05f8408850b1804142416182c2038407e440388061d5a624c52924ed30962e793709803030c1e14b5fa2ea000a5a9c63925691eb63d68ffa969b152c104910b040d2d2e9758a049693451c2ac4b478b2612c42054597811a165c1164acf8a0613ec2bd4acd9b521d2a563c2b105860b1c7bb42a985520abc160906085533e641548f82951b0414714870a94f308a4063924694a70c3c8e849c589ba47224e1d1c5053926c604d8280931304ec19b443583a2020c21a86d10baa4b3a479cc2d15b11cee1cc81050e7502ee05d8ad3087e2b1a05dc43d0175236e0ce835091af1b7409e828091a319dc98948cb8a360fbc938481390263d2420d8f3e918f06f48f14871882610747fa4813883a107c85f480f883a) (ReplayFast.packedGroup 6 0xd521fdc0050c5e02b41db83b9107e210c8a980bd06ae215c6628db2878f0e9c18383c71152112448743c7817a25d42e080050e2e0a1c0ce8a2903e245848a987c706ae1d841a6821104b10e9e1db83b911fe02c405e884515fa25021cbc62f06050cc622e83a685cf198432f87d484eb18941888648831304f41b989b0828b1b7c0c44141837a319a094c331235500361db83f4800b00140068867025226a40a089cb19da12444e8845f132905060068005025226a4433846119da2742094c005001a219c0a0844b139500360028141139600141db83b915fa34c2002c00509060edc00283b9025205045ec4005801a05144da8141000a266c1db83b915fa21620a2c141000a00346768d1e82070edc71d4005801a00141db89b31512121c4a4888d020605141db848307f6262a0a2c3fd077230044d18313020a12fc4dd84d3158e051413a8917017a1c1409e8147117221344b041458f0a143c27e850b0a0a132c45c8d0d0b5d040e243888d076e2a244a48313020a12fc4dd885f0376040c3938cb90906262a081c85f0206134c56387710e0a0514173814704f647ec4b0400d801a12541cb83c710be125425589c708be12644c543c7889e0e5c0068499074f21442258461130233b44c94397801a12541db83b909322bf45ec416b876e0ee46a8400d801a05ac0a0c4c5000900361d38005097e003445a81b302821f1c25f84c5253226ea0a0c005097e0e9c00688b50366050408384d50ee21ee41cb83c7133e3344489839b0e0a04e409d895d25ba35244a2827b06260b9a1e3c107097e4b644c3843d092226ea1cbd233000a12fc00680ad076e0ee42138433133d051645c8ac710be04f40818704801b05140028107074e13541cb85af001a143c27e850b0a0a0e5426288b910be04f408187390e5e340491a4397828a001408383a70c46143c27e850b0a0a0ee46c185af0dc606f426288b91152268c1fc839704ea271c475930f0b66026c2d18f44872f245c23983aa828b188c23683b709c21b840df84a31b0605121c6c3970736240a0a0c141000a0e342628930871b0edc1dc8457071a210a1d3c4cb00090e3657e843d125505ae4468457087a20cc454888482830504002850f09fa142c28284cb098a12fc436888d11161b84984837925f9050608383190c4600142d786e3037a479c0a091e106321ca43ff812f058a19220a0c1bd0dc60c641d3878d0f9a132c26291611171042e1bc816a801b06cc0dd8836800b003447c8005001a24e44eb810b112e0c642d786e3200206f41b688c3074e1e343e684c722c2273a085c00d092a12644e7810b13310036002800d0b5e0e340a08a1f10f206f497c878d0f9a458449884c7113e124424089271af224b20a0c005001a16bc36e888102820f1c44991cf0f1a1f348008d2b22c2272a1e3c6dd078e11fc9b592a488ff143c27e850b0a0a0edc3118625110e2a2443e43c78c261b7468286ad1add0e3636e850f09fa142c28288cd10e623d44698d04859f10847954185837e4ce2006c005001a05062d7837106ea2332006c00d0b5d017e103820e801b1b74002850f092a00ac1dc800d01d2130414d838d02820a8418383a50f1a1ccc8a9805f117105068a98930801b00148a989cb126226ec1e383170c261a343fe92a4800b001424a8005001a05042d78499059e09dc0c2802b0042009c00c88df08ba20ea167c02b0042009c00c818511be116c477418586ea454a0a0c00509322664006810b876e0ee4221845d028226b2006c00d1172273c28784fd0a16141468980050932262c00688b91396042c16785af036e289c0c243fba3ca38ea167c1cd0b5e217c45c89cf0dae143c27e850b0a0a0ee4167896101d226ec475813d19f50b3e42f85af0dae143c27e850b0a0a04ec167410b9172273c36b84871366154c4e3847f12c2042c09d83fa88ff16bc45c850f09fa142c28283b901d226ec09e88eb19f609dc42f410b8242273c36b88b912c20dac676848d13460c9c09d8665076e0efc0858645071e41c21fdc5af0a1e13f42858505039a217c167ccfb11d5042e2d7832712c20f1c0858649062206163d1894882170f1c56388030ff61ef43bc87d725b2042c19c85c70202252413d891703fe0bf2006c00d059e271a006c5af098226ec4e7850f09fa142c28283b911d611fc2d38c0113460fe48c484ad07022582002c005001a061445c83fb098226ea1fdc005030a273c4e586d7111a143c27e850b0a0a0fec4e38d8307fa16bc27a8357074e23ac3c385a725e113d62d783b908fe30044d183f9095b273c28784fd0a1614141dc88eb0b6e169c1ba909e895733b4670447f89fa009c2858019077216dc0528f3687fb06f42d743fb800a061416743c7876e188c3128cea859f10fc4d188a908b2217a0c7c1f122750616248800d030a0edc8f284c71c7622b20c5c4d509a626ba0c4c553031d06162488ced098e22c421d88ac82832bf44354103816602c4699405f82ba143c27e850b0a0a0ee447593051a721332002c005001b057427e850b077216dc67940059b0e1b6c002886d0982222c3318d2d1126134428784fd0a1614141db83b919a221dc1cd805f090622a444388330c46070c271800d0f8d017e2278882800b361c00288bf098226f402f89b70906113c4ca405f837e1b6c27187c7020e))) (q (q (ReplayFast.packedGroup 6 0x13564af8103137112b65e287ef1b3d12ae0f181e1247512361af88d488ff11fc44c835d11a911fe1ad8373114511ce0e08c66843723644be836912a507e6049837f11ad060e0c1827304e207e410d446d90b6040c423444986be4dd210dc21b077f10fc22c88548437218422089a483f303342ec87a0830707e448a81831232114423941f98306115448c418388da060c0fc86a10fd9060e002851109fe1434283821b122a3cdc25c8182843711244828457145a113c21e883d0f1224244868dbf0f7644dc1de83c910ea24449198497123907e62468c29118a123444d844909560efc41e809308fe09e42f98f310a3a077c77f853703c63c5c0f08f090bba209c28681d50fda114c554855712021f7410d871903f21f4a246c48d095709dc23f84ff0a1a16ca246c83d091a132422b8914891b1fb423fc47f0892078446290510fd511fe23f8277123111fe22a8451122a11ce248890888db09dc8284449918a24141ad837506da240449083b711f50ff62b98be4878f19948d943bf82ba009400b883d0142024c77643b983c63dd41588f4e8207056408143b783c607841c1915a875b1a4c3528690874f084c2e091450bd10e36148835486631dcc910870a84d717649a542318a520fb460541fd86a20d342ca8d6683eb4e5c6669232831700fc6e483ba82d71b746cb83a4825b06e40db81b51469040e0f181e10cfa0d52052c1b7036a212a015c02b1d520fa4849402b87c60f847584019837a1cac444400d8a4a0eea002c00509260034015801900090036015800d000a125c6b5402b88a2003200cc49713150036002800d0aea040c00c400d814a006400283b7077200340318e3b10c6196457e802b134e0efc24289b4801b003400c40a5800a126c00c888f08e622342218ced11090066135899319da260413b844110a100360068005076e38ec32c8018805700341db83ed20f1009e54c8ea480333a7c1ef8ea0801b11cc00c812d001a009c431885f19da110c42b402784ee22a4096800d138e110c4d34019819e003400283b7003215d471d40198032009c052802a825b003422f800d08e604b422d885e801b09ac006888309360012006c47303160034135816b025a262a0c5c307000a062c31781fd03ea271a0fec18b04d6003418380050c5e07d44c983b70772110c57e89a683eb1bc42ba865a831700342d7830f031505ae22d8d64825b0edc1dc844508b62bf44d1402b89fa142c1dc84d6801b09ac00640218dd6196a006c00d00423344139802b10c6111442b402b99a2111c22f89a680433344428898104e611344c9400d801a214423983311315003601083b702d60b5c013800d0a1608c41838005075a0ee4081820b145200ac7438ebb1d6e3ae47488e791d820764028853903fa17fc2c285270e0d00ae287800d00560a6c14f83b7025a3b247418e8b03ea25ba096c50f001a00ac14d829f000a18f41db8525025a185c27785ff1d123b0c73e805103fa07d60fa8cda825b1fc43fb87190e9a2ee4737896f1cf504965888c188043008441f8063121500861d3802100c6009c006850b0462212409282131075049610583b7209a412a010c3a703e2049409683b702d62a24006838d12b221444c180b109aa0f1c0c8876700560084013801904ae084c46f43c7828e04ec4c384c111590e9e0028307074e018c107857513261184249898a874f003409580270a1608c44248851107e20ec1db82131ede0f8c7b6416b8b5e00141db830f108a24fc22f8e3b0aea252a006c5af061e00340b5884508e62524198826b892e00120b5c5af061e00340b5818b84ee252a0b5c8a9128200142248949093a111449f400d8b5e0c54135816b108622a4495800508e624c422189270af200320b5c0050c5e05ac2d78395077203a418383b70e2e0a1c9a18101033a069451481ff031611cc6b083fd08720e9c1e343fd800a1c5c0ce8287004e142c1fe43c7933e268c40f88b08317001418385af02d6124c0028287145207fc38b819d0c5e4d0c1dc80e9031627044dd83a7116a0ddc8a9418b800a18bc9a18287145207fc38b819d02020ee407483b71512062c0de843d139e0e9c1fd88b8874f009c285846c84d700142d78315060e09ac1d383c704e6113449a43a784d616bc18a8307074e11cc22580050c5e4d0c6b08287145207c428784fd0a16141448b89cf22761d843c2939f11d511ce2498004874f00142258cd484d705ac2d78315060e0e9c135892b19da116449a426b800a009c1db83b90e2e0a1c0ce81a5145211cc135843888e700141438717033a04043179343077203a41db8a89031606f4013850b133e26b41fd88b108db0e0469143fb872a04f466f43a7800a33441fd416b8b5e0c541878307000a05ac66883a7016625041fdc3c712550e9e2d7830f062a05ac1d3827110890e9e2d7830f062a05ac1838005074e0f1e14381ff14510e9e2d7830f062a05ac138884282d70c1c1d3816b015a0014013850b076e0ee405880b311fa243c38b828708d905ae056816b199e09dc41f80bd10ad05ae1d380ad060e0014013850b076e0ee40b583fb107e210c38b8287078e11b60ce843907fb1b148cb43fb800a22a41e38493122d0f1e00280bd0926268a0b5c3a7060e001401383fb078e24d448d8717050e02f40ce8a29134e05ac135c6c504d6) (ReplayFast.packedGroup 6 0x60c058839b09fe1434473889911ee238446c84d30cc604f40da90e30b8e1b741fd878502021f5c30e82cb0ee2233a3fdc0951ab51fde3b0823d1ba11fd602c91008fe3071c8a8817c8fdf3fc41598fce8fbf032c01647db8dba169c1ba8bfc8abb43ac9d2455b81ca11aa275c55d09d6156a3ecc54327211f56105826e800b00143fa4463800a118a3e0c005225d0526002814881ff001407f4181800a06023dec00522cd1eae00291a48ac300142b047a1800a43723b8c0051bb11d46002935c8e9b00146e3473f800a456239cc00523811cae00292268e4f001490c45d3800a174a38ec00522511c5e00290de822f001408b402d800a00b2289c0050a2509fe0f181df04fe24ea1fec6f107f91c1e7bf8e7e8e0b08dc1218efc8db73b9c11e8fb28d6b405411a8f028d5706f493046a783c247ca0d1c1a103451a4e0e083aa88931b7422442ad86ae0ab2348c05b16991a3692e807a871b05441c6468986421c5a333c5290f55198628e87d8874307143554115822a0e8232fc6e9269d17461c192428807174420140c9800a093c0c180c88c970e64948463f8dae4bfa313c30d254d188602087de8c3f394c0f7416d837a05b230bc317270118461ee93308c071b7468245d7862a40022e2c0cb26fd161618792968a1f1b8c353450b8986216a268c45712bd02d613b88ec80f701ec26580b4891b030c3ab447f92661154497433586621f2a05ac0b5098a01ea170c9790ae624ea13fd15710fd094e516912d04b9086e4a9813b114d02d610d80b503c6078403d915b08fe236205ac21b11d2142c10d88e9113206e40f181e100f6456c46a813b016a009400b8839014209fc12980951e2d094e0c18253107202c4268839b066a123446782e10dd22362246c4d103060e6c0f181df16a6238c46c86e9145a15cc3c2850f11e109fe00b8025014220e444c81df012a3bfa10dc0b503c6078403d915b0306084c4af821b04fe115c423427f84ee078427f850d185209fa10dc1e303c201ec8ad81830426228c1b98952816b02d4474821b016a1234285c27708aa23b2246c1e303c201ec8ad818311b2226441c847f027602c451691850f0909f60c1824f04f1086e05a81e303c201ec8ad88d4816b078c0f0807b22b602d44af895304fa09dc22a8962816b02d410d8c2903c20d9c13b84ff0a1a09fe2d987ea816b086c45b80b506b6229a05ac48d03c2060c13b88bb03be404c2e08823114e3a3c516817f00961e14334866704fe1d8405a825a891b07847df81e3206e40ec15182cd113909fe0f08fbf03c640dc0ef901303aa08348228e8f0a6e147401a873f0faa1c0c3a8827f23ed086e0128017014209f410d81e106ce3c24049884a84fb005c01280a103c6078403d915b08fe3c2404d821b916e115c41a41f392e6212c225896c81c3120c882407b81c201ec2d3807b03e6078c0ef81e10fda1fac7f7905f204e41447cb80cf1d660abc118909483e7038403d81e303c20dd41bf821b12fe229a070c07b03c607844be80e106b60dcc4b3897f118103864be81f3060e038418e83270652254444a89d5037a4ddc128c3310f11038603d818303c6078449b80e112ce084c81b827d1f7d038649b81f3060e0384434807b12fa078c27f850d03c20d340a68139118206dc1d1878d0e66094481b8fbf04ee0abc2d88165011e1faa128c1f3060e25f40c181e303c20d340a688c1036e0e8c3c2878d020626fc269850b12a204e41a7865d01c221a41cd82510656275437186250fae170413b89d284a325f446081b7126e060c1cd81df112a0414079819104a23d820f9c07b030625f40f181e103e6084c4b38103069a142c0a689bf0272254446084d3036e171449b8309091a1e341d141f392fa078c0ef81e1202640dc81d82d912a215cc8ab89d506362252070c1e303e62544070818300f607844be858512ce0d6c1098fbf03c640dc49b827d856241220f9c18300f607844be858512ce0d6c1098dcb1f7e078c81b81df20260704058882f0736075416c81f305be09f413f83a3207624dc3c6820d064e06447479045112a050c03085af9b5e4c622c2c97d0382060c05880cf00f60e6c0f1802503be078400b8103069a142c0a689bf0272254405088c109a60dcc0498eff1e2e0b6416f8cd7074512360c1839b03c6077c0f0830920b2406c81d82df04a20642171ca2d26ea2172165c7850ec21e341cd80b1038220341718190843b1b749ba90e3106901ee0f188d911ee12342d7889900f6087416588c8843b236447b848d0b5e22642c2807ba1c61e1c3f987850ef21e2428881e309fe143428381e1041a0874464807b11aa0d3c1a6865d0272349c54b9309093623d22d7c8f7091a236436e85af11aa175c183820d074a1e243c2877900f6232410ec31d064e0ca4467886f066223c203dc6650dba20940f181df00f6233c5a985730646238c478936510dd01ee0c181e303aa077c0f0827d206e3f3c80b905d06723a6410e81f3244a00d403d87428baf17142c288c88b8b078c16545af83c607844bf448d91b2078c0f0848d06ee0d340a688988b0b078c150457383c6077c1928a28891b123446c450f8c461f5a285c1e303be07841a7834d0d864b6a282d0131f6a08dc81344fd863a0bf2170c33505be0b84872446d994e463423644f5a7420e2226bc6dd273d)) (q (ReplayFast.packedGroup 6 0x36aa16cc4d909be36aa13fce45058e365213ec50909f616ca10ecc9f087e32ba057c04b009a02ba10dc01121f907e628c851d1b4507ce2ff8e0e83ab02cc8e1416586324e12094c12920263bfc11a8fb4828f4dcc58c414386be1e4209fc5f50c0d048e7eb82c726d1040e77182c71df1039e7a4823520ad0296270938a81430a7414c82c91aed00a66bb80258b2e03a200bc0a500f60d5c0c1827d002e21a442083b7070e212c4238835107206dc09d80250f021e348a58bf0804b1ccc0528017108201ec13e8869070e20d41db88470276212c0db835702d2005c052884104fa21a403d8839070e026c41a401784fa02940148017126e248c03d801f004a143428380a10dce1b8c3748933143e24bc2e784c9071207cc081840a8143232403d835703c60784050889d07124e8409c8cfa8143132422b892e802f060c058802900f60d5c0128017027e0edc1c380a10286051c07388991146084c09193750f0a1d8489e88bb0dda025c22992011156166c8d8412380f60e1c37186e90439039e03d813f076e0e1c01280170142051c0a1818301620d5c28884ff0a1a141c07388d50276048c3b387810f1a4dd41d186a50d521b8c19c825d11ea0b642b988ce82470edc46a813b00f60e1c0a180950e6601ec1ab816881cf04fc1db80e708a6115c25540e78126029403d813f076e0e1c01280170142051c0a1818301620d5c1cd81e303c2084c09d92011dd23c1468d82e10a461ccc38d819102ca205c073812324a5051e0a1818301620e6c0f181df03c2236410d88a712a6024c10982e11a363c1477e819105be040427e893a828707040da88a6827f09f409f81c112f904fe13e8183049e01ec09f896702060e0413c89bf118204f447b809309a625f40c180b100f60d5c1cd8143102e051c3c68733032205946db8123139a125444a414780f60d5c0ef937507461b8c1838d8113a9050e4df88c111ee024c4be807b06ae1c542dc872f0f1636dc9ba89cd0dc6124c4ea413f84fa23dc05281830162084c13f813b0286051c09f88c1137e25f40ea87130b721d843c5825b0d524e6a0eac07b12fa060c109882f01620d5c0ea84bd139a28b43c287870ec21d7412b8097240203541238035009607e213fc183042602c417080a303060e6c0f181df0322040413f84fd12a109fe0ef81e104fe041416d82df112a0c9c80842e18306084c03d83570ece1e0416ec25b0d5e2fc213fc07b06ae060c1cd81e303be078419b900f0f02064408282dd112a0c9c81a427d84fa1a04170905104fd0b8642586dd00f60d5c42e82e3038a1e1c3f9846d0b4e20e213ec68120a209f413fc7ed00f600942868f370816040c25e838e84fb1a043f6807b06ae060c0f0845711d220844b985a71e2607048c6821309a907e6381874b161502960f181df014a0c1c0fc827d05c209fc18b889122ae2532170c2d7061a1ff213ec1f90ae6126c40141f986320c2c18a82e0814b0a7c13e87f70a16029401485cf00f60d5c0c1851109fe143428381f91072236405881c107461e243c687ff0e36035420485f90b6e132422b88ea8813144427f850d0a0e153c2ba820d0aee23d446e80630a1e10220fcc29f04fa1fdc28580a50052173c03d84ff0a1a13441c290510b6e07e410685f883f307e479544d183060a7c052807b07161324353821309a2211a353c50b20a2078c0f08f051e2a0ac4774450b8a16078c3534821812e23a2285c0a504fa0a7c28587f78d721bb4346450b909620844258839005209f42e7829f00f60d5c1d187850ef2142c434868d0cba1fda285c18300f60e14423920b0a151a9e0698d36814b0a7c03d827d07220e2428680250052040c0f081e32742067c2e780a483f307e4353481f858e3dd2401c87f061221ea3fec94d061225e23b1c23d201910260f181df119e455c43743bfa44a00d43a1874b0e8a1c6438783b9a1c21d0416b87fc8597041c90b41f9858e0ee20f9c431093a122c1ec40a588161d5a014c029014a131c0f940298052029414f807b072213140f9c441077d00a60528029088224a2014c183014a02c403d8025002e07e41db8387014200a4457896d12b623840da809304264804012850d03c210242088f0e805302942258447005212ac0f980a50896070416544ab92be12444aa40298052007c012801711d2124446f42cb80f60d5c0c1880304261a943718dd10ec61dec5f8813b043b22dc24988bc83f3029403d81f9070208740c180a5059625b44ad88e108921e143bc920b133a12f41dfc45713410b2e22080a483f302940fc88af0896111c45b8491115507e605281f9043b26ac2258447139a12444cb41f9814a07e4223844b00f60d5c1df810305961e3410e80a5088e07ce0f9849112d10b2e0da807b06ae1ccc16588d912e2024c8bf42cb8596024c6ad8985092226e21dfc38f00f507e6052807b071e040c47088af135625b40fc899c814b0294425881f10d221541df8861095620860e281bd10ba125441844ab9072212c36e807b1006211c1c084ab1082197435c86c50fef212c36e807b06ae0ea43c387f308da2a5c2cd88650aea17e2052c84b103e21a442a807b06ae060c41a80a510720e3c081821d10b61e146ad87f72319207e42a84c5087a2172401c07b06ae060c1098dc507511ff62ac91fd00d50b2e03d838f0206) (ReplayFast.packedGroup 6 0x3cc23b3c1f1021206b417b83390a25118e2668463096d1d4601b84288e5707c408480af0e2e09fa38ac6eb0d451c4e2428d4c88873ff42218a328e071b0c35c865a8db31b6473c83f11fed1b661f583ed1cfd19d6369867516311b4e1ba837316611b2e0bb8171015d152623d854905f6047c250863a8d7f2cb41b98c588d5342641f78eaa8d4f0b1c6244679a0ee0b1c7c2467586fe317232ccfed07de39da315c2c71e69185602585372519184615f8ff08c0f191479a4603976a2a2c18d8bbe8bc303e410345b981b2035c05745af8b5e3be428b8ef68b5f14742918f468b0f288c5228311146116065b58b5116aa0c4450f453b940628041888a0c888f111c29d455581d6047a2a2cc2d24c623ca29ccc63061e307a223c4470a722e1a223c611088e2e4a29dd301141114e62258b8a8a67315c1888c168a1b0b0c16382b11f220cfc7be410382063d22285c1ad053113ce279850b1e8208d4829450b846e090c78644ff9446112c60a44fda70e28c2279cef11ffe08f47e1447d88fa477226fc72b01b513760cb91ac89b7170460944d9839206a2268c0d31d69133e15487ef1ea10326064826e88e3097c2cb446f809a0fa4095803300d511ae1a380ae88d310fc33a442b8a4a45da141c2b3050510a63e291410019105e04480ae881b10245c6859f172110262d185a719310ede18e8750809301243fa43b580921f6209fc049027d0ece02493a2867301242c34337809232b2171c04921e504d6024813485c301244e142d98092388a03ec04900f909fe0248fd0843f01249d341f9809248da0f9c049228506be02487f8835b01248e241a98092472a0cdc0492399062e02491c681f301242a240f18092446a072c0490da502be02481ae814b1bb42ba80210d8618ac3de86a280e301243fa83d680cf02946524049809202bc03880670315012605783dd00920c1c0d486bf09b213740cd86cb026e128c32d83b7081102be0388049060e019c0d486bf09b213740cd86cb006a02bc1ee8137094618f432d83b70a16149c92281f30bfe0f8c71340af809201c40338c491aaa3884095804900e2019c62485272462356402680f080e3338c02480711a8204ac31e80671b0a087c23883b71b12368c1f1833916ed01c66a08ce300920c1c03381a909b213740cd812b026e128c6d183dd1b0a45546ca4049809236140248ce303f234540388471076e36241f1804d1a820ebc0188cc900ce06b40cd84df1b4636542928339001a03948b98b770f261e6c3cb8679024e1ebc39287e71aea4b3423591071d2a103409e86630dae363c06d80750852034c42986f880e33504018827e809301c403382d9015e0124624806709b213741ee83ef07c6128c2388121076e389c07c8d56809300d4033863d0cb211c402483ef1b7902be6aa82d9006a075c0fc806709b6137c1718d8b1a5238241d980751c42383c29380e501ee37cc1708471015e16ba170c6a109be136c6c58e090766019c1db8e01009a25dc11a82e11b9d0b8e694841f1c350b6667781f919b2105c2108cf71b22340a13fc06709b2136c6c2851b102a368c6ca879b0f2e0ce407287250fce186421580fc843f019c6c2851b07de45cc6ca41f9a482019c10f8cf71c12363c1f6852903f211c402480af263209fc5db421f83f211c410f840f1b09087e207851d0092019c677821f07e24c6413fc74521c211642ab421f80ce33bc6c280af05c507e610680708317312467740718352066c674813703160f74038418b9af6378c0338c488123149427e40719bda019c35f84d909ba1b2c2518de91a9618f432d85ff1bc60edc5bb83e31bc9019e29d835709fe09fc03880911b463504033863d0cb211c40fc804901ca332419c83e51b0a36b43c987970f2a1ebc3f390e10ab611a430a855508de1b6433184cf0bc2179488940678122019c6a0807109fe0a7c1048d7103160484196820d05ae361423892a312dd062e038853903b202446a08ce300660f7413f80e51b460ce41da853b1b0a14941dd818b0f2605743e9850d066e3672033c0911b4601c426c84dd094604842688d8519c6149402683e307761e6c3888067019e0b62048c091058e343a048cd6d007a09fc07281d700e20ef41da853b0b7214a4301850b009a0eec3c986f9168a49c40678091251234f2038c4ff053e137426f80710c0e45941db853308e2180c02485b9102a0fbc2c087930f2a048438c90e10e82392c16b925480e309fc1da8da3067236242798d41076e03942388ce303f202bc01980710f2620546c2407183b21be4038804903b21c643e986f91ef60cdc10f824f1b3a1d7c6ba46079aae0b1c71846039a120b1c66e45b99c420b1c6aa4581806a487c89885b88a7714ec6d18dfb058235b229dc53b0b0116e601a8e388b0335fc1638d4e8a770b0c1628d4089ff13fc6f68d7b058e352a288c023045d143626c84db245d142e6848e2107c638c227fc4ff1b460afc6a044ff85760af46b644fd856645aa26ac01b0ebd1346268803f006e3372268cd55006633ba204c40919e912ae01f8b5e877f147402583be88db159c289440987be0f9c677427f84fe35721dbc4dd09be0fcc29d43398bfe365219bc5810b06363c2068d7485c70fc45db4147828e2cc2170c58d0c510b2e0de82ca84a702f42e3825285bf188c30142db84ee))))) (q (q (q (q (ReplayFast.packedGroup 6 0x224c1bfc37f06e62f9a48bc91916f521761cf885c91e70d1c942829c90fb0b5443e82d08287316464c8c91028630f22a4c377185d015e02b8548814b0ca405243fb836e0fea42fc85f15bd224e449891690bf0db4479426984d2217a214c03f085109d637182748fab17643ea492d8c1224b247ac1b9156d134e30488f481f307c407c43fb89a60fea4aac3991519037e1cc80de8c7f184c31f495383723272393d3210e4d254616082c31f19249e4938b82923f247c5be494f8836103c844486990d231d23d5d3210f55253618a8ac2861b326c562831b18b90c261868309265d208e54f88229297492418483151535252660b8abf061e315a4a2d075083641ba4a1c0ed015d2506378865a911f223c62b418d8dba063249fc07b113303fc44c493d86ba310249dcaf917ba0ddc5f944b7896e133249ccb7b171e0c5c5ab4937a5ea2a149958b8291371bb40f8810903be226a423c84701c924d631282e89223245c488492396ba248c5aa416594fa2e3c5c88b7b02ca2d5a499cb6f15e5245e48b928f1709182e1b8860a922324445ac493195c62e445c592e116f524be1688383053924b61a0829685130a24016492b813a027c016486f90de29ea0d0c14f034113661c884d9071524a699983aa924f2bac1bb8ba8809f0d74027492386ee2b72490c6731131247e57283771735247637186dd1751246e08391a690df2a1c1bb8a66834306840d1814d10dd24665c8837715c5245e1b8836f15d9245637183a49227106c20f8f2c92232d545ae92e115b913d627a8390921f0f9c7f9459d8f22167457040f9821203e2486c5012249242e1da886492132dec7398b8a920b2e445bd8ae31ab62e22481cd670102240628091df07b523fe28c861489ab13541eb40db83a2036a47ec89315ee0dd457f436786ce2bda472c09d013e239247dc28703f923e6143834c91ef328c36c82330eed23d61a580ed053923ce1ad837315e923c678e8fdb046a40ea477c35302a2142c1a748e5873e1c5c01680af01da0c123b4c0bd0ed121c643888e51ddd23b62078f4291d7041435548e987220e3c18fc287063d239e3718b728ebf1cdc3af801b07b5233e1c8838f10b6233a31ac6350a9923964388ef291c740f478f82351fb923861ce80ae918b231412088c5046e411245fc8bf1d01019601a80648da31b0436885f8916f22dc7dd474f8a6e1d3c3a048bb917608dc120901291bf147430a48d791ae0fc41f6907e917f22fc74b48dda0763f6c11b90748d6b1ad47dd48d98d76347246bce9f07d63a8a46ac50107b5234e1c78391119f0a1c1aa48cd846e090c78848c9919239c411d8e76919308dc1208e8e918b4abc7e347eb82de0cfc1c747b58fd61ed411c823f1f91230e1f88e7a91830f941f38e7e917f08cc75948bd87220e3c164887291773ecc11d8fb4917340fc1199074916f40541199026916b3a5c1f39052916739ec11b8e92913f1654115489d913a227c5868369164522c6026804b204122be85a8a6a915b395473a82431d4922ae11f8f28915309041218f1c914f2fb48a98bdc914b3bdc11e8fc688d70e7c08e846b2215228e8f488a3047a4ac2451ceeb046e3c1a450c53d0c75227e1ad8375162d22761b9837f06ce30da44dc2031121225e44b8c5d06d230ba44cc6ed0d45225e1ba835b1881222e4458ac315360c445554895835a0b4a449c36d06f20dec59148918b5616b438e885c911f324c60b8b39165522361408afa91174a1c187831b1835221e5598c7324663192442cac5155629bc6ad8abc910728c452285851445220619382d0834f06640d3813690f30e4443c838e8b6314ac2d845b38a5616ca326c6df0c9921fe2928529155e403243ec287071d212616480ee8cf719dc33d80049043208475240f1873a0394078884890f7420475283e3210d21e616483548b630ce42d845418a82196c31782068f8302743e048778b2e3cda43acad301e62cf2439c67d257121be19c867e90db11dc251486b80920f6a434cbe10c2631ca433c1bf2635219602483d88247048c81948638d860d041824861892e1264196483d8d3220f242fcd43032e4bec280827e8d2f16ac37685ad0d2e217631b80e490b71b0c1a0830086430c8432d4859871e00541c448579fce3f341598f4e90ab03a426648538c5e0c8401048518dd6087a426cc6b18ed0c7e18f919e90970c9c26e48498cee144a423c9c50c6a144a422ce610f5a45e42754843942e276c1878a149083070c98d4823981e208c639483f837e277a41ec69f01c920ee9b78fa8882b3b7477184151dbd20e60bc84e703a520de2d391f88c6f18dc3198512906b11dc8b24833845e142414e483188aa20c22c9c59301c920c622b92b2905f3afc8f590ae905b1a841c8482b81ca0d540d6863a90530d0c1c4447b88f6047a34ec6970d3a0392413c135065a195e329865701c920964128eab07be3aa2412c3e707da423a186cc09061a316a411c313156520861f69080902f3a741f6906e88fb016423e48039d1a0fb481e47fda592128a3fccb1f06ce30ca3fbc645212d0f8686091211d7e0f8476347f58b6e19b428946a98136025c4fa402b80561aa484747efa0de103c83947519d0a407c80b8f610ea240a23f6c339066e16da3ecc47907e91f168778f368f7b02040fe82288f17369483846078c0e) (ReplayFast.packedGroup 6 0x2c6a450c8a107d60fb4767493f8e72217249ecc2b234232ca49cd2711fd124c6867845908aa2902487c9dd23422792441c88313c1226616b832c8baf1b9c2eb4831806e00fc72f472d8e5a11546da474197de11545f6454997e62f745f692e115f11296418889886e312943a0436b833e065c0be432f833a0cfc1824087810e33e20a3c14706e21524197836b028d238662c8c9906ee2cb2450cec107e242f244cc98b149610fc959488192ce2c4a3efc0c70fbd20ae0298436902f10b46c54635886e031c40442e181d60b821e7c3cf0c691f8e16182c125d11e767398a308be317c473b47479dd2034c738471d90e22d144ba416b86be05aa366d0b308263cea2d2c5370b490d2e057834b135d186614b82ac8a4f199c293851d2179185e5238459193117c60698eec8bdf4ccc9194371927a31721b2c5ef06ca0dc41ac8c4a8bdf26845f045a98f3a25ba2c0c6c30d921b34423456d8b1617c22b1c8e1053114ce4d38ca08a234ab486190b107d242f21a4c5950692144417040459b020112277c5331925105e20d841121210c265f68c93062e315a0f9cb2b08962c920f4c04b0a6e280a0ccc0d30c290116022820e83170094266416592b223f209bc71d0d4501160b284950089044e184811281ff021420b404584ee05942f780450aee04dc8a884dd034e03fa089c1e9143d03fe08989c7086e36aa078c4dd04dd01162bb85f70bde153c0b28277002e071c2b6856301fe062c1c480f10c3a011430b806b889e114c50440458bee158c2f7856d04ee005c0b281c701fe062c1c480f104e6065c2bb85f30242029c01c89310ffa04941c98dab086e11dc1ec804500d61c443cd924d24e9062e0b281c704ee029c13985ef032e15dc2f989ab002e17dc0c9856d0ac624fc0c580ff0332121c44c8817126624e42c0882522ae0f6400e82d883d32f341888bdc8317062c4dd40ff8ac615b40b281c7033206540c985f70bde0b5449f890f105609dc00b80ff03e61a0401c829f0ac615b42fb85f30bde17742438881035a144c450857d05ae252c93a881303d2149c31887430e921d1c38c87e70fc618642d484ef206247dc765494b8ffa233e1c98c4924e920ae13b8017071e03c446786c3090e20aa49fc273032e15dc498c5ef04ee26a2487c27702ca071c05343df87be243c73c43df87be0fb473d48179262244440b4025804a21ca48bc33f05f921de23b89b88ceb19d448b416582ca083a354c6a9169505962f981648aeb006c06588090ead05962ba8577127e09cc0b292bf126e237443b87fc82cb17bc2b1856d02ca131c24086f504ee005c26282d505a221f41c7828f114203c230bcb7b15c62e3c30b8b56927f059413b84c7014d0c2e924894b15560c2c604416582ca083a233c6dd08cd22fe1a489d08237232445f405d823601720b2c57502c9237646e9351129a287a49dca81150a299c3218a7e80bb032c02e437d86fa24ea492c92518ad12be522831b13c10c4e04984af160229b41898b2091bb4d0462d47fd87260fb4092416582ca285413b87fd11b913f627e8c5691bb2884411845d1115059610785f3257e09dc94485630ada17cc2fb85ef0a9e285454488ab127e0b540b28817122223744994a898ac615b413985f70bde285413b801724b2165c07884a308ee10c46d54a6b89824492506c9eb08ae227a4ecc087015d227e506889f13b22aca44fc319062a31ca25bc41b1dc5055e25b84cd10aa055c11444b790aa227c25b4a158aee083a506ca1f17c20c6c54949d9862e2b5246ec277002e03c436190d28373070c0dc89d891731e0c84048ab915622e446e492f925e0b52501d1490aad280675382c71cc5276e20d8ea893af016c3d549d595f62f845ff8d5b17f1274e93281ea929f253c94a908093a3165433f466b8cd63c9a4e0d3a51381273e0758298939b2d1483749cb853e0e424e3c53f10c927167e28ef5047a401a4e1c5d9198603349be49c1a5920f4c8eb8547060526fe04b926c937b17644de447d85fe11f417e49bd819a09ba4ddd1bd0a2526e607283b50c7526b631b82fe8ec73bec3b18fca917308ec1208fbc915722e47f247b18f6226b44558fe491532b042d08ac48f6326b445487b0936f42347f282c71f1526d60408263268d26ce3a6848c93630db48a940ed81da0d4a33cc6791fb526be075829a935b3c747ed824320e926ae3da89a99b56165c3ab49a788b2115450d49a58e9a10c24d1cc6707564cec65d49a197ae0d7c5ff4995883a42521bec99518ba0df458c499f87d6357a4cec3eb1bed266e11f8f4693332c0c85149979e763fdc12190ba932b0dc41b78b3086cb30c41b28c7493272fbc21f8be8931711649c14987930e115c21e8a32930f317c51a49858bf22f949a5498388ae39cc50149818a3a14dc253497f88aa10fc5fa47b5988a1ed24becedb08263e424bccc250bf125de176833f015d133e2f28ff6855b0ab426748ed883a23b24bad09108263cb24b9c5d926e11cd636b873492e305e40b980ae88cb113c228846492db113c5fd49698dce32424b3c455166d25960ba816f015d258e9c9829c92870e7c07591f0907710f45ca40eb81d6250a3fccdb10ff246e220ac415107610642108f9a92c3164c20248e181da03ac470829692bf102c2c9c58f0b2525765fd843d17ed256e18d932a92b3)) (q (ReplayFast.packedGroup 6 0x70c1e3890e814315dc007802d0922125c24c848307ba0fd418e852d04e6149c1de86d1053e0c1c260859d0daa02840d8840508ea0e0453c88ce88eb0dac3da8ccb078510165408b6714122e5c5bf81bb125246820d8ce730386138c3e587bb1e6e49d46658c49072629ec5b28b6117062df431284748143130426585f7014205cc41c804907b614042028f36814302840d845f79ce6261a2cec4cb0a4e0c1c00b85f917ca1cfc164879e805b1c7c2fb80a7005910062ce8b7f05022b9a198ce7309c61f2c3e487bb0e5e252c6db8c0d18da0cc455843c1846e410a0a9cb611ce62d9a016c71f005a1bb4164849104e6062a016c31d001e1c7c13982d30a4e126424b804307ea12440e986ed0d821af435c8483060e0f7400b84cd0f3e46041e0842f080215540a9802c8f3f02841ae471f8aee1c7a3cbc8c91d65106648984188ebf106c72e471f801e17e424180a707ea309400d89851e6d10561c983bb18921e5c4e290470ec5028614f87b521de055c0ae8415197a312467e80a1142e002404b8bb68c331e7c38f4419932a3cca050cebf1d72106472c400f892e003c050837f8d4205521b2c37f11f902862da800f814216b42d5857707ea17d42f683dd002e125c0078861073e18dc19b400f853e0c7400786a1112906361c586188143125c050857707ea09cc24c84830922218469a875f077a17d42f6859b10d20e840c68357071625d418383a30f121eec73982df06ca2474305918d196d06361cf85f50bda166c1838e7305be0d94156836d05de0e8c09f87890cba1eec0c6891d997e32cc9198ad686cb0c1c739836517fe25d4443c7db17f10b7e7398ba115022e5c5d182df10e121a618383bd107e1dd491c837b08ae1b3241fc869156631cc63292d112610dee1bd8a3b08ae31d23bac98316fd04a64f78eec814315dc69a8e4d063a120c31d83dd053e003c09f865d04e60fd43af8491064e0ef42cd81291ac64a2418382d304f602841ae88870742070c38ec77518e5070e0e1883e86bb260c0d8cb7f07421c72094c5f51a6a393418e8577090618ec1ee85dd053e003c19c85b7027e09cc1fa875f09220c9c2f682090b360c1c094883913ca13048ec8a96825319741ee829f0922120c1fa83bd05a609ec269835d025205f426081b1110f221c4878c73197e1f6c65b490f9ce6115c51c4887a5a20f1c49e87759566303c44387750e150f1e22b9299121e1f2a094c129099a12c488b889d24de14dc1e3435d85a6134c24883dd06ba445c266817d0362260c38ecb7f174224744b38b7e86bb44fc25884c106ba1c7249ec3ab0f121eec49e83752365259e1d58a4d0f11003e1998c49083a003a1b0c89306c1142e4b3850a95331b345044a179e724bcc777487196aa39cc5ac44a7942e39cc50d43c78a4e21c41e385fd094d225644a8876952f17d42f6813f227e1fb2549d16d1fd1279645e84cc92eb21cc17791168317062c1c749199bf229b2479ca9d155923b607c820691d707048c180d490cf279450f46cd8f22277c51c886714750d96739836486bb2cdc22b835c878f23b4366436597fe2f845eb8365078d22461cf88908a7325d429c48678632219a396c1670e59175604488f2814b01ec0524297852e2dba1e7c5d5079d1f5636e939c84d3067c1344591819a1f52133c59104cd02d605a801691cb072447248918dda2242190c62f06411cae0ef872a8ecf078c3b346d38da624622dfc30f11d516f62de85bf0fa5289682182351e5925d618d8af0879b0f344ba41b983724a62487c7bb0ee6243c919870b14492a363b987bb24661c2c58246078c0e3c72488c1ff01910d864888a8d11f90a5e1b6836106f630da076c29901da0a5a546c37f12212a26544837906de2dfa544cae706da2c72542d22d1701292e10683f48fef1fdc84943498b1a2aa48da4155892205520dfc34901c905560df820d1496493c0aa81bf063a09f42da827904c629fe1fa88778d361a5443b8336949b2a041988b66949706fc13c8209137a12920dfc2d502ab12640aa41b9837e06e242fc1ff04f10d9e42f8bd306ce2d524f7cc491e592766373818882ab12440aa45c5812e27ba136cf1f18923baa0aac53314060ab430890db065a124430882ad05de0bb41cf827d0b6a074c0aa858d066e0e7c13392d5135d099e13692fa82ab184415682ef073e029c13e85b5066e05544d7826704f1055630882ad05da005c5e8829102aa010c01685c5094920262b689d9101128be517845508ae282a517ca0908b22e7a50ac1ff2591280e26585b48cf3082c96b46118cf20ad615a8a030c223d42501c2b9056e3d7233cc67912a325447f382c51e9d160635d85808a9b080408c85c4840718dc289874d0ace080c1e5854c93fb070c98149cd939a3f6a4f8c6451fd90ad615d82b5057a3e623b8c6370ee125f610592c8882725f44f882c31eae104c76949f19f56104c77249e595ee0c6c53449dd97c60c6c54a49d187ea369410749bb81d60a521aed38913e228bc1ae89fc895b1ac425649ab873e0bbc19c44d189a23cd24d4c757086617541ec49a79cc20fc469b49318c46041c67384748ccf439c49845278a4e199c7fd85191fed2686228843b08a629324c5c2ef068203924bac7df086d25be7c782c7212d259e1ce829492b3151c8db494d8dee21724a5cb012342) (ReplayFast.packedGroup 6 0x4cfc183805f04ee19d41ea843523be23dc4378841124e1b7c2a981f50902247a2ccc3f504ee16d42b0ce3b0f3d150e164829f092208c613b85b5019e149c651840d204e223c7f782311d65105624883d4880f0fd43cf438782a60e1c8d087bf0f721e3c3e383a316fe2adc5c2438796fa1e445cb438397161e445bd43458a8602aa0d8cb2f18b6323c6ad8c9a8317149c13882d3053e017c0c586810d420e0c00a883d0d3214b40d88039098a0d140f787bd07ba49d44098c490c6242e420f8f38868b0a7c13b88a50e5a059c52584830eea10520d8c699002a20f41c183870d3e1a84194831d00be30a499f9259098a12fc0d881ef068a12320d8c329080e166442381b109450d1623b89b90a1244920d8c1b11495062e13882d3063a0a7c13b85b5068a010c2b0818b0392484c41784690bc2233a2b0c4c724be351413b85b50ac120be6a28c0703c2212426f45619e6e1f142b0434584ee16d402f80cf02f64cfc601838f031613942408491023e16e41a281a31c761034417418988aa062245fc44f08a22e7a452c27708d122567818ef91cba16bc605489380b2047a447d02d1ff2302c75f48878bca185243fc5a318f1176e2ed865690f725a40c4486b85da21aa436cb53023a21ae1b280ae8ddf1bbc8b186a290d309dc4c9484d9d8a34dc7308fd30a6a013403486cd169120be426882e906f017c13b8836909b31248048fff1d020134465482fa17620bc7fc4841a6222e0241fc09d0f82045c9b343d589020f5241dc03311fd20ce08782de8e6309dc3e587310e811f2e02f82771582115455f47bd8cae21b237ec1ad117e039210cc21917090ec61d8804d0df902fe2c980be8f6f2d5c5d78bef17aa432c5ee47a181560392356ce731701191e35686468f3f09dc067840d0cea1e7c7f7440b8dde1a8a0d1c3b507b1019e0338ca8810f4afc04387b68117022c20581a28f3f3acc85191eb21351c7e1f9820e8d73359c3de85090ac51a3e59f837318e519f613b87a704e2359a2b5c87f226512d608982ad22b60d9a200c56b26761002122c2451ced09fe0f8810926da454413f440b896a102a2f0c12507260fbc2ce45d582262d648a98b5486f30224075834710650d9604483471a4a26ba099cbe322a62fea02fc49b0932017c347809d013e09dc09992090f4104ce02f868f011e03ec06b81330d9507365998b3c834f2cb422a8b2a80bf017c088832322b905460ac84cc8227224c1b2410d834e2b8c1b78b7a80bf017c089810d05a9044e193805f8d1e023c07d849b092a1264243810d039a09dc0a884dd22a24cfc38f827106f2017c08989cf03fa1b3c868874086f34cfc04780fb04ee09c4412805f139e07f41b1c44f12f5069e1b68379163105460e6868f021a121c24c84950266054404780fb04ee035c0d385b886c3179446241a7811e03ec0d389cf0a1236ec35c434f93521cb20d3c2ad0e81054604780fb00fa0c1c13b820d01ae09c42dc8ca306c205441b1845b12f5054618381510db2328c3f181a70baa23dc43841a78ce60d3c8ef872c821f454c426410d8f96043c41d915d021a09dc2da827d125d043e13b87cb0932126c8ae810f107612540e681a722a2121c38f827100be04341ab82d10f3e24bc14e867d0dee1784107854f107e223c8a9919a907f09dc8cd844f08a244e46138cbb062221ea41dc7cb0d1e073426e915d22a2043c24c849b07120e7413b827100be273c27a8d670a021e9c13f820e8f971a3c06b87cb0d1e020403f808f064e13d403c813490732fb45ee8b571b862be23e5c487064e0e241ce84950d1e126409a838902b202a413b80110e5a187c4d4890d07b10d961b289228f9321f41c8479f925e13323bac2290456006c46a473f86e62bea397cd4d04de26f49ac47018a4a1c02343c68707c11a3e24c84950d1d017e28184fb0af6017a38fc9c70da3353410746cd8a3a146428b900c8d8325fc4ae46b98e5a4cfc4d4468f839a190e13b91350e5918fe13b872c83132cac62b8189191517de1228ef68b3b308445288cd184115ae5d284551741158643c88bd0ad512de8048411200511a6234883b173d0cbe05780eb0ba90b7e65d8c71173e32d459e933b0311070e1d081c281430e8405081bb146903be0d280ef0fbd00b6016800f002e120c24c82df0dda12dc3518839099621841c4839f0aee23642fc8be504120cbc2e6886b07e912de2b0856885bf124424b8499090600b4007857704e60b7c1fa44758f22138c90e87910c7e2c8c3218c6e880b287c4ea835d8f222bdc3218bde85bf0c1c16f835c86f708dc78a42df87220d5c94484c105be101479b881324ea0dec2cb82c7012e0f1e25b839285bf21c454c82df16fe2e0c4208b8486bb0ef41e3835d014e086c26089790daa0f1c202837b08ae20fc1d083ab06da1e2465887bb0b4e24721bdc37b14c228d44f38a5f0b4e2a3a1bdc9b106f61b32202d239074239cc4438bfe86bb0d74260847507b71f143da43c785be1dd21aec361083106c62a383da81430e840e18ab2805b15dc01684c1099602840bd821b011e124424b84990906003c183856907ea0ef44bc86d5063a0b4c13d83c7272608441ae81b10e3a0e841d587890f0e1eec3ae891d0b4e0dd412543c786ba06c438e83a107561e243c387bb0fe624742d383750fb61a3c62141b19ce6))) (q (q (ReplayFast.packedGroup 6 0x42e183827706622b9c02f827716fe2a042eb8b9e81530d5c35082770d82484c1ee8307019e09dc09988710b46115457d809b112901fe01786a1023e0304014802f098a02a41ab830700be09dc0af919b07461e34399807f034e0cbc04d810b0206168c560407f934e376c03f411f818200bc26282770e8202fe228896c81530724321407f8bc222fa017c029018200bc0a182770b6a044c20c402f80520824060802f180e136413b85b500fe125c60384d9032e190a03fc6f30ca602fc79b402f8716301c02f832d10c61a3426c80c3032e09dc2da804309be1f141c640298052132c01481c9011e030413b827101ae00bc03f832501520ab408f814d24b202ac24b87b6823f072406b80a9055a023c13b86b903fa02ac43087b68157328c47b8932815326ec2b1814d0cee1ae41a9407f80f6035c04e809f00be0cb438b86ca805f05ec014c0c1005200bc054832504e2036406b86eb04ee300c055807f0ac6142c13e8b0680ff300c08f807f02a219cc8ad92030e29047e1568c03267e036406b805f04ee16e435c811f096a1f6465187408157300c99f80d901ae1bac02f82770976121424e8653023e16e403e815b12be19cc4d485db0e2902a601780290182017c104827101ae036419680a905da16e4054805f065a0bb403e84c5011e0c1c0a9805f065a0bb403e82ef10d6023c18381f504ee02ac5448e7308aa2a12055c159027209dc08088330802048c34d80aa824705644af840f0245054e075815283eb03ac0a84153827209dc0a8815902a621c40ab818b9ce611545f141578e7e2f820a8c4bf02b5048e7f5850d214104064b78fe88153017c1968b53055a0b5c34080cf267e149c26284a307ba0fd40548903096902a60548c491f9e35cc7f840a982a23fa2017c02901820c1c1ab8123064a0e24138802f067e16e4080808f00be09dc99f85550916123c23c8e3b0e62069a017c0d7071219cc32b931f274201fc43986530dd64cfc054895f005e055c13b8497090a0d3a0abc3890ce61bac31e80cf090a127441681a31352213471d8868824700a4060805f041209c406b80d907120cb44bb86a100be0cb45a98307098a128c1ee8b5307120d5c0478277019e4cfc05480130a4e0fd40c593a110e604e441981531a6e39843d685e5024649c20a9c277143e4cec1ae888d17c102a694f80a88247012c09140e18102477a054c0a901024e82055c361196100a606080e102a6300c0558325052a09c40148493099902ae13b85b51806030408980e102a6023c183805f065a436c17685b904e2035c06c83650a4e328c0ab815f03ea32c4206913907ea197c055815908e902ae13b86f7053638b428180ab082d07d60898ca304ee16d406783b50ba9055e0898ca304ee16d4293813902ae32c4248840c82af044c65182770b6a023c06783b516b62b745aa854303e9054e13b85b5018203841568153064a08241388113011e0c1c06785271946055c2ea84050a5e49641da41578922055a0c5c9011acd055e089823082a7038415680c1060e017c104832d0226328c0a984970a91054e24e823081c30e44060c0c10996062c06080e102a60054194831d04ee09f453f831d0652062c060801501c2054c262827704fa21dc0f7872c82a70b24138801506520c74183805f098a057c0ab848d0b2e1ed40a9415787b62292070c0c1002a062c164831d04ee0a040708156851f0dcc630418998ae0dcc595415785920ca418e830702ae300c8b186a30daa062402f815f04f609dc24184bf07ea0ef40a9828f05be39cc2718c77156a0cd4608428f82be115438e868f06e6319c1c18a7082a709dc0a9828f06631154356428f80be09dc5bf8ba1150209444d1418985920c740ab8c0322c61a8c36a805f065209dc25184bf04e2035c06c828f0662062435f433184ee0cbe5c6845517150a3e164831d04ee38ec23c832f11ee22fa140c0c1002a062c164831d04ee0a04070c28f267e300c13e928322c60a74138920306a635dc2b6848d01c218fa147c4c501810a06060818b059209ec18e81571806458c35186d51806017c0af808f06520c741838277097e328c419828f0906292c44983bd0b720cc409c871d05020e8c5388b3f07072a343c4428f83120e0a0abc1d10dde035c0754151a03e302c754414383920f52060c18b05920ca413882090182050c0e483d501ae078c0e480eb1256054402c86ca82a3027c0e4805f107e0fd4251414383160b2413882770b6a0c7419482090182050c20383bd1a8a078c0a8852d09062564266828f0f6a165c0ab428f865209dc37b81e308d20e1c147874d222d054619482770dee16d402f84a30e5a11dc1e7852d099a118c25887a08287062c138831d0652082406080d701b2101c1de933f04ee16d4164829f00be033c0a183dd0906149c2aa85b9065e05441c3889d076b1e5c282804b181624e21c3c05f02be0c74183827711020e1a0a1c18b04e20c7419482090182101c04782770dee16d4164830700be128c23b84790b7204e426983b501ca02ac42a84150cea10340a1919b034e428c2a1c5e70501105613b88811945101e13b85b505920a7c71d840687ab35140be40c1898e03020fad0251d62206c7f640c1859207d41ea925f01b6030420a43d5892209dc2da829f0ac107d606b854309220a7c1648599077a) (ReplayFast.packedGroup 6 0x3e46854129809614dc07b81fb049e107477283f10a3a106c7d8920307b63dcc7cc8233175a4c5407cc74508b2321a07bc04b0a3a00d41f887550e321c3c3ee806908b21aca077c2f105ea3e34151800281bb499c7d5405181ba0f747d183f31f4e014407787091cda15e42bb83dd006e01a406780d302aa0f6c77240ef8df6463c7088fab0846499c20e8ee481bb082c7b34071814a0c1c03c85f304ee005c69a80dd098e38ec95580f719460f6c0bc817324b60e2c4b8804310ca01c43ef8485090e03bc148832c81ef1b643f18453094d037603c85f3105a044c65140a5865209dc2f98327053e0c1c03c859b04e617b41048d3501f2029425c84c701ba38ec24083d90aea0f4a06ec2770bba19d435481b1120a22149a684130dc609342fe8c491e02260479d40a584ee0c1c07c829f014a13046d58737117a35dc06e81470d5204a2052c59b04ee36ac39b80f701ba0d5c05240f9a512480c05384c1098e037407bc90901ee02846458c570fb6325207bc4570f39037647b806a814b114c2278a61146a2964050918c80f31a8403c82d50bda1a8403c80a50996131434a85030b5a16ac37685f304ee005c19384a30b02211c0d7833301f61aa41b1899c80f3131434a85030dda09dc03c82730bda141407c8daa80f3132c34a86a10a0613d42d685ab0dda17cc13b801704e617b442e8527028a46d41ce81590a160ccc03c80dd0d521b6465180f7133d0e761ce84b519450e7635486cf21ae04a20a2c39d155245a44778347104d03e602280f9028914162f6889b0089140e13b800f0a0601121b3c2a115520d9a281c5ed04e609dc00785f31136274227ac277250113c650c845717d9054e0a981b089db442c3b392c880ab35344de80550e5d13669728d4d05fd046608c82fc89a71bc42a043b98f261e6c3ca87190e220ee223acbfb04ee286a1b4c52b1bfa11d42bd435b80be09dc4548a7c852f0a5c1b48be716ba0d6c5ed43698d0224cc1b4837517a510ce2198a09087a281a219c44108ae2e4a218c43104ce10ca247c25f041d11d632a86510b6111be16884f488c71fdc837441991e2273220bc82308aa15120d5c05f04ee02ec630831b00cd042613b84cb098a017c3508109092e12fc9868611143e048c0c5845513b904260d581f1021200a20d5c419082e09dc13e86a100f61ce48918d51098a08349868277035510661fa841780de1c7a0d5c6110d8101be014806f0355105620a824304823bfa20ad027047e3c0a10bc2170fa50d4e2f28fe285c302bc1a982e101c90d8650f836116b10e9e05185a10dbe17041b48665082a19041d342258442089414386c90d8a4c9a20ac6650dbe48fc3f4880b0bd21914345441398ba315439a8b18880f18d46c543d58b121fd2110c0230026089406440758d223532036c661025643b403640038006406474d8fd900ea41b41f8851d0a6e08842ab83d50fc1088674d8003203201d4836804b0442177413c824f1ef61d541eac799102a4192110d06500ea41b41f58fd91f06000c80c807520da14746ee8e9b009638bc014905a80eb3a6c83280032032012c7ec8f830a520fb4717820d20b5000e001820b20d9000e203825f2072093c7ec851d1d36082482d827103fe000c78d8075046a055c3a187450eb2438411084ed07e2156431e83d48007101c138820920b63a6c7c18fd902560aec6f58002880f3a6c7c1820b20da3f64104905b0cc21d2c387846f20ce1a446a683dd09e11016317802080073f64001931880eb01d4039906908e240e2200c0d3110d0f6e94486a123b50f56069853a800743fc00143b596ae2d6422e89fe87673e1c979907c871b1bb42fc413780f61bac2b2856f026d0e1e29189d2870711dc485436f8abe0cb21b2c35b17a90d8653b939916a90d761b7836d05bd0b8617c82e0869f025c50c4335841a0cd219bc3f1256d00b613b802c85bf0b7c533805f13da126424a8ae308ba2b9a19ac20b00890cbe0ff8db8864319ec19042df865e0b7a002c66d0cde00144294331837a188c18d8aa4865f1244571832f09262baa197c48115ca35f457042df95ce115422b8ae904ee27b2081c10301c90a56642902c8447160c11142818b2e228a118c3150d5507d667f90e283d7492c36841a7886210dc0d2880882b3039417783b282af00ec0f54153948a024c5974151856620420a2cda51056081a0a1cb8d140a11845c54133828a2db208fc5a710fd042e81389bf212900be370802e8207165411640c1917e0cba03fcedb0c563bb2017c6e5174900a6106802900fe00bc13880c10206131408f805f02860c1c13b810b097e39cc0c582ad10c20bbc1fa8337102e11542098b1f01e62ad2085c4c5023e050c1838277021612fc09182ad10c20bbc1fa8101066e107420788171e5d048e5ac8bfb17c22bec4ec8bf8823f050c1838b0702460c1c08f412384ee39cc630848d0b2e1ed4198411f82161062081c02900fe00bc060810304ee466c1838e73060e050c0858277097e328c62b887b1715042e544815710e1040e262802e81532fb43c88bdc80ff00bc350802f09960304014820900fe09c401784c501520f7413b810b023e040c22a89b1163d040e13b8b3d0b46040c20e8f370b2e0e4a08fc03900be09dc067809b0b5e040c2d1811f01e621d44d88ab4823f3b5477086151c9d)) (q (ReplayFast.packedGroup 6 0x68605187d68287085c0a1845d08be2e7a0bac04b0a6e0ee20b7c5f30f4e16ca02bc277001e162c2db86291a6a39341fa804500b6015c0b78175027e12c489f8ccb068212441ee84cd09320e04506852f0342155443841a18a5e09b20bac04508ee20d431d842f05e612cc3e4416f84e6134a02bc2770b1618a41fa800f008a39340538d1724ce05d46b1816f085e02bc02b84b1027d063622382771b4d02ae2f685f30de209dc1399203031a02ac0d680a71ac6068419483250a15068632d87030c5e258c14c418d84e61bc413b820904361502055c277014e149436185ed0de202ac27b8432815709dc2f685f30e060c941958329001e1b0c13992030b361bc400b808f07aa13ec2d681a101560f6c0fe40ab831a02ac5ab8a19175e2a445ee8bd5016206ec90045258be604fc329820e80c72e445078063150d0d8e04b82de801b149400686ff2189070e36181c306010bee06182e124250bce17d82f300890a561b18294804300842da44b5835212d22b1d29b1ff5158631b813e8abf483413c45598d8a2d1c3ab4555883a238a2a9c0491a5d150e5e4804d0f4909961328278862702641898a20847b0f1c11e82431e9514ee7d68f5904863b82297c8570a5e014429cc2af000514be158881e8a3f4c6401a8acc86c7107420d8f0281f703ec1b1451b81f64b8a1b4c0fb06d103fe07d80fe870703ec1c141a781f6069a0d1c0fb0345144607d886a8a1b03ec436437981f60de2282c0fb0df9140e07d898a89fb03ec34b44f581f620220dfc0fb037d13b607d86ca89d703ec4dc44b581f626ba075c0fb01d512ce07d897085c303ec17044a781f62592236c0fb0b2511a607d896088c303ec34e445b81f620f2221c0fb10c910f607d8656886703ec3f6443181f616e2024c0fb009104fe07d813e867303ec19c42e381f60b8a09ac0fb02690b6607d82d880fb03ec03e41f981f607e20d6c0fb0359039607d80e4815f03ec057442d827a370a214c429088613f2214c4fd08ba3ff2212c2bd00a1108e508809315dd104e02f827887cf065c9bc404f913a013a10cc1bd14a5013e16f804f043100ae288868700550f0616d872c875f14742d24281850222ba199c029014d0ad69068597086103de7c780f708363e5a10bc143258e282a07bce6507823b6c1998f951f1e0ebc28d83ef056a08247a88f6103ae14dc07c80f71796093c90180511f263dac31085ff042d0ad67c28f8f006e0ccc7ca83ef06663e540288f930c8a17fc15a90c4879b13b46d243c1883a3e3a199c5f306663e3a19dc48322c90cce20791231f2104360868b5717ba0dcc57c41fb81f607ea141c27b2659099e0ce8916820703ec133810284ab231c444423b8a7223cc56541dd8a3a08d40ab41b5836a4d3448c40fb81f6107419940658256019205bc23b173902462928d18808f147c3008033078210ac5bb86850d061e4c023879480ef00fc1e04047885202440d9876b02a204ec141860101c6077401f83af016e0cec2c187d3008e0f34298864a808f011c03b86f8816f18941cc810501c6077401f83af0efa1e043bd87730ffe06443f28cd325a602dc29885df0afe09542e443d39ce62c621e6c73b100a4b4a1e0c701001905ce69d83f102e50e7e1208f58847708ec12083c084773f0411d8fe8848b39441228e80873b170412e4005800a21421b3c6a50c8d0d8e192892d0cad0d2e234827708650d26238859c80cb494c0048064854718cc9bd4293803e0a8a0e1c6c70525028605084e1038500a613b802885e30714270815f00be27f2170c1c90f810a8e00883cc852718241a542918b52384213fc459088231fa116c4c1147d07ee07f822c825304a45ab41cd839a115421e8b34836f15c423641b5836606d40db89de83171c1c46088c28247048c84283e71d45048e1f283f11d41022607b8bca805309c42da858d03c21a8434a869b03f60e7c8da8349052600a4044852b127d02260848a0300be1a84901858d25f607ec116808901b646d496e801b0d3612fc308820f024615040c58a1f11ba116c4ee4239898a128a0fdd24f0b1a08b401186a1069209f414c802905a906be13e91230e7212320bcc1af15260fac0bc41b18a8a116c41141af835e45b4119823f07d63c420d7d26f07d628920bccef71f8e08e493741739cd20fac73340ab871602aa0acc1590dc21b8c62b415999261ba462d414798ae118462c4145846e4102094ca1901262be2077c2c72179037637a897880a33e8c09480511f46037420e840f0b6a3b947d58d07014d014607780511f46051c06e841d081e16d47728fab01ae499c68b86a1261a09c40708d770c221eda028c0ef00a2083c1fa81451dca1f0c06c80d704e2476c7d18d69081e3eac93380831a2e162c21686a1261a2d1c34d84b309863e64170836681df39b41068faf041203ba06ecfa301ba04a620d8fb081bb39b42f98faf01ba03be0948f5c81bb0514772827324063dcc2f98faf1cda0fc42f68277002e17741048f5d0a3a03747d3854b1b4a224407793190e8a438427583db1f1a3d747cc92df0466044c97a81c704fd03be7c68f5d1ad20a7c30882a301de0e2c001885b05ee04fa06ec5f31f5e39b41f881451dca177467887dd0df62f24211842501b9051e1f68e6c828b10747d141299ece04a47d140f987e2147401a804b262a) (ReplayFast.packedGroup 6 0x4a424a82c70be2058a242c2ad0a91117e193811307220cd4651445d89fa0e42223c0391cae3bb47988f2d1dfe14a40f44145828a423220bc1bd0bde1dba1bdd39919290d7627c85090b162692190c451005d0c46223845e801f0424007430f8ec6090c1bd428f89222832027c04f11f2044a084c277021216d20e6c34b051e0732076c53d01d90a9664b831b18b10a6e02f8277082d02d63af8e58805f02d42498491174a0c44541802f17322e346be8b80816b2e7c05a815d053502d65c0831105be0d742658ba70dba2a0c0de80b5054a2e9418a8b5b061e2da41908b7506be0ea43c687cd09262adc5cf432187020a1c99190d906410d76152835d174905ae332816a86bb39cc2498b9e854b0b7c0178b9906222a0c1ae8b9f170235f4152435d86ba132c5d3435d86222a0c1ae818485372e040178b9922a60a6c7394311892a017c24c8142805f00bc2438a82805f120c1888b81090a2e9424080cf173e12a43c487290ee61ffc22e83dd04322da401780b509ee0d2a10cc31b020a143c13a8219243620ec444445d89020302188cb8d1416120422e8b9e857b08344be402f890a0af45d282df005e0c441aec7d10f1e12a45c043118366138a15ec481173d0a962488b8c85372e041ae8b5b0ff2210414d82a525ba2da41878311150612845d242a5833a0a9424c8a82854b0c6c15e429b97022e34152819d05362a0c6be82bd861e2e943448b68854b2e0496e8b69061e0c44541849b17490a6e270829a800714bc00182bd054914ae1e183c089a33cd426890291d6a3fc42cc90a488db424c80f8ea9077f14dc1df4103810a040a1f3c1a507cd09fe229827e86f31b0c1bc408b88da022a15bc2b712a1020600980808a0f0e1449042058a0e0812292c0110ac913660208524852717ac2b74193833e064a00ec01d05250e0e14384d886f31aec1c143418b52185a0c9c19306f10bf614382fc854f0e441c7834105a10a9615382bf1e99000e0288003054a14ba1bfc3531fc902561bf8095013627fa27bc54d05f5137e1b9809304950b6e5f282da88eb0494451812b04690fde1e081ef0ccd09164c08efe847f15541228243047e3aca040c02301020322074c5dd08ea025c2cd8be1038201e45ff87d506ea1e1c8c6875d17f2092c10882731762084c1fb80e917ad0fde1fb85dd08ea025c340859b01620704900860508a62f5c5fc8bed00ae35da246c2bf057a3d6a22fd1a912b62a5418b8ad8880b07040dd8ab487a729d418a8b20840b13dc2808205135904ce5078a8717222e9c0998ba885bb1d843bc82dc873f18bc3d542b38cce331c6d540478566011a079c0f312750dc637186df17010d8e4cc8363133640221b1c2410bed0c2e07b839f1f590b167d082411ea50a6e02f8142847b14fc2d942218c8a003210fc371102907e610b876504b5007e008801f003a4cfc26f4163948e27d45208a19146229143098952812b02541b1407b80f202a4014807b0d424c34308830b179e117c421407b8d4201ec34a81630b5a16ac2b0416381521a840b18155098a199a0b1c69b0d2a10142b7821e827b008c110829a81db14ac2bd40a9821209dc26586a1098a0b5430880bf021a229a03bc2770a564c5c11e4029899601e43508029092e04240aa4029805216e43508681098a12fc1998077014e345c308813d002a12341e040779e563c7478f8f25058a17fc03b402980521a842dc84cb098a174a014c6a10b7201e434d81f90052431c26581090b8900a626585c903f2101431e807904fa16e435086950d02131424b86a9066600a4054829f01da058c1e98b2a81db41dc30d906e8153043407690d50151174e16a8611021a02a22e4c0790b721a8426585c500be042411c45c582aa1aa2219c43307e90dfe2e282de83f317cc0fc42e385e204b458e41f983f204240fc837f0af207e634d869503f214ac2bd82e30bd64c5a2dcc4c50b721a8416a8611017d16e61ee85b78782173c2bb42b988aa305a15bc2b9056e0142200c0310a2e0fc420040df81be1be22d9c3f3255516c602088308b5f00fc01e9292878f140427c857a847b0b8c0fc857a846b08f41e38f5b046a3dc22d4c45308a229922d2c5a506ee0fe6628844114610dde2d48a3d147e291c4fa8d5b07f20ddc20f86048b5311045928c7b0ff6320a2d2c4530876293c5198a4913c629446bc89f685db0b5416980eb05da0a722ccc03b11bd15ee19a857a8b2b19ec17145938e0a1ad2199cf870b2a164c7b4841d1db21f0c022840f066616d46f78f888b27107476c8f4f0b2608dc1198f8b07b63e122c9c41d1db2164c73183ed1e9e0f6c30889068b2b3e1c2c9c41b1f1516362c684251401163673a92111cbd160600d8d3e840305c404f809d0e2e10c208cc20102310b7609d821305b915fe8ec838111f515de19a857580f20e320c0c18105c504f65f58839027a2be22b7c6bd0d920ce42d945658036275a21ec21f087a23b410745559cba39441208e568a4b00d459d44eb88a627fa259c11321a60a5a212c2bb084912c645d88b6888f115444f443388ee13aa1dcca7514da0c5c53441f383e627d20b9c1730db20b0465142e181ae0b82192c1ef0abd0bce12781830ba5028e1319334808f028c02342998146255206fc0a301bd085e051873c8323028c0c841fd81461ada0d6c0a30fc9)))) (q (q (q (ReplayFast.packedGroup 6 0x32c02f80c701ca324c22b8a4481cb032c059804511b20c7c02f80c7062e13c2065c0c7124a039418d80cb04ee115464b40e5818e1f2c06389250197115c25740c7872a02cc18384c5092a032c18d86e3158a03944f080e9154e0d7c33284490f0a1de40638a8b142a04fc13d8245223a29bc25e8abc818f1d8405983070162031c56085c1073a06840f8862325922aea063c0c715722d0458a40e9892a032c18d84c501ca278456288dd01660c1c9728287027e180c0748b14827f046410283d9241a09cc13f40e989ae1e143b081c106360c1c0748ac1008a0cd406388d91572063c17f40e986ea16842e080e881cb0c6c56288dd016609dc0e882711582180c2e080e5154e2c541ad837501d227240a6857e81d31b8c1d4914d0f0e19143f983ac81cb0c6c13b8ac104e2180c9af8b14819712542628c9b0196291413b8271192e180c21f8c8101ca30fc9af8b8e81cb030c13b8c970b3e23740598271158606f418392e5050e046458a89a906ea165c8c68873191d032e24a8ac308b211041528c81018f011419a91028167222c24a84ef1116017c22b8586809f17cc022804f07e901e65208a3d04a62842022c045092a011405984b9018e09dc249848100f21692063c04f0b9e101c66340b3898e011602783c10b9e10dc05983e7001e0112059c2770782013c2e784370196003c90680791a6a005c1ae8629008a081c26992f6812b02c40598bba809f013c007808b808a015e19d93a4809f003c02280571a9a11dc2a592ab066a01e400782730bea0f3409f87371b4a0ce427d8941009e0a9c42d84c10cfd013e6a684770a964aac2e78277221e184450f80950786070c045804f229e05dc06340958c22287c1f3809526c6235c47b8936812b328c22f404f814e013c04a8606818f031c9b188d702f224da063cca311ba106202bc5f5001e01141398da501ca015c24c8277002e173c00780c7053e117430840c78d86003c1f9894104ee029c1ee8079001e031c136887d0129031e03c800f10fa03a202bc277002e039400786c3008a09cc6d280570786031c0b183b700860f6c8874163801e09dc03c804507e609cc6d280e50796005c361894107aa015c1e181a5229e058c0ae851507ba09dc007819f054203a47f0833281d309dc4f589370922115c07442a1851e3f720cfc3dd18920a3c1d94163853e184442d838a80af173c03c80e50d86003c1f98941008a09cc6d2873707ba015c217910f0c221624361827300f2393413b800f143e067c14b911702c644945e384b50fe2072c1b080e9141a39cc91c419f801e117a072c00f008a09cc6d283f30b9e1cdc03c918101ca10f417b82a10786067c1aa82d124a2184414b9251143e118c20787ef213a191485042a180f20fcc1ee800f00ae058c1f182a1052e287c22fc45f1892118a22fcff113e23f6a1f1c00f05990f362a5800f0bda17d413983cc87a709dc19040a5814a3f921dcc113029a0a5a155c037077502461558090876b09dc638805f04ee32ec18d8ad2800b15cc00243718dce0dc45c1434f8d6a164c36d434d833a0bd423740dd87e6122406e4275922a1e243ff8274868b4e948758074815302a48ed4319811e034c09242e7a57e00a440c42d987d2147a161c20b072d06fe13181be84d7219c1dc831907a509161f18ac4819309ac1a24083929e020c95f40818046004c13c80c901021f12094ce7904823afa080c5af1ea503ce16f80f306c103ee44584510a8902ae20d8e9e814b3a9440d901c80ff1ca43dd87ff0083105c8ca804d008101c616e878480831b741ca939724660cc4311851919e214d430687dd21c21bec3e982e71002170c0fe400f869a01042f680a5065203ec31e83db00720d5c00783350bba01c4249807e814b01041a6800f025202ac25180a5098e20b2055c34d00821a840078129041217b42fa80a5065a0e2c2818b5280ff149c42288a6808301041a6800f0149010622f834d001e04a4104833504ee1774020832d015600e41619363048a4d8c03f841d020109165ab834f04890b0e1a6800f0252010419680ab08be34d4243833504ee38ec36c8ca311420b6414b82c311ee45c40e583b48083117c1a68d35066a09dc0208e3b0db2328c45082c305b223dc27542d9801e0d34139873709a901061a6800f08be177419a82090a4e0b5c9b18041090a0b6420e8f310e9e3bfa242d0930e9e407a16cc34d04ee358c13992030bba0cd4104845f001e4d8c02082d70a4e121c0ae85ed0bea103c242874f0ea2408c4d582d912ea4492242c00f069a117c9b18487066a42742c58a6a80833aa473b8eb51d623a14020848501ed121e1a68079090e0d3413b80a70072003c10483350bba328c354807f0489121e007834d014a044a242c2c71301091677682451e61117e03c834d801e0d32223c3ed1c6d0d36037834d0ccd0f8e55581f5154d0d3626285b48657120402a41a789fe305a0b1cd770ada0d3209bc3070b1a10942b182bf1eaa0f8c7a9408d8dd604dc4b54085810a023421c41298252071c2f6832b02c613040d341638252058c2f681c7090e110c2bb8d34865712541e04163825212540e3819d033e053c27a852a825301e42fa85ed066a0cac1938323060e082422f8113072203dc2cd85dd00be04a42f184950a161212094c1130722017c090844709a2) (ReplayFast.packedGroup 6 0x84418e8327183a2b14082870b050606420b3c04f066a440c13b84c9148e1104641416384ee16dc0acca4708ae32520a3cc9b06f62b1209fc04f027e0cd48818146827f09dc09f414784ee0fe20a1c6f1066a124c04040e980820cd407486f10102124c074c041066a013c13b80e9148a115c2208c9322063202074c4c701d104ee0eb81db049103a60de87d50f1a1f340c28041008a01fe3ed84c119150106020807f193231640a18375171901fe2658b2d008232440a38c8d171a026c2168c58808301042628c988083316403f8041092a2b0203fc493192e316424a8ac101d2132464c898d132204ec0de807f0edd051e25c814680ff1e243c7807e828f051c22b8c90828f31640a384bf1931051e521805f158213040204143a2a63242020c1bd0dba1a0447083a90f1a1f3459681430d0206f436e88e107521e243ff87bb0e521e3c020414391ea3242020c98d132212046448493192e0a94020413b8902322208fc11f1cba107475f411f8836107c72c411180be09dc6578ad318e2105c65d40ff80be09dc2a280b301fe111492f823a81cb38ec0088da4809309dc017837104e2007c04780a90022017c5bd8015171e482453e894f0402165c16f88e702da2dc45ab82870ba221cc482401f81521244008805f002a4afa008c3dd027604441e3816f0286074413883d30022301c0fd87fc802304ec1ee8111078e09dc0a181d104e2359c0b787b3159e035c15e820b128600441ef93571256131400f88b504660394412401f84ee20dc3d48237023e0c6c4014011a4960124008811900b2007c94f92df0969050e09d811107ba017c15e84a2822318bc856813b02864c841ee827101ae0af4105924b14520e5c472819d092609dc228844f167a0f7413b88bf02ce0fdc8cd8afd0c3e1b142c78373097e044441241438276301c161413b87ba38ec09d8713041d04ee46b813b08a2113c1da413b87ba38ec4e080c303a2036c09d86bb0d8618e41bc81a302e2007a09dc3dd1c76149424081ea822b09dc2da92be82234bb446940ff80be09dc0d8801481e3090c0c540ed87fe056a072c05f04721f2200ac01511b9032e65190931fda03dc35390a4818b041c1b68230817b3f5478c824320d5021602788a28103013c16d4071815a0f0a012c04f0b69004e00980ca802b004c0228413002602cc1838603162a03a42e080ed004a0c342658081010a01c416b8aab163206cc61782130276005413d89890efa1dfc3dd876504b237440f88291259248cc62940158426442c08c8c53020e02f462880c5016228c400a81ef1a9a0f642a382fe818b0e6c0fc40bd873602f45a08765042d02060598307050e0b42012c0e900262c5407686df0c0617041cd808101660c1c34083a70b4201c461792e5050e4c8c62986750c46009462a8663222206b2040c01301660c1c361865d0d8a020430180c525ca0a1c339838306020bfc18681a503e20394076c07118b503a6022936081cb1b5c0388c530c461da421b8c50818b180c1cd8b150cba01140598307018a021407282a50636170436f8c2f04260e9c186867118aa46743bf877b0eca06b426d862303e24b2462940e598b6325c5df817f187d03165558ac102fe2a9a042c6cf0996225a040c013008a104a009c24f018e0c1c0598085078e004c062892501022c22062c1ff0222351c42582fd0d9208bc6264013816607fc12780c7008a0894009892501ca315a040c24f0026060c0408085860e02cc0ff820e81030c1c05983c705a20a1c11782d109ce07fc08a8271010249fc36489110086029c0bd8042810306740d287170336010c36284c502f6234a009c3070166031c06580e9261628540ff801b00261b24362897305e649fc28a819d041e098c9948081098a131c4694081962a02cc16b8307096202dc205811b006e056445881f724d21d52009c0b303fe0c1c138801b0026045450a8045122203140ca927f0d761b0c0d1820f010a03b404040c5816607fc18382250026045448880c5261603fc07880b3060e03fc176845b098e21f2078c2f905a103a60ff81150222351c0e786c901d2004c07f891081d3351c36481ff02220bf40a180f08197237424a8308818f011407480c711ba017c03884e1028e28c2063c0b3060e07fc270804504e2031c06581631b7246fa0b1c38111b505661ab88db112d032e27080b304e2074c1838a1503fe056414388db04ce081417f84430d9201140658325085105662708045019636e421440c7816607fc18381111a8e0bf436480f1018e050e11783c7041d031e05981ff060e138408882fd008a09c450a801b018e270c8df40e980e22ed2022c143008a01c4074414384ee01c45184045892a0cd4022827700e2050c88183f8828701c413b8a3108ae249209fca3101d3115c62b40c79a9a0f642a3919880e3031c065807100be199a072c05f02b2324461d8a41237e050c9cd87850ec247b41978bbc80e3032c059811100be031c0ac8307008a0cd413988d92332467c0f8827b229e039459480e9148230ec5958b8b177a01c49ba40e9965228b43c2877901d228ac50889f50c9e2812074cb29008a112c07482df170e2dc40fa85cf071a2e42074ca2d0f0a1d843c687330f9a03a45778bb3084645ea074c045101a02c42dd8257071a084c62088f5161d01c6058807081cb)) (q (ReplayFast.packedGroup 6 0x9dc2069363257641d2040c0cf21163a947f291eb210d01e624980790102017c00884910029020602f82770a8a114424880b280f3083c054856b00f2124c2628081092219f40138085010f20848408fe5136e3122042c2770f060fb420640818152021426284910101021606788210149020613b802f08a2103203cc0db24be021a039c5a308a242047f286a7211901b6069806c807700ec020403d9cee00f44ed8eb2807b3aa401e804f081e448c756403d9d5200f420d8eb2807b003c74e80f7007a0aec06587cf0e921f9c28e8eb50c8a464475740458ec60c3c073403b84e601e401d8073008a048409f8143066a02140b381470dda0202042c121027e1774074816c808b02541ab8335009e09dc0229103092a2ae422089e0808b04fc371833504ee050c02280850f1a1c6c3c487ff0bba02043768159014607040568bbd17da2e2c0588613012e169c06a824d08ce079c0f286af06ce07a472040ad82b2115c051ca411432184c6cc822c812b09dc0a18a45012a2b0c24a8457192502560a18b8f1426326c09f85dd01d101ce01d8079066a0e4437684c5010100ee03c813f009e00ec9b1810d01be141c1b68364807701e40a18045066a013c2ee80cb00e600ec4558209023603dc2588033016e01c628e85171fdd00ee13b8143027e011404287870eba1e143b08073066a032c01d808f00f208442cb8d670afa028c12582470a2e02545088dd1147a01c409f8277009e0cd40a18045010a1e143b08a111ba228f48818a41038a1e1c3ae82471432291442781d70196092c28b85dd04ae096c29b86b30d621f743e9860f154902561088277028604fc02280850f0a1d843c6871b066a032c04785dd0382025405880d50206095a04ad31f011e02e405680e1012902e609f8143177e1b8c5d78335009e032c02285dd11d64adc1c682091782184c81440a380764c7c1088277028604fc02280850f0a1d8419a804f019601e42ee8fdb041e3a7428e803503e2028c5df8baf071a2de45e040a384ae096405880b90a624a32042c9150746070452240738076023c03c8143027e011413b8a05171e2d3c0e086e30ede02c43c288eb0ec201cc19a804f019617740428fef08363fa2042c51d244a0efc3a2825d21c214c42ab4073809e251201dc079028604fc0228335009e177404287b516ae2e3c05180df01963c747ed9075207600ec0ee80730b061d0c1c387590c2605ac11140df96ae013c9b181390219028e03c804f010a1ed45ab813f0146037c9b1813986b2141c5b840df827e09dc02780850f6a28140e08143008a2e3c3b787850ec22d3c0588079066a177406580df0a3a05340ab874521c2155c359853104b9037e0278fef1dda10847f440a380f209dc08680a30d523bb2051c10d0271021603c8597010a043405180df027304e40a6c335019614740a185dd0412395c77f8103806a02da051c079021a050c02282770d523c72042c085066a028a06fc04f197902de0f4874f02422262042c04f0a0e050c02280850f621fc40b68b90810b053419a804f0ad20d4446c80790286021437a84950396040c288832c810b165c1e0836b078501e619a804f04e605bc03c80b7010a1ed42cb80a323b2065c0e5852a810b0cd40428209009e09cc05b807902de0a7c0a180450bba0e0401c80a30b3a04941a782350d9a012c0ec898103d20cdc35986150e9e1d1c0dd8215042602c43ee8c3f12ae037a051c04f04ee165c051822b045229e42fc850100360f5c37a82b2810b02dc0b7804f04e6050c02280850b2e22ba05bc07902c604fc0b78375066a013c2b48273053e050c0228171019602dc1078e9d11563f6c98c859724b21d0c83993230df62eac3c540b782c604fc0b78375066a05c4065808f0286011436e83a50f0e1d7414f820901ee054c02785dd023612c401989811fde106c05b417182f601e60a1816f027e01140b186dd06ea0e9403c81390f0e1d740a9c2110b4e092a09cc2770d5101e619a81790412013c0b88277027e01e41d08143008a058c36e816f06ea0e943c687330f9a15a434085dd23aa1ed42ce8125069e04e43668039033104e645e887902a604e40b481b9165505e60a1804502de013c13b8179014e228a0bcc33502de083c0a1813f008a05c403c84a304ee074c0b186dd06ea0e943c48773009e09cc340859702f241cc208907482f307c41c78343067a4bbc1a28269056a02bc8ff8935034d01e60b88163027e05bc1ba804f066a23641398681053e050c022827702420c9c10781f102f247543d8866b115a23a46d282b503e601e40498eeb05b23c820bcc33502de0c9c10781f102e2050c09f804502c61b741ba83a50f121dcc02788d90ad209cc3408277114622ac6729151071e23a426e83551b4a4d1421b827b23fe0b940d34171866a013c881813f02c61a0413b84b906ed05be0b1816f02db04fc13b8a050dba050c0228335009e1a4c3c687cd02e2440c0b6417194fa2e3c0c28b8a82df0cd4139832702de12540e3818d09ba1e8c10785cf1b4a10da0b7c13f04ee28140b186dd02860114349878d0f9a0b7c24a88f5171505b62208b8682c7058c262816302ce013c13983352206050c09f8045072a09dc3698a471722326c5988bc1190624540e080950b8e1e243c687851c821dcc3b082dd03e207546208569041e) (ReplayFast.packedGroup 6 0x1b643bb823700d502ae37a80db097a033c234408d866a013c76685dd00760fb485d407b866a013c63e4047805e0c844a3402981563a940148024800b125c023800f160e001426280ba808f023401080c3093e01ea002c0050ae900fe01f804681cf19647f440918636105a03dc00f00f500fe01f809081c3013c2fc40db809e440a014c00f0051033e02788d88187127401040bf87d2150a056c51105d609ba03ec04f06d1005e05682f1002e0382021c45900f9010607480408043013c021802107e6039c05840218086125c021804f004a02fc01086c30d7609f4007820f018607fc21940c3809e028a010c04f001e008423080c2817f0a4c027800f01b6083a021c04f01750076253933e8003126419a801d009e440c1fe802d0086029c16a80008087029405384c105aa184443888ab1996253a00ec04f04e6440c2b488d90b9e0ff400e802d0a5a010c4e880cf017e4afa067c2a30e4e100c06740ed816a107c75f40eb8ee61c2c3948105037a1b8c4028625073204bc098862724f6192410c80e3009600cc29b85190c0201a4384876b0b7a1f4c142866903f9005e0e0801680e716c426c81008083010413f843f00e5015e229845100ad0006000828e81d300044d040e78002157a072c0010265038600082e2800b00140c040638002018a06fc0010625036e000826481b300040da40d78002217a06ac0011105028600080a0819f001410140c9800228ba061c00102a902fe0008a0c8177000433340b980020d0205bc0010a6501ae000806a8167000410d40b180021292056c001025902a60008db8814f000494440a58002029a051c00104f1027e00081d2813b00044f440958002213a042c0011431020e002851281030004503407f8002297a03ec001146101e600089e080ef0004511407580022812039c001147901be0008a4080cf000452a405f8002295a02ec00114b9016e0008a3680af000450e405380022912024c00113cd009e00089f2803f00044fd4017800227e2008c00114c500260008a34800b005c000c06f00be09dc0008009078203048cd898f018600140e49213013e0274138808f23be004422a84510b462ef470a875b187606a452d8717192a252403f4011800200241e080052426027404f8277131e017c00884a3022e007a008c009007600041e080052426027404f8277131e030402f8011004e35341cf846500a5009e004803b00020f040029213013a027c13b898f0182017c1fb861f0d7a1b140a7851b0e2e11940918077004d00460008009078200149098277131e017c170862d215a01741e884650416048a002c00500be00040af82770012466c060845508a2168c373818916560ea404d878d0f0a1ccc3b08271177a17048a6854f041e07c41ce818702d1001613b80010012030402f803b089e2cf404d80050092004400082770012263c06083c100a7235c0d780268093002401d8c07009239541f68f1e809309dc02f8001001200ec2278ad323360ed423283150d1202fa002c27700020024060803b089e2cf404d919b06e60f0402f8c470092301c1388bc314f2084c7838f09076a119400283888093002401d800104ee263c1e0805f009206bc46b801180221192024c27700020024060803b00be0044232802711ad002624b807900ea0424000805b00ae01241fa861f03de0ad42b8874d097e014c004811307222512029c2d5263a2162024c3f3041e09c46d280570186125c03a8109000209dc02980090106253c2ac80c90a5a01241ff84bf129901260008497001201e402d805f0666023c0248361056e03ca024c10900ae0f241de805b092e01e4047800104ee0124039810f0221014e03c80d900ae030c13880e100b6300c03a8109000214b403381090a5a015c03c820f00b60bd402982cc80cf10c403e93070ee226cc1ff815b0ba2133202bc05b092e000402f827718c202ec0e680670356245499b87890ffe02041f98057041d020613b8001092e019c99d81ab07ea153c9cb84830439016e02d808100f2130430f405b87e6016a040c271092e01e40848001069606ac4a7817b0b2e22aa02dc1c904e201e404e809f00ea083c06b854b00b605243954079892e01d40408c070212000403c8403257e0a6c0428203036e14b2042c00105364c1c004408180ea0424000849700f24afc02180090536153414482d080f309c400081ab05020d2a03ac1e3000209dc168800308fd0016344838f10b20012029cc03018609c407080d9041e2d0c168834d050e0a2c218807d0ee203b44d9402787ba01d41f68053004d01d61ee88b900a709c40f089b524b2165433e404981ae0364138800106ae22ac0709259078209c410789d108d619e200fc0c309da484a005c1451fcd002602f82770621001e7ee82c72105000600380790002016c24e848b03d5001e03c820b003e074413880e501ae00046d2805b03be017c24893a503d601d400a843505f6038408e80eb086202a402488ab0fd60cfc25d815a800309c403c820b0922039401d8491092601e4105827100a6039414f80a900be033c00a8081010a179400580070002002475183b12109021606780810bca0d4c6028ea280a701e41058493003e09c402f80a907ea039400a8084803f01e410580db00a609c400f86f30a81007e2628491003e03fc08a4085898a))) (q (q (ReplayFast.packedGroup 6 0x15e406f85670ae2023c0468319012609ac79b930b1869006e2f292b680270234012810a8017002c009801d041a0b52009c01b014a05ec00d400b8036002c053801c8017014c31e83c701e6083402b8013011a02ac03c92a9008216442fd84c50722072c2a9813700160ccc1638fde80370234027820d0036015c01188a3008a0afc11a40238036015c02780530c7a0f1c079820d0046000c020c263004a0cf409e822e8047184402b401b809e083416a801b013a004a00dc0530c7a013c1e3826304c203cc10680ab198234841178023053a006c21c8040809f013c00983f10026013c1f5808d01d9013e0468c7c808702347c08f4d04863b5a00ec013003a23da009c0130081005e1938056802700944de803b21d6483402180530c7a004c027854f041a08f400b835700f1005e029803b0dbe00941d280610f1203c43ff84c51bde193400b861d06060152027c04f09c202ea027c04f091d018636f83a50f121ffc256864c80ab00ec51382b8809f013c14f80530c7a004c01d86df003a0d5c1278211064e0c7402a8c5700de028455f8c17074a16145138275020a16fc3c487850a3209540308bcb0ee61de43aa87530e161c8c3f3876d01c641540a8814b01f9015600e831d064e014c31e80130422131402a84c7071d015626280f1053e0d5c1c080770902015203bc04300750156029803b0dbe18f41d287890f0e1e3c3ae813b00aa0254024807701d6035202ac05300761b7c26f844d14de045c593404f803a02dc02784c5098e0e42027c05700a6315c03781c1009e03c430580b8809f014c31e801300761b7c1ab8c57074a1e143bc8057009e0d5c02a8323070a130c60b8c3b23de322a027c26100a618f4012832d09461434265809e8027093c0638012803b02ec24a808d01060d8c11f80b70176093c00e829f009e0fc426284c70ce9013e0598bcb0e321d0c98c8fe9137e3bb200ec08d003a2a8c79b401d80a618f419682d7098a098c1308025044e013c00e80ad060a06740be81650115013e029863d065a0b5c26286c3009e022e059821f011502ce0468025082a3ed2041c0b701060c7402b80b305de0ab2059c261016e0334041831d0166015c13180530c7a007405682ac803b131418e819509d20dbc88b801c81670984029863d004a128c2868177013d020e0668227016e014c31e808d004a0cb405984a30a5a036c4688083079e0f0206dc34705a502ce029863d04c202dc19680cd04c60b4c052828d098a072c25e81a909ca02cc23d8504819b009405480408187023429d4053810a014a05bc025041d027604687fc80ab0c9c0518261105204d200dc025259201540f5801b1a220462045c08d1fd23cb4121909480a7014c04584530021022e22880538176124c02984590075021624980ba80b301644db40258186131401280b7019a0274105859d0412021405184750072157404540cd8922030e0428111016102de12f80a2813b082404e40ab85a2000c02b406b893201aa042c209010a02760538078810b082c0468471008a08d404e82bf0109027610488a2811b00842628024810b00e42388349008a178411083928103124c24b80ba80f7125405d40798c220b5402b406b809201e40358457018501ae0248079005e131403585a70926036c36b807b011a461c25c808080f7072c03c849301b600bc262806b0b4e012404b80a301f601ec3ea8375231a1e243c380810ee61d740a784410496037410885d9019a26f46268481015e07c407080e905d202aa03cc45900930274024809d08a2124403c404988aa012202bc0b7010a124402b803a822f07041d587890ffe1eec3948107232a4e5c0489223003201340308551078a1864883408588b202dc02b84910109045610f8fba822343ac051410f8076116403a410980aa028a081c4cf1ff103be0778f9e8203028c9068491016103fe12780a2808f39fc2f28e808003000402340578002015a017c001005d03ee000840481cb000407240f7800203ea060c00101810106000804081af000406b40f380022b3a064c001019102ee00080ba8173000405c40b7800202da058c001016103c600084088153000405440e9800230e2070c0011845028e00080a2813b000404e40dd80022b2206dc00115b1030e0008ad280bf000402f405d8002017202dc00100b502ae0008aa0811b0004539401180020042040c00115a101ee0008ab480d7000456d4059884a1234806402d86ae02aa00ec2ef0a09000619a801d07ea00b4000801c809f0d5c196811307720a5c25981cb06a245a4288402d805a0076027807b0bba00ec1f8811f003a0cd42ee803b01b601ec1f883eb009e01ac09480a71945007600e86f5078100762ee803b066a038404085cd00f6177401d83e507e20cd4027808d136a046c06183d72692016400e40c391660f82046c3350b9601ec2ee803b07ca0fc4027808d07c203c472d408d8b9a013c1eb858102490206229843b0101022e36688a3008a0494279864510390006000808a80f7023419a807b018602cc000804f069603741fa40c3866a01ec05380cb009e030c85d82411fed030e03d804f066a029c046830b019600041ee80c32012033e1608c488187032c02788c5048243bc25b408d866a013c04680a518f902ae0028112811b09cc04685dd00760cd463485970156) (ReplayFast.packedGroup 6 0x486a003c085002a006c07b820f078e002c00e847d03d60424003917c8027004c051400380060dfa00eca150145003614f89368017000c1ef4007850e015a002c0031fc5000600f80110182131c001800d0016000414f8005005a039a002c003001a002c002801f00020a7c003400b803e004400580030002007c00b800d053e082400e811301cd007614f832d05ae043400180cb007a3fa410f8fb4800f0df47f4803d195600dc0034017803e01ea003c209000d003600f801100020a7c01080c0800f000c0658fe9007a3ed40ba83ba8003000c003800100ae0ca40048307064e0c74011400780060f7400080570652005c0ae82090012148401890091d023d6c7fc800d024e12aa000c0570652005c10480090702001c0548000802f000c0048057060e005c18e80270046029c00e40238db2011200ec003004e082429086d9004600ec00e85e50049009e00b83dd000e000c06c8209001200ac01990091d0200360018fbb009600dc8068fef1956015c1698f5b04f610ac3cd802724e20034392871101a2058414c8e4880670024018c41b0057000c081802e804b000c77b8e7f088e3ee2011c0031df23a040128fba800f000c1ee800900ae0d5c015802f0046011c2f280068057000c93a4025888e3fe200ec0031cf23edc7fb84011ddd001e0019009007e3fda001c003000e02aa001c003001e00ac08f40038006083414f801d1892000c00382d3014e007400783ef18f9007600780251d7e00d4001829f041a082465590bb205a00740f6402b8006001c0154025800e0094001802b814e0b4a012c025041a003c63e4025801200ca00ec7430e3203fc5e54003803a015c0038002804313141c8401d803a015c00380a705510076106820900ae001c01c8d371cc201441588f5f0086269c1df401b804a006a005c4c50181001e003800b041a01e2004c0090145002e05180410412002c0048057000e00741ee8b4508da0b04018401d800e03042628021168a4d8c236400b81460074004c00900150076051800700820c1c193831d065200ac00e8045805e01d45b18b7b171e29f412884728057003c1ee800b01821314072802b0016030419582610326011423c8477015e13a40df404592b213940df4041800e01e2018cf631f3e0efc733402180ae05cc003c0a7000e0f740108030800f001c0088b450061001e0038031001e0122018c00700820f741648057006200241048045077e08340774041800e00441068040808b40bc1638f628083001c164805701de01cc0188209008a0b1c020902e808b0b2402b820901de00c407c8f628083012c07f83ae8063399c1638ec0804300245a24007803e0084212808d0666016416382cf000d00860208021008a312402080210062011408740318016014c018839280430084262807c808b0114024c3ed023d01160228edd083e3e82022c041023e15ac173845300c9010604680b70082241c05b8045008200ec2f290811f423cf40368ebe808301041f58c7c808302dc0208045a17a3af483f8f9f0256201c85b404187e2047a01cc2c70a7100ce2f2802e806318f41e392ec804f3fe408a9008803f002400ec4910191006e06b8098803300240644013a41a0d2a004c0130996029424c8013098a002426580a3049e023401283dd00320834655801d016a31f414a8459256d006600984c50146009410783f3241a02c2009c0190146093c046802507ba006c02080131df240247dd8e8100620122009c04100360234962801f0146093c1ee8cab0026009c01980391e8e011404b8c0a804f006c04683dd004e3afa01cc08d1956028c1278033179601343aa80391e7900ce0468025006640b2026c0a3049e012606990f680270234065803d00263cca020c01b004a007c051824f011a0f7465580a7019600f484a902700822f2a011c0a71fdd006e20d801b0092028c127808d004639e2024c0251f6d006e20d80250486012478080a30836090c2918049049e02341ee8e590036265a024c0a70836007c012901f003e00f404680cb00e2028c12783dd003500fe164900b1eb200fc7ea4045811a167414f8ddf017a0abc06140418eaa00e63cc82aa803f02341ee801f0252106c74080279cd61a9c768401f8032023465580a3049e009401380391ff240b485d80351796007c1624039804e00640468cab0146093c1ee80390082402419b845924d90106051824f07ba00640138039011202347d683dd019d00e604680251f7600ce7b286a72065009e0128241004e106c7db40278482006404680a3049e106c011ccab1fee040c19b401f85824b2a00cc3f30201002600480488023002c05140098146002c004805d00b61ba424b801109520c6c3c487bb0ffe120c008805f246648ac9cb40098146002c24b845500fe1154004831b02821e243ff87bb0dce028c005801909060db403382cb018a48cc9cb80f5087e02fa00cc12101420f7400486e7092e120c03f80670636041c48d80910662050400c804d0f1200cc03487bb0ffe1c243869223272e1ebc3f387210bfe146405f855b1d2a441c21383fa803b0074051806b0015007604b808f0146002c01c801d003e0f74127808d004a203c14a90f7023d007e047808d041a4afa00ec1210146002c0128307041e15e400e809b003e0c6c013401d8146002c1838025041e)) (q (ReplayFast.packedGroup 2 0xc0048079000a12440034005800a02ec26284c71395000e002800901020034017808d000500160028001801e08340004005800a124400c8004800f0fcc0094005817613140428011005e001c0148063000a0f1c314859f010d00160148011005e083c00281f101ae0fc45bd8a7d16c62e3c0de8c67247a) (ReplayFast.packedGroup 0 0x170002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27996 : (runProg 6 (evenMask 217) (s27996,get4 s27996 0) p27996).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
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
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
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
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  intro h38 h40 h68 h82 h84 h86 h88 h96 h102 h104 h106 h108 h110
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u110 (R u108 (R u106 Z2163 106) 108) 110)
  have u98 := (R u110 (R u108 (R u106 Z2173 106) 108) 110)
  have u122 := (R u110 (R u108 (R u106 Z2174 106) 108) 110)
  have u74 := (R u110 (R u108 (R u106 Z2175 106) 108) 110)
  have u44 := (R u108 Z2242 108)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27996 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3861,(R (R Z7264 u82 82) u122 122),(R u1 Z3 1)⟩,⟨(R u84 Z951 84),(R Z4786 u86 86),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1912,Z5584,Z1912,Z1912⟩,⟨(R u49 Z2921 49),(R Z6536 u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4080 u96 96),(R Z7650 u98 98),(R u65 Z226 65)⟩,⟨Z1248,(R Z4948 u86 86),Z1248,Z1248⟩,⟨(R u108 (R u106 Z2269 106) 108),Z5766,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3177,(R (R Z6762 u68 68) u82 82),Z3177,Z3177⟩⟩,⟨⟨Z512,Z4322,Z512,Z512⟩,⟨Z1390,(R Z5116 u96 96),Z1390,Z1390⟩,⟨(R u113 Z2530 113),(R Z6023 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3324,(R Z6922 u98 98),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z728 15),Z4560,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1532,(R (R Z5370 u86 86) u96 96),Z1532,Z1532⟩,⟨(R u49 Z2706 49),(R (R Z6194 u82 82) u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3595,(R Z7105 u74 74),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3902,Z7344,(R u65 Z27 65)⟩,⟨Z1046,(R Z4827 u96 96),Z1046,Z1046⟩,⟨(R u38 Z1943 38),Z5639,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u63 Z3023 63),(R (R Z6568 u98 98) u122 122),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z294 u86 86),Z4140,(R Z7711 u122 122),(R Z294 u86 86)⟩,⟨Z1289,Z4988,Z1289,Z1289⟩,⟨(R u108 Z2288 108),Z5828,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R u110 Z3223 110),(R Z6820 u68 68),(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨Z565,Z4366,Z565,Z565⟩,⟨Z1424,(R Z5146 u96 96),Z1424,Z1424⟩,⟨(R u49 Z2547 49),Z6058,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3417,Z6973,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z749 79),Z4634,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5413 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2768,(R (R Z6231 u82 82) u122 122),Z2768,Z2768⟩,⟨Z3647,(R (R Z7135 u74 74) u98 98),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3994,(R Z7433 u122 122),(R u1 Z45 1)⟩,⟨Z1094,Z4864,Z1094,Z1094⟩,⟨(R u40 (R u38 Z2034 38) 40),Z5671,(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨Z3080,(R (R Z6670 u105 105) u122 122),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z331 79),Z4186,Z7794,(R u79 Z331 79)⟩,⟨Z1305,Z5018,Z1305,Z1305⟩,⟨(R u110 (R u106 Z2381 106) 110),Z5872,(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,⟨(R u127 Z3252 127),(R (R (R Z6847 u68 68) u98 98) u122 122),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4440,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1480,Z5189,Z1480,Z1480⟩,⟨(R u113 Z2624 113),(R (R Z6104 u74 74) u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3467,Z7007,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z766 15),Z4708,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1786,Z5472,Z1786,Z1786⟩,⟨(R u63 Z2815 63),Z6286,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3733,(R (R Z7192 u82 82) u98 98),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z152,Z4038,(R Z7587 u122 122),Z152⟩,⟨(R u88 Z1158 88),Z4900,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u40 Z2050 40),(R Z5729 u96 96),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u63 Z3126 63),(R (R Z6735 u68 68) u74 74),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4282 u86 86),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1356,(R (R Z5077 u86 86) u96 96),Z1356,Z1356⟩,⟨Z2454,(R (R Z5963 u68 68) u82 82),Z2454,Z2454⟩,⟨(R u63 Z3270 63),(R Z6898 u74 74),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z677,Z4500,Z677,Z677⟩,⟨Z1505,(R (R Z5341 u86 86) u96 96),Z1505,Z1505⟩,⟨Z2679,(R Z6159 u74 74),Z2679,Z2679⟩,⟨Z3536,(R Z7057 u74 74),Z3536,Z3536⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4741,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1821,(R Z5538 u96 96),Z1821,Z1821⟩,⟨(R u40 Z2865 40),(R Z6454 u98 98),(R u40 Z2865 40),(R u40 Z2865 40)⟩,⟨Z3799,(R (R Z7232 u82 82) u105 105),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3868,(R Z7290 u82 82),(R u1 Z9 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4795 u86 86),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z1920 u102 102),(R Z5598 u96 96),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2956 113),(R Z6540 u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4100,Z7665,(R u65 Z237 65)⟩,⟨Z1264,(R Z4955 u96 96),Z1264,Z1264⟩,⟨(R u108 Z2273 108),Z5776,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R Z3198 u46 46),(R (R Z6773 u68 68) u105 105),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u15 Z529 15),Z4330,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1395,Z5124,Z1395,Z1395⟩,⟨(R u113 Z2534 113),(R (R Z6028 u68 68) u122 122),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3351,Z6935,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z733 15),Z4574,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z5377 u86 86),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 Z2731 113),(R Z6200 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3616,(R Z7110 u74 74),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3922,(R Z7352 u122 122),(R u65 Z31 65)⟩,⟨(R Z1070 u86 86),(R Z4838 u96 96),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1989,Z5648,Z1989,Z1989⟩,⟨(R u127 Z3045 127),Z6590,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4148 u96 96),(R Z7733 u98 98),(R (R Z298 u86 86) u102 102)⟩,⟨Z1293,Z4998,Z1293,Z1293⟩,⟨Z2314,Z5835,Z2314,Z2314⟩,⟨(R u63 Z3234 63),(R (R Z6829 u68 68) u98 98),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z577,Z4390,Z577,Z577⟩,⟨(R u84 Z1435 84),Z5152,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u49 Z2551 49),(R Z6064 u98 98),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3434,Z6980,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z753 79),Z4644,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1630 u24 24),(R Z5417 u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2775,Z6242,Z2775,Z2775⟩,⟨Z3690,(R Z7150 u74 74),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4004,(R Z7443 u122 122),(R u1 Z90 1)⟩,⟨(R Z1098 u24 24),Z4877,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u40 Z2038 40),Z5703,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R Z3094 u44 44),Z6704,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4258 u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1315,Z5033,Z1315,Z1315⟩,⟨(R u110 Z2390 110),(R Z5886 u82 82),(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R u127 Z3257 127),(R (R Z6855 u68 68) u122 122),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4456,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1491,(R Z5314 u86 86),Z1491,Z1491⟩,⟨(R u113 Z2635 113),(R Z6122 u74 74),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3493,(R Z7036 u122 122),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z786 79),Z4714,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1796,Z5509,Z1796,Z1796⟩,⟨Z2829,Z6298,Z2829,Z2829⟩,⟨Z3759,(R Z7200 u82 82),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4046,(R Z7611 u122 122),(R Z164 u20 20)⟩,⟨Z1167,Z4907,Z1167,Z1167⟩,⟨(R Z2107 u42 42),(R Z5743 u96 96),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3139 63),(R (R Z6745 u68 68) u74 74),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4298 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1366,(R Z5085 u86 86),Z1366,Z1366⟩,⟨(R u108 Z2499 108),(R Z5984 u68 68),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨(R u63 Z3274 63),(R Z6902 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z695 u46 46),(R Z4514 u96 96),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1509,(R Z5349 u86 86),Z1509,Z1509⟩,⟨Z2684,(R (R Z6166 u74 74) u122 122),Z2684,Z2684⟩,⟨Z3543,(R Z7070 u74 74),Z3543,Z3543⟩⟩,⟨⟨(R Z885 u20 20),Z4748,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1828,Z5543,Z1828,Z1828⟩,⟨(R Z2881 u24 24),(R Z6472 u105 105),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3826,(R (R Z7238 u82 82) u98 98),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3878,Z7295,(R u65 Z19 65)⟩,⟨Z1023,Z4803,Z1023,Z1023⟩,⟨(R u40 (R u38 Z1927 38) 40),(R Z5605 u96 96),(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨Z2976,(R Z6558 u98 98),Z2976,Z2976⟩⟩,⟨⟨Z250,Z4114,(R Z7689 u98 98),Z250⟩,⟨Z1273,Z4969,Z1273,Z1273⟩,⟨(R u108 (R u106 Z2279 106) 108),Z5783,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R Z3202 u46 46),(R (R Z6783 u68 68) u98 98),(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨(R u79 Z544 79),Z4346,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1401,Z5134,Z1401,Z1401⟩,⟨(R u113 Z2538 113),(R Z6034 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3359,Z6943,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z741 15),Z4579,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z5381 u86 86),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u113 Z2739 113),(R (R Z6210 u82 82) u105 105),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3620,(R Z7120 u74 74),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3974,(R Z7386 u105 105),(R u1 Z36 1)⟩,⟨Z1075,(R Z4849 u96 96),Z1075,Z1075⟩,⟨(R Z2024 u104 104),(R Z5659 u96 96),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3056 127),(R Z6600 u122 122),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4160,(R (R Z7740 u98 98) u122 122),(R u15 Z308 15)⟩,⟨Z1297,(R Z5007 u96 96),Z1297,Z1297⟩,⟨(R u110 Z2329 110),Z5858,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u63 Z3241 63),(R Z6836 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z590 u44 44),Z4408,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1452,Z5156,Z1452,Z1452⟩,⟨(R u49 Z2595 49),(R Z6079 u105 105),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3454,Z6989,Z3454,Z3454⟩⟩,⟨⟨Z758,Z4678,Z758,Z758⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5427,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2801 u86 86),Z6252,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3699,(R (R Z7172 u74 74) u122 122),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4012,Z7458,(R u1 Z104 1)⟩,⟨Z1141,Z4882,Z1141,Z1141⟩,⟨(R u40 (R u38 Z2042 38) 40),(R Z5709 u96 96),(R u40 (R u38 Z2042 38) 40),(R u40 (R u38 Z2042 38) 40)⟩,⟨(R u108 Z3105 108),(R (R Z6714 u68 68) u82 82),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u40 Z360 40),(R Z4263 u86 86),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R (R (R Z1338 u74 74) u82 82) u122 122),Z5048,(R (R (R Z1338 u74 74) u82 82) u122 122),(R (R (R Z1338 u74 74) u82 82) u122 122)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5915 u98 98),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3261 127),(R (R Z6883 u68 68) u122 122),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4466,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1496,(R Z5327 u86 86),Z1496,Z1496⟩,⟨Z2652,(R (R Z6130 u74 74) u98 98),Z2652,Z2652⟩,⟨Z3500,(R (R Z7042 u74 74) u82 82),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z793 79),Z4724,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1809,Z5519,Z1809,Z1809⟩,⟨(R u127 Z2846 127),(R Z6346 u122 122),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3764,(R (R Z7217 u82 82) u98 98),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z194,(R Z4059 u86 86),Z7634,Z194⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4917,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2204,(R Z5747 u96 96),Z2204,Z2204⟩,⟨(R u127 Z3153 127),(R (R Z6749 u68 68) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z462,(R Z4306 u86 86),Z462,Z462⟩,⟨Z1375,Z5098,Z1375,Z1375⟩,⟨(R u49 Z2516 49),(R Z5994 u68 68),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3295 127),(R Z6908 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u110 Z706 110),(R Z4534 u96 96),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1513,(R Z5353 u86 86),Z1513,Z1513⟩,⟨(R u84 Z2689 84),(R Z6172 u82 82),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3572,(R Z7080 u74 74),Z3572,Z3572⟩⟩,⟨⟨Z917,Z4756,Z917,Z917⟩,⟨(R u40 Z1837 40),Z5549,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2896,(R Z6495 u98 98),Z2896,Z2896⟩,⟨Z3842,(R (R Z7247 u82 82) u122 122),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R Z7331 u122 122),(R u65 Z23 65)⟩,⟨Z1031,Z4816,Z1031,Z1031⟩,⟨(R u38 Z1934 38),Z5614,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z2990 u42 42),(R Z6563 u98 98),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z264,(R Z4126 u86 86),Z7702,Z264⟩,⟨Z1285,(R Z4980 u96 96),Z1285,Z1285⟩,⟨(R u108 (R u106 Z2283 106) 108),Z5787,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u110 Z3213 110),(R Z6807 u68 68),(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R u79 Z555 79),Z4358,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1410,(R Z5138 u96 96),Z1410,Z1410⟩,⟨(R u49 Z2543 49),Z6042,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3395,Z6968,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z745 79),Z4588,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5405 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2750,(R Z6226 u82 82),Z2750,Z2750⟩,⟨Z3639,(R (R Z7127 u74 74) u122 122),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3986 u86 86),(R Z7422 u122 122),(R u1 Z40 1)⟩,⟨Z1084,(R Z4857 u96 96),Z1084,Z1084⟩,⟨Z2029,Z5667,Z2029,Z2029⟩,⟨(R u127 Z3063 127),(R Z6626 u122 122),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z317 15),Z4176,(R (R Z7757 u98 98) u105 105),(R u15 Z317 15)⟩,⟨Z1301,Z5013,Z1301,Z1301⟩,⟨(R u110 (R u106 Z2375 106) 110),Z5866,(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,⟨(R u127 Z3248 127),(R (R Z6840 u68 68) u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z618,Z4420,Z618,Z618⟩,⟨Z1470,Z5183,Z1470,Z1470⟩,⟨(R u49 Z2610 49),Z6095,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3462,(R (R Z6995 u98 98) u105 105),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z762 15),Z4694,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5462 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6270 u105 105),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3716,(R Z7185 u82 82),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4028,Z7567,(R u65 Z129 65)⟩,⟨(R Z1151 u24 24),Z4894,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u40 (R u38 Z2046 38) 40),(R Z5714 u96 96),(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨(R u108 Z3117 108),(R (R Z6721 u68 68) u98 98),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4270 u86 86) u96 96),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1343,Z5054,Z1343,Z1343⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5956 u68 68),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3266 63),(R Z6889 u74 74),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4476,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1501,(R Z5336 u86 86),Z1501,Z1501⟩,⟨(R Z2671 u20 20),(R Z6140 u74 74),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3517,(R (R Z7050 u74 74) u82 82),Z3517,Z3517⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4733,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1815,Z5529,Z1815,Z1815⟩,⟨(R u127 Z2852 127),(R Z6426 u105 105),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3773,(R (R Z7226 u82 82) u122 122),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4068,(R Z7643 u98 98),(R u1 Z207 1)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z4939 u86 86),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u108 Z2224 108),(R Z5751 u96 96),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3164 127),(R (R (R Z6754 u68 68) u82 82) u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4312 u86 86),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1383,Z5105,Z1383,Z1383⟩,⟨(R u113 Z2526 113),(R (R Z6006 u68 68) u105 105),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3317,(R Z6915 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u110 Z713 110),(R Z4546 u96 96),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨Z1517,(R Z5362 u86 86),Z1517,Z1517⟩,⟨(R u84 Z2693 84),(R Z6186 u82 82),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3589,(R (R Z7097 u74 74) u98 98),Z3589,Z3589⟩⟩,⟨⟨(R Z939 u20 20),Z4764,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u38 Z1873 38),Z5577,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2906 u104 104),(R Z6530 u122 122),(R Z2906 u104 104),(R Z2906 u104 104)⟩,⟨Z3854,(R (R Z7255 u82 82) u98 98),Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3863,(R Z7269 u82 82),(R u1 Z5 1)⟩,⟨(R u84 Z952 84),(R (R Z4788 u86 86) u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1913,(R Z5587 u96 96),Z1913,Z1913⟩,⟨(R u49 Z2926 49),(R Z6537 u98 98),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4084,(R (R Z7651 u98 98) u122 122),(R u65 Z227 65)⟩,⟨Z1259,(R Z4949 u86 86),Z1259,Z1259⟩,⟨(R u108 (R u106 Z2270 106) 108),Z5767,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3182,(R (R (R Z6763 u68 68) u82 82) u122 122),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z513 15),Z4324,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1392,Z5117,Z1392,Z1392⟩,⟨(R u113 Z2531 113),(R Z6024 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3325,Z6930,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z730 15),Z4568,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1533,(R (R Z5371 u86 86) u96 96),Z1533,Z1533⟩,⟨(R u49 Z2707 49),(R (R Z6195 u82 82) u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3613,(R (R Z7106 u74 74) u122 122),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3903,Z7345,(R u65 Z28 65)⟩,⟨Z1048,Z4828,Z1048,Z1048⟩,⟨Z1977,Z5640,Z1977,Z1977⟩,⟨(R u63 Z3024 63),Z6572,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z295 u102 102),Z4142,Z7730,(R Z295 u102 102)⟩,⟨Z1290,Z4989,Z1290,Z1290⟩,⟨(R u108 Z2293 108),Z5832,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R Z3225 u122 122),(R Z6826 u68 68),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨Z567,(R Z4378 u96 96),Z567,Z567⟩,⟨(R u84 Z1428 84),(R Z5147 u96 96),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u49 Z2548 49),Z6059,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3418,Z6974,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z750 79),Z4636,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1627 u24 24),(R Z5414 u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u38 Z2769 38),(R (R Z6232 u82 82) u122 122),(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3649,(R (R (R Z7136 u74 74) u98 98) u122 122),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R (R (R Z87 u68 68) u74 74) u82 82) u98 98),Z3996,(R Z7434 u98 98),(R (R (R (R Z87 u68 68) u74 74) u82 82) u98 98)⟩,⟨Z1095,Z4865,Z1095,Z1095⟩,⟨(R u40 Z2035 40),Z5698,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z3082,(R (R Z6671 u105 105) u122 122),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z335 79),Z4188,(R Z7795 u122 122),(R u79 Z335 79)⟩,⟨Z1306,Z5019,Z1306,Z1306⟩,⟨(R u110 Z2384 110),(R Z5875 u68 68),(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u127 Z3253 127),(R (R Z6850 u68 68) u105 105),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4448,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1481,Z5190,Z1481,Z1481⟩,⟨(R u113 Z2632 113),(R Z6106 u74 74),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3488,Z7013,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z767 15),Z4709,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1787,Z5503,Z1787,Z1787⟩,⟨(R u63 Z2820 63),Z6288,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3739,(R Z7193 u82 82),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z159,Z4040,(R Z7589 u98 98),Z159⟩,⟨(R u88 Z1159 88),Z4901,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u40 Z2055 40),(R Z5730 u96 96),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u63 Z3127 63),(R (R Z6736 u68 68) u74 74),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4290 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1361,(R Z5078 u86 86),Z1361,Z1361⟩,⟨(R (R Z2477 u44 44) u46 46),(R (R Z5964 u68 68) u82 82),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R u63 Z3271 63),(R Z6899 u74 74),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z688,Z4502,Z688,Z688⟩,⟨Z1506,(R Z5342 u86 86),Z1506,Z1506⟩,⟨(R u84 Z2680 84),(R Z6162 u74 74),(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3538,(R (R Z7058 u74 74) u98 98),Z3538,Z3538⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4743,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1822,(R Z5539 u96 96),Z1822,Z1822⟩,⟨Z2870,(R Z6456 u98 98),Z2870,Z2870⟩,⟨Z3813,(R Z7235 u82 82),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3873,(R (R Z7291 u82 82) u122 122),(R u1 Z10 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4796 u86 86),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z1922 u102 102),(R Z5600 u96 96),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2961 u105 105) u122 122),(R (R Z6546 u98 98) u105 105),(R (R Z2961 u105 105) u122 122),(R (R Z2961 u105 105) u122 122)⟩⟩,⟨⟨(R u65 Z238 65),Z4104,Z7685,(R u65 Z238 65)⟩,⟨Z1265,Z4956,Z1265,Z1265⟩,⟨(R u108 Z2274 108),Z5779,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3199,(R (R Z6778 u68 68) u122 122),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z531 15),Z4332,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1397,Z5125,Z1397,Z1397⟩,⟨(R u113 Z2535 113),(R Z6030 u74 74),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3352,(R Z6936 u98 98),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z736 15),Z4576,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5378 u86 86),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u113 Z2732 113),(R Z6202 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3617,(R Z7116 u74 74),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3950,(R Z7354 u98 98),(R u65 Z32 65)⟩,⟨(R Z1071 u86 86),Z4839,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1990,Z5649,Z1990,Z1990⟩,⟨(R u127 Z3049 127),Z6591,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4150,(R (R Z7735 u98 98) u105 105),(R (R Z299 u86 86) u102 102)⟩,⟨Z1294,(R Z5002 u96 96),Z1294,Z1294⟩,⟨(R Z2316 u46 46),Z5853,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u63 Z3235 63),(R Z6830 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z579,Z4392,Z579,Z579⟩,⟨(R u84 Z1440 84),Z5153,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2568 113),Z6067,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3437,(R Z6981 u122 122),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z754 79),Z4646,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1631 u24 24),Z5419,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2781,Z6246,Z2781,Z2781⟩,⟨Z3694,(R (R Z7151 u74 74) u122 122),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4006 u96 96),(R Z7444 u98 98),(R u1 Z91 1)⟩,⟨(R Z1100 u24 24),Z4879,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u40 Z2039 40),Z5704,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R Z3095 u44 44),(R Z6706 u122 122),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4259 u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1335 u74 74) u82 82),Z5034,(R (R Z1335 u74 74) u82 82),(R (R Z1335 u74 74) u82 82)⟩,⟨(R u110 (R u106 Z2393 106) 110),(R Z5887 u82 82),(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,⟨(R u127 Z3258 127),(R (R Z6872 u68 68) u105 105),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4460,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1492,(R Z5315 u86 86),Z1492,Z1492⟩,⟨(R u113 Z2636 113),(R Z6124 u74 74),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3495,(R (R Z7038 u74 74) u82 82),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z788 79),Z4716,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1797,(R Z5510 u96 96),Z1797,Z1797⟩,⟨(R u127 Z2834 127),Z6307,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3760,(R (R Z7201 u82 82) u122 122),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4048,Z7630,(R Z165 u20 20)⟩,⟨Z1168,Z4908,Z1168,Z1168⟩,⟨(R Z2108 u42 42),(R Z5744 u96 96),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3140 63),(R (R Z6746 u68 68) u74 74),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4300 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1369,(R Z5086 u86 86),Z1369,Z1369⟩,⟨(R u49 Z2509 49),(R (R Z5990 u68 68) u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3291 127),(R Z6905 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z696 u46 46),(R Z4516 u96 96),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1510,(R Z5350 u86 86),Z1510,Z1510⟩,⟨Z2685,(R (R Z6167 u74 74) u122 122),Z2685,Z2685⟩,⟨Z3553,(R Z7071 u74 74),Z3553,Z3553⟩⟩,⟨⟨(R Z887 u20 20),Z4749,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u40 Z1830 40),Z5546,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2886,(R Z6490 u122 122),Z2886,Z2886⟩,⟨Z3829,(R Z7240 u82 82),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,Z7296,(R u65 Z20 65)⟩,⟨Z1025,Z4811,Z1025,Z1025⟩,⟨(R u40 (R u38 Z1928 38) 40),(R Z5606 u96 96),(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨Z2978,(R Z6559 u98 98),Z2978,Z2978⟩⟩,⟨⟨Z261,Z4116,(R Z7694 u98 98),Z261⟩,⟨Z1274,Z4975,Z1274,Z1274⟩,⟨(R u108 (R u106 Z2280 106) 108),Z5784,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R Z3203 u46 46),(R Z6784 u68 68),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u79 Z545 79),Z4352,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1404,Z5135,Z1404,Z1404⟩,⟨(R u113 Z2540 113),(R Z6035 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3392,Z6944,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z742 79),Z4580,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1553,(R Z5393 u86 86),Z1553,Z1553⟩,⟨(R u113 Z2743 113),(R (R Z6211 u82 82) u105 105),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3632,(R (R Z7122 u74 74) u105 105),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3976,(R Z7397 u122 122),(R u1 Z37 1)⟩,⟨Z1081,(R Z4851 u96 96),Z1081,Z1081⟩,⟨(R Z2025 u104 104),(R Z5660 u96 96),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3057 127),(R Z6607 u105 105),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4168,(R Z7745 u98 98),(R u15 Z309 15)⟩,⟨Z1298,(R Z5008 u96 96),Z1298,Z1298⟩,⟨(R u110 Z2330 110),Z5859,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u63 Z3242 63),(R Z6837 u68 68),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u108 Z601 108),Z4410,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1464,Z5168,Z1464,Z1464⟩,⟨(R u49 Z2596 49),Z6091,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3456,Z6990,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z759 15),Z4680,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5444,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6254 u98 98),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3703,(R Z7173 u82 82),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4017,Z7459,(R u65 Z126 65)⟩,⟨Z1142,Z4889,Z1142,Z1142⟩,⟨(R u40 (R u38 Z2043 38) 40),(R Z5711 u96 96),(R u40 (R u38 Z2043 38) 40),(R u40 (R u38 Z2043 38) 40)⟩,⟨(R u108 Z3107 108),(R Z6716 u68 68),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4264 u86 86),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R (R (R Z1339 u74 74) u82 82) u122 122),Z5051,(R (R (R Z1339 u74 74) u82 82) u122 122),(R (R (R Z1339 u74 74) u82 82) u122 122)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5918,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3263 127),(R (R Z6884 u74 74) u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4470 u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1497,(R Z5328 u86 86),Z1497,Z1497⟩,⟨Z2664,(R (R Z6131 u74 74) u98 98),Z2664,Z2664⟩,⟨Z3503,(R (R (R Z7043 u74 74) u82 82) u98 98),Z3503,Z3503⟩⟩,⟨⟨(R Z810 u96 96),Z4726,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1812,(R Z5521 u96 96),Z1812,Z1812⟩,⟨(R u127 Z2847 127),Z6402,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3765,(R Z7218 u82 82),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4060 u86 86),Z7635,(R u1 Z200 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4918,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R Z2212 u44 44),(R Z5748 u96 96),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3154 127),(R (R Z6751 u68 68) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z471,(R Z4307 u86 86),Z471,Z471⟩,⟨Z1377,Z5102,Z1377,Z1377⟩,⟨(R u49 Z2517 49),(R Z5995 u68 68),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3296 127),(R Z6909 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u110 Z707 110),(R Z4538 u96 96),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1514,(R Z5359 u86 86),Z1514,Z1514⟩,⟨Z2690,(R Z6174 u82 82),Z2690,Z2690⟩,⟨Z3575,(R (R Z7081 u74 74) u122 122),Z3575,Z3575⟩⟩,⟨⟨Z934,(R Z4757 u96 96),Z934,Z934⟩,⟨(R u108 Z1852 108),Z5550,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u88 Z2898 88),(R Z6496 u98 98),(R u88 Z2898 88),(R u88 Z2898 88)⟩,⟨Z3847,(R (R Z7248 u82 82) u98 98),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3883,Z7332,(R u65 Z24 65)⟩,⟨Z1032,Z4822,Z1032,Z1032⟩,⟨(R u40 (R u38 Z1936 38) 40),Z5615,(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨(R Z2991 u42 42),(R Z6564 u98 98),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u38 Z267 38),Z4130,Z7703,(R u38 Z267 38)⟩,⟨Z1286,Z4981,Z1286,Z1286⟩,⟨(R u108 (R u106 Z2284 106) 108),Z5788,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u110 Z3217 110),(R (R Z6817 u68 68) u122 122),(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R u79 Z556 79),Z4360,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1413,(R Z5142 u96 96),Z1413,Z1413⟩,⟨(R u49 Z2544 49),Z6043,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3397,(R Z6970 u122 122),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z746 79),Z4628,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5407 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2753,(R Z6227 u82 82),Z2753,Z2753⟩,⟨Z3641,(R (R Z7129 u74 74) u98 98),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3988 u86 86),Z7423,(R u1 Z41 1)⟩,⟨Z1085,(R Z4858 u96 96),Z1085,Z1085⟩,⟨(R u40 (R u38 Z2031 38) 40),Z5668,(R u40 (R u38 Z2031 38) 40),(R u40 (R u38 Z2031 38) 40)⟩,⟨Z3068,(R Z6662 u105 105),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z318 15),Z4178,(R Z7766 u98 98),(R u15 Z318 15)⟩,⟨Z1302,Z5015,Z1302,Z1302⟩,⟨(R u110 Z2377 110),Z5869,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u127 Z3249 127),(R (R (R Z6842 u68 68) u98 98) u105 105),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4426 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1471,Z5185,Z1471,Z1471⟩,⟨(R u113 Z2621 113),(R Z6098 u122 122),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3463,(R Z6998 u98 98),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z763 15),Z4696,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1736 u42 42),Z5465,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2806,(R Z6272 u105 105),Z2806,Z2806⟩,⟨Z3719,(R Z7186 u82 82),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4030,(R Z7577 u122 122),(R u65 Z130 65)⟩,⟨(R Z1153 u24 24),Z4896,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u40 Z2047 40),(R Z5715 u96 96),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R Z3119 u122 122),(R Z6722 u68 68),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R (R Z4271 u86 86) u96 96),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1344,Z5055,Z1344,Z1344⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5958 u68 68) u74 74),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3267 63),(R Z6890 u74 74),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z669,Z4482,Z669,Z669⟩,⟨Z1502,(R Z5337 u86 86),Z1502,Z1502⟩,⟨(R Z2672 u20 20),(R (R Z6147 u74 74) u105 105),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3527,(R (R Z7051 u74 74) u82 82),Z3527,Z3527⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4737,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1817,Z5531,Z1817,Z1817⟩,⟨Z2855,Z6442,Z2855,Z2855⟩,⟨Z3774,(R Z7227 u82 82),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4070,(R Z7644 u98 98),(R u1 Z211 1)⟩,⟨Z1235,(R (R Z4941 u86 86) u96 96),Z1235,Z1235⟩,⟨(R u108 Z2225 108),Z5763,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3165 127),(R (R Z6755 u68 68) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z483 u42 42),Z4314,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1387,Z5111,Z1387,Z1387⟩,⟨(R u113 Z2527 113),(R (R Z6007 u68 68) u105 105),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3318,(R (R Z6916 u82 82) u122 122),Z3318,Z3318⟩⟩,⟨⟨(R u110 Z717 110),(R Z4548 u96 96),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1518,(R (R Z5363 u86 86) u96 96),Z1518,Z1518⟩,⟨Z2694,(R Z6188 u82 82),Z2694,Z2694⟩,⟨Z3591,(R Z7098 u74 74),Z3591,Z3591⟩⟩,⟨⟨(R Z940 u20 20),Z4766,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u38 Z1879 38),Z5581,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2912,(R Z6532 u122 122),Z2912,Z2912⟩,⟨Z3858,(R (R (R Z7256 u82 82) u98 98) u122 122),Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3864,(R Z7270 u82 82),(R u1 Z6 1)⟩,⟨Z961,(R Z4789 u86 86),Z961,Z961⟩,⟨(R Z1918 u102 102),Z5593,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2932 49),(R Z6538 u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4092,Z7657,(R u65 Z232 65)⟩,⟨Z1260,(R Z4950 u86 86),Z1260,Z1260⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5774,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3188,(R Z6768 u68 68),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z518 15),(R Z4326 u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1393,Z5121,Z1393,Z1393⟩,⟨(R u113 Z2532 113),(R (R Z6026 u68 68) u122 122),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3327,Z6933,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z731 15),Z4570,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1536,(R (R Z5372 u86 86) u96 96),Z1536,Z1536⟩,⟨(R u49 Z2719 49),(R (R Z6196 u82 82) u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3614,(R Z7107 u74 74),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3911 u86 86),Z7350,(R u65 Z29 65)⟩,⟨Z1063,Z4832,Z1063,Z1063⟩,⟨(R u40 Z1978 40),Z5643,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u63 Z3025 63),(R Z6579 u105 105),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4144,(R Z7731 u122 122),(R (R Z296 u86 86) u102 102)⟩,⟨Z1291,(R Z4991 u96 96),Z1291,Z1291⟩,⟨Z2295,Z5833,Z2295,Z2295⟩,⟨(R u63 Z3232 63),(R Z6827 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z573,(R Z4380 u96 96),Z573,Z573⟩,⟨(R u84 Z1429 84),Z5149,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2549 49),(R Z6062 u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3420,(R Z6976 u105 105),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z751 79),Z4638,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1628 u24 24),(R Z5415 u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u38 Z2770 38),Z6234,(R u38 Z2770 38),(R u38 Z2770 38)⟩,⟨Z3651,(R (R Z7139 u74 74) u105 105),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z88,Z4000,Z7441,Z88⟩,⟨Z1096,Z4866,Z1096,Z1096⟩,⟨(R u40 Z2036 40),Z5700,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z3086,(R (R Z6672 u105 105) u122 122),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z340 79),(R Z4254 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1307,Z5020,Z1307,Z1307⟩,⟨(R u110 (R u106 Z2386 106) 110),Z5879,(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨(R u127 Z3254 127),(R Z6853 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4452,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1483,Z5191,Z1483,Z1483⟩,⟨(R u113 Z2633 113),(R Z6110 u74 74),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3489,Z7014,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z768 15),Z4710,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1788,Z5504,Z1788,Z1788⟩,⟨(R u63 Z2821 63),(R Z6290 u122 122),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3756,(R (R Z7196 u82 82) u105 105),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4042,(R (R Z7596 u98 98) u122 122),(R Z162 u20 20)⟩,⟨(R u88 Z1162 88),Z4902,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2104 u42 42),(R Z5739 u96 96),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3128 63),(R (R Z6737 u68 68) u74 74),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4292 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1363,(R Z5082 u86 86),Z1363,Z1363⟩,⟨(R u110 (R u108 Z2492 108) 110),(R Z5966 u68 68),(R u110 (R u108 Z2492 108) 110),(R u110 (R u108 Z2492 108) 110)⟩,⟨(R u63 Z3272 63),(R (R Z6900 u74 74) u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z692,Z4508,Z692,Z692⟩,⟨Z1507,(R Z5346 u86 86),Z1507,Z1507⟩,⟨(R u84 Z2682 84),(R Z6163 u74 74),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3540,(R Z7066 u74 74),Z3540,Z3540⟩⟩,⟨⟨Z881,Z4745,Z881,Z881⟩,⟨(R u40 Z1824 40),(R Z5540 u96 96),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u40 Z2871 40),Z6460,(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3820,(R Z7236 u82 82),Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3874,(R (R Z7292 u82 82) u122 122),(R u1 Z15 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z4797 u86 86),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z1923,(R Z5603 u96 96),Z1923,Z1923⟩,⟨Z2966,(R (R Z6547 u98 98) u105 105),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z239 65),Z4108,(R Z7687 u122 122),(R u65 Z239 65)⟩,⟨Z1267,Z4966,Z1267,Z1267⟩,⟨(R u108 Z2275 108),Z5780,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R Z3200 u46 46),(R Z6781 u68 68),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u79 Z539 79),Z4338,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1398,(R Z5127 u96 96),Z1398,Z1398⟩,⟨(R u113 Z2536 113),(R Z6031 u74 74),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3355,Z6937,Z3355,Z3355⟩⟩,⟨⟨(R u15 Z737 15),Z4577,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1549 u96 96),(R Z5379 u86 86),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2733 113),(R Z6203 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3618,(R (R Z7117 u74 74) u122 122),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3954,(R Z7360 u98 98),(R u65 Z34 65)⟩,⟨(R Z1072 u86 86),Z4847,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2015,Z5650,Z2015,Z2015⟩,⟨(R u127 Z3050 127),Z6596,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z300,Z4152,(R Z7738 u98 98),Z300⟩,⟨Z1295,(R Z5004 u96 96),Z1295,Z1295⟩,⟨(R Z2318 u46 46),Z5854,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3237 63),(R Z6831 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z582,Z4400,Z582,Z582⟩,⟨(R Z1443 u96 96),Z5154,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R (R (R Z2593 u82 82) u98 98) u122 122),Z6071,(R (R (R Z2593 u82 82) u98 98) u122 122),(R (R (R Z2593 u82 82) u98 98) u122 122)⟩,⟨Z3451,(R Z6982 u98 98),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z755 79),Z4648,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1659,(R Z5420 u96 96),Z1659,Z1659⟩,⟨Z2790,Z6248,Z2790,Z2790⟩,⟨Z3696,(R Z7170 u74 74),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4008 u96 96),(R Z7450 u98 98),(R u1 Z92 1)⟩,⟨(R Z1102 u24 24),Z4880,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u40 Z2040 40),Z5705,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R Z3096 u44 44),(R Z6710 u122 122),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4260 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1336 u82 82) u122 122),Z5043,(R (R Z1336 u82 82) u122 122),(R (R Z1336 u82 82) u122 122)⟩,⟨(R u110 (R Z2398 u102 102) 110),Z5890,(R u110 (R Z2398 u102 102) 110),(R u110 (R Z2398 u102 102) 110)⟩,⟨(R u127 Z3259 127),(R Z6881 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4462,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1494,(R (R Z5316 u86 86) u96 96),Z1494,Z1494⟩,⟨Z2645,(R Z6126 u74 74),Z2645,Z2645⟩,⟨Z3496,(R (R Z7040 u74 74) u82 82),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z789 79),Z4718,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1798,Z5511,Z1798,Z1798⟩,⟨(R u127 Z2837 127),(R Z6310 u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3762,(R Z7215 u82 82),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4052,(R Z7631 u122 122),(R Z166 u20 20)⟩,⟨Z1171,(R Z4910 u96 96),Z1171,Z1171⟩,⟨Z2189,(R Z5745 u96 96),Z2189,Z2189⟩,⟨(R u127 Z3151 127),(R (R (R Z6747 u68 68) u74 74) u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4302 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1370,(R Z5087 u86 86),Z1370,Z1370⟩,⟨(R u49 Z2514 49),(R (R Z5991 u68 68) u98 98),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3292 127),(R Z6906 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z697 u46 46),(R Z4522 u96 96),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1511,(R Z5351 u86 86),Z1511,Z1511⟩,⟨(R u84 Z2686 84),(R (R Z6168 u74 74) u122 122),(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3559,(R (R Z7072 u74 74) u98 98),Z3559,Z3559⟩⟩,⟨⟨(R Z888 u20 20),(R Z4752 u86 86),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u40 Z1831 40),Z5547,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u88 Z2889 88),(R Z6492 u122 122),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3830,(R Z7245 u82 82),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,Z7305,(R u65 Z21 65)⟩,⟨Z1026,Z4813,Z1026,Z1026⟩,⟨(R u38 Z1930 38),Z5609,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R Z2986 u42 42),(R Z6560 u98 98),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u38 Z262 38),Z4118,(R Z7695 u98 98),(R u38 Z262 38)⟩,⟨Z1282,Z4976,Z1282,Z1282⟩,⟨(R u108 (R u106 Z2281 106) 108),Z5785,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u110 Z3211 110),(R Z6790 u68 68),(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R u79 Z550 79),Z4354,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1406,Z5136,Z1406,Z1406⟩,⟨Z2541,(R Z6036 u82 82),Z2541,Z2541⟩,⟨Z3393,(R Z6945 u122 122),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z743 79),Z4584,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5394 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2744 113),(R (R Z6212 u82 82) u105 105),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3633,(R Z7125 u74 74),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3978,Z7411,(R u1 Z38 1)⟩,⟨Z1082,(R Z4855 u96 96),Z1082,Z1082⟩,⟨(R Z2027 u104 104),(R Z5661 u96 96),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3061 127),Z6619,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z314 15),Z4172,(R Z7746 u98 98),(R u15 Z314 15)⟩,⟨Z1299,(R Z5009 u96 96),Z1299,Z1299⟩,⟨Z2341,Z5863,Z2341,Z2341⟩,⟨(R u63 Z3243 63),(R (R Z6838 u68 68) u122 122),(R u63 Z3243 63),(R u63 Z3243 63)⟩⟩,⟨⟨(R u108 Z610 108),Z4412,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1465,Z5169,Z1465,Z1465⟩,⟨(R u49 Z2597 49),Z6092,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3458,(R Z6991 u122 122),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z760 15),Z4684,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5454 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6256 u98 98),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3704,(R Z7177 u82 82),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4018,Z7486,(R u65 Z127 65)⟩,⟨Z1148,Z4890,Z1148,Z1148⟩,⟨(R u40 (R u38 Z2044 38) 40),(R Z5712 u96 96),(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨(R u108 Z3114 108),(R Z6719 u68 68),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4266 u86 86),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R (R (R Z1340 u74 74) u82 82) u122 122),Z5052,(R (R (R Z1340 u74 74) u82 82) u122 122),(R (R (R Z1340 u74 74) u82 82) u122 122)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5931 u105 105),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3264,(R Z6885 u74 74),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z658 79),Z4474,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1499,(R (R Z5329 u86 86) u96 96),Z1499,Z1499⟩,⟨Z2668,(R (R Z6132 u74 74) u98 98),Z2668,Z2668⟩,⟨Z3505,(R (R Z7044 u74 74) u82 82),Z3505,Z3505⟩⟩,⟨⟨Z811,Z4730,Z811,Z811⟩,⟨Z1813,Z5522,Z1813,Z1813⟩,⟨(R u127 Z2849 127),Z6406,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3767,(R Z7224 u82 82),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4062,Z7641,(R u1 Z201 1)⟩,⟨(R u88 Z1218 88),Z4919,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2214 u44 44),(R Z5749 u96 96),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3162 127),(R (R Z6752 u68 68) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z473,(R Z4308 u86 86),Z473,Z473⟩,⟨Z1381,Z5103,Z1381,Z1381⟩,⟨(R u49 Z2524 49),(R Z5996 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3298 127),(R (R Z6911 u82 82) u105 105),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z711,(R Z4540 u96 96),Z711,Z711⟩,⟨Z1515,(R Z5360 u86 86),Z1515,Z1515⟩,⟨(R u84 Z2691 84),(R Z6176 u82 82),(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3578,(R Z7095 u74 74),Z3578,Z3578⟩⟩,⟨⟨Z935,Z4758,Z935,Z935⟩,⟨(R (R (R Z1867 u68 68) u98 98) u104 104),Z5562,(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R (R Z1867 u68 68) u98 98) u104 104)⟩,⟨(R u88 Z2900 88),(R Z6511 u105 105),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3848,(R (R Z7249 u82 82) u98 98),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,Z7341,(R u65 Z25 65)⟩,⟨Z1038,Z4823,Z1038,Z1038⟩,⟨(R u40 (R u38 Z1937 38) 40),Z5616,(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨Z3018,(R (R Z6566 u98 98) u122 122),Z3018,Z3018⟩⟩,⟨⟨Z275,Z4134,Z7709,Z275⟩,⟨Z1287,Z4983,Z1287,Z1287⟩,⟨(R u108 Z2285 108),Z5823,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3218,(R Z6818 u68 68),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z557 79),Z4362,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u84 Z1422 84),(R Z5144 u96 96),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u49 Z2545 49),Z6050,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3412,Z6971,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z747 79),Z4630,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5408 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u38 Z2761 38),(R Z6228 u82 82),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3642,(R (R (R Z7131 u74 74) u98 98) u105 105),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3990,(R Z7424 u98 98),(R u1 Z43 1)⟩,⟨Z1086,Z4860,Z1086,Z1086⟩,⟨(R u40 (R u38 Z2032 38) 40),Z5669,(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨Z3071,(R Z6663 u105 105),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z320 15),Z4182,(R (R Z7767 u98 98) u122 122),(R u15 Z320 15)⟩,⟨Z1303,Z5016,Z1303,Z1303⟩,⟨(R u110 Z2378 110),Z5870,(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u127 Z3250 127),(R (R Z6845 u68 68) u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4428 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1478,Z5187,Z1478,Z1478⟩,⟨(R u113 Z2622 113),(R Z6100 u122 122),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3464,(R Z6999 u98 98),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z764 15),Z4704,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1765,Z5469,Z1765,Z1765⟩,⟨(R u63 Z2808 63),Z6282,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3722,(R Z7190 u82 82),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4034,Z7585,(R Z139 u68 68)⟩,⟨(R Z1154 u24 24),Z4898,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u40 Z2048 40),(R Z5716 u96 96),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z3124,(R Z6729 u68 68),Z3124,Z3124⟩⟩,⟨⟨Z406,(R Z4274 u86 86),Z406,Z406⟩,⟨Z1349,(R Z5074 u86 86),Z1349,Z1349⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5960 u68 68) u74 74),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3268 63),(R (R Z6891 u74 74) u98 98),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z671,Z4496,Z671,Z671⟩,⟨Z1503,(R Z5339 u86 86),Z1503,Z1503⟩,⟨(R Z2673 u20 20),(R (R Z6148 u74 74) u105 105),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3528,(R (R (R Z7052 u74 74) u82 82) u122 122),Z3528,Z3528⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4738,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1818,(R Z5532 u96 96),Z1818,Z1818⟩,⟨Z2859,(R Z6446 u122 122),Z2859,Z2859⟩,⟨Z3793,(R (R Z7228 u82 82) u98 98),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4072,(R (R Z7646 u98 98) u105 105),(R u65 Z221 65)⟩,⟨Z1236,(R Z4942 u86 86),Z1236,Z1236⟩,⟨Z2235,Z5764,Z2235,Z2235⟩,⟨(R u127 Z3166 127),(R (R (R Z6758 u68 68) u82 82) u105 105),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z484 u42 42),Z4316,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1388,Z5112,Z1388,Z1388⟩,⟨(R u113 Z2528 113),(R Z6018 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3319,Z6917,Z3319,Z3319⟩⟩,⟨⟨(R Z718 u74 74),(R Z4550 u96 96),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1519,(R (R Z5367 u86 86) u96 96),Z1519,Z1519⟩,⟨Z2700,(R Z6190 u82 82),Z2700,Z2700⟩,⟨Z3593,(R Z7099 u74 74),Z3593,Z3593⟩⟩,⟨⟨(R Z941 u20 20),Z4767,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1886,Z5582,Z1886,Z1886⟩,⟨(R u49 Z2917 49),(R Z6534 u98 98),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3859,(R Z7262 u82 82),Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3866,(R (R Z7281 u82 82) u105 105),(R u1 Z8 1)⟩,⟨Z969,(R Z4791 u86 86),Z969,Z969⟩,⟨(R Z1919 u102 102),Z5594,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2953 113),(R Z6539 u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4098,Z7658,(R u65 Z233 65)⟩,⟨Z1262,(R Z4951 u86 86),Z1262,Z1262⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5775,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3195,(R (R Z6769 u68 68) u98 98),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z519 15),(R Z4327 u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1394,Z5123,Z1394,Z1394⟩,⟨(R u113 Z2533 113),(R (R Z6027 u68 68) u122 122),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3328,Z6934,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z732 15),Z4572,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1545,(R Z5374 u86 86),Z1545,Z1545⟩,⟨(R u113 Z2727 113),(R Z6198 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3615,(R (R Z7108 u74 74) u98 98),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3915,Z7351,(R u65 Z30 65)⟩,⟨Z1064,Z4836,Z1064,Z1064⟩,⟨(R u40 Z1984 40),Z5647,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u63 Z3037 63),(R Z6580 u105 105),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4146 u96 96),(R Z7732 u122 122),(R (R Z297 u86 86) u102 102)⟩,⟨Z1292,Z4992,Z1292,Z1292⟩,⟨Z2313,Z5834,Z2313,Z2313⟩,⟨(R u63 Z3233 63),(R (R Z6828 u68 68) u122 122),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z576,Z4384,Z576,Z576⟩,⟨(R u84 Z1434 84),Z5151,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u49 Z2550 49),(R Z6063 u98 98),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3432,Z6979,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z752 79),Z4640,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1629,(R Z5416 u86 86),Z1629,Z1629⟩,⟨(R u38 Z2773 38),Z6236,(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3689,(R (R Z7144 u74 74) u122 122),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4002,Z7442,(R u1 Z89 1)⟩,⟨(R Z1097 u24 24),Z4867,(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨(R u40 Z2037 40),Z5702,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨Z3093,Z6703,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z341 79),(R Z4255 u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1308,Z5032,Z1308,Z1308⟩,⟨(R u110 (R u106 Z2387 106) 110),(R Z5883 u74 74),(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,⟨(R u127 Z3256 127),(R Z6854 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4454,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1490,(R Z5313 u86 86),Z1490,Z1490⟩,⟨(R u113 Z2634 113),(R Z6118 u74 74),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3491,Z7034,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z785 79),Z4712,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1789,Z5506,Z1789,Z1789⟩,⟨(R u63 Z2826 63),(R Z6292 u122 122),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3758,(R Z7199 u82 82),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z163,Z4044,(R Z7604 u122 122),Z163⟩,⟨(R u88 Z1165 88),(R Z4905 u86 86),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2105 u42 42),(R Z5741 u96 96),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3137 63),(R (R (R Z6738 u68 68) u74 74) u98 98),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4294 u86 86),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1364,(R Z5084 u86 86),Z1364,Z1364⟩,⟨(R u110 (R u108 Z2493 108) 110),(R Z5968 u68 68),(R u110 (R u108 Z2493 108) 110),(R u110 (R u108 Z2493 108) 110)⟩,⟨(R u63 Z3273 63),(R Z6901 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z694 u46 46),Z4510,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1508,(R Z5348 u86 86),Z1508,Z1508⟩,⟨(R u84 Z2683 84),(R Z6164 u74 74),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3542,(R (R Z7067 u74 74) u122 122),Z3542,Z3542⟩⟩,⟨⟨Z882,Z4747,Z882,Z882⟩,⟨(R u40 Z1825 40),(R Z5541 u96 96),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u40 Z2876 40),(R Z6470 u105 105),(R u40 Z2876 40),(R u40 Z2876 40)⟩,⟨Z3823,(R (R Z7237 u82 82) u122 122),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3875,Z7294,(R u1 Z18 1)⟩,⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),(R Z4798 u86 86),(R u84 (R (R Z1020 u68 68) u82 82) 84),(R u84 (R (R Z1020 u68 68) u82 82) 84)⟩,⟨(R u40 (R u38 Z1925 38) 40),(R Z5604 u96 96),(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨Z2969,(R (R Z6548 u98 98) u105 105),Z2969,Z2969⟩⟩,⟨⟨Z247,Z4112,(R Z7688 u98 98),Z247⟩,⟨Z1268,(R Z4968 u96 96),Z1268,Z1268⟩,⟨(R u108 Z2276 108),Z5781,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R Z3201 u46 46),(R Z6782 u68 68),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u79 Z543 79),Z4340,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1400,Z5128,Z1400,Z1400⟩,⟨(R u113 Z2537 113),(R Z6032 u74 74),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3357,Z6938,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z739 15),Z4578,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5380 u86 86),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2738 113),(R Z6204 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3619,(R (R Z7118 u74 74) u98 98),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z35,Z3971,(R (R Z7361 u98 98) u122 122),Z35⟩,⟨(R Z1074 u86 86),Z4848,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2016,(R Z5653 u96 96),Z2016,Z2016⟩,⟨(R u127 Z3051 127),(R Z6598 u122 122),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z302 15),Z4158,(R Z7739 u98 98),(R u15 Z302 15)⟩,⟨Z1296,(R Z5006 u96 96),Z1296,Z1296⟩,⟨(R Z2319 u46 46),Z5857,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3238 63),(R (R Z6833 u68 68) u105 105),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4406,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1447,Z5155,Z1447,Z1447⟩,⟨Z2594,(R Z6078 u105 105),Z2594,Z2594⟩,⟨Z3452,Z6984,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z757 79),Z4676,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5421,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2800 u102 102),Z6250,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3697,(R (R Z7171 u74 74) u122 122),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4011,(R Z7451 u98 98),(R u1 Z100 1)⟩,⟨Z1129,Z4881,Z1129,Z1129⟩,⟨(R u40 (R u38 Z2041 38) 40),Z5706,(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,⟨(R Z3097 u44 44),(R (R Z6713 u68 68) u74 74),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z353,(R Z4262 u86 86),Z353,Z353⟩,⟨(R (R Z1337 u74 74) u122 122),Z5047,(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨Z2401,Z5891,Z2401,Z2401⟩,⟨(R u127 Z3260 127),(R (R Z6882 u68 68) u122 122),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4464,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1495,(R Z5317 u86 86),Z1495,Z1495⟩,⟨Z2647,(R Z6128 u74 74),Z2647,Z2647⟩,⟨Z3498,(R (R Z7041 u74 74) u82 82),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z791 79),Z4720,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1808,Z5518,Z1808,Z1808⟩,⟨(R u127 Z2840 127),(R Z6312 u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3763,(R Z7216 u82 82),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),(R Z4058 u86 86),(R Z7633 u98 98),(R Z167 u20 20)⟩,⟨Z1181,Z4911,Z1181,Z1181⟩,⟨Z2203,(R Z5746 u96 96),Z2203,Z2203⟩,⟨(R u127 Z3152 127),(R (R Z6748 u68 68) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z455 u74 74) u105 105),(R Z4304 u86 86),(R (R Z455 u74 74) u105 105),(R (R Z455 u74 74) u105 105)⟩,⟨Z1371,Z5092,Z1371,Z1371⟩,⟨(R u49 Z2515 49),(R (R Z5992 u68 68) u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3293 127),(R (R Z6907 u82 82) u98 98),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z705,(R Z4524 u96 96),Z705,Z705⟩,⟨Z1512,(R (R Z5352 u86 86) u96 96),Z1512,Z1512⟩,⟨(R u84 Z2688 84),(R Z6170 u82 82),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3560,(R Z7073 u74 74),Z3560,Z3560⟩⟩,⟨⟨Z889,Z4754,Z889,Z889⟩,⟨Z1834,Z5548,Z1834,Z1834⟩,⟨(R u88 Z2892 88),(R Z6494 u98 98),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3832,(R Z7246 u82 82),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,Z7321,(R u65 Z22 65)⟩,⟨Z1027,(R Z4815 u96 96),Z1027,Z1027⟩,⟨(R u38 Z1931 38),Z5613,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2989 u42 42),(R Z6562 u98 98),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u38 Z263 38),Z4120,(R (R Z7696 u98 98) u122 122),(R u38 Z263 38)⟩,⟨Z1283,Z4977,Z1283,Z1283⟩,⟨(R u108 (R u106 Z2282 106) 108),Z5786,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3212,(R Z6791 u68 68),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z551 79),Z4356,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1407,Z5137,Z1407,Z1407⟩,⟨(R u49 Z2542 49),Z6038,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3394,Z6960,Z3394,Z3394⟩⟩,⟨⟨(R u79 Z744 79),Z4586,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5404 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2745 113),(R Z6222 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3637,(R Z7126 u74 74),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3980,Z7412,(R u1 Z39 1)⟩,⟨Z1083,(R Z4856 u96 96),Z1083,Z1083⟩,⟨(R Z2028 u104 104),(R Z5662 u96 96),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3062 127),Z6620,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4174,(R (R Z7756 u98 98) u105 105),(R u15 Z315 15)⟩,⟨Z1300,(R Z5010 u96 96),Z1300,Z1300⟩,⟨(R Z2347 u105 105),Z5864,(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨(R u63 Z3247 63),(R (R Z6839 u68 68) u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z4418,(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,⟨Z1468,Z5170,Z1468,Z1468⟩,⟨(R u49 Z2598 49),Z6094,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3460,(R Z6993 u98 98),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z761 15),Z4688,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5460 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6264,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3706,(R (R Z7178 u82 82) u98 98),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4020,(R Z7488 u122 122),(R u65 Z128 65)⟩,⟨(R Z1150 u24 24),Z4891,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u40 (R u38 Z2045 38) 40),(R Z5713 u96 96),(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨(R u108 Z3116 108),(R Z6720 u68 68),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4267 u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1341,Z5053,Z1341,Z1341⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5943,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3265 63),(R Z6888 u74 74),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4475,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1500,(R Z5330 u86 86),Z1500,Z1500⟩,⟨(R Z2670 u20 20),(R Z6136 u74 74),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3506,(R (R Z7045 u74 74) u82 82),Z3506,Z3506⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4732,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1814,Z5528,Z1814,Z1814⟩,⟨(R u127 Z2850 127),(R Z6410 u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3771,(R Z7225 u82 82),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4064,(R Z7642 u122 122),(R u1 Z206 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z4938 u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u108 Z2223 108),(R Z5750 u96 96),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3163 127),(R (R Z6753 u68 68) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4310 u86 86),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1382,(R Z5104 u96 96),Z1382,Z1382⟩,⟨(R u113 Z2525 113),(R Z6000 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R Z3316 u96 96),(R Z6914 u82 82),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u110 Z712 110),(R Z4544 u96 96),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1516,(R Z5361 u86 86),Z1516,Z1516⟩,⟨(R u84 Z2692 84),(R Z6182 u82 82),(R u84 Z2692 84),(R u84 Z2692 84)⟩,⟨Z3579,(R Z7096 u74 74),Z3579,Z3579⟩⟩,⟨⟨(R Z938 u20 20),Z4760,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1871,Z5563,Z1871,Z1871⟩,⟨(R u88 Z2903 88),Z6522,(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3849,(R (R Z7254 u82 82) u98 98),Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3886,(R Z7343 u98 98),(R u65 Z26 65)⟩,⟨Z1039,Z4824,Z1039,Z1039⟩,⟨(R u40 (R u38 Z1940 38) 40),Z5630,(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨(R u63 Z3019 63),(R (R Z6567 u98 98) u122 122),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z284,Z4136,Z7710,Z284⟩,⟨Z1288,Z4987,Z1288,Z1288⟩,⟨(R u108 Z2287 108),Z5824,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u110 Z3219 110),(R (R Z6819 u68 68) u98 98),(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨Z562,Z4364,Z562,Z562⟩,⟨Z1423,(R Z5145 u96 96),Z1423,Z1423⟩,⟨(R u49 Z2546 49),Z6051,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3413,(R Z6972 u98 98),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z748 79),Z4632,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5412 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u38 Z2767 38),(R (R Z6230 u82 82) u122 122),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3644,(R (R Z7134 u74 74) u98 98),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3992,Z7432,(R u1 Z44 1)⟩,⟨Z1093,Z4863,Z1093,Z1093⟩,⟨(R u40 (R u38 Z2033 38) 40),Z5670,(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨Z3073,(R Z6667 u105 105),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z328 79),Z4184,(R (R Z7768 u98 98) u122 122),(R u79 Z328 79)⟩,⟨Z1304,Z5017,Z1304,Z1304⟩,⟨(R u110 (R u106 Z2380 106) 110),Z5871,(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨(R u127 Z3251 127),(R (R Z6846 u68 68) u98 98),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4432,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1479,Z5188,Z1479,Z1479⟩,⟨(R u113 Z2623 113),(R (R Z6102 u74 74) u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3465,(R (R Z7000 u98 98) u122 122),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z765 15),Z4706,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1770,Z5471,Z1770,Z1770⟩,⟨(R u63 Z2811 63),Z6284,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3724,(R Z7191 u82 82),Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z150,Z4036,Z7586,Z150⟩,⟨(R u88 Z1156 88),Z4899,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u40 Z2049 40),(R Z5728 u96 96),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u63 Z3125 63),(R (R (R Z6731 u68 68) u74 74) u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4276 u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1355,(R Z5076 u86 86),Z1355,Z1355⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5962 u68 68) u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3269 63),(R Z6893 u74 74),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z676,Z4498,Z676,Z676⟩,⟨Z1504,(R Z5340 u86 86),Z1504,Z1504⟩,⟨Z2678,(R Z6158 u74 74),Z2678,Z2678⟩,⟨Z3531,(R Z7055 u74 74),Z3531,Z3531⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4740 u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 Z1819 40),(R Z5537 u96 96),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2860,Z6450,Z2860,Z2860⟩,⟨Z3794,(R Z7229 u82 82),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4078 u96 96),(R Z7649 u98 98),(R u65 Z225 65)⟩,⟨Z1247,(R Z4947 u86 86),Z1247,Z1247⟩,⟨(R Z2241 u105 105),Z5765,(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨Z3175,(R (R Z6761 u68 68) u82 82),Z3175,Z3175⟩⟩,⟨⟨(R Z485 u42 42),Z4320,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1389,Z5114,Z1389,Z1389⟩,⟨(R u113 Z2529 113),(R Z6019 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3320,Z6921,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z726 15),(R Z4552 u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1520,(R (R Z5369 u86 86) u96 96),Z1520,Z1520⟩,⟨(R u49 Z2701 49),(R Z6192 u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3594,(R Z7104 u74 74),Z3594,Z3594⟩⟩,⟨⟨(R u84 Z948 84),(R Z4785 u86 86),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1911,Z5583,Z1911,Z1911⟩,⟨(R u49 Z2920 49),(R Z6535 u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3860,(R Z7263 u82 82),Z3860,Z3860⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27996 ok27996)
