import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s35828 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 120959097700444) (lf 57349)) (node (lf 1400995) (lf 963880284506996808) (lf 1098976173398310950) (lf 1400995)) (node (lf 6241755205) (lf 7600896313666168111132) (lf 6241755205) (lf 6241755205)) (node (lf 110016824881924623630630956) (lf 981897974504865868) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11476770955) (lf 3309923) (lf 909804095509299212) (lf 11476770955)) (node (lf 131954281660560) (lf 783705503087034384) (lf 8117540267814424346674) (lf 131954281660560)) (node (lf 46734814781461) (lf 1116994970222805036) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104933028069) (lf 1062954524816015372) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12013723795) (lf 1080953530431176720) (lf 8117333085738890510356) (lf 12013723795)) (node (lf 1548349) (lf 981863889644453904) (lf 9003074060844199149628) (lf 1548349)) (node (lf 12765696388745191374922) (lf 864791196093382710) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 114852675792889672658419772) (lf 14965735462) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85837127663781805736230924) (lf 878301994572759086) (lf 891806189405683748) (lf 85837127663781805736230924)) (node (lf 97926681115941660810297348) (lf 963875879145439256) (lf 1098999263142936668) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 9298239977124063477814) (lf 1925351) (lf 1925351)) (node (lf 1157563659344281792) (lf 1004410481660166204) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 1204359) (lf 3473729) (lf 7231790286609372577804) (lf 1204359)) (node (lf 32438747504683) (lf 138549404860492) (lf 1098993765584617510) (lf 32438747504683)) (node (lf 1071978770998051014) (lf 9298059818845317169180) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7449731119) (lf 1135043453861691468) (lf 7449731119) (lf 7449731119))) (node (node (lf 80999653353768227677749252) (lf 3178869) (lf 7305793435686459179020) (lf 80999653353768227677749252)) (node (lf 8929043885775664726162) (lf 8855220860888101011472) (lf 972885277557686328) (lf 8929043885775664726162)) (node (lf 12618104419557713788950) (lf 1135017065582231596) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16712130775) (lf 891817739512496148) (lf 16712130775) (lf 16712130775))) (node (node (lf 98966046916740) (lf 117660831105048) (lf 7305757411287486660628) (lf 98966046916740)) (node (lf 106115557187741) (lf 85767544340504) (lf 8707809066472044118084) (lf 106115557187741)) (node (lf 6241869901) (lf 1116998272784728128) (lf 6241869901) (lf 6241869901)) (node (lf 139104664527069) (lf 129755190755366) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121508719730829) (lf 12080930892) (lf 1098976173398310948) (lf 121508719730829)) (node (lf 127008023109831) (lf 138546787221528) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315693637) (lf 8855364999165921312826) (lf 7315693637) (lf 7315693637)) (node (lf 3375377) (lf 1004413780731969604) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1155205) (lf 3195211) (lf 990868890009763852) (lf 1155205)) (node (lf 24741897609229) (lf 138551552344148) (lf 93465468141610) (lf 24741897609229)) (node (lf 7583932489) (lf 9298239962830412316700) (lf 7583932489) (lf 7583932489)) (node (lf 13577380161132323242088) (lf 9150666042126304673878) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5301739535) (lf 3539325) (lf 9002920912068589207564) (lf 5301739535)) (node (lf 65424633258023) (lf 9150404794865009737744) (lf 1062964968028782648) (lf 65424633258023)) (node (lf 1777753) (lf 138546787287084) (lf 1777753) (lf 1777753)) (node (lf 113643749955258445950812216) (lf 105014769303588) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 48932092846101) (lf 927848736091652124) (lf 7969885233938512265236) (lf 48932092846101)) (node (lf 516155) (lf 131948911886360) (lf 8707836089169320017990) (lf 516155)) (node (lf 51132995575837) (lf 1080977172347093070) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105595) (lf 1062972119015325738) (lf 2105595) (lf 2105595))) (node (node (lf 1319063) (lf 981891933365026870) (lf 1098981670956531748) (lf 1319063)) (node (lf 57730333745221) (lf 1117012562409111576) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781959) (lf 1116998268757835840) (lf 16577781959) (lf 16577781959)) (node (lf 3490077) (lf 972886383981690950) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355901063) (lf 3391835) (lf 7231889365801174908940) (lf 13355901063)) (node (lf 11142328850567594819598) (lf 927820693310210064) (lf 8117513241818613563434) (lf 11142328850567594819598)) (node (lf 102158438020455122562727954) (lf 119858847760428) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880275) (lf 860290892316508172) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731956877) (lf 107214464483344) (lf 846758097832935444) (lf 9731956877)) (node (lf 32439015923739) (lf 8043681215233716191248) (lf 9002893916859104002108) (lf 32439015923739)) (node (lf 8120901705) (lf 7379562416274619760686) (lf 8120901705) (lf 8120901705)) (node (lf 16980599027) (lf 118760074313764) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550627475) (lf 105564055535660) (lf 9002983966861419020308) (lf 12550627475)) (node (lf 1597507) (lf 136351522422808) (lf 1098989367538286666) (lf 1597507)) (node (lf 1585337443753328672) (lf 9150449851752004452406) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 8658067577) (lf 105015977410616) (lf 8658067577) (lf 8658067577))) (node (node (lf 4362346525) (lf 1135014320964337722) (lf 972892974139195428) (lf 4362346525)) (node (lf 129206509461643) (lf 9297942725255005323292) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846266603) (lf 927851480038883400) (lf 16846266603) (lf 16846266603)) (node (lf 3326247) (lf 972892981051457618) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548869) (lf 3277113) (lf 1098999268176199772) (lf 548869)) (node (lf 10773348923200854310916) (lf 113260637044812) (lf 118753161838630) (lf 10773348923200854310916)) (node (lf 6241755149) (lf 9297996768450533867548) (lf 6241755149) (lf 6241755149)) (node (lf 110016824881924623227781164) (lf 117653516222540) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 11476885643) (lf 3228009) (lf 76972793724940) (lf 11476885643)) (node (lf 11289668611578869858322) (lf 900799095143497744) (lf 9003074055346641010738) (lf 11289668611578869858322)) (node (lf 51133264076821) (lf 927847081589604396) (lf 51133264076821) (lf 51133264076821)) (node (lf 1135043461982863588) (lf 105013292859412) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161436819) (lf 1135014318145765392) (lf 9002812830075578630164) (lf 14161436819)) (node (lf 33539064438813) (lf 9150548910053085855760) (lf 891820485338775620) (lf 33539064438813)) (node (lf 138003542139091) (lf 1080963978207559734) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067245805) (lf 122608700391462) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 103914386186381) (lf 927848737299611694) (lf 93465468026916) (lf 103914386186381)) (node (lf 1026930679425286276) (lf 109956263641112) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990891) (lf 864793388674187322) (lf 1990891) (lf 1990891)) (node (lf 3252619) (lf 972882535489667132) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335435) (lf 3178821) (lf 8707529812508821061644) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 981897981551394894) (lf 134148204068902) (lf 90068884478223274941366282)) (node (lf 8781650092016033906830) (lf 981870486714155036) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194287) (lf 1117005965339295822) (lf 16175194287) (lf 16175194287))) (node (node (lf 81000834017453136196747268) (lf 3342709) (lf 8117450174931155845132) (lf 81000834017453136196747268)) (node (lf 134702859460787) (lf 864790094165835792) (lf 1098986069003108408) (lf 134702859460787)) (node (lf 135804250415315) (lf 119852807847980) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577781975) (lf 1004418175557320724) (lf 16577781975) (lf 16577781975))) (node (node (lf 3691192343) (lf 138551552344088) (lf 8117414150532183326740) (lf 3691192343)) (node (lf 139100906021021) (lf 1116978477548142616) (lf 8707836088069808390212) (lf 139100906021021)) (node (lf 68725718605909) (lf 109963243061320) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445872513900345131228) (lf 860285396771553322) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8117414157133615939724) (lf 119859855130714) (lf 111055640920100) (lf 8117414157133615939724)) (node (lf 8486430125394151096454) (lf 1080977167783411736) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6778560549) (lf 9298276008120105762874) (lf 6778560549) (lf 6778560549)) (node (lf 3490065) (lf 1004421477313478724) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221601413) (lf 3162451) (lf 765688905285812236) (lf 13221601413)) (node (lf 59926403964941) (lf 1135026963804553306) (lf 7969840210036866383914) (lf 59926403964941)) (node (lf 7583932433) (lf 864786790262095916) (lf 7583932433) (lf 7583932433)) (node (lf 1990771) (lf 122609640030271) (lf 1990771) (lf 1990771))) (node (node (lf 9731956875) (lf 3506559) (lf 8117540246923703418892) (lf 9731956875)) (node (lf 104465887019158) (lf 9150422809263519252496) (lf 1062968266563715128) (lf 104465887019158)) (node (lf 48934106603545) (lf 1117012562409111596) (lf 48934106603545) (lf 48934106603545)) (node (lf 1153058410315284696) (lf 12818251812) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10330573028832560988180) (lf 981891931620196380) (lf 7969903248337021779988) (lf 10330573028832560988180)) (node (lf 1564859) (lf 864786790262095896) (lf 9003074066341757288518) (lf 1564859)) (node (lf 16913244378) (lf 138550545711188) (lf 16913244378) (lf 16913244378)) (node (lf 2105535) (lf 882810542271004722) (lf 2105535) (lf 2105535))) (node (node (lf 1269911) (lf 1135014320695902262) (lf 972885277557686308) (lf 1269911)) (node (lf 14564270279) (lf 98966515843100) (lf 14564270279) (lf 14564270279)) (node (lf 13282160193960349040712) (lf 963875879145603136) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3490079) (lf 108864469794886) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1187973) (lf 3318163) (lf 7969759128750899150860) (lf 1187973)) (node (lf 131403384971407) (lf 1116971880478343184) (lf 8707854088174666743850) (lf 131403384971407)) (node (lf 981902380672499858) (lf 864791188308672556) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16309182643) (lf 891817738975625228) (lf 16309182643) (lf 16309182643))) (node (node (lf 1319057) (lf 878304191582781456) (lf 990873288056274964) (lf 1319057)) (node (lf 94905178124558541550600218) (lf 927820693310636048) (lf 909830485801779260) (lf 94905178124558541550600218)) (node (lf 103972048106303450790821912) (lf 9150485876150976970798) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16846315739) (lf 12818645028) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698373275) (lf 113262784528428) (lf 1098959680724336660) (lf 14698373275)) (node (lf 680003) (lf 927841584031383576) (lf 8707836095766389784658) (lf 680003)) (node (lf 876647) (lf 9150485880549023481910) (lf 876647) (lf 876647)) (node (lf 8658034801) (lf 111063492804664) (lf 8658034801) (lf 8658034801))) (node (node (lf 4362346513) (lf 927847087293972544) (lf 990910671452045348) (lf 4362346513)) (node (lf 1053962173196812426) (lf 900818891990171676) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943787) (lf 963880277192114248) (lf 16040943787) (lf 16040943787)) (node (lf 3375405) (lf 115461539561554) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 155659) (lf 3473723) (lf 134153237332072) (lf 155659)) (node (lf 56628540203047) (lf 13086916684) (lf 103361072824358) (lf 56628540203047)) (node (lf 59928551661581) (lf 864776895999770652) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135039063399416036) (lf 138546787287116) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1155085) (lf 3195245) (lf 7305757406889440149516) (lf 1155085)) (node (lf 102816619602099) (lf 1080943082922672144) (lf 972880879511109688) (lf 102816619602099)) (node (lf 64327672045637) (lf 1135012667535654956) (lf 64327672045637) (lf 64327672045637)) (node (lf 1135043461982748852) (lf 860280997248581652) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 10182728842672787832836) (lf 102265520603160) (lf 909808493555810324) (lf 10182728842672787832836)) (node (lf 68723839311917) (lf 9298239956233342550032) (lf 7969903274725300846660) (lf 68723839311917)) (node (lf 138003407855771) (lf 1135009372759359546) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105067180221) (lf 122609103093798) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 103914654638229) (lf 1080959575597105187) (lf 846774590507466788) (lf 103914654638229)) (node (lf 98531217821735768226848834) (lf 1117002666804314136) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990819) (lf 9298023806540972556346) (lf 1990819) (lf 1990819)) (node (lf 3326211) (lf 122608163815484) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7158066364012550996100) (lf 3293509) (lf 801717702841630732) (lf 7158066364012550996100)) (node (lf 129204361715851) (lf 1117005970372755534) (lf 9002812842170206535722) (lf 129204361715851)) (node (lf 5302231057) (lf 7896134290838605381660) (lf 5302231057) (lf 5302231057)) (node (lf 16040911023) (lf 981902372551442516) (lf 16040911023) (lf 16040911023))) (node (node (lf 702640716170477700) (lf 3449251) (lf 7969885229540465754124) (lf 702640716170477700)) (node (lf 134153036538034) (lf 98965710864400) (lf 1098987168514752568) (lf 134153036538034)) (node (lf 135804116164807) (lf 113255335444524) (lf 135804116164807) (lf 135804116164807)) (node (lf 2039929) (lf 1004423673115541524) (lf 2039929) (lf 2039929))) (node (node (lf 12282159251) (lf 107214464581660) (lf 7305793440084505690132) (lf 12282159251)) (node (lf 139100905971869) (lf 100059182366744) (lf 1062957271447568452) (lf 139100905971869)) (node (lf 68725718605853) (lf 113261777895500) (lf 68725718605853) (lf 68725718605853)) (node (lf 9335178535360133824700) (lf 1004410480452206634) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 270359) (lf 138551552802940) (lf 6979780644) (lf 270359)) (node (lf 4899528773) (lf 119852807913496) (lf 4899528773) (lf 4899528773)) (node (lf 134156258156740) (lf 7896107289032050409536) (lf 134156258156740) (lf 134156258156740)) (node (lf 3326229) (lf 122608700686404) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4764852231) (lf 3342675) (lf 891789696731234316) (lf 4764852231)) (node (lf 59927477723149) (lf 1135039060579942512) (lf 7305793452179133595690) (lf 59927477723149)) (node (lf 925713) (lf 100067638165548) (lf 925713) (lf 925713)) (node (lf 7852679219) (lf 105012755988492) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892706443) (lf 107212047581200) (lf 990868890815528972) (lf 13892706443)) (node (lf 35737953558553) (lf 7600923328666862616592) (lf 129749620686904) (lf 35737953558553)) (node (lf 66526426882121) (lf 98967724130350) (lf 66526426882121) (lf 66526426882121)) (node (lf 140754200477912) (lf 107764957872164) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 3959660571) (lf 1134996726765027356) (lf 7969939277134040809492) (lf 3959660571)) (node (lf 11806208975238779568160) (lf 105565196386328) (lf 8117540281008563880010) (lf 11806208975238779568160)) (node (lf 138553297944732) (lf 837769591886659638) (lf 138553297944732) (lf 138553297944732)) (node (lf 2056383) (lf 972882534818578482) (lf 2056383) (lf 2056383))) (node (node (lf 1237135) (lf 107214866579514) (lf 1098986069003108388) (lf 1237135)) (node (lf 50033081294923) (lf 927827290380140572) (lf 50033081294923) (lf 50033081294923)) (node (lf 1925227) (lf 9298239982621621616704) (lf 1925227) (lf 1925227)) (node (lf 3227941) (lf 972888583004946506) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1138699) (lf 3473761) (lf 9002776796880513089548) (lf 1138699)) (node (lf 1974447) (lf 810733704497561616) (lf 972875381952938034) (lf 1974447)) (node (lf 51133264076883) (lf 1080963973643681836) (lf 51133264076883) (lf 51133264076883)) (node (lf 112434676557187077582389332) (lf 945860934504169484) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5570207763) (lf 89619861962768) (lf 846758097832951828) (lf 5570207763)) (node (lf 103916399583387) (lf 1080943082922934288) (lf 972880880585080892) (lf 103916399583387)) (node (lf 16644776150) (lf 1116988373153185838) (lf 16644776150) (lf 16644776150)) (node (lf 16846119099) (lf 129757338239012) (lf 16846119099) (lf 16846119099))) (node (node (lf 33537050976269) (lf 119857706909740) (lf 103358119854116) (lf 33537050976269)) (node (lf 1728707) (lf 900822184887795736) (lf 1098993765584797778) (lf 1728707)) (node (lf 942147) (lf 963870381587398710) (lf 942147) (lf 942147)) (node (lf 8657969217) (lf 120959097602104) (lf 8657969217) (lf 8657969217))) (node (node (lf 12953329821) (lf 1080969474624847936) (lf 1062970465587003428) (lf 12953329821)) (node (lf 7315497035) (lf 6863008536317934354460) (lf 7315497035) (lf 7315497035)) (node (lf 9224444023324234301610) (lf 8855401035659521736776) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408175) (lf 1099000918718709842) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 666609713080860684) (lf 1204357)) (node (lf 10847144907794593103878) (lf 131952334995532) (lf 1098986069003108390) (lf 10847144907794593103878)) (node (lf 5302214671) (lf 900805692481929244) (lf 5302214671) (lf 5302214671)) (node (lf 138554573168868) (lf 1117012562409111628) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 42333143965709) (lf 3285391) (lf 8117414146134136815628) (lf 42333143965709)) (node (lf 102816619585683) (lf 6862972500923845558288) (lf 1098981670956531768) (lf 102816619585683)) (node (lf 1761367) (lf 963880277192015916) (lf 1761367) (lf 1761367)) (node (lf 7986798647) (lf 105013293023252) (lf 7986798647) (lf 7986798647))) (node (node (lf 99516339626117) (lf 13086851096) (lf 81370840236052) (lf 99516339626117)) (node (lf 11658900736126696767532) (lf 864776894657298456) (lf 9002920942854914785348) (lf 11658900736126696767532)) (node (lf 9224371956933029609626) (lf 105565196550208) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224719037) (lf 122610042732582) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 121508719763613) (lf 1135014320159031342) (lf 972875381952888868) (lf 121508719763613)) (node (lf 118211393167559) (lf 117653516156952) (lf 118211393167559) (lf 118211393167559)) (node (lf 7852597349) (lf 9298059835337991585850) (lf 7852597349) (lf 7852597349)) (node (lf 3244301) (lf 1099000917242314812) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630618117) (lf 3227975) (lf 891789696731217932) (lf 4630618117)) (node (lf 1053937981793255562) (lf 119859854393428) (lf 909820588183715882) (lf 1053937981793255562)) (node (lf 925775) (lf 1134992876326518812) (lf 925775) (lf 925775)) (node (lf 7584211049) (lf 1117012562409111636) (lf 7584211049) (lf 7584211049))) (node (node (lf 85771370446980) (lf 3219847) (lf 7969903243938975268876) (lf 85771370446980)) (node (lf 31339772796967) (lf 7084369458605781860368) (lf 1062960569982206008) (lf 31339772796967)) (node (lf 8191327264458147414166) (lf 117653516222508) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528306077785) (lf 1062972117538930708) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14429905047) (lf 864780749122306076) (lf 882786897804951572) (lf 14429905047)) (node (lf 1135012671898730652) (lf 5100634136) (lf 7969939304621831503942) (lf 1135012671898730652)) (node (lf 8389369933) (lf 136351522422860) (lf 8389369933) (lf 8389369933)) (node (lf 1007735) (lf 1004421475568648234) (lf 1007735) (lf 1007735))) (node (node (lf 188431) (lf 107214598144054) (lf 972880879511109668) (lf 188431)) (node (lf 7047028807) (lf 981902372551442456) (lf 7047028807) (lf 7047028807)) (node (lf 7449927719) (lf 9298059838636526469184) (lf 7449927719) (lf 7449927719)) (node (lf 3375389) (lf 1099000917779185732) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1171591) (lf 3490135) (lf 1062926485121449996) (lf 1171591)) (node (lf 25841409253391) (lf 819734300642705424) (lf 891806191687614506) (lf 25841409253391)) (node (lf 63228026216531) (lf 12080218156) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577896691) (lf 860280996711710732) (lf 16577896691) (lf 16577896691))) (node (node (lf 7600842263877932630150) (lf 107212047745040) (lf 9003074034455920082956) (lf 7600842263877932630150)) (node (lf 1405189058732695606) (lf 9298023783451228373008) (lf 7969876248729490063420) (lf 1405189058732695606)) (node (lf 8120901717) (lf 8043600166933097791534) (lf 8120901717) (lf 8120901717)) (node (lf 8389615675) (lf 111063492804644) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537361555) (lf 13087703084) (lf 9002956945263654748180) (lf 10537361555)) (node (lf 11806492703664705568800) (lf 12080283672) (lf 990902975675990090) (lf 11806492703664705568800)) (node (lf 1827023) (lf 864791189114060854) (lf 1827023) (lf 1827023)) (node (lf 1958111) (lf 122607492726834) (lf 1958111) (lf 1958111))) (node (node (lf 8191210140627507527822) (lf 1080966176089964602) (lf 972888576092618788) (lf 8191210140627507527822)) (node (lf 99740291233316286277107722) (lf 1134992876326191132) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7449960491) (lf 981894675969966152) (lf 7449960491) (lf 7449960491)) (node (lf 3162407) (lf 122609103339594) (lf 3162407) (lf 3162407)))) (node (node (node (lf 5033517067) (lf 3162467) (lf 9002812825677532119052) (lf 5033517067)) (node (lf 1581201) (lf 702640712344371216) (lf 9002902918560800620594) (lf 1581201)) (node (lf 51132995625029) (lf 900822184887795756) (lf 51132995625029) (lf 51132995625029)) (node (lf 13724936103172250566740) (lf 990896930777956364) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10134659219) (lf 107212048072720) (lf 1098959680723795988) (lf 10134659219)) (node (lf 9224227824150620029098) (lf 7896134284241535614992) (lf 8707854098070271393852) (lf 9224227824150620029098)) (node (lf 1794139) (lf 9298122879135705120814) (lf 1794139) (lf 1794139)) (node (lf 68727329366109) (lf 122606955348006) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85835946946058649289785356) (lf 136352529055788) (lf 129749620146212) (lf 85835946946058649289785356)) (node (lf 46734412128261) (lf 900825483422728216) (lf 9003002018643323879512) (lf 46734412128261)) (node (lf 1925349) (lf 9150512902146787754038) (lf 1925349) (lf 1925349)) (node (lf 17249050817) (lf 129755190755384) (lf 17249050817) (lf 17249050817))) (node (node (lf 303139) (lf 927851487487967304) (lf 801734195516096550) (lf 303139)) (node (lf 42336231399437) (lf 9150404801462079504412) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930637) (lf 9298239987019668127816) (lf 68727060930637) (lf 68727060930637)) (node (lf 3195187) (lf 1062968272133914712) (lf 3195187) (lf 3195187)))))) (node (node (node (node (node (lf 90117) (lf 3424567) (lf 122610311299164) (lf 90117)) (node (lf 1466531) (lf 1080973872671359048) (lf 103358120001574) (lf 1466531)) (node (lf 7315497029) (lf 837755298235498524) (lf 7315497029) (lf 7315497029)) (node (lf 110016382146554406048989228) (lf 1080977167783411788) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13624254603) (lf 3342691) (lf 945832893065134092) (lf 13624254603)) (node (lf 1466419) (lf 98965710536720) (lf 9002983983354093436978) (lf 1466419)) (node (lf 64327135158293) (lf 1135009369000722476) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028021) (lf 1062972117002059788) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14161207443) (lf 1080971122617221136) (lf 8707628896098669903892) (lf 14161207443)) (node (lf 35738222026797) (lf 1080943082922999824) (lf 7748524331441874059332) (lf 35738222026797)) (node (lf 12765696388745191374874) (lf 900819993112412214) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 114852675792889672658288700) (lf 105015977410598) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 86322065875085) (lf 900815593925050414) (lf 945849385739436068) (lf 86322065875085)) (node (lf 97926681115943859833552900) (lf 981890277923356696) (lf 9003074078436385194076) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 7379562422871689527354) (lf 1990887) (lf 1990887)) (node (lf 3162371) (lf 909832140706365500) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335431) (lf 3506497) (lf 7748299120674179547148) (lf 1335431)) (node (lf 32438747488267) (lf 138551552344140) (lf 118754235842598) (lf 32438747488267)) (node (lf 999912930287337614) (lf 927827290380402716) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194347) (lf 963883575726997582) (lf 16175194347) (lf 16175194347))) (node (node (lf 81000833945388945089052676) (lf 3228021) (lf 7453367388276404027404) (lf 81000833945388945089052676)) (node (lf 8929061900174174208146) (lf 9150368766067990708240) (lf 990899676335603768) (lf 8929061900174174208146)) (node (lf 12618104419557713690646) (lf 113254932774956) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16712130743) (lf 1004411578487455764) (lf 16712130743) (lf 16712130743))) (node (node (lf 810733704834072708) (lf 131954482479128) (lf 7453331363877431509012) (lf 810733704834072708)) (node (lf 139101174472891) (lf 963856087935844376) (lf 9002956971651933814852) (lf 139101174472891)) (node (lf 8389369947) (lf 1135012671294242880) (lf 8389369947) (lf 8389369947)) (node (lf 139104664527037) (lf 129757338239014) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 6936696433977169445004) (lf 113262785364046) (lf 103358120001572) (lf 6936696433977169445004)) (node (lf 127007486173319) (lf 113255335444504) (lf 127007486173319) (lf 127007486173319)) (node (lf 7315693605) (lf 981886979388637242) (lf 7315693605) (lf 7315693605)) (node (lf 3408145) (lf 945863686705791044) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1220741) (lf 3244363) (lf 76972793561100) (lf 1220741)) (node (lf 59926403964965) (lf 1080981571400237142) (lf 1062942977796014122) (lf 59926403964965)) (node (lf 5167980561) (lf 9298275991627431346204) (lf 5167980561) (lf 5167980561)) (node (lf 16175194349) (lf 9298239996915272777818) (lf 16175194349) (lf 16175194349))) (node (node (lf 3154239499) (lf 3359103) (lf 7969939272735994298380) (lf 3154239499)) (node (lf 93696104730989123407855638) (lf 7084387473004291375120) (lf 1098993765584617528) (lf 93696104730989123407855638)) (node (lf 5973401685) (lf 1080981565829988396) (lf 5973401685) (lf 5973401685)) (node (lf 113643749955258445145505848) (lf 122606955348004) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10330428900450345598996) (lf 89620667334684) (lf 8117459186528457113620) (lf 10330428900450345598996)) (node (lf 516151) (lf 136347495268376) (lf 9002983994349209714758) (lf 516151)) (node (lf 68725718556701) (lf 1135020367875637326) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105591) (lf 1098983323848310826) (lf 2105591) (lf 2105591))) (node (node (lf 1319055) (lf 1080963977066709046) (lf 891820483057057828) (lf 1319055)) (node (lf 7047159881) (lf 1135026961187029016) (lf 7047159881) (lf 7047159881)) (node (lf 135255904018630) (lf 1135012667535753280) (lf 135255904018630) (lf 135255904018630)) (node (lf 3522845) (lf 1004421477447696454) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1187975) (lf 3440987) (lf 7305676342096147333132) (lf 1187975)) (node (lf 11745452175) (lf 79170474541072) (lf 8117540263416377835562) (lf 11745452175)) (node (lf 120410953375891) (lf 131953475846188) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880243) (lf 1004406080392364044) (lf 16577880243) (lf 16577880243))) (node (node (lf 1187983) (lf 819744752043212816) (lf 882786895388770324) (lf 1187983)) (node (lf 67623924949035) (lf 8855337954478412857360) (lf 7969885255928744820796) (lf 67623924949035)) (node (lf 5973286937) (lf 9150449847353957941294) (lf 5973286937) (lf 5973286937)) (node (lf 16980599019) (lf 122610042732580) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698111123) (lf 109962102112300) (lf 990873288862040084) (lf 14698111123)) (node (lf 565315) (lf 837769590141796376) (lf 9003074068540780544074) (lf 565315)) (node (lf 843877) (lf 9298023804341949300790) (lf 843877) (lf 843877)) (node (lf 8658067569) (lf 122608163455032) (lf 8658067569) (lf 8658067569))) (node (node (lf 270365) (lf 900825489529700416) (lf 990907372917112868) (lf 270365)) (node (lf 1053962173398212802) (lf 819754098697355292) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15906726091) (lf 7896134315027861192776) (lf 15906726091) (lf 15906726091)) (node (lf 3162411) (lf 1004421478253002834) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 90119) (lf 3359035) (lf 1099000919389798492) (lf 90119)) (node (lf 1315106069256880132) (lf 113262784528460) (lf 6979780646) (lf 1315106069256880132)) (node (lf 7315496973) (lf 7379562406379015110684) (lf 7315496973) (lf 7315496973)) (node (lf 139104396091627) (lf 119852807913548) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13624369291) (lf 3309929) (lf 1062926485121597452) (lf 13624369291)) (node (lf 11289920815357227327522) (lf 79169937834000) (lf 882808885621522488) (lf 11289920815357227327522)) (node (lf 64327403610181) (lf 105558753935404) (lf 64327403610181) (lf 64327403610181)) (node (lf 1135043461982863540) (lf 122605478903828) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 7748434236364146507923) (lf 10939105304) (lf 846758097833099284) (lf 7748434236364146507923)) (node (lf 68723570860077) (lf 9150566924451595370512) (lf 8707755023276515573828) (lf 68723570860077)) (node (lf 138003542139083) (lf 1116992775226589238) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067245789) (lf 108864469516326) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 121506572230797) (lf 107214061338670) (lf 1062942977795899428) (lf 121506572230797)) (node (lf 125357547602052) (lf 109956800512024) (lf 125357547602052) (lf 125357547602052)) (node (lf 1925315) (lf 8043645209526441345082) (lf 1925315) (lf 1925315)) (node (lf 3285391) (lf 990896933999181884) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597579) (lf 3195205) (lf 9002677717688710758412) (lf 1597579)) (node (lf 90068884532266470469812234) (lf 1080977167783411747) (lf 1099008059235991590) (lf 90068884532266470469812234)) (node (lf 5302231113) (lf 1080949679992700956) (lf 5302231113) (lf 5302231113)) (node (lf 16040943823) (lf 1135020364117213262) (lf 16040943823) (lf 16040943823))) (node (node (lf 81000834017453136398098436) (lf 3252619) (lf 882782499758440460) (lf 81000834017453136398098436)) (node (lf 134702322573461) (lf 900818891184865296) (lf 972886377069330488) (lf 134702322573461)) (node (lf 119311441748119) (lf 131948912148524) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781943) (lf 972882532805312532) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838675991) (lf 89620667007004) (lf 846758100785922068) (lf 5838675991)) (node (lf 106115557138589) (lf 1134992876326060056) (lf 9002983993249698086980) (lf 106115557138589)) (node (lf 51133398294557) (lf 1080973873812209736) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445872513900345131196) (lf 105014769418282) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8117414155484147122316) (lf 131953476264048) (lf 115454224302116) (lf 8117414155484147122316)) (node (lf 8486466154191170060422) (lf 1117005965339246616) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443613413) (lf 900825483691229248) (lf 16443613413) (lf 16443613413)) (node (lf 3178773) (lf 990899682979577924) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221666949) (lf 3227987) (lf 76969572352012) (lf 13221666949)) (node (lf 33538124849165) (lf 1135026965952036954) (lf 8117414162626811232298) (lf 33538124849165)) (node (lf 925769) (lf 963865983540641836) (lf 925769) (lf 925769)) (node (lf 7986913395) (lf 14966128703) (lf 7986913395) (lf 7986913395))) (node (node (lf 9731956871) (lf 3539327) (lf 972854492306014220) (lf 9731956871)) (node (lf 135252682399922) (lf 9297996761853464100880) (lf 1098997064119550008) (lf 135252682399922)) (node (lf 5973401673) (lf 1117024657037197356) (lf 5973401673) (lf 5973401673)) (node (lf 140754200477940) (lf 14965735460) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10330573028833030774806) (lf 1080953531236483100) (lf 8117477200926966628372) (lf 10330573028833030774806)) (node (lf 1564855) (lf 900815587817930776) (lf 7969939306820854759498) (lf 1564855)) (node (lf 14832844956) (lf 1117024661063794800) (lf 14832844956) (lf 14832844956)) (node (lf 2056439) (lf 1004410480989077554) (lf 2056439) (lf 2056439))) (node (node (lf 1269903) (lf 864793393975787578) (lf 990899676335603748) (lf 1269903)) (node (lf 14564270277) (lf 819740897712635932) (lf 14564270277) (lf 14564270277)) (node (lf 13282196222757368004680) (lf 1116998268757901376) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3522847) (lf 122608834904134) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1646725) (lf 3375457) (lf 8117333081340843999244) (lf 1646725)) (node (lf 1071961176664260750) (lf 1134986279256260624) (lf 9003001993354556440618) (lf 1071961176664260750)) (node (lf 1089988771729391762) (lf 900819985864507436) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2007157) (lf 1004411577950584844) (lf 2007157) (lf 2007157))) (node (node (lf 1204243) (lf 864780748316999696) (lf 81370840072212) (lf 1204243)) (node (lf 103916399648939) (lf 79170474967056) (lf 945859282820808764) (lf 103916399648939)) (node (lf 136903762043081) (lf 927837185985052718) (lf 136903762043081) (lf 136903762043081)) (node (lf 16846315707) (lf 14966128676) (lf 16846315707) (lf 16846315707))) (node (node (lf 1286173) (lf 10939433004) (lf 93461307244580) (lf 1286173)) (node (lf 1614019) (lf 100061195714584) (lf 9002984000946279481426) (lf 1614019)) (node (lf 942183) (lf 9298059833138968330294) (lf 942183) (lf 942183)) (node (lf 1056889) (lf 122609103093816) (lf 1056889) (lf 1056889))) (node (node (lf 270353) (lf 927848738507571264) (lf 118754235842596) (lf 270353)) (node (lf 8634058124478159274122) (lf 98966516170780) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250187) (lf 981894675970031688) (lf 16846250187) (lf 16846250187)) (node (lf 3391789) (lf 122609640210514) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506491) (lf 134155384815720) (lf 77978150488493595035746308)) (node (lf 56628003266567) (lf 117660831105100) (lf 945863679390810150) (lf 56628003266567)) (node (lf 59929625468941) (lf 8855301932278463594524) (lf 59929625468941) (lf 59929625468941)) (node (lf 131957302051044) (lf 1080981565829988428) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 15944059559941) (lf 3244397) (lf 7453331359479384997900) (lf 15944059559941)) (node (lf 100617462112403) (lf 1116971880478507024) (lf 990895278289027128) (lf 100617462112403)) (node (lf 51132995510293) (lf 109956263641132) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023543) (lf 1004396185324437524) (lf 2023543) (lf 2023543))) (node (node (lf 10182981044251920580612) (lf 109962102112280) (lf 945837291111645204) (lf 10182981044251920580612)) (node (lf 68723839311901) (lf 9298275985030361579536) (lf 8117477227315245695044) (lf 68723839311901)) (node (lf 9224371956933029675210) (lf 900825490670551104) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067049149) (lf 115461539381286) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121506840682645) (lf 1080959579020197934) (lf 882803388063301668) (lf 121506840682645)) (node (lf 98531217785703672605851654) (lf 1135017065582231576) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8929278100447367282850) (lf 900822185156345914) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3350935) (lf 1062954528037240892) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3342661) (lf 76969572335628) (lf 1089541)) (node (lf 129205167022219) (lf 1135020368882270286) (lf 846770192461004842) (lf 129205167022219)) (node (lf 647241) (lf 981870486714220572) (lf 647241) (lf 647241)) (node (lf 16040714415) (lf 1080981565829988436) (lf 16040714415) (lf 16040714415))) (node (node (lf 702640716170477700) (lf 3506553) (lf 891789699013197836) (lf 702640716170477700)) (node (lf 134152566751380) (lf 1080962876280012816) (lf 972888576092618808) (lf 134152566751380)) (node (lf 118211661586583) (lf 1080977167783411756) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528440393833) (lf 105013293416468) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14429642899) (lf 878301993364799516) (lf 7748515297854340235284) (lf 14429642899)) (node (lf 864795044787683484) (lf 102258474057752) (lf 1098986069003403332) (lf 864795044787683484)) (node (lf 6241820749) (lf 12080283724) (lf 6241820749) (lf 6241820749)) (node (lf 9445872510601273245884) (lf 945860936517435434) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 270351) (lf 837769597188259894) (lf 129749620293668) (lf 270351)) (node (lf 48933166964805) (lf 131948912214040) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892455) (lf 8043681241621995257920) (lf 1892455) (lf 1892455)) (node (lf 3375385) (lf 1062957277017636932) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2617434119) (lf 3359063) (lf 909804095509151756) (lf 2617434119)) (node (lf 11068532865973856059404) (lf 1135043456478969976) (lf 8117450191423830261802) (lf 11068532865973856059404)) (node (lf 1728595) (lf 102266661453868) (lf 1728595) (lf 1728595)) (node (lf 7986896947) (lf 122604942032908) (lf 7986896947) (lf 7986896947))) (node (node (lf 11745222791) (lf 734172510832263184) (lf 8707854071681992327180) (lf 11745222791)) (node (lf 66524816023607) (lf 864770298930003984) (lf 1099008059235991608) (lf 66524816023607)) (node (lf 48934106505241) (lf 6863008546213539004462) (lf 48934106505241) (lf 48934106505241)) (node (lf 140754200461528) (lf 122608700391460) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 6107144219) (lf 1135014318951071772) (lf 8117513229723985657876) (lf 6107144219)) (node (lf 11806492703664705601592) (lf 109963242962968) (lf 972888577166475338) (lf 11806492703664705601592)) (node (lf 16913244316) (lf 9150422830154240180278) (lf 16913244316) (lf 16913244316)) (node (lf 2023663) (lf 990896933328093234) (lf 2023663) (lf 2023663))) (node (node (lf 1564823) (lf 927848738104918074) (lf 972886377069330468) (lf 1564823)) (node (lf 58829979639883) (lf 85767544471580) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742795) (lf 9298276011418640646208) (lf 7315742795) (lf 7315742795)) (node (lf 3260709) (lf 1004421477716131914) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2885787659) (lf 3490145) (lf 801717703244398604) (lf 2885787659)) (node (lf 12953444497) (lf 6862891436130552741904) (lf 1098976173398360114) (lf 12953444497)) (node (lf 48933972369477) (lf 1116992771199516716) (lf 48933972369477) (lf 48933972369477)) (node (lf 13724936103172250681444) (lf 1004418175020449804) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3422740499) (lf 107212048007184) (lf 882786895388786708) (lf 3422740499)) (node (lf 138001394393259) (lf 1116971880478769168) (lf 8707836083671761879100) (lf 138001394393259)) (node (lf 136354006221000) (lf 981880382318870574) (lf 136354006221000) (lf 136354006221000)) (node (lf 9298289549712696230074) (lf 134153237332004) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 51129237020685) (lf 131952334995500) (lf 107756703236132) (lf 51129237020685)) (node (lf 1613893) (lf 102259682131992) (lf 9003074072938827055186) (lf 1613893)) (node (lf 942115) (lf 1080963973643862070) (lf 942115) (lf 942115)) (node (lf 1056833) (lf 122610311200824) (lf 1056833) (lf 1056833))) (node (node (lf 12953329809) (lf 1080971125838446656) (lf 129749620686884) (lf 12953329809)) (node (lf 5167996941) (lf 7084369465202851627036) (lf 5167996941) (lf 5167996941)) (node (lf 1941613) (lf 9150548940839411433544) (lf 1941613) (lf 1941613)) (node (lf 3457327) (lf 990910678095855704) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335429) (lf 3375425) (lf 6272559594774731063308) (lf 1335429)) (node (lf 10847144912192639614982) (lf 131954482479180) (lf 972886377069330470) (lf 10847144912192639614982)) (node (lf 5302181903) (lf 8043681221830785957916) (lf 5302181903) (lf 5302181903)) (node (lf 1957999) (lf 1135026961187029068) (lf 1957999) (lf 1957999))) (node (node (lf 42334217707533) (lf 3375473) (lf 846753702739410956) (lf 42334217707533)) (node (lf 133603213598867) (lf 783705505100316688) (lf 891820483057057848) (lf 133603213598867)) (node (lf 48934106587207) (lf 981894675969933356) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986667575) (lf 860290892853379092) (lf 7986667575) (lf 7986667575))) (node (node (lf 810733704834072708) (lf 113262784528408) (lf 1062930883168108564) (lf 810733704834072708)) (node (lf 11658900734477227884572) (lf 900805692213133336) (lf 7969939303522319876164) (lf 11658900734477227884572)) (node (lf 9224371956382669815962) (lf 963875885453852736) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224653533) (lf 120959097602086) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 103914386137229) (lf 107214598996022) (lf 990889780730806308) (lf 103914386137229)) (node (lf 127007486189767) (lf 119852807847960) (lf 127007486189767) (lf 127007486189767)) (node (lf 7047258181) (lf 102260219150394) (lf 7047258181) (lf 7047258181)) (node (lf 3260685) (lf 891820491177246788) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2483200005) (lf 3293511) (lf 909804095509135372) (lf 2483200005)) (node (lf 1053944578863022218) (lf 131954482479188) (lf 945849385739550762) (lf 1053944578863022218)) (node (lf 647185) (lf 8855419025868775440412) (lf 647185) (lf 647185)) (node (lf 70926084186217) (lf 1135026961187029076) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 85771571798148) (lf 3375485) (lf 8117477196528920117260) (lf 85771571798148)) (node (lf 31339772796951) (lf 7379517363785671557136) (lf 1098989367538040888) (lf 31339772796951)) (node (lf 9076798002144061571222) (lf 119852807913516) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528306077753) (lf 1099000914557960212) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 963870385950048390) (lf 900827138327379996) (lf 8707745989688981749780) (lf 963870385950048390)) (node (lf 1135012671898681500) (lf 113254932512792) (lf 9002956972751445442630) (lf 1135012671898681500)) (node (lf 6241755165) (lf 138550545711180) (lf 6241755165) (lf 6241755165)) (node (lf 1007727) (lf 990896932791222314) (lf 1007727) (lf 1007727))) (node (node (lf 516111) (lf 927848737836482614) (lf 990895278289027108) (lf 516111)) (node (lf 57730333745223) (lf 1080981565829988376) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986798631) (lf 927847081589702720) (lf 7986798631) (lf 7986798631)) (node (lf 3391773) (lf 909835989198389318) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1237127) (lf 3211609) (lf 6567806579146423091212) (lf 1237127)) (node (lf 61026049810471) (lf 864770297587499024) (lf 8707755008982864412714) (lf 61026049810471)) (node (lf 50033618214931) (lf 113261777895468) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846332147) (lf 860285394758287372) (lf 16846332147) (lf 16846332147))) (node (node (lf 1187857) (lf 783715955024183312) (lf 765693303332306964) (lf 1187857)) (node (lf 1405189058262908952) (lf 900799095412162576) (lf 8117450201319434911804) (lf 1405189058262908952)) (node (lf 5973385241) (lf 8855256906177794457646) (lf 5973385241) (lf 5973385241)) (node (lf 8255332443) (lf 122609103093796) (lf 8255332443) (lf 8255332443))) (node (node (lf 10537361547) (lf 100066497314860) (lf 8117540251321749930004) (lf 10537361547)) (node (lf 12953559201) (lf 117659824472088) (lf 8707854105766852788298) (lf 12953559201)) (node (lf 761945) (lf 7600923349557583544374) (lf 761945) (lf 761945)) (node (lf 1958079) (lf 1062954527366152242) (lf 1958079) (lf 1958079))) (node (node (lf 1318945) (lf 1080971125435793466) (lf 990902974870536228) (lf 1318945)) (node (lf 99740291233317385788735498) (lf 6715398554930970476572) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8255266859) (lf 1080973869248512072) (lf 8255266859) (lf 8255266859)) (node (lf 3211559) (lf 1062960575552520266) (lf 3211559) (lf 3211559)))) (node (node (node (lf 80396297311661228071944203) (lf 3195235) (lf 846753699786588172) (lf 80396297311661228071944203)) (node (lf 1974465) (lf 8043483056850111528976) (lf 9002920932959310135346) (lf 1974465)) (node (lf 64327672045651) (lf 102259682132012) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104933028083) (lf 1004423672578670604) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10403094675) (lf 963877532305375248) (lf 765693304271880212) (lf 10403094675)) (node (lf 9224227824150620029082) (lf 8855364976076177129488) (lf 9003002003250161090620) (lf 9224227824150620029082)) (node (lf 51133398278219) (lf 9150666020136072118318) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329366077) (lf 105015306240038) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127663781805736280084) (lf 138549404860460) (lf 93462246801444) (lf 85837127663781805736280084)) (node (lf 97926681115943860034904130) (lf 105558217064472) (lf 1062968266563846232) (lf 97926681115943860034904130)) (node (lf 1990885) (lf 1116992771199762486) (lf 1990885) (lf 1990885)) (node (lf 17249018097) (lf 129757338239032) (lf 17249018097) (lf 17249018097))) (node (node (lf 319523) (lf 109962102210632) (lf 93462246801446) (lf 319523)) (node (lf 59929625469003) (lf 7084387479601361141788) (lf 59929625469003) (lf 59929625469003)) (node (lf 68727060930605) (lf 9298276015816687157320) (lf 68727060930605) (lf 68727060930605)) (node (lf 3227955) (lf 1062972122102333528) (lf 3227955) (lf 3227955)))))) (node (node (node (node (node (lf 155653) (lf 3506487) (lf 1062970471157170268) (lf 155653)) (node (lf 1315075282931302404) (lf 1080973874818842696) (lf 107756703383590) (lf 1315075282931302404)) (node (lf 5167947789) (lf 8855274910680699322396) (lf 5167947789) (lf 5167947789)) (node (lf 110016824881924623630434348) (lf 1117005965339246668) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 11476787339) (lf 3178857) (lf 972854491232010252) (lf 11476787339)) (node (lf 32439284424723) (lf 819734300642869264) (lf 9003001997752602951730) (lf 32439284424723)) (node (lf 51133264076869) (lf 900825483422728236) (lf 51133264076869) (lf 51133264076869)) (node (lf 136905641205941) (lf 1098983321835044876) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12013756563) (lf 1116999919636250640) (lf 7231925398996240449556) (lf 12013756563)) (node (lf 35738222026781) (lf 1116971880478834704) (lf 7969885260326791331908) (lf 35738222026781)) (node (lf 12765696388745191309338) (lf 100067638345782) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 114852675792889672121417788) (lf 122608163455014) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 103914386186389) (lf 95668450983982) (lf 972870983906312228) (lf 103914386186389)) (node (lf 125357748953282) (lf 1080969471201902616) (lf 1099008059235991656) (lf 125357748953282)) (node (lf 1892547) (lf 864793388137316410) (lf 1892547) (lf 1892547)) (node (lf 3187075) (lf 945860937725395004) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597575) (lf 3522881) (lf 7969660049559096819724) (lf 1597575)) (node (lf 58827831894059) (lf 113262784577614) (lf 1098997064119549990) (lf 58827831894059)) (node (lf 1071978770998050958) (lf 85767544733724) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175194343) (lf 981897974504915022) (lf 16175194343) (lf 16175194343))) (node (node (lf 81000834017446539126980612) (lf 3277173) (lf 7748515293456293724172) (lf 81000834017446539126980612)) (node (lf 8929061901273685835922) (lf 9297942718657935556624) (lf 107759119401016) (lf 8929061901273685835922)) (node (lf 12618104419007622332438) (lf 5637767212) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16577880279) (lf 909832138022010900) (lf 16577880279) (lf 16577880279))) (node (node (lf 98966516703364) (lf 136352529055768) (lf 7748479269057321205780) (lf 98966516703364)) (node (lf 103916399665309) (lf 981870486713761816) (lf 8117540277710028996676) (lf 103916399665309)) (node (lf 6241869853) (lf 109963242995784) (lf 6241869853) (lf 6241869853)) (node (lf 139104664395965) (lf 134153237332006) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8117288054694580748428) (lf 12080930900) (lf 107756703383588) (lf 8117288054694580748428)) (node (lf 8486466157489772093634) (lf 963883575726948376) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7852564549) (lf 1135009369000935482) (lf 7852564549) (lf 7852564549)) (node (lf 3440913) (lf 1004418178778546244) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1613957) (lf 3293515) (lf 1062926485121433612) (lf 1613957)) (node (lf 33538124898317) (lf 1135024766928781398) (lf 1098971775351849002) (lf 33538124898317)) (node (lf 925773) (lf 98967723819052) (lf 925773) (lf 925773)) (node (lf 17248952557) (lf 9298276037806919712880) (lf 17248952557) (lf 17248952557))) (node (node (lf 3154239495) (lf 3383707) (lf 945832894541742092) (lf 3154239495)) (node (lf 93696104730989123407757334) (lf 837748700628860944) (lf 990910671452045368) (lf 93696104730989123407757334)) (node (lf 48934106603593) (lf 1117010363385823276) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905775554777) (lf 105015306240036) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10330573015638421454868) (lf 107212853379100) (lf 9002902902068126203924) (lf 10330573015638421454868)) (node (lf 516143) (lf 138546786959384) (lf 9003002008747719229510) (lf 516143)) (node (lf 68725718491165) (lf 119858847760468) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105583) (lf 105015306289202) (lf 2105583) (lf 2105583))) (node (node (lf 1564833) (lf 1080971125167358006) (lf 909834881834975268) (lf 1564833)) (node (lf 119310502125765) (lf 1117024657037197336) (lf 119310502125765) (lf 119310502125765)) (node (lf 108807751488355205487820872) (lf 8855365002464456196160) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3359007) (lf 990900782491205702) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13490069639) (lf 3490139) (lf 7453250294686092181516) (lf 13490069639)) (node (lf 16040452267) (lf 963849490866044944) (lf 972870984980430890) (lf 16040452267)) (node (lf 133605361344659) (lf 138550545711148) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846315731) (lf 882810539720867852) (lf 16846315731) (lf 16846315731))) (node (node (lf 1187981) (lf 878301992559493136) (lf 945837291111481364) (lf 1187981)) (node (lf 94902964506261946789871642) (lf 9150485859658302554128) (lf 891816087292264508) (lf 94902964506261946789871642)) (node (lf 8120901657) (lf 900815588086579246) (lf 8120901657) (lf 8120901657)) (node (lf 16980599003) (lf 120959097602084) (lf 16980599003) (lf 16980599003))) (node (node (lf 12550627467) (lf 10939367468) (lf 8707854076080038838292) (lf 12550627467)) (node (lf 581699) (lf 900819985864507416) (lf 8117540285406610391122) (lf 581699)) (node (lf 876645) (lf 900819986133090358) (lf 876645) (lf 876645)) (node (lf 1056893) (lf 107764957872184) (lf 1056893) (lf 1056893))) (node (node (lf 4362346521) (lf 105564055633984) (lf 115455700910116) (lf 4362346521)) (node (lf 981897982089117834) (lf 837768497206870044) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15906726059) (lf 8043708267617806041160) (lf 15906726059) (lf 15906726059)) (node (lf 3244331) (lf 990907379560972370) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 155655) (lf 3391803) (lf 129755190755432) (lf 155655)) (node (lf 10773348923200854310916) (lf 5637767203) (lf 129749620293670) (lf 10773348923200854310916)) (node (lf 59929625468997) (lf 864776895462899740) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104396091621) (lf 131948912214092) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13624500363) (lf 3342697) (lf 1098955282677432332) (lf 13624500363)) (node (lf 11289920813158002606098) (lf 927820693310373904) (lf 909830483788398648) (lf 11289920813158002606098)) (node (lf 48933972254741) (lf 1080969471201902636) (lf 48933972254741) (lf 48933972254741)) (node (lf 1117027414004498612) (lf 105013292875796) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1220629) (lf 13086588952) (lf 882786895388934164) (lf 1220629)) (node (lf 68723570860061) (lf 9298140877041540218896) (lf 9002902928456405270596) (lf 68723570860061)) (node (lf 121510733373595) (lf 864793395116638266) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067245757) (lf 122608834625574) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 121508719730843) (lf 963877534318641198) (lf 1098971775351734308) (lf 121508719730843)) (node (lf 1630279) (lf 963880277192015896) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 8855301948771138011194) (lf 1925283) (lf 1925283)) (node (lf 3293443) (lf 1004423675799896124) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335443) (lf 3227973) (lf 76968364376076) (lf 1335443)) (node (lf 102816082649227) (lf 1080977171206242382) (lf 801734195918815274) (lf 102816082649227)) (node (lf 647245) (lf 1116978477548535836) (lf 647245) (lf 647245)) (node (lf 16040943791) (lf 9150666037728258162766) (lf 16040943791) (lf 16040943791))) (node (node (lf 86321394720907) (lf 3375481) (lf 8707745985290935238668) (lf 86321394720907)) (node (lf 134702859460757) (lf 98965710798864) (lf 108858631045176) (lf 134702859460757)) (node (lf 135804250415303) (lf 136347495530540) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577650871) (lf 1004421474092253204) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838659603) (lf 878297595318222876) (lf 8707709960891962720276) (lf 5838659603)) (node (lf 139101174472885) (lf 95660598984728) (lf 8707854102468317904964) (lf 139101174472885)) (node (lf 68725718605901) (lf 1117002670831239240) (lf 68725718605901) (lf 68725718605901)) (node (lf 9445872513900345000124) (lf 860290894329774122) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8117414157133615890572) (lf 131954483036272) (lf 118753161838628) (lf 8117414157133615890572)) (node (lf 8486466157489704943750) (lf 1135020364117164056) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906676933) (lf 7600959383852160712768) (lf 15906676933) (lf 15906676933)) (node (lf 3277077) (lf 1004423676336767044) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1105927) (lf 3277139) (lf 846753699786440716) (lf 1105927)) (node (lf 59927477723173) (lf 1117024662070427760) (lf 846770195413827626) (lf 59927477723173)) (node (lf 598033) (lf 981880382318559276) (lf 598033) (lf 598033)) (node (lf 8255348851) (lf 860268902083624972) (lf 8255348851) (lf 8255348851))) (node (node (lf 13892722831) (lf 89619861889040) (lf 8707836057283482812428) (lf 13892722831)) (node (lf 1107989974220161174) (lf 7379562399781945344016) (lf 1062970465587003448) (lf 1107989974220161174)) (node (lf 8120901719) (lf 1135039055815114796) (lf 8120901719) (lf 8120901719)) (node (lf 1153058410315284696) (lf 105015977410596) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10330573028833030774804) (lf 1080971123422527516) (lf 909808495569223700) (lf 10330573028833030774804)) (node (lf 1564847) (lf 1080959575597105176) (lf 8117513259410799607882) (lf 1564847)) (node (lf 138553297944732) (lf 7084387493895012302902) (lf 138553297944732) (lf 138553297944732)) (node (lf 2056431) (lf 909832140035276850) (lf 2056431) (lf 2056431))) (node (node (lf 1564827) (lf 900822190994817082) (lf 107759119400996) (lf 1564827)) (node (lf 118760746303684) (lf 900805692213264412) (lf 118760746303684) (lf 118760746303684)) (node (lf 13282196226605860044872) (lf 1135012667535818816) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3178789) (lf 1099000917913403462) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1646737) (lf 3408225) (lf 765688909446594572) (lf 1646737)) (node (lf 1581231) (lf 702640709660016656) (lf 1062942977796407338) (lf 1581231)) (node (lf 1089990970752647314) (lf 100060658843692) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 68727597867093) (lf 909832137485139980) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1543675923) (lf 878307490117713936) (lf 1062930883167944724) (lf 1543675923)) (node (lf 103916399648923) (lf 963849490866470928) (lf 9002956967253887303740) (lf 103916399648923)) (node (lf 136354006221000) (lf 95663149383726) (lf 136354006221000) (lf 136354006221000)) (node (lf 16846250203) (lf 129749620351012) (lf 16846250203) (lf 16846250203))) (node (node (lf 18143888187405) (lf 13086916652) (lf 97859890626596) (lf 18143888187405)) (node (lf 1630403) (lf 1080963973643681816) (lf 990907373722501202) (lf 1630403)) (node (lf 942187) (lf 927841584031563830) (lf 942187) (lf 942187)) (node (lf 8658034753) (lf 118760074313784) (lf 8658034753) (lf 8658034753))) (node (node (lf 532513) (lf 105564055699520) (lf 1062968266563715108) (lf 532513)) (node (lf 5167996997) (lf 1080962877085319196) (lf 5167996997) (lf 5167996997)) (node (lf 16846250155) (lf 1080973869248577608) (lf 16846250155) (lf 16846250155)) (node (lf 3457325) (lf 1062972121699680338) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1106053) (lf 3522875) (lf 1099008064269221996) (lf 1106053)) (node (lf 56628540137479) (lf 119857706909772) (lf 972885277557686310) (lf 56628540137479)) (node (lf 1695823) (lf 9150449837458353291292) (lf 1695823) (lf 1695823)) (node (lf 138554573168874) (lf 1117010363385823308) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 24740152582149) (lf 3309933) (lf 7748479264659274694668) (lf 24740152582149)) (node (lf 102816485367955) (lf 1134986279256424464) (lf 103361072824376) (lf 102816485367955)) (node (lf 64327672045589) (lf 927851479636181036) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147479) (lf 860285395295158292) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182981046450943836164) (lf 109964249595928) (lf 972858889278521364) (lf 10182981046450943836164)) (node (lf 68723570745373) (lf 85764859985944) (lf 909834883848290372) (lf 68723570745373)) (node (lf 8191345281055680184474) (lf 105565196484672) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224719085) (lf 122609640030246) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 103914654638221) (lf 1080959575597277230) (lf 909824986230177828) (lf 103914654638221)) (node (lf 98531217821732469624815622) (lf 113254932774936) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876069) (lf 8855337977568157040698) (lf 1876069) (lf 1876069)) (node (lf 3457291) (lf 1062972120223285308) (lf 3457291) (lf 3457291)))) (node (node (node (lf 1409392645) (lf 3162439) (lf 846753699786424332) (lf 1409392645)) (node (lf 837765199679471754) (lf 117660831105108) (lf 882798990016839722) (lf 837765199679471754)) (node (lf 7583948873) (lf 1080949679992766492) (lf 7583948873) (lf 7583948873)) (node (lf 8855513644349823500462) (lf 1117010363385823316) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 79174300680324) (lf 3539321) (lf 8707754992490189996044) (lf 79174300680324)) (node (lf 134153036538004) (lf 1116991673299042320) (lf 990902974870536248) (lf 134153036538004)) (node (lf 135804116066455) (lf 1117005965339246636) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528440295481) (lf 122605479460884) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12282159239) (lf 837759151358033948) (lf 7969876226739257507860) (lf 12282159239)) (node (lf 1135012671898730676) (lf 105557411594264) (lf 9003074065242245660740) (lf 1135012671898730676)) (node (lf 8389369941) (lf 119858847760460) (lf 8389369941) (lf 8389369941)) (node (lf 1056891) (lf 1004418177033715754) (lf 1056891) (lf 1056891))) (node (node (lf 221207) (lf 864791194952532022) (lf 134148203675684) (lf 221207)) (node (lf 57729259987013) (lf 136347495596056) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274567) (lf 8855337980866691924032) (lf 7047274567) (lf 7047274567)) (node (lf 3424537) (lf 1062972120760156228) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4764917767) (lf 3408215) (lf 972854491231862796) (lf 4764917767)) (node (lf 11068532865973856010252) (lf 79167790186512) (lf 882798992432857130) (lf 11068532865973856010252)) (node (lf 50033618231379) (lf 105565196386348) (lf 50033618231379) (lf 50033618231379)) (node (lf 8255332403) (lf 105012756004876) (lf 8255332403) (lf 8255332403))) (node (node (lf 13892706439) (lf 878287698908119056) (lf 1062926485121990668) (lf 13892706439)) (node (lf 66524279136281) (lf 8855301925681393827856) (lf 7305793462074738245692) (lf 66524279136281)) (node (lf 66526426882073) (lf 7084369475098456277038) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056315) (lf 108864469516324) (lf 2056315) (lf 2056315))) (node (node (lf 3959644171) (lf 12080930860) (lf 945837292588253204) (lf 3959644171)) (node (lf 96718788228421268288241696) (lf 12080218136) (lf 8707836091368343273546) (lf 96718788228421268288241696)) (node (lf 1827035) (lf 9297996782744185028662) (lf 1827035) (lf 1827035)) (node (lf 2023647) (lf 1004423675128807474) (lf 2023647) (lf 2023647))) (node (node (lf 1826967) (lf 107214866645050) (lf 108858631045156) (lf 1826967)) (node (lf 99739700883462732043010058) (lf 1080949679992438812) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742763) (lf 927851479636213832) (lf 7315742763) (lf 7315742763)) (node (lf 3309861) (lf 1004423676739420234) (lf 3309861) (lf 3309861)))) (node (node (node (lf 5033271307) (lf 3514795) (lf 6936777489418304241676) (lf 5033271307)) (node (lf 16174817455) (lf 7084252365015470014480) (lf 8117450195821876772914) (lf 16174817455)) (node (lf 64327403610195) (lf 1135007169977434156) (lf 64327403610195) (lf 64327403610195)) (node (lf 13724918087124272316500) (lf 972882532268441612) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 3422773267) (lf 927831143100301328) (lf 945837291111497748) (lf 3422773267)) (node (lf 138001394393243) (lf 1134986279256686608) (lf 9002983988851651575868) (lf 138001394393243)) (node (lf 136354006221000) (lf 1080959575597416494) (lf 136354006221000) (lf 136354006221000)) (node (lf 2072701) (lf 134155384815652) (lf 2072701) (lf 2072701))) (node (node (lf 51131384569877) (lf 131954482479148) (lf 108856349081636) (lf 51131384569877)) (node (lf 46734412161093) (lf 981886979388424216) (lf 990910672257384536) (lf 46734412161093)) (node (lf 106994141370981130044981282) (lf 1116992771199696950) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050873) (lf 12818645048) (lf 17249050873) (lf 17249050873))) (node (node (lf 105563922071696) (lf 1135012670153392192) (lf 134148204068900) (lf 105563922071696)) (node (lf 51132458688581) (lf 7379517370382741323804) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129722712141) (lf 8855419050058031251528) (lf 62129722712141) (lf 62129722712141)) (node (lf 3506479) (lf 1004423677678944344) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1597573) (lf 3408193) (lf 666609714423037964) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 136350381572172) (lf 1062958370958917670) (lf 88859811120685952352403462)) (node (lf 131405532717255) (lf 8855337961075482624028) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584210991) (lf 1117024657037197388) (lf 7584210991) (lf 7584210991))) (node (node (lf 42334217674757) (lf 3457393) (lf 8707709956493916209164) (lf 42334217674757)) (node (lf 6863008549520194945170) (lf 7600842263873569800208) (lf 909834881834975288) (lf 6863008549520194945170)) (node (lf 12618104419557713788998) (lf 1080973869248479276) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16712130803) (lf 882810540257738772) (lf 16712130803) (lf 16712130803))) (node (node (lf 85771907383428) (lf 13086916632) (lf 1098959680723943444) (lf 85771907383428)) (node (lf 11658900736126696652828) (lf 85767007469592) (lf 8117513256112264724548) (lf 11658900736126696652828)) (node (lf 1810525) (lf 981890283963367488) (lf 1810525) (lf 1810525)) (node (lf 141304224653501) (lf 122610311200806) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 121506572181645) (lf 102266662314042) (lf 97863514603556) (lf 121506572181645)) (node (lf 113812943986823) (lf 131948912148504) (lf 113812943986823) (lf 113812943986823)) (node (lf 7047258149) (lf 1116994970222952506) (lf 7047258149) (lf 7047258149)) (node (lf 3293453) (lf 1004411581708681284) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630683653) (lf 3342663) (lf 945832893064970252) (lf 4630683653)) (node (lf 8633913991695749628042) (lf 136352529055828) (lf 972870983906426922) (lf 8633913991695749628042)) (node (lf 7583948817) (lf 9298140883638609985564) (lf 7583948817) (lf 7583948817)) (node (lf 7584194665) (lf 1117024657037197396) (lf 7584194665) (lf 7584194665))) (node (node (lf 1171471) (lf 3391869) (lf 909804097522712588) (lf 1171471)) (node (lf 31339772698647) (lf 819734302119346192) (lf 972892974139195448) (lf 31339772698647)) (node (lf 9076798002144061472918) (lf 131948912214060) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528305946681) (lf 12818104356) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 31337759301653) (lf 89620667269148) (lf 9002893894868871446548) (lf 31337759301653)) (node (lf 1564735) (lf 5637505048) (lf 8117540278809540624454) (lf 1564735)) (node (lf 8389369885) (lf 113261777944654) (lf 8389369885) (lf 8389369885)) (node (lf 974959) (lf 1004423674591936554) (lf 974959) (lf 974959))) (node (node (lf 10551816850932691550222) (lf 107214598209590) (lf 103361072824356) (lf 10551816850932691550222)) (node (lf 5973286981) (lf 1117010363385823256) (lf 5973286981) (lf 5973286981)) (node (lf 6912794663) (lf 105558754033728) (lf 6912794663) (lf 6912794663)) (node (lf 3440925) (lf 1004413780866187334) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1630343) (lf 3277145) (lf 765688906225369100) (lf 1630343)) (node (lf 11142328850567594852390) (lf 900799095143333904) (lf 8117477213021594533930) (lf 11142328850567594852390)) (node (lf 102158438020456222141603906) (lf 12080283692) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16443662547) (lf 105012756152332) (lf 16443662547) (lf 16443662547))) (node (node (lf 1224996691971784716) (lf 878297594512916496) (lf 801722100888141844) (lf 1224996691971784716)) (node (lf 1531963) (lf 7600959357463881646096) (lf 882808888037507132) (lf 1531963)) (node (lf 48933972287513) (lf 9297978763947629002798) (lf 48933972287513) (lf 48933972287513)) (node (lf 8255332411) (lf 115461539381284) (lf 8255332411) (lf 8255332411))) (node (node (lf 12550643867) (lf 100060054863916) (lf 972858890352525332) (lf 12550643867)) (node (lf 17248559293) (lf 119858847760408) (lf 9003002010946742485066) (lf 17248559293)) (node (lf 761889) (lf 864791189650931766) (lf 761889) (lf 761889)) (node (lf 1827007) (lf 1062972119552196658) (lf 1827007) (lf 1827007))) (node (node (lf 2214830105) (lf 1116994973108994106) (lf 111057654333476) (lf 2214830105)) (node (lf 129207314800843) (lf 783712102170083356) (lf 129207314800843) (lf 129207314800843)) (node (lf 7181262891) (lf 1117002666804346952) (lf 7181262891) (lf 7181262891)) (node (lf 3227943) (lf 1062972121162809418) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9597722763) (lf 3228003) (lf 882782497342423052) (lf 9597722763)) (node (lf 1974417) (lf 8855139796094808195088) (lf 8117513246216660074546) (lf 1974417)) (node (lf 51132995624981) (lf 927843783054671916) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905641320629) (lf 105012756545548) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12013707411) (lf 981874338628845584) (lf 6936741465019331723284) (lf 12013707411)) (node (lf 9224227824150619963546) (lf 9150512881256066826256) (lf 1062952873401057340) (lf 9224227824150619963546)) (node (lf 67626206978123) (lf 9298239972726016966702) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727329235005) (lf 122607492284454) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127663781805736280076) (lf 138551552344108) (lf 846770192460890148) (lf 85837127663781805736280076)) (node (lf 97926090784102505085681668) (lf 927847081589604376) (lf 1098997064119681112) (lf 97926090784102505085681668)) (node (lf 1876163) (lf 1135007169977679926) (lf 1876163) (lf 1876163)) (node (lf 17249018049) (lf 134155384815672) (lf 17249018049) (lf 17249018049))) (node (node (lf 352291) (lf 109964249694280) (lf 846770192460890150) (lf 352291)) (node (lf 51132458688525) (lf 7379535384781250838556) (lf 51132458688525) (lf 51132458688525)) (node (lf 68726792233005) (lf 113255335444556) (lf 68726792233005) (lf 68726792233005)) (node (lf 3277107) (lf 1098997069152944216) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 286725) (lf 3522871) (lf 1062972122370768988) (lf 286725)) (node (lf 1315106069726666786) (lf 1135017068199903304) (lf 108856349229094) (lf 1315106069726666786)) (node (lf 7315628109) (lf 9150422815860589019164) (lf 7315628109) (lf 7315628109)) (node (lf 110016824868412175078228012) (lf 1135020364117164108) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 13624270987) (lf 3211625) (lf 990868890009927692) (lf 13624270987)) (node (lf 63225878470707) (lf 864770297587662864) (lf 1098976173398753330) (lf 63225878470707)) (node (lf 64327672078421) (lf 105558217064492) (lf 64327672078421) (lf 64327672078421)) (node (lf 139104664461493) (lf 1099000914021089292) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14161240211) (lf 1134996725959720976) (lf 7748434233061047418900) (lf 14161240211)) (node (lf 68723839311931) (lf 1134986279256752144) (lf 8117459212916736180292) (lf 68723839311931)) (node (lf 121510733439179) (lf 100067638411318) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792886373586534460) (lf 107764957872166) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121506572230805) (lf 107214061273134) (lf 990885382684229668) (lf 121506572230805)) (node (lf 109964384813188) (lf 1135012667535654936) (lf 109964384813188) (lf 109964384813188)) (node (lf 1892515) (lf 7600923351756606799930) (lf 1892515) (lf 1892515)) (node (lf 3219847) (lf 1004418178241675324) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1204363) (lf 3547567) (lf 666609717644263436) (lf 1204363)) (node (lf 90067113590792198824411146) (lf 963883583041880142) (lf 1098999263142838310) (lf 90067113590792198824411146)) (node (lf 1071978770998018190) (lf 963856087936237596) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175194319) (lf 1080977167783460942) (lf 16175194319) (lf 16175194319))) (node (node (lf 81000834017453136398098442) (lf 3309941) (lf 7969876222341210996748) (lf 81000834017453136398098442)) (node (lf 103915996995733) (lf 819754097892048912) (lf 1062957271447273528) (lf 103915996995733)) (node (lf 119311441748167) (lf 117653516156972) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880247) (lf 1004413777510744084) (lf 16577880247) (lf 16577880247))) (node (node (lf 1237015) (lf 138549404860440) (lf 7969840197942238478356) (lf 1237015)) (node (lf 139100906021045) (lf 1080949679992307736) (lf 972885278631592004) (lf 139100906021045)) (node (lf 51133398294605) (lf 927851486481334344) (lf 51133398294605) (lf 51133398294605)) (node (lf 139104127525053) (lf 134155384815654) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 8117414157133615939732) (lf 13087703124) (lf 108856349229092) (lf 8117414157133615939732)) (node (lf 7896134315035445444742) (lf 981897974504865816) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7852564517) (lf 9298239979323086733370) (lf 7852564517) (lf 7852564517)) (node (lf 3457297) (lf 972885284470063172) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10000375941) (lf 3342667) (lf 1098955282677268492) (lf 10000375941)) (node (lf 59927477723179) (lf 1080983770423492698) (lf 7231970447087142141994) (lf 59927477723179)) (node (lf 630801) (lf 819750793317302316) (lf 630801) (lf 630801)) (node (lf 140753663541484) (lf 122605479125012) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5301985295) (lf 3408255) (lf 9002956940865608237068) (lf 5301985295)) (node (lf 135801968418967) (lf 8855274904083629555728) (lf 118754235842616) (lf 135801968418967)) (node (lf 66526426882133) (lf 1080983764853276716) (lf 66526426882133) (lf 66526426882133)) (node (lf 141303956283609) (lf 122607492284452) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 84628054252200188107210772) (lf 963877533110681628) (lf 7748542319452104507412) (lf 84628054252200188107210772)) (node (lf 1581247) (lf 98967723819032) (lf 1098987168515031110) (lf 1581247)) (node (lf 139103053766813) (lf 131953475846228) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105567) (lf 860290894866645042) (lf 2105567) (lf 2105567))) (node (node (lf 1826977) (lf 1135007172595253302) (lf 945863679390810148) (lf 1826977)) (node (lf 13490512069) (lf 1135043453861691416) (lf 13490512069) (lf 13490512069)) (node (lf 13282196226605860044900) (lf 9150512907644345892928) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3473695) (lf 1004423676470984774) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1646727) (lf 3539291) (lf 7748398199865981878284) (lf 1646727)) (node (lf 16040452239) (lf 1080943082922508304) (lf 8707836073776157229098) (lf 16040452239)) (node (lf 1089990970954113218) (lf 837769590141796396) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846315699) (lf 1004410478438940684) (lf 16846315699) (lf 16846315699))) (node (node (lf 10805715085) (lf 837759150552727568) (lf 972858889278357524) (lf 10805715085)) (node (lf 94905178124558541550665754) (lf 9298059812248247402512) (lf 8117477222917199183932) (lf 94905178124558541550665754)) (node (lf 66526426767385) (lf 900815588623450158) (lf 66526426767385) (lf 66526426767385)) (node (lf 16980598971) (lf 122610311200804) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698111115) (lf 13086851116) (lf 9003001981259928535060) (lf 14698111115)) (node (lf 614467) (lf 100060658843672) (lf 972892975212986450) (lf 614467)) (node (lf 942181) (lf 8855337975369133785142) (lf 942181) (lf 942181)) (node (lf 8658067521) (lf 122608700391480) (lf 8658067521) (lf 8658067521))) (node (node (lf 270361) (lf 107215269232704) (lf 1098993765584617508) (lf 270361)) (node (lf 1053955576127045770) (lf 864790094971142172) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943819) (lf 8855365006862502707272) (lf 16040943819) (lf 16040943819)) (node (lf 3309867) (lf 1004423677276291154) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 548871) (lf 3440955) (lf 129757338239080) (lf 548871)) (node (lf 30239724199943) (lf 10939433036) (lf 990895278289027110) (lf 30239724199943)) (node (lf 51132458639373) (lf 7600923335263932383260) (lf 51132458639373) (lf 51132458639373)) (node (lf 1135039063399416036) (lf 136347495596108) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 7453250302387237781643) (lf 3178861) (lf 7231970430594467725324) (lf 7453250302387237781643)) (node (lf 11289920815357025861650) (lf 79170474704912) (lf 945859281344233528) (lf 11289920815357025861650)) (node (lf 64327403610133) (lf 1116998268757737516) (lf 64327403610133) (lf 64327403610133)) (node (lf 1135041812513980596) (lf 122605478920212) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 46731190542357) (lf 100066497314840) (lf 891794094777892884) (lf 46731190542357)) (node (lf 35738221912093) (lf 9150666003643397701648) (lf 7748542345840383574084) (lf 35738221912093)) (node (lf 138003407855819) (lf 102266661666874) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067180253) (lf 111063492804646) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 88521223348365) (lf 981891932828155950) (lf 97860293378084) (lf 88521223348365)) (node (lf 47834057990151) (lf 1080973869248479256) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990851) (lf 9150449853951027707962) (lf 1990851) (lf 1990851)) (node (lf 3318163) (lf 105015977771068) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597587) (lf 3260741) (lf 765688905285795852) (lf 1597587)) (node (lf 129205167055019) (lf 1080977173353726030) (lf 6936777505910978658346) (lf 129205167055019)) (node (lf 7583948877) (lf 1134992876326453276) (lf 7583948877) (lf 7583948877)) (node (lf 16040911055) (lf 9298239990318203011150) (lf 16040911055) (lf 16040911055))) (node (node (lf 86321394720901) (lf 3424633) (lf 9002893890470824935436) (lf 86321394720901)) (node (lf 103366241173652) (lf 927840488949137424) (lf 1062958370958917688) (lf 103366241173652)) (node (lf 119311441649815) (lf 138546787221548) (lf 119311441649815) (lf 119311441649815)) (node (lf 9150697582724241866934) (lf 990896931314827284) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5838921751) (lf 98966986522652) (lf 9002857866071852417044) (lf 5838921751)) (node (lf 139101174472861) (lf 12079955992) (lf 9003002007648207601732) (lf 139101174472861)) (node (lf 51133398229021) (lf 1135017069340753992) (lf 51133398229021) (lf 51133398229021)) (node (lf 9445872513899808129212) (lf 882810541734133802) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 270363) (lf 138550546030716) (lf 120952453529636) (lf 270363)) (node (lf 1646665) (lf 117653516222488) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 900825484228100160) (lf 16443547845) (lf 16443547845)) (node (lf 3293461) (lf 107764958167108) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2617368583) (lf 3293523) (lf 882782497342275596) (lf 2617368583)) (node (lf 59926403915789) (lf 1135039058432458864) (lf 8707709972986590625834) (lf 59926403915789)) (node (lf 7583899665) (lf 1135002771930857516) (lf 7583899665) (lf 7583899665)) (node (lf 7852679251) (lf 1004384090159480844) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745222795) (lf 89619861536784) (lf 9002983962463372509196) (lf 11745222795)) (node (lf 135252682399894) (lf 864770298393133072) (lf 1098999263142838328) (lf 135252682399894)) (node (lf 5973401625) (lf 864790096179101742) (lf 5973401625) (lf 5973401625)) (node (lf 136905708437720) (lf 122608163455012) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1269787) (lf 1116982328255512604) (lf 9002920916466635718676) (lf 1269787)) (node (lf 1581121) (lf 100067638165528) (lf 9002956974950468698186) (lf 1581121)) (node (lf 138553297944732) (lf 837769591349788726) (lf 138553297944732) (lf 138553297944732)) (node (lf 2056415) (lf 945860937054306354) (lf 2056415) (lf 2056415))) (node (node (lf 1826971) (lf 102265520750650) (lf 1062957271447273508) (lf 1826971)) (node (lf 1663051) (lf 85767007600668) (lf 1663051) (lf 1663051)) (node (lf 13282196226605860028488) (lf 9150666030031676768320) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3195173) (lf 1004418179181199434) (lf 3195173) (lf 3195173)))) (node (node (node (lf 109960827551876) (lf 3440993) (lf 8707628891700623392780) (lf 109960827551876)) (node (lf 1433745) (lf 6420169578360718196752) (lf 9003074050948594499626) (lf 1433745)) (node (lf 8929206034056095482002) (lf 100061195714604) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306045013) (lf 1004413776973873164) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 3422724115) (lf 900827137522073616) (lf 1098959680723779604) (lf 3422724115)) (node (lf 138001394393267) (lf 981863889644388368) (lf 8117540273311982485564) (lf 138001394393267)) (node (lf 14564376776) (lf 1080959575597350958) (lf 14564376776) (lf 14564376776)) (node (lf 16846250171) (lf 129755190755364) (lf 16846250171) (lf 16846250171))) (node (node (lf 33537319477261) (lf 117658683621420) (lf 3758407716) (lf 33537319477261)) (node (lf 1663171) (lf 864793387331960856) (lf 9003002015344788996178) (lf 1663171)) (node (lf 876579) (lf 100061195894838) (lf 876579) (lf 876579)) (node (lf 1056881) (lf 122610042732600) (lf 1056881) (lf 1056881))) (node (node (lf 10805813393) (lf 107215269298240) (lf 1098997064119549988) (lf 10805813393)) (node (lf 6241755211) (lf 1135006072613863452) (lf 6241755211) (lf 6241755211)) (node (lf 15772246187) (lf 1117002666804412488) (lf 15772246187) (lf 15772246187)) (node (lf 3359023) (lf 1098993770618060882) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138821) (lf 3277117) (lf 1099008066416705644) (lf 1138821)) (node (lf 10847144912193109418018) (lf 119859854393420) (lf 1062957271447273510) (lf 10847144912193109418018)) (node (lf 5302214727) (lf 9298023790048298139676) (lf 5302214727) (lf 5302214727)) (node (lf 138554371817700) (lf 1080983764853276748) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 24740957921293) (lf 3342701) (lf 7969840193544191967244) (lf 24740957921293)) (node (lf 133603213615283) (lf 6715398548333900709904) (lf 1062952873400696888) (lf 133603213615283)) (node (lf 64327135043605) (lf 109956800512044) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147447) (lf 1004400583371014164) (lf 8121147447) (lf 8121147447))) (node (node (lf 99516339626131) (lf 10939367448) (lf 990873288056438804) (lf 99516339626131)) (node (lf 11658630518499585654812) (lf 819740897712504856) (lf 8707773037675025088580) (lf 11658630518499585654812)) (node (lf 9224371956933029675162) (lf 927847088434823232) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224719069) (lf 118760074313766) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121506840682637) (lf 1080971124630487086) (lf 945853783786012708) (lf 121506840682637)) (node (lf 98531217821735768159698950) (lf 5637767192) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315726437) (lf 9150485882748046737466) (lf 7315726437) (lf 7315726437)) (node (lf 3178765) (lf 1098983325056270396) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483134469) (lf 3211591) (lf 882782497342259212) (lf 2483134469)) (node (lf 1053944579064422562) (lf 119857706909780) (lf 891806189405798442) (lf 1053944579064422562)) (node (lf 5302198289) (lf 1116978477548601372) (lf 5302198289) (lf 5302198289)) (node (lf 1974385) (lf 1135024762163740756) (lf 1974385) (lf 1974385))) (node (node (lf 85771571798154) (lf 3187075) (lf 7748542315054057996300) (lf 85771571798154)) (node (lf 1499191) (lf 1135006071808557072) (lf 111057654333496) (lf 1499191)) (node (lf 9076798002144061571270) (lf 1135020364117164076) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 70926621122665) (lf 1062954525352886292) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14429642887) (lf 878304192388087836) (lf 8117450179329202356244) (lf 14429642887)) (node (lf 9298023808194401697948) (lf 109955994976280) (lf 7748542346939895201862) (lf 9298023808194401697948)) (node (lf 6241820701) (lf 131953475846220) (lf 6241820701) (lf 6241820701)) (node (lf 1056879) (lf 972882534281707562) (lf 1056879) (lf 1056879))) (node (node (lf 221199) (lf 900819991971561526) (lf 882808885621522468) (lf 221199)) (node (lf 5973286983) (lf 138546787287064) (lf 5973286983) (lf 5973286983)) (node (lf 7047274535) (lf 9150485886046581620800) (lf 7047274535) (lf 7047274535)) (node (lf 3490073) (lf 1098986074036666436) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4765048839) (lf 3424599) (lf 76972793577484) (lf 4765048839)) (node (lf 1433647) (lf 98965710372880) (lf 8707746001783609655338) (lf 1433647)) (node (lf 63228026200147) (lf 109963242962988) (lf 63228026200147) (lf 63228026200147)) (node (lf 7718199347) (lf 122604942049292) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892968591) (lf 89619861700624) (lf 1098955282677825548) (lf 13892968591)) (node (lf 66524816023577) (lf 9150449830861283524624) (lf 7453367414664683094076) (lf 66524816023577)) (node (lf 5973385289) (lf 819750795330633774) (lf 5973385289) (lf 5973385289)) (node (lf 8389615707) (lf 122608834625572) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107389979) (lf 12080144428) (lf 8707809040083765051412) (lf 6107389979)) (node (lf 11806492703664705601568) (lf 113261777895448) (lf 9002983996548232970314) (lf 11806492703664705601568)) (node (lf 1827031) (lf 7379562420672666271798) (lf 1827031) (lf 1827031)) (node (lf 2023615) (lf 105015306682418) (lf 2023615) (lf 2023615))) (node (node (lf 1564815) (lf 981891933633462330) (lf 1062958370958917668) (lf 1564815)) (node (lf 99740291179273090748661770) (lf 1116978477548273692) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449960523) (lf 109956800544840) (lf 7449960523) (lf 7449960523)) (node (lf 3326245) (lf 111063493050442) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2885804043) (lf 3539297) (lf 801717706465624076) (lf 2885804043)) (node (lf 16174669969) (lf 702640711807500304) (lf 9002893911361545863218) (lf 16174669969)) (node (lf 48933972369429) (lf 864793387331960876) (lf 48933972369429) (lf 48933972369429)) (node (lf 13724936101522781798484) (lf 1004421473555382284) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5570453523) (lf 927848735286345744) (lf 972858889278373908) (lf 5570453523)) (node (lf 7010609527555859234970) (lf 927820693713305616) (lf 990895279094595644) (lf 7010609527555859234970)) (node (lf 16644776136) (lf 8855401021365870575662) (lf 16644776136) (lf 16644776136)) (node (lf 70926889558077) (lf 105014769303590) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 51131384569869) (lf 136350381572140) (lf 118753161691172) (lf 51131384569869)) (node (lf 55531042086981) (lf 1135009369000722456) (lf 8707854113463434182744) (lf 55531042086981)) (node (lf 1892581) (lf 1135007169977614390) (lf 1892581) (lf 1892581)) (node (lf 17249050865) (lf 14966128696) (lf 17249050865) (lf 17249050865))) (node (node (lf 1335331) (lf 109962102145096) (lf 1099008059235991588) (lf 1335331)) (node (lf 59928551710789) (lf 819740899189112860) (lf 59928551710789) (lf 59928551710789)) (node (lf 59930564993069) (lf 9150666034429723279432) (lf 59930564993069) (lf 59930564993069)) (node (lf 3162419) (lf 122610042863704) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1138823) (lf 3440961) (lf 6936642381429482881036) (lf 1138823)) (node (lf 1400875) (lf 136352529055820) (lf 1098987168514752550) (lf 1400875)) (node (lf 113813078204559) (lf 9150485866255372320796) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449927727) (lf 1135039055815114828) (lf 7449927727) (lf 7449927727))) (node (node (lf 42334217805837) (lf 3482023) (lf 9002857861673805905932) (lf 42334217805837)) (node (lf 8929061901273753084066) (lf 783705505637187600) (lf 945863679390810168) (lf 8929061901273753084066)) (node (lf 12617969311018801217558) (lf 1117002666804314156) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 16712130791) (lf 1004410478975811604) (lf 16712130791) (lf 16712130791))) (node (node (lf 98966516703378) (lf 117658683621400) (lf 7231970434992514236436) (lf 98966516703378)) (node (lf 106115557187765) (lf 927827290380009496) (lf 945863680867319876) (lf 106115557187765)) (node (lf 6241869909) (lf 1080969475765698624) (lf 6241869909) (lf 6241869909)) (node (lf 141304224522429) (lf 12818645030) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 121508719730837) (lf 109964250480712) (lf 1062947375842476068) (lf 121508719730837)) (node (lf 127008023060679) (lf 136347495530520) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852630117) (lf 1135009369000869946) (lf 7852630117) (lf 7852630117)) (node (lf 3326221) (lf 909834889686761540) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630814725) (lf 3162443) (lf 972854491231846412) (lf 4630814725)) (node (lf 33538124898341) (lf 138549404860500) (lf 990885382684344362) (lf 33538124898341)) (node (lf 630857) (lf 9150666010240467468316) (lf 630857) (lf 630857)) (node (lf 8657969257) (lf 1135039055815114836) (lf 8657969257) (lf 8657969257))) (node (node (lf 3154255887) (lf 3416479) (lf 8707773006888699510796) (lf 3154255887)) (node (lf 30239992635415) (lf 819734302656217104) (lf 990907372917112888) (lf 30239992635415)) (node (lf 9076798001593970114710) (lf 136347495596076) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66527500640313) (lf 14965588004) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 31338296188949) (lf 107212853313564) (lf 7748524305053594992660) (lf 31338296188949)) (node (lf 532543) (lf 117653515894808) (lf 972886378143219782) (lf 532543)) (node (lf 68725718556749) (lf 963883582035247182) (lf 68725718556749) (lf 68725718556749)) (node (lf 14093889000144529899582) (lf 105014769811498) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 1319067) (lf 963877534855512118) (lf 1062952873400696868) (lf 1319067)) (node (lf 7047028805) (lf 1135024762163740696) (lf 7047028805) (lf 7047028805)) (node (lf 16040911047) (lf 1080969471202000960) (lf 16040911047) (lf 16040911047)) (node (lf 3473693) (lf 1004418178912763974) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355835527) (lf 3359067) (lf 6936741460621285212172) (lf 13355835527)) (node (lf 11142328850567594852366) (lf 79169937670160) (lf 909820590197129258) (lf 11142328850567594852366)) (node (lf 102158438002440724053245970) (lf 117659824472108) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662515) (lf 122604942196748) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956877) (lf 98966986424336) (lf 81367618846740) (lf 9731956877)) (node (lf 33539064487979) (lf 900799095949033488) (lf 8707746011679214305340) (lf 33539064487979)) (node (lf 66526426865689) (lf 8855274920576303972398) (lf 66526426865689) (lf 66526426865689)) (node (lf 8255135803) (lf 122609640030244) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698127515) (lf 102265520603180) (lf 8707836061681529323540) (lf 14698127515)) (node (lf 1153027620231151776) (lf 131953475846168) (lf 1062960569982451786) (lf 1153027620231151776)) (node (lf 729121) (lf 8855301946572114755638) (lf 729121) (lf 729121)) (node (lf 9445859000902036996286) (lf 1098983324385181746) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 2214830097) (lf 1135009371618508858) (lf 1062960569982205988) (lf 2214830097)) (node (lf 120410416439435) (lf 8855220867485170778140) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040960235) (lf 1135017065582264392) (lf 16040960235) (lf 16040960235)) (node (lf 3309863) (lf 1099000918181838922) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10403029131) (lf 3260771) (lf 891789696731381772) (lf 10403029131)) (node (lf 16174817425) (lf 9297861653864642740240) (lf 9002956961756329164850) (lf 16174817425)) (node (lf 64327135158341) (lf 1080966172666970156) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664576181) (lf 122604942589964) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14161191059) (lf 981891930814890000) (lf 7231889370199221420052) (lf 14161191059)) (node (lf 9224227823600260169882) (lf 9298086833846011674640) (lf 1098981670956892220) (lf 9224227823600260169882)) (node (lf 51133398212635) (lf 837769598329110582) (lf 51133398212635) (lf 51133398212635)) (node (lf 68726792364093) (lf 12818251814) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85837127663780156267462668) (lf 107214464729134) (lf 882798990016725028) (lf 85837127663780156267462668)) (node (lf 97926681079912863791333380) (lf 105558753935384) (lf 9003074076237361938520) (lf 97926681079912863791333380)) (node (lf 1876131) (lf 9150666024534118629430) (lf 1876131) (lf 1876131)) (node (lf 17248952513) (lf 882810542942093372) (lf 17248952513) (lf 17248952513))) (node (node (lf 417827) (lf 963880282359513160) (lf 1062942977795899430) (lf 417827)) (node (lf 59928551710733) (lf 837755297698627612) (lf 59928551710733) (lf 59928551710733)) (node (lf 110016824881924623630630988) (lf 963883575726948428) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3309875) (lf 1099000919121363032) (lf 3309875) (lf 3309875)))))))
set_option maxRecDepth 524288 in
private def p35828 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11fca054835906a10148424835802e020c07292b301760fd40d092c48f1f0e1c3c392c88f171c9c19c47878b2a505c96580df0b5a4a84a0193f910621e3c3ea91ad03f250ac1054387a35a17cc06f94170b2a07e49ff85b1070e0d9c2e98787078e4aac1f8863d0b6a180c2ba888f116e21e23c3c5d307e24ff21c3d2b32412037c0419085006e023491e85d50be6505c2d893ff03f2005c2ca857d0b6e4e4c3e6878510f215d41b2838681bf505c96585950afe15f42bc8787235a07e441a92a10b5a0114964803101be445401d9435241216dca1287cd0fa61e143c58879109a0d9c2e98574909b213495954358c9e194495e810924e150b637c84950ced213642683e881bf48242bc941725961e1c8d6857f0afa20d49508045006203f493880eb03f219442ca85ad2592037c3e687850fee0a3c16e942d247a08f412b87d90b6e086402b8387a5560f1c1c3542da35a07e4a0b92cb0f0e15fc2be88352542011401880fd24e219442ca85ad2592037c3e6878501fe4af443c83690baa15d42db920881bf07e47b68f6f041a4214103824d01be4a42106c1f9006e093c1065423833e15429f5c5d30c0520d6a169417259615f42bc94230f9a1e1442488350082010c842911507f2103c24b92b3258a4fac1f44835a8461f543c78831235a00fc1b18787282e4b2c2ca857f0afa00c441a9115092e0efc1c05433a10a0fe4959483581d61f543c788310f9a1e144248363282e4b2c2ca80fd01fe49c495e865108fe117c1c084991069508ea1191aca8630104a13542da35a00fc1b181f9282e4b2c2ca942d00864454a1893f4a85b46b401f81f90f0e505c96585950afe15f4018942d286320c43c787d5041550be0fc823f041950b61b193f50706445423f80ff257950a62ea82490c0520d62be8577075e0ed41d592aa81bf4f740cd93db01be02c23c3c835235a00dc842878728524a42a15c5ad235a00fc9504787906a48240fd8595235a00fc95085ad25921e1c1268206a84320b4449c8ab112520d641a9421235950a602d8059002a3db47b79428a7bb06549ee542981ca02c40ca818903b1508690481fb284150960fd8595041646b241ad1ad0042013402e92ab106a4a842d692c90f9a1e1443c87e30fb248240fd85b506ca0054a0b92cb0b2a15fc2bd821b056e509491e85d5048615d43289271054a0b741158073210a509e07280b4906b1f543c788310f9a1e1441a85b506ca505c96585950afa15ec1da83950702126423f846b2579509602e92ab0b6a48243e687850fb201340fd821904ae15fc2bc82388f0f0174955859507721e1a443c6fb0ced1e1e3e78787110e017495585b50c7a1722a0bc5ab2592505ca125407a80e1f8aa12d1ad0b5e4a84a11c03f03f250862ca820aa83f090c9c9541d90621e3ca0dc7d52725506695980832109505e3ea878f106246b42d792a1007e0d8c2ca941708060dfaa0bc5af28064a82426c84d092a120c96285072579213642688a527d619dc37c92c4a82b1e2c4528676a82716549c954118d5a04e4166540f848246b2a06c7cd2725502e95e850708d9502641f9407916e20a23c4c82d0f12224ca02c63d0c05500e1df92c6a8030a8c93853fd8b5a4b248d693ff258e16542bb807106ce18f49fe860327760f5a9ffc243049e48f40409084a7fb00ac00f8415082e0ea495553fb907e22dc3e64209807207f412085a904114fe61b193f5222a009c00b837b06fe124401c92c5210a4fde0ce811ca7eb169401e849707054fce24180f102294fc62d3820ca7df1ab409c84baa7db078c0de85610f8a231443553eb89f2141c95e83690c9e03c423053e9822a4f9e3e987ad91321eb29f1c12b0d2a052c36188b38f6e21d445941258dca145a08fc1250032047a304c081016100261f880088c0b0dbc9f145658c12159430253e58ba60fec30353e38bde02341f353e18dde0be29efc5690b914f7607380b0a7b703ec07c81d8a7b312d435753d78b6e001c2e593cba7961f62212c63308494ef612391868e670dac1c347318e621d0439953a584060aac9d240098012000c9de47e18ab210923c9c7930fc14f563ef883b90d220ea9e9c8b7107d4f461b5838aa79f1e1441a4007800e00042db8218a79b20d49e5c8b711094ede1b593b6a79322dc3f153c7906e21029e2c78b10994f0e0048001278316d41c953bf8f0e221a3fec78b0ff920de3c38836a77b174c1eb438986d60e223edc7db11721fe23f3c8450fcd4eee41f88b7111d4ee645c87daa76f16bc1c553b581fa048a422c78f10894ece45b87d88ff71fec3f2c8ab0fc94ec607f81228f4f227c3d34619826604dc01846158c3215e430a53af826a04c401853ad8dca057c28b41bb837606dc36c82e90e0a202c46288ba86af0cfc1ab53ab80c601a40184691812e0372345c6910af61a2a9d4c4db09b2130c5de53a7a74e11c4242929ea74f4a8423c92bca74b03f432f82a0a74707040e481a8a56b4e8c95183f925694e8e1fe840f253938565cf84cf1c294e860ad815f07d14e7e9cf92b908224a729cfc3ff07f24a9a9cec5990d7619c29cdc187032607629ccc1c3039606a29cbc49108f24b0a9cac3c325b94e4e0fc8208a723114456d538f888e2b8a9c6c04907154e2e0238122a71311cc2429152a70f4e1c866840f26ed4e1e208840d2191) (ReplayFast.packedGroup 6 0x1774a27541986de5062a12c36f284950d63349434a7fb0dbc9fe53f586c64fd2106c5a3041950061b794008fc70d943f153e186924f829d6c547275909ae1a6826a885315642144235840208d211cc201047108de10082368a271554289438586d60e121f5c36f07d50f961b783e487c70dbc1f144238ab2108a210c5590841109e2ac842685970d2c16542cf86960b3a233c37108cd0bfe1a482fe85f30d2417c42f786920bda11dc20104750a76101829c8543080c150446f86e211ba234c37108d10eae1b683aa897f155c25f44bd8aae12f225dc55709750b261a582c8859b0d2c16642a584060a9214fc203053d0a8e10182a2847b080411e43ad86da0eb21d4c36d07510e961b683a4874f0db41d343e786de0f9a1f4c36f07d111b61b8846c896f155c25b44b98aae12e21afc34706bd146e2aa851a8a2f155428b45158aaa145228cc5550a314e861b793a0a8df0dc4a37545d840251729f7c55727dd49c61019270a8230d2ca0854b380964eda3d5c28d0f560452a58c19f023d52be0a3921990de1ed645887b4a1ef43dc87c9225091a4862a56c03d0701216643a8858900722c440154ab82ba068aa54c675294f0e04910c831114d43d687a9220a94b098c0428238a9471ebc453438b8b5a0e2aa50c60b0c1a164aa4fc1670249527610186e70dc20a92069c0d3019e00c21c0c3630701526e3b98560a8271114a095499a93211d4247848b22655266a4c848308fe44d2a4cd151092e4c6a909c6e50a8e1cb2235c37108d543de9099215092e43da909c48f091643ca87ad49921ea125c9095499890611fc8795497861e525629b946ca9270784182949182a205eaa47c48326394c7e24b8483263d52363b5948908aa217c43088c5117e21ac42a944703621282a45c76b09b214dca3e81e310ee05ec3e1c8270f8551b60f6946ca913055c36f948788aa140aa42c6e705f1520e11782f8a90318943118592a8ff21bc457c8b1115d51f60f185370ac151ee89e932b08ee4c8a976d167265e12049b74c818e861d2c3944c0786c600f40899449070111ae334846a97af320460a8c0706062f5a910d0f92442120490c512fa25e4bb424092e088d70424235546d8ee615849dd8356990351b46478305190151e6023860885f70d2417d547781fe11b2a3ac47709023b8c1e58ed2a8e7155c2785471854a00c4116816505f951be2aa855708cd0a360ff828ca8db0c241878d8e9993331422a8cc8a8d70dc407f846aa8d31b9c17d52ab8eee4aaaa33c77906bd51961b8846aa7371d5c3aa939aa61b4c3420b9318a8c702fc13042fd86920bf2a30c3490dce0bf2a2fc15d035151762f7808d0475516e2cd85ca844f07f40398226a8b318c4316859286fb0d8c1be540783fa01cc1154d218492501a685cd0b1a4242a41fb90d29a43342c69083f5215934861fd8d0ba17e42ec20690a296c3102420283f326252d3e5a78b611a020b5c6854b6185a20b546904b4f96c22d3c1698b50a8af1d2c3a086d0a8ab1d8c381545387fa0fe4996545180725132a27c1fd00f208aaa26c5a10705501e20885a10baa0d8c0fe8073007208aca038382906321a4418544b81e200ec24193f127ce044a3d7c8690f5d512641987b190321ec2379c5790af61bcaa23c4d90ac1511630e8345017e097aa21c363080616841bf54418b3e1bec30347ab8fee1eaaa1fc0bb0eea1d7aa1ec36d0ab2155c1d6543b80f208a23fbc8b70fed50e6a1c85a70b464cd2a1cd1cf0b3e4742a1bc5930cf6183aa1ac10908dd0b0e1a182c2a867130c2678b96a5970cfc965542b8986133c5db542581060f92a0cc15f02b60f92a0bc5570c3200c40ac81d8a827114421c8ae8a81f206c3f7c8c50fdd502e43687bb917e1eea05dc6e30dc2164a05bc0b7002e02eaa00c08307cd4ffe37285470e5d10962ac80d708494ff604183e8a777208c439c87510e54b2e0f68358a57b011c9ed8030a557188c3af52718cd2042415041ad8cb2164c34f868c835706ac0df81ac909b125c0778114906b167410547e38b7a015c1ca40df81be4b1a3ecc63d0c011e3e37a85508f13011c3c3c19b02351b4e373875e8d9f1b4c3a186ce8f0b1ddc3944573833a02e22b8c8930fa10e1e37c84130c0d037ea0b92cb0afe15f42bd85771eda037c00f802700e20e1c2b5856d0ae6193c32892bd24e21e1c95085ad235a4b249ff857125660234041923d210a00dca0987cd0f0a1f643f1822b05ba482415282b70436015c95583c7075612cc25882ce8ae3037c3c392a10b5a4b248d693ff282e4b2c1c3864f257a15c42b68071004e16542be857b08da13e41f8863d07b24eec30147878f124b1406f93fd06e61e1c3c74789a82e4b2c1c385710ada037c0138595106a4acc0468083109a48f4842940f080a0efc3c3837b0f124b229fcd3cf105120d61f68834907f068405d483581be505c96583870c9e4af42b8856d00e2009c2ca857d0af6500c9fc88290f0a20fc1ec84f908d91e3ea0b85b0870f037c1c392c90b5a4a843c78835247a02040469432a7fb103c1fa9418906b1e3c1c392c9235a07e42d692a12856037c0388027002e505c2ca857f0af620d4948823f285e1f343c287e327fa421404180e5256602ec1fa85dd258a08ac0ce82dd05be0ad4a0053fd8f1e0e1c96485ad080a4a82426c57d0af6)) (q (ReplayFast.packedGroup 6 0x189c0f68aa315261ddc2f9860b15e61fb411b8ac904420c0ca638823103a20643f58253012210241f9946324262c2c36f94e499e309ec138877703d6111c21d94610be6182c3218cf11c0a370465680bf0fda367411b82210fd20c0c04894c710361fbc405825f0e760ba40ab8e192426518e1988ab4a427151c3728559275a3cb490981ab27321d7c32e946b0962109a3f6c6e706521fb2a30c43b088e1ddca1d8e048fdb0574a30956f28c608e23f4c2210606094c3f487ed0fde208412f873706ad55e62168447087e2b72abbc44508963772ab9d573161e1114579557582ba51a2ab9c44708a23872ab8c65f0d1955be0e594a505f955b602080b0aad71ed40a15565aaca058c14e5565a4e2559414f55698dae1c12ab3c53d0a7230b2ab2c6670a2d558e021806eaac304c4164555b8a6a079caad555f81fa0a72aaec1390979556e26d95598ac251ec38141bb844206eaaabc37106de1452aa9c221288a554c17455558a32072c3f047c38f8605f2aa9c80d0fe155460e58518aa9f0294aa6c79f1065552e2e59549a77e20aaaa3c4db293501960d581a900860194a8f554580920e2aa87c3492a1d550e021945300615506a3d8560aa7f0114399553d8f6a207c1ac553b8bde1f82a9cc5c1075548660f184db021e4864a3e553784de08e2a9ac0fd2a67010c09055318af21624346552f84fa1852a96c39d084d54ae3a68646aa532184436552786ae05f4a92c7c11045548ea7883808cc7198c357552182b2056c9d55417815e505aa8fc15902b600c2a8ec1290295546e0af81a8aa331974a35551782ba518290cd219029954563a1874b0e5d544e3cf8896aa231a943af550f8dd60beca86c6630ebd542e310825eaa13172ca83d3bf0f9d541601c80a8aa071bbc17e55018e9612eaa6cc31329b1187e186861ea9ff054436c82e8a9fb179411b4d398b5e0e2255acd39156953ee3b38d4b86ae1c1444c881c9a5b08841744ab59a9611442258ab500da34b2a7cd219029553de9df88909a7309f455a84471a7153d60248732a9e7082ca78c7d71065141636f83d10a0953be1aa94bb029553b69d782cea7c71bc428d46998aa6146230fc6d902a20d0429e876503c621ac436880b0f76226417482e702f605f4382870327c601cc2ea865101de0264301888f27921fdc3e58229051a1a6430f887ca9d7011c059429b8dd6058414d82fe8f871f0c46054e982ae1b7c17454e7a0d2093c93354cb8fde202ca65825ea9cb055c28254e385320b22a70c23905fd18a63148646a9bf16b41c254dda9920d5aa6dc12b029553663b38356a9af057c28c54d58b46534e127820d0ae2181aa5cc89b0fde202ca5c825e83771b6438281bb11761fbc12f54d182d21bc428c54cf8732108aa66c77106ad532e39d82e8a9931ea4411425586ae09543f68820a98f1dcc1ab54c5a81605f2a61c083017153063728518a97f1cd41ab54bd8f0620a2a5dc7b7104552e60db82e8a90f054c36b9486a96f1b5c281548d90ae1282a41c5610e0a51ee44c886ca8e30214a31c08d0fc1514e02c805b03b151463c687c6a89b06f443f544b8c4e109aa23c5a5295150ee3138646a86f0e6425e542f8eca50b629e8560a7e3042433482a2a7c71c0c2cf8704a7bb080ca3853c18b5650da955c6952919232e26a93e291935264a3d48c78ed6511a462c59f2859230e2d38886870f167c1c3469183be1a4245fc34d290522f61ff945291731044a2848b78dc64aaa458c34528c522ae0fc944a914b0d8ca26489f8bba50ea43ac365278121a601d93f090cb169ca17483583f220d2426c04127b9209e01e884c851307fc144420583f208121acc33f06b1097e1a2825e845707f4115422983fa08a21edc36707b50e461b28390872b0d941ca42c586860b1210dc1fb0435085e0fd8216843307ec10c421d83f60872130c34504c10f5e1b383d684bb0d1412e420b83f2082a103c1f9040d0a3e0ff828e851707fc1454355867e0d521a9c33f06a50d4619f835086ff0d8c1bf437b86c60dea1c1c3630705117e1b4845e87270d941c9439786ca0e5a22ec36908b91e564138794904b209c4124815904e2052403c827100d06f643a81bc8f8321d43e0481990ea21923d4c8750f511ede43a87b68027206400947d790321f5a3cfc8190f3d1e36434878c8f3b21a43ce484f90d2213a03dc89f00f5227644f889c8fe7227c3f947ed913e1fb242bc8b110ad226645f88bc90c322fc430480d917e20323f5c8bf0fd521f6462887c8f2323143c8485f918a217a429c8c510a5202e462880a9003231440048839132229242ec89910b9205e44c88169013226440448439156210a3ccc8ab0f31216e45c885a8f9722dc3e54783916e1e0a424c8b710911cfe465873e9103231c39f487f91921cfa43ec8c30e7d15d643f857490f721f42ba487990f615d23e5c8790ae91f2644185748f8f22042ba41bd8f9206f23e2c7c703791e563e581bc8f231f140de407b8f2a01ea009c79100251e363c680128f071e0c00954b580964f42172c34105c90b9e1a082e685d30d0417443d586ce0f521ecc36707b111861b48460a71312349c454a5840252921c5c36b0715527e2aa949ea93707b4a4d548586925212092c5550249519e1a39466a71b0dac9c65469869251a2a3bc37128ed4b2e3b992caa89f) (q (ReplayFast.packedGroup 6 0x4ff42138507078a3c4c78b86c908ea1ae471e55e5907e3a34025838b1e423c7c31e95e5296a1654adc8ebd0c06225c3eb8206ac1b1f343ea87d127a61e7444983d7014a10f43015601ac2a0dfaafcc0751e171f543ce80a89def20fc74683b51e1657342c1960e907f57e441f8f25092e3c1c77b85ad1e4257942bc84951e3656e4b068f1f0fa2224c2418f131d7a169c31e860308160fc472a8f0f1df7141c9fe4ef7abf220fc79284971e0e123cae38f16907f57e4b008ebd007620fc77b8f1b2c1a1f543d7853702213bde77b8efb2bf215dc2d785ab1e3e3c1c79084811e26583cb0687d510623af401d9442ac1f0ebc1da8f0b2b87129c77fc05d07553bde77d960d0f9e4efc3e693d32bf2043475e95bf06920d3477f8f070b521204789865d2bfe0abc39286891e3e1ac4ae98f0b094e119ca3284f90a0e009c0108f0f2b860eac2c085b3047a172c77b837500f217741ec4effab8e3beeb00883f1d7a00ecb0687d50f5e0444afc87490eae3c5c24684771e0e3c4caeb85af0cba39540b88f0318e71c943688688907f57e408695bf1dfe050478b95c91e0e124c2408f1b1e2620fcaff82ae907f56fc0a08f17107e0b5c16896011d7a0d2cadc960d0f9a1f3c3fb93bf1e3e3bec2ce856b0b9631cc34295c7077e3c1aafcd6011d7a00ec41f95bf069658343ea87d30f5e220c089960f2bf23c9477f814105a20b5c78b8d7b0d0a585a77dc83f2b7e0aa477f8efb05a20a32afcc83f2bf219d416b8efe9b4b0c141898da4ac2f583c75e803b2c1a1f5441895c71e0e0e04b0ac3bf1e3d56e675e8349068e373cadc8f031dee090c1208f211caa584e393961183420ce2b06cebd00765834b07cebd0b3a3c7ab06c20b1d79582e0d08349068e58263928338ac0701141c555f78d72123c33a55d78b5e4e326c7c30d18ed338e3e988830ce520fe77f8ce3107e57da5a4c34b069a0d1c66a82d51691338e67187490eae1b4475e883f1e3e167410387cf277e0d1caeb8f072b860efc6424ce3907e0d1c647483f9e3e56fc1a487490eae0d341a38dcf2b723c0c77b883f1d1a0ab477f8f250d961aec6c7822119c520fe75e95b91dee090472a82431e42373c7818f1f0b3a00ecb00804101ca20fc78d820b1dfe1f543e987af1106582479287230b56580c08a849327a23c1ab04cebd0b3a1aecafc84950ce956e675e95f32bda56e2b01c16b06920d1c0ba9602ac0f100c30356058cba1a22b01c3391e0557e632895f91df5580607880ef1e263becaffc349069657f60848669054957ee2f1860eabf30d241a586490c9e0a940848f12abef0d2c1a38c6905aa2cd2afac2d5170d57962ea95e51ded578e10295e3014957be001800504561fec1474dcf9d7a093411f95ee9abf373c16a8d5eabe70d241a695deabe3323c1688c72abdf3c8477b95ed86920d34a7e55eb83360ccaaf4c65f053d56feadf8ebcabcf01cc05455e586920d342e885d3047a023478755e38f321f429c5c19d2715578632e87210d1d577e0408234abbb16bc1c255db8076044caecd3e70415575e3a487572bab1b2cae486d0aba70ed42da945aaba3191cae7c34d068e0a02ae6c4a728d5572e32b80f708bd571602195c181fe0482adfc34b068e3bfc5a795bf2b821d243ab8f1f0da220d43e793bf2b8a3c1cae4c5af2b8f0f2c1c255c586960d1c5a786b12b860efc1a583471a07340c5a982d11a25570e1d783c928b616d478555c18e921d5c019803f1e0e16bc1c483cb0da156fe1a583471dfe2d3cadec7490eae1b2aaddc67511061f4aadccf21049e3952adbc65d28ed56a626a95a8ab6b0d0436c887c95bb56d4228843915b956d6571843b1bcd43fe01f803b21fd5436333950cab6734542238aa88e0b1b6438255b18782516aad7c1690de2145aaacc7652ab1032606480cb006156b634894c9a9920d62ad5c315044253faad4c12b0d2a1282403c80710ed569e9d7803105260b3295ec08104024af2a62d4c50ac10b1616a81290d2e0b12acbd59725a21af49c255978d721afc9694df3ab2e2ed426b8b908997132c6f955a582ea05dc81244cb89c6132aad1c5fb0e0d568609c84beab3f148c595559d83ce052a6f9d59d1be613945c6559d899a133c5c844cb89c2132c5de535b9a1622f4989841126b5566e2728e148207041c08181d8978f2f1c2668bbe987b14e429d852118794e1e9c39324ab33138c26d8deeab2f138426c8b8aab2b14e429d8533187135c6094812b1ae1564e223842d15f956463b386d70a5a352aac7c34902ba0762a96c0d50c4e54b2ac6c15d05f9562e29a84db28d956263b785fb0dae148c382558783e2519aa9dc2390c5654eaac2d5831c5a10cc0368df6ab07560c587843b1c59560e228843915f9518e31980d7084d484e9098cca99e3488433847ed8fda518c6785581884a035c319945d04d5552e0c893da99e333c43f6954b28c155fe0258120aa971fb4aa5557d85d255f41ab54c783da088418186df02ae531c174957d901a2072abdd5771c39552e70e806d2aed545e0408d9ca8c709bcab954618502503e0f8832f28cd484e2288a929c33552c1bf4cf18fda55cc0368cf09b3b179411c4cf1aaee10fc6fb47ed84fa1fb2585d40f04bd2b261949516903307b4a6347ed99e21fb457e842d15e51fb613d8cf115ae09c43bb86270c8e) (ReplayFast.packedGroup 6 0x4540b580b88ae757fc76e847f0c9e0d8c2c48fef1d82228c77785731e2e19dc450884908c213e49fe8ed90bba368a2b9c8a31dde57fcb278e890b123b7423f864f06c615cc33b8f178dea58622b9c8a1008e3fbc7608751039a368c2ee8ed90106373c2b985169b4720fc0fd87cb0b6e3ba2451c5891fde3b04aff8edd08fe175445180052c9e3a241538ecd0df6091cb228cf39062100c1c148a38b123fbc76085d52bfe3b7423f864f19e63a241538ecd0df6091c33b96451146213c44984611e2e5102679c5892bfe3b7423f864f1b46229c33b86f519e5368e327961c99e70d241a386fb0df232ee76688cbac223b923aed5ff06920d2c1a68347053a557c14f801901d6009c2c4865f047a3b0446583351dba3b4474484810ea20d243ae8749069a0d1c19981a1275a3b943948dcf1db213ec6d18cf3044232eab22c8952c0d5876240884f106211849fa8f1789f20fdc9fe8ed891973bcc76e8ed11d12120401e86491d9a3c5c46596191ddd3c5e37a8677114e02e43d7816b27e5232e24b803d06920d1c37d88871a22348c45383051e2d230e2db8fae915317d4768859b1dd117d6b2095ff06920d2c2fa88a9119600fcb22968d1ce2393424088c32d163a12461c8cb115217d4b22968d1c9a57fc738848101e200fc327820b11861f543e987af11065872b46d5ff1d663fa424080f1007e082c3ea87af106204541c0816b075e3af2b45c65f054a0064010820b0faa20c41c083af00dd5a2600c9687804e02d2b42c5d50c055a0e020968180de59fe00f80b49d7b010475e56758706508430156518cbe0aa414f56458bea039473e562981d65942b0ec1130cea0d2c1a38fe585aa0b5c6ae48cb8bea3eba461c20b0c9e120c07887cd0faa1f4c42487af1106117c9f981130cea19dc0ee87611195221e241864f110d22a62fa88a91f5d089610882250f9522a601f88c32b7222a2461c34b0692557c15396330af6162432493a52bfe3f947388e851cc211fc33b88c30dea185c7404fe586960d24aaf82a72c6603f49d295ff1fca40447c786490cee1bd4461900d2c3315ecb144fef86920d34b0c4fe5808e3fbc023847f09224fdc7f24fef9fde11e49fb90088beb57fc41f81fb06920d2c2db961d06c600fcb3a93a52c6603f4aaf86490b1215ec15388350f9a1f543e987cf0f9620c444193bf2cfe011c41f85b70ea21d241df838106fe17242fa8637023a0674396860f2c8959fe7388e851cba59f623f96798d7619d2b3ad61d007e59e4b3a8e4cacf700fcb1cc8350faa20c4b1c5679ac3a00fc41a87d5106257fcb3d96791ce159ee01f9675906a1f3c9df883f0b6e0efcb3a85c8acf31204b1cc3bf07015876aff8fa306d2399441f85b7050607ec1a4834b069a58e414e955f053e587407580271d3a19242c4803b090608f441a8f2f0f9a21243e584610baa177427c8fb31b9e3e7ab1cce652cf220d4103803b1d3a57cc1539638acf339943e793bf008220fc2db96750b920ebc07283b91f3659de02e806eaceb18dcb39c34d068e0394140567186920d342f29618acdf093c9c943878baa0e1ab36c4fb07b159ae1df837eacd315c430156678b6a18f4b3353e5815214c49f2566787721722b32ce6504823cbab31c6bf0b95598620b83d6acbf17542e98f3f2b7e3f5a9e3c2df2bdd002620b8009278e4f0aae8c75b0e925742b2ece592b7e39b2b2dc5b50b9159662cb85b5077218f42e494f70c05595e9e383d6acab1974a324a8585a22a12a78c20b29e20dfab29cd5705aa36dab28c0f106920d2caff82a50cbe3fbab27c0ef01e23b14aff8edcac9b01cc03a8f2f2b7e3e7ab25c49928c9592641d87c6ac8f0b5416b8c68ac8b40542489004ac87160430b5641ac8216742cd8ed0ac833ebc2d48ee8ac7f067c19c563d856a58cc158563ba77e171ab1ccf2f047e3dfab1bc5ab0d12162430756358aee1604309563386920d2cb18c0fd054958be37e8676ac5b178ca00562b8e421a24b14c5890c2d589e240849709263b747798ee50cba58962d587210d11588601f96210415588e00a8021024158863e793bf2ba5587ea91820aac3b0d241a58fb72bd23d22b0dc2a91efd5866040823cac2f01cc0525615a77e1722adfc349069a54262f7808d04793c961f886029e43541c2e44f1f8baa1f2a78dce152b362e6278bc7af02293c4e2ee83d69e1f2e7c6e0cdc11ae93c1e3c18f038f9a082a70ac499099a38526e0c2d105aa370272ac5991ca93bde2ce950910692c2658484cf14d13a3606381bc94b329641698a5a9cab1944afb4e1f8f1a1f526e7c5e327f920fe41f8e8d1caa3c6c6e78f070096387c203838b1e41387e41f8e8d1b9e3c1c02593d1107e3a346e78f07296639543a8875b0e9216b478f86471e421ca431e8e1f1caa3c6c41f8e8d2b7e1be437f8f0e9d7b01bc059c01f0165373e72a8f1b08023af401f85a91caa3c6c41f8e8d2b7e5854242847909223c5c7898f25055a3c0c6e793930faa20c41bf8ef71e3d585675e9601807e16a4af2d4f3070556e63eb820a9cab3af4adc95e51e0e16a401f93930faa20c472a96009e1f3c0c1568f249cab5794783883f1d1a10141f68e551e1e583e023819d2985579641f8e8d0eb6075c3a48757009652cca5a838b1e4a15e43998f211e3e191c31e95e508160fc472a8f0f2802)))) (q (q (ReplayFast.packedGroup 6 0x6847a983f52bc9106e2d4803f04860fdc44f4287850e16a401f8f4d1d4a03bc2218fdb0486106a221c5a9007e0d241a387231d190a1e041844319e63adc7ad85a9007e3a6c10583630f9a0a1c1988ed9808202e274dc0ef0b5200fc1a483471d1b0ce40b58da3abb20452679c7231a990b6e07b82da97e316a401f9392913f50741c143378e4a0cda221c2430b5200fc20dd39319e61f5216dc65708c104f603d857308363dfc730803f0b52082c3ea883117e23e4c09e8403114904f609e95f31e5904f674d8bf11f2600fc2d48f4704161f4444982430baa581c37a82af0baa090c24b8f9709023e1432e803f0b52082c3e888930fa620243e693d327921f5c1b1883f03f60cf41a583470d1e1a2c2bc86b108863e3c7b08f830b6e0ae403c889f289e0fdc6b087c91a020b6c12d82e105c60f5c3b3865303ca04f4746887e97e300fc2d48f471d36082c3e683632ce23cb415782870902124c24b8f851f162fc47cb4d898e4235f62d5868e850f20fc0fd834906960d346838d0f19a20a1c11244438902124c7c28efb1f15106e2b981c5039a106c72d81a3055e110a6b0c3f70ba6181a221c83f0886357615c8e5c9aab01c411e4d4f847e093472c95ed1d01106e03d857308360abc6aa823f1a9d35562b98f49069257cc4628f2e9aa70ae416d4d4fabe63cba20dc2af083535362d58c838bc6185a5b1c7d510620e0a20dc41b06920d1c5a4cd0f1a320c0c62e441b88363a5424b8f5f09023d3c32e84931ea616a401f820b0fa21f3c44993bf169208fc5b186f50e423d6c5f1c5d52c0d2d8e41f868b0d1e1ac42d58f571eb616dc31e85c6969357cc794441b907e0d241a5834716922d8c240849709262f8c15c841a97c7320c2d4803f06920d1c5f18f79049a174c1fb93930fa2224c3038c5319770c1c62a4c83ace23d0c7998f3b17e316acaf04be39e5656fc7b44b63abe63a425a4c349119708fc462c2df18a501ee2b98ed100f63b2245ac76d0d8222d441283588f271db41ac421d8626320a091c4fb1a8901de0fd8077009e004a03dce51024601ea0aac2ad066d048e0aa812306920d1c10e8e890926232a10ec349068e066c19c415582463b1441f82b906920d2c1a38ecd2be63b0416f8d4d1aaa0c44633412382aa3b1441f82b906920d2c1a3821d1d9a1e4c15782b102461a0c76e8d531ac211e41828ee5033a2fe23c9c83f05720d241a58347083733fc680830318a1048e7668ec506920d2c15782b10d06354c09182df2ce23b0210ec21d1dba1e4c19888c5055a1a0c20d48c5856622a602388a781fe04723c9c21d1dba0d241a387931dca0684199479389263a240238792843b11fc23c8ef30e4a3b920aacec5107e0ae40aa82d716920d2c1a383491a9a57cc63482211d810556358841b008e0874762883f05720554779847f09223b7477280ff27ed1eae1a48347067105560918edd08f23b940ce81550d160ab476687ab05be3b047f788a38af2162434447ab86920d2c1a38d4d1aaa0c4c5f8415586920d2c3928ecd2be60554760444386920d2c1a38cff1a020c145f14123808e3bbc3a88749039a03fc32e846d02463b9428c95bf1d82110c39782ad0f27066c9d8444386920d2c34582ad1d9a1bfc16f8d548247197407f846d008e3bbc0ce850702463b6415683f71d9a0d241a5834717ee35641828d4e88373b1441f82b906920d2c7448481092e124c76e8ef31dca197420d87251d9a0abc67f868d05be15e47f78ec088370d241a3868b2c220aba10ec6b11d8a087420d96271d11106e7628349068e011c20d8ef308fe124476e8ee5033a4ec43c582b0883720fc15c85ab08363b7423c962b1dc9106e2d596711d820d241a5865d0d121c8c766815585be2d8a03dcec5107e0ae4728807b0ace16842d28eef02aa3bca10ed6711d8220fc15c834906960d1c16b8b491a9a08846344155ace23b041a4834702aa0b7c7668723066a0ce4156816b1d1203bc01e87aa82ab0d241a58d5080f73b1441f82b91ca20d241a5834700f63a240aa8d071aba354416b8d7b043a0ab43418ecd060e35f210ecec5069620fc15c8d07008e3bcc15886510cea066c450811d0fee03ac1464155907e0ae41a58b6a80f73b1441f82b91ca203bc01e80e500f6044c60387ad105e0e0c1a58443157d01ee01e80ef107e0ae4728813f028204f4770804102aa01bc1e48ed500ae01ea0aac83f009a017476a85bd1dd20ed43c9407b907e16f41b181fb067a0ec41c08829279e4ecc3fb8783072608741448155082e106c111807b0f891e4e1c0821b0ebb1e4c41945f5842e15ac146457386920d2caff85f511523b447288edd0eba15cc77982ab0cbe0aa474482a52c52120400c80271146039405848a3914616ac744803d038a07340b581a7022a1c843d6882f0706185c2f183ed1db1228e7448ecd2be63b0477785d5048e100c01e8349068e0e0c419882d0f62224c08a86070626221e1868d888ae717d4aff8edd0c9e22a4728875d1da211fc2b996331d120d241a582a5003203ac013803d1b46221c7778dcf09f2118442887b11145221e2fa95ff1dba193c4548e510eba3b4423f85732c663a241a4834b054a00640758027114e19dc37a8347110e231465d4da39dba11fc76c8da3105e0fb49fa4da3807a1eb445148a7807a11fc45387af1147) (q (ReplayFast.packedGroup 6 0x373c7fb8fd908e213ec5d84b838aaa2edc5c18b75060e2f0ab08c55506622edcb06cbc30a6a2ec25dbc5230a3e2eda5aed0030aaa2d7428f8b58ac17031ca8556078aae15645d29607087609f4532560987924fa2b03c5570ab22e9421c8bba90b7216c4154b0b818e188458555e58aaa1564a1294411cfe10448074af98aae1564af28aed085a2be2af2c5570ab210ec2238dfe9cd7125c24090132bb23faa72fce7f2bca39dc72f95e51cee581ca348e6b1cfd51a623995a11ce54fde07f846e9cd739ac2cd93f7111620c4a348380ac0f39fcaf28e4f007a39ac2cd8e77091a0e0441593bf27ee39dc72fc6bf1cbd57de3908548ab43155c2aa95a0abcb51a4af255ef8d9651caaf2ce7f0b3651cc35893f7111a56e472955e1892e12047438e732bb31974a3755cd8346152aad0c0ff08d152a62ab94a92b3f1ac427847d98ca203bc1c08829106620bc3fb87b10fb155c61b89434aa4f1c9ca11547f8d6251caa34c03f1ca551062aa85592837178c1f154058aaa1c9c2a44e6b8aae15641d783b527d239aa9fbc59b0aae1564ae98e6b1cae16dc2e593f5875e4fa602e83a68e0f1d9438353b18de205a417e4d4b8ece1b5c6a550158ba61684b3a46558caa1b6414750098a6a19b4463947f0d81401619394689fdf567c5924fdb8ef61b42369c7770da53e9eaa485c8961313945844f9b8b3257da7cbc2dd04753e2e02b82189f0b01d41fe966c9f0701d42e9960c9e53092c794484f8f3a506a3ffc84f0ffd3dc63a986469ed3117c00683949eb7093c7724f4d88a614747a64f5384964e4a7a7c6e50a253d3628984fb07fa382a7a3c4fb1c153d0e2f286169e7717943094f338b3a4e4a794c17127d24e4a792c5e307cd3c5e2728b969e0f17bc1f44ee58b2e599c75bd50727253abe20594049d4b01d41ff80a49d4313dc748877b0ebd3a6e2a4815f0aa53a662a485531d2b057c28d4e9189ee1a842774e8d8eda513273cc5d30c7a3c9272cc0750ba63962738c6f50aa305ac2a84e6d8baa0924a034e698dce1caa72cc3ff07ad393624c86b109e535763a587431aa31a1c3954d4f8116023417e4cd78d5a5682668c05d075917d607b828f0bea4e4a008ccd10ace081c3e693c90fee0042668c28b2bde1ff43e9820498df0aacab841238246396a1bac5f50415048e6378e61066e39e415685a9007e20fc091965d19a239c432e8375090a39d4ae68e5d1cd20ae42de80570416086c9dc87ce86eb0d241a58d071a1e0a141ba4cd188f203dc1ba41239cf21d440e683cf0a3256dc738847902450cde1568349068e067c19b4c6f9a9e00fc2d493930f9a4f243fb8c6f1cb256fcb2e93d3276620fc3a88749039a1d5c72e82b919a20a342b6856b0c92195c10d8e710016015ca3b8e6909f21464ae683d907ee3a04368962499a320fc006821b0b6e39f2637c83f05be357400847db8cba141ca3b401185160a242b6801104551f66441828f104e0c3433b44438b52088e01f820a827b0d241a39612822701ec2b9813d02263d247328e9d007603bc1118fa708861f643e6964104151f6641f93b30fee0a342b586490cae086c7d180571f36010407284a72d0e519231dc5a70ca2082c14685f58fee1f3210bc5f50f9a082c2b38563051a1f6c10b45f5a7661fdc2fa44438ae60f6e7a4883f050f0ae47b242239cca15cc7a482231d3a0d241a3848f09123edc1438faa84473a7441f834b1eca0ae42214113827a01ec2b9883f069600fc2d481131cb6393407782231cb2397415c820b0f9a4ecc3fb828d0ad6192432b821b1ce2013402b8e6907b639d4246844382822daa1edc349069a0f2425383ab28ca1604013823c8447088c72e883f057231ba1bac83f06920d2c1a68d071a1e110c668422381de16a401f84810926123424b8e711cf239d4742865d1cba20fc15c820b0f9a4ecc3fb93d3051a0a242b6856b042e086c111804d00ae39a41e484a7074e119c20a84f90a0e0f6c736411386920d1c08983751d2a124c24b8f53050e3d7a1bac11319ae0dd431d84931d6518ee0898cd706ea3acc80084972c1640421bac7d906ea3abc0d08e99107e16dc2d4803f0572082c3e693b30fee086c006828d0ca218ea1bac83f0b6e16a401f834b090a3aac74c82b904161f349d987f7042e086c006805705123a8411083c918d60dd463647d98b5200fc249848d092e082c3e693b30c7606847f9883f0b6e3dc415c821b0082013402b8fc501ca0f24037463b907e16a401f820b0fa2224c180834906960d1c19c86f50fb21c943918f71200a0ae412185d50c02319c6348bcb0c760b84679c1e12a4d1f661a3834906721bd48048727202a090c2ea87d899af57cc1a483471d22124c24b8f3b1e860a1e0d09608822716a401f81132c7257cc79f41138226106c7ab41138b5200fcb1c828719ae0c0480885a9007e20fc105865101de1f343ea87d30fee1ebc4188883051a0a3c413811307020e0c33b867505720b0417081dd09ce15143b0817d0d8622bc3de4cd788363aca221c22319ad106e2d4967a850f0a1c20d8e95107e31bc15c8e98883716a401f883f06920d1c20d844301de31bc15c8f790e460ce40b581a1022a3dc43d683f5105e0e0a66bc5a9007e0d8c0fd820f1e0d31be1a4834b069a354466b822118dd110e2d4803f06920d1c7ad87230672) (ReplayFast.packedGroup 6 0x1b241c780771c621e6435d86b91edd38c603b8fff0eaa1d1c36487990d7e3df25d8c4fb099a38c23ccc7991fbe3ffc24295a10aaa3fc4413c4fb1c711e6601c859b0aaa12445db882f110638e42918678871f140c1c7445b8aae0ebc27a438f871e00dc773438fa01656847f3864f00ee16647ea8075104e1e64b1c8fad08fe0fe42ab85550ab238247058dfd0706116c1e9838f1051209ead08fe700ee1d643a385570aaa401c1ff86470c7a385c70984551c191e660fc8ee68a0701dc7c894b30f32140c4138fac941b1c8c7c6438fa7a60d9c1c783d6904f0fe401c80770b3657647f3807506ce155c2aa8559104e38247058dfd141a0e0c22c845b07a620a41c7c7830f9601341c78bb0904f209c1fc95d91fce155c2aa8ca908aa329a413cee7049e090412590071e7a3e342d58e6a8a071e6403a95d90e9e0ff47e5859b00723d3441383bf06fe20cc416879f0a063fb42d5853701523b7c120824b1e6a3e1c735c7231e85209e1fe95d9012239ac4138fec9e9b11e47a64fcb87fa5764048874f038e073c2aa8fa509f63d3429a85371c3630a40d487231f6a32a41278ed2908717943084799abb202447e78fd51f42103c23c87991fba209e0e381cf0aaa382c29185251c223f2c6124799abb23f3c7ea8fa108f2103c4138ca48a07210c3cc85029fb359147e34fcb8e4606a2712c4fb0aaa1564712855b082e59147e14fb19fa6156c7ea4f919d4e3ac4aec8ea90e9e3d34aec8ea908f211c474f95c91d593d662ce8eeb806e4e4a75ac4fb05b539fe9df85c49cd7104c01c8383105220cc41693d30f3e140e4498502976316cca1e8fc6963f197c07e82ab0545209e1278eda8a0701d42e98f8507b2140c1278ede8a0701d49f24077963e209c7fb80770a063ec4aec8feb17863f645d896451f952ec624d8417176138fe2728557099e38d2715d5d7038e073c2aa94b32b992ec62ab855909b6388a413c5031f62572403b450380ee57647f585550a0639ac23c8eb52006209c7c887252845209e77585a9007e01dcaec8feb0a0611e480188271762403c12693930faa20c47f7837e976301dcaec8feb0a0611e4b2790028a0738ac2818bb09c5716a47754bb1904e0e0441987d704163baa5aec0570b7a0e4a413c557075e590c2778ff680ef155c2aa901300ee209c7d895e50b4a2ec47ec900f07ea0fe48018e7f27ea152c2a4816b033a1bd475a803d16ba3fac1b8943528de3d6432494a296bb193c5ae93f2904f01dc4138e7f07e6102c7ec9441201d209e9e29003104e404c3ac874f0e8e1564aa2900f0e52191c37c8e2b087238fa9e2c049071659c2433d46f0af64f4203bc0771f6220547fb87550e8e1b2458f85572b3520562ab8814904f404c2ab88671d6a123c4134e4b90863962433d0130aae56847f58475104f3fdc40ac3cb09dd01de80993f500ee140e01f8eea80ef2c7c03b86b128e613947fb4077a02601dc32785a5070620bc441867480ef4f1480985a5070620bc44188290fee20cc58f8e4b0aae15547f58371286a3d64b0986510f6216941b1882701de19dc33a81dd02a61954147828d0a62140c186812910c6219c40188150f2a0b1403b94fea78b404c2d28383105e220c41987b10aae15549e28feb06e250d47ac86512bde400cad08eb5104e14f433b55efa02620bc44188330f621694af786f50aae15541b894351eb256842a68eb502d6209aaf7d0130aae15541b894351eb2194433886b11c6213c4b1353c5a02616941c188291092193c22e87470eaa57bcb13484b87ee174c42593c5108620bc1ec8003114959d602e943ca7eb125c23f93f51d6959c63a787470aaa15242a581a10e5559b627d86f91c7559162ab85592c895056a0a882eac872c841d98fcaac3b15dcb2154a38aaa5514b0e85490a963ec437a816b0b4a19dca518826ac9f1554afb564580ba0f1c1d356398b5a52d2b15c3f90705589e2aa87470eaa3fdc36484cd1c7150162a59405034558762ab8555092e120c7d88feb071611a600c8468ac27568475a438784920e1ab08c5550ab202342f783eaac1b197c15156078e4a15329fad5a11fd52c862ab855927e92c7e58f86f5164215542a44b1f963e2c84b03874f0e8e15542a585491fde2e6c5cb84551fd651bc32e872b06622d527f7c5550a92152c807874f0e8e2ec47d88bc31fb20ffc73f81a12bae1caa5e1c5550ab20f941f180170af24f425d8d5e507ee3f625d1c7590e8e191c5d18ba7885a10e45ce4ba38ab22c965ca844517512c7e2aa8559163e2e9c2168b9a963f51047ec8b1f2c0e1564ad08b2508aa3faa58fc5550ab251047ec8b1f17862eb41e88ba0963f3ad4a208fd9164215542ac87210e4e404c58f95451f62125c5d88b25972e0f445d14b1f9f223ad40e381cf0aaa156473f81a302e22c7459283d1163d3dde2ab85552ae12f061758332913f00fc44f4bb7881e0e0a5c1c0fd02412d76a5186769643400c3a787470eaa155459086cb17061cb45ae8331176e2f042928b28976f3ddc3a3875516421b2c80986bd28e63fda5c1d003176e400c2aa960c9643400c2aa8b5d17062c847f785250a7a2f0a590c5570aaa1a0c33f946f09e23fac7fb8471176214945904b8396ba400c3a787470aae071c0e785552c223e441af81a9034e0aacad082fb1fd62e0c341872f09e2))) (q (ReplayFast.packedGroup 6 0x3bc222dc07708b61f347998ef088b7116c9d987f70ade01dc0ea87551ef60b3c791849d274a16dc10d82b91eb915be22d95a11fda07543aa800d1ef60b3c791849d274a3d7432b82b90519140e2cd966a88b756847f680771ef6116c1558ef11eba3d6407b86570f9a1fdc14682b91e45116e7bd80770e8e1d5480b86cb0d76405cad08fed28e63fec23a8cbe88330e0c02880550832116c7ca824b1de1116ead08fed00ee116c2aa819f09fa405c327854d0dea3bc42cc8f7b106a1aec67144fd833e1554b03449d9ef601dc3a38755202e1b2c35d8ab48833093c76d824904a20ffc1c180510a3a01dc3ac87470aae156431e86471c26380c20c843b15e22e8c09581e7099e0514a3687b31b7e1fbc139950b19dd116e01b845b1de23b6c22bd6451dae00261dc800887070154028963908ae0e0c22dc03709390e0e2aa95270ade116cad08edf00ee58e42818ecf048a3b0c27e83831dea20bc23f864f110619d435886b928e63b8a27ec5e50e9e073c39085ab09fa184417d8271046d116eb27845a8baf16dc2e4445b849615bc03b96390a0656842aa838308b6549c7cc445b905e220c03b96390a0656842eb8f8708b63d8a2ebc5552a4d15beb1c85551da6092ca938f808a0716742cd8ed2893b00e4769445780a2015422b80772c9e58e4ad0850288af56842aa95f7006e01dc2ce963908ae50741c1445780ee1274b1c8fa51e9603dc32b8f590f9a1fdc1468f0905723d9a1c1c38308ae3f3c23f8fde88af01dc3a385570eaa0fe422b837f0d920ebc2774383880a0e0a24ec4fd1eee58e403b849d0a0715647698ef51dbe3b6c2cd803908fe01d41fc962b196220cc3cf843b0149127627e9639093913f632f82ab1b11127603b859d006e4e4c3e988830faa20c47bb87470eaa1b2c27e84571f9e3dac7ef845b8c9e59f222bc3f9093a0dfc22d845689fb16742ab85551f723e947b3864f0d76332433a449d87f20f041bf445d83da1dcc1ac93bb2935115e7d48fd31ffe3f8c23f962a814755341bf405580ee3a9c02a80a31d3e166c01c83f9076a0dfc41493cf082e2d7474743d3838e073c2aa9404871f155471587250a91028e03b83f3082e0ee42ab85591bfe37541e58ead098637f202acea307a6014475380551d463a3c0fd807506ce01dc3cc859b00720fe4590837f1062028c75c85d308ba1f1c37a864928de3aa422b838e814700e42cd8b2106fe20ac9df88330f3e1e642aa85c9093a15340b5845101451276590859b00720dfc41593bf0f32172c35887211d761ae4a398eac88bb20b444983f90b36174c1eac63d0bfd0e3e0288ea700ee0fe401c859b070620a49e9807507ae20cc3cf85551e9a153a02acea3038e073c04880550346591474f87470eaa3e4402e838f287a3aec2bb858318e50156751805507a7591474f405580ee0f4c75680750b3600e41fc83c106fe20a49e983d90ba6015475c438f80ea0fe401c80770b363ab41e0837f10524f4c1ea882b277e1e6435c84390b89015675680770e8e1d542aa854d0e423aec36486b9091638e2028c09100ee071c0e7850300a23ac475381a5071e117402a83d39f223a8a02acebb1d623a7c248859900722edc41493d307fa01d404881c7039e06942608055082e0f5202ac7990922166401c8bb7105e220c41493cf06ce391c2ab855509f613f47548371286a3a5c0ff86510ade1acc35b87cb0bae0f4c43f8859104e127425083b500aa0e4a413c5570ab2149461847998b6e3a3a2b7c6510ce9117675d8eb11d3e124403b87470eaa155475686c90d72117471c438f9d7601dc3a38755071e3ab436486b9090e38c422ec525186d0e3e1c78ea909f60f2c22e855dac8a3a8a22ec5550ab20ee420b8de4871f51bc2bd95c680a3140c1c7805108ba157440a95a10e8e1d54364855b0aaa3ffc7f1847b104d15761c7850300a21174ad0947f0aae15542ae8fff1fe211c45d8455d80ee1ae47f1847b1c4911767d895a11f9e3f7c23d874f0e8e1024ae385ad0e523f7437c8e1080a30e3c28180770f32568473583630b3600e4207805108ba3f3c7ef84790c9e0e0c41484ff0f9607e476d44ff8b6e3c4222ec40f007201dc2cd807508ba103c01c84791f0a50241c1445d80ee166cad08ff109223e441c18fbf10524f4cb30412d8d62574a028c38f0a061e64735840f007201dc2cd83632b4213042aa85590ada11747248fcf1fe212441c18829105e220c7c88fbf076a04b40288055082e38045ca84ff0a4615743c8939d0f66052a096d5a11f223efc9e78fcf00ea3fc42b7856d0ad21e0c1ca8875025a0f4c429445d8a0611747ef838f1cd601dc2b68f7c9ed315b42b48f689f23155c2ac96089efb103c01c859b08f20e0c41788830cea1aec7b5445d871e140c3cc8e6b081e00e403b859b08f20e0c41493d30e8e155c3aa807509f60f5422e8f7d0d9613d27bec3c9082e3f3222ec56d0a060e3c3cc8e6b08f2103c01c80770b360e0c414884909f6118422e812d27a601d41ea882f1106214e26085550cea1acc35d8b9b0292105c3d9885309453d360b5843b014539ae03b8fa11f7239ac35d8f669e6b16dc7844e6b9f7256847d2847b09f61d1c3aa86cb1c611e661c7850300ee1d1c3aa86c90f323e847dc8fa90d72121c71884fb2b423e92718c5551c711e663aa85030e8e) (q (ReplayFast.packedGroup 6 0x3b7a5d1c05509023b4a02ac0550af616bca378ba31dea120c76f4ba388b201542bd946f0b5e2e8c2d6967117862ef42418f2680ab1164ae38385008a0e2c9c68bc3177201542478477177a576479340558b3a3f4c73b80551ff52ef62ce8e731f9e3fb402ac41700aa34825dcd4751dc63b7c24795d91de92e8e5d1900b09063f9a5d1c49508fa3fc257cc83b0fa920b62e885d318623c4222cc4591e191ec6790820a8abf1c8c30844599d7e2ef4aec887b2c8a3c247c88f1919de0f5424687fd075e166c01e838110564efc4168893105221245de8ba30b0215dc78a80f108b2039472b8f291e0a157c791824f0c7a3abc2e2856d099a117a2afc87b0aae15542f987230c2218dc13f85c50d62157c26684e50ab62f1c5dc8d4b1701116667783d51e2a03c443d96451e123e4478c848d0ffa0ebc2cd803d070220ac9df882d112620cc3eb87b110522ef45d185810aee116472b8f291e0a2be4b088f111a423c8c39186110c6e171435f8f009a43093c73c4af984123be222cc3d501e207e49e9803d0b360d8c43d8c311e220fb46908ef90bba01e43e583d908b22be2690c0812ada05ac08a4cef8ffa0ebcb228f091f223c645de8ba30b020434ad0805107f63c5472b8ebf1e4611cc618803f080618f478890150486093477c8f0519c70204072819b29d52ef63a387551e4e3c347c896451e321b2478486b909162ef2664c03b041532c6241867498e71204b154ba3acea3c320ffc7f703fe1f2c14785d11f2d2c863ac87470c8d17fe41688930bfd21ee2db887b1e322c840288e5717463c54639847308ea3cd4aeb8f2698e716dc780887b1e321afc3aa87470da22ef261bc19d0a952ef671f8bb4976300fc1e0961e97472c84ad083d4964321ec2db8f191e0205043aa87470da21afc2ab8bbd09862ed243dc5b70b6a3e447864879ab423c52429c0fd008e048240ac03f2c3d0fee1ea805100ee1554ad083fb1dbe394c6e794b32c9e3b6c7698ee70b360fd423c837b1052212475a88151d8d209e0408238902b0f549d281d50eaa0b3a2b2c3d500a215923fec5570ab24fa23c3c0470e9e073c07e8b1f006202043c382fc8df311e41fa8f4687f701dc2ce83d52b4201442aa86f9007e397c1058dcf0faa20c41bf83812c9e0fec23c879987da3f5237cc3d500ee52cc2ce95a103aa1d5479a8fa51e120b3c7b393a51e96195c07b82b9051a1fe43fe93b90fa6086c000820a8d6f13342728b5a87f73f9c1fa8fce87ab014403b8e4f07aa3ae41fd83af104e3a7c2aec5ad16410fee0288e4f07aa3ae403b8e8b07f6551474f43fb8aaa373c753859d007e0fb4a7843d580a2393c2aa855910a6157475d86b7176201dc745859d03f21e640288e4f06ce21ec4498815104e3a7c9e28eb10df20fec1ea48159d1607e42ae80770b3a01447278bb10f323aec35b836710f6224c43c93bf07e218f42e285ff102a1be474f93c51d61157674580511c9e01dc5d18c371d3e22547538c73106a00242ae4c738c7a16743cc8f20986f2e8c2ce85550ab200fc41a87d510620dfc1fb88529747209c5d185af1d3d30c62aa855901060faa5d8c5d30baa3a9cb088e9297470ebc4138e9f164301241c448958aaa1564a124853a84a3a9a40ac87b0f8e224c41885ff0cda0dea35bc5570aaa193c3288ea92ae23a5a359c6b306f5159672f96391ccd07f60fe85971e3d0e1e35b8c4080a30144a20838689ff009c00b811c883309140bb80a8870f0e1c27f8e8a870f159427f805100ee106477383870ab63b8a1c3c0772c223b0c20c8ee7070e205476943878826175412480730b2e0d8c01c83871dea568476f8479117234844148833105a0b74424879f11262c7c05486071d8e14c416d4419ac223b0c5e18ed3082200e42cb966b0baa0924039841100721062359d54928b515be1e095b12a920dfa1c3c36309220e1ca1088b88acb3bc427fc05100ee13fc2b286b31d72214c2b795a11fd9214e2db8f228adf15542ac81f90b3a58442b7889510a617441f14895ac2215bc01b859d2819214e1b493c90f96501c32b864f05ba3d7458f9016904f2c841da8ea28d67014427f86b30ac91ade2928e428d6701dc2ea96110ade167475780370b3a22522b2c0512c2213fc7499611006e15bc7a080770d66209c4298f3d0d6e167431e853d0aca225644b87d72cdd214e2aa854a904f1554209854b1e791ade01b859d0aaa15649c987d50fa21e7444980a900e20fac2e88eae8d6705ac01b86b30faa0832359c79d2c2215542ac83e507c601c42bc80a9296a1044798456f849e09047a044ffa882014224ec41716b9116eaa680a888af1fdc14544198aaa12721c1ce7f1055015644793d31cb1014602880550706106422d84ff07fe174c03a845700ee165c2aa856f0dea181c44a879d015205ac2a5456f80a201541c1841908b601dc2cb845709fe01d41ff85550a9a05ac054879f112e39e227fc45700ee116c2cb8edb0ade59bc03b84ff2b423f3c2cb87590e8e155c3ea87cf10624efc02186b31f4259142d795c91f7a0e247e98647075e126c31e8bbb0b8a137c71946b38b2e1044b35456fab423f3c03b85971fbe193c03b87470aae1d542aa8f6b0d961aec9c98cc92b751276419882d0f3e224c0548e710c0d115e01b8edb006e00e422d807708ae3b4a22dc45b006e) (ReplayFast.packedGroup 6 0x50d60958f5c88572cec2158b38a847315416b8b2ea83b043c0bf54098a8e535a54ec42d15395016175823699d710ec2238ceaa7f70a44a0853f583ba1d8429e84e50e0f550438353e5825e12825f6cbed021e351a9e2cbc9021e31729ddc7450ea61b2a9d6c45108722a329d5c3b123994e7e3b285350ac135fe16b82d11afd4e760f78d20a55710d42208ca2a02b04cc2365013a26a45041da915c9bc3009c0ad8de0a01f0a44802500983920b32801c12905853fde28c851302c651927f8c53b1c39128e34a84a29fdf04a40a34fed8b6a3bda719c4cf1c653fae9ed813a9f9f136c2728cbe9f9b04140ec4fcba73e422c83e83f721013efe0b4816108d922ce0a588b30d813ef609c82ce9f6300840374f99a4da495c1da925a9f0f00fc7c34f8b8b7a3e2a7cbc4e519893e569af90d507f24cc279ac1051e693e1ea0e8e38909f00dc42796169aa300dc42780028f87054c3e19568836b4fec1ec418185d60aca0bfc17f035e06020d8c03b272505363a687451aa105260a681b1029105ee0da817a9f07125c44f4e41978a133c7204f819a8210ec5594f7d971236ac16b8ddc9ef70bac19c4f6b9b6a359c1688b8e9ed305849d54f678eda3d727b1c32501713d760f294ee9e4f01fc7934f5b808a01ba782cf05239e10148224f479e8e2f1426d8e3c9eb336fc2168dc49e9b05a417f4afb95f610b45784f4789ca13645d94f4180c212bc1d54f3585da0a8a72fc4e309ca37da6f9ce5f1be502ce00a80b29e53133459f4cc59686133c6624f27831202c23efc7df10761f8a77cc0171df13c8e64f82d719093c7e1698b309e331d143a986850d953c562708b369e23068405b40ab8d764dfa053c0270161000e0558003014d3c3621d8cb29e13057417d4f058806102c81b4f01810202d277ec307190d3aee34b88011d753be600f806e9deb04041504edf808202d2767c1ef03453b1e02e83a89d873e9c1bf475d8eba0dfa75dc8ad0d813ae604482388adf166c2b745f58cae17d275ac3f11f053abe0f495ac9d5b179c1f44ea98b3259e2091c57302453a9e01b8f5a883301cc20c4c73807a31ca5d8c59b17613a8e01b8f289c271d847094e9f8b2e3aba74bc59b2c413a4e3b195a29d1f1d94aad4e8b899a4aaa490c1e31241227e2d4889e8abf16ac2af4e7f807258aa369c3490da52ede01c8bb69cf3165cb334d618b423582735c5971cf1397e27295988a0b055c2824e578a56521a71cc5a91c7108a612482289cab04d41674e498656561a723c1e129b122fe37788be91730d8c45c486983f221a21a9c77306a5390e066944a9c7f15549d64e39807e0dfa718c3b9077e470a715c15d05fd38a62d48493113d08a603985d50451389e28383e89c4b147caa3406583de0192111c59b04453856356955c9c27136480442c38d2e0b0a56ecdef15b938060af8516874f01841d34dff839207040d24def889a112c2198afa9bcb16fc1d4405f80be0762574c43f089a10cc5744de3889a112c21f8af09bc304840d240cb83de032c0ec41d581de075210cc5b70431368e541843b18b5362641f8f751e7e3d5c11f82df05720042091c1231cc934862ac80cd03b133be0f28146924314942b0491f923e24842c94bc78d6238542728b9896a32f9c68c810f16a12ef622a852b22a52ee62f7808d0a8e0fa25d1c62b0b251436045850d07d12c86040823a93ff1dd436448798dce0a4419382fb03920b22433c1f106bd20b60f1817a8f0f078c0be446987e2105c70144598ca20a321fdc5570aaa11a443343958936572a0eac03b1b4504b60cd947880ab389c21d8b02809b11641b2887b03aa1d5402a805107aa395c75f95a103f2167478a812d072a0b3c9d28efd0cae013478483b5177a0fec1058f230f9a20b43e5404d80aa013478c83d500a2395cad08f15025a57241cacf2708fe11ec78493c51e3904b60268f1900aa0f540288e571d7e568478a859d08b204b4793864f072a3c241da8bbd29510e5679395a11e2a1d3c3a38555112a4f14aa28f111e3a3c8c394966c825b3afc2ce8459025a3c241da8bbd2c3d04b602695c91e31015602a8459072a3c241da8bbd0b360e0441593bf009a3c640969472872b01540268f1908b215641dc8bc31e22105c1e58de0809b11641dd8b21009a3c245dc85570ab201441ea8e572b42225478a8f110936105c6f1404d964211641dd887b0b362ef45d1805107aa395c75f81f910f20d942ab849b08e627fc500838110524f3c4248f69072a1f2c026864f0cae3c9c77e82ab0f0d2e8e5de859b164211641dd855700aa0e04417888317463c5424d8de89747155c2aa8ba2977b00fc75f4ba386e250d4aec8efd1caa3c9a590cb2108b20e3426083cc96432c8472b855b1e3a575c9e24b21977a0144086809116420f4c7914b2180a201545e38f1108b2155c2f98ba32bb23c54590849b0c7a38ca5d1c45909821d1c3aa85590d922e8c20b8e28978f1164260838d17860f325dec55b1e392ee6022805508b20eec26087470eaa34e43648def17473c9c35c8f1880ab2ef4aec8ba30b3a11642ab8055091a12045dc8fe280ab2ef4aec8ba30076167402a84591f4a11dc7d4820b28fe1f3c9df859d10f60ee42e54bbd80aa3c245d1859d08b2155c24b848d1ffe2ee6acf9620974701545d18ed3092e3bd25d1cba32bb2))))) (q (q (q (ReplayFast.packedGroup 6 0x1d4c031806900da0394074842b066256649ff94d90e5e053427b8df30e6619fc402890f16521fb408b81872d5e076409d90150b7e3b1c5d1843f13c9243ead182cb2a420aac0d147edab3219fc198814d0e8a1d3439793ff0eb61d643a98b29022e061c0ec813b202a16fc7638ba30fda2db45b38a1c8fdb550448787ec88572c9c3a6874509ee37cc3998f150856561418096ad0e521a1c33f8df3186a51b2b56c3011be659ee28e946cab0b1d343a287530e561cbc0a682af165219fc28e8203059e3ef45d183a72b0a2dcc22296b32d5910ae6f984f70e9a1d143a983272c0e1cac397814d055e19fc2a5820327622e8c3028de50856561697192f125e6425c75391b8a5574b4412791b09f9b0efc1dc929a96531d343a2872b055e19fc7e6442b96520c3c21595852556324a215cfcb1e4653bc2154b29962e3f2cac28c19086a308a58bcb17165130d661a96b52cf610e45d18c230a6e37f2b5ace0d0a6e30aa61ac53b0a66111461a54d9a9b20aacaba524fa136093c8de51bfa13a493c12091bead670c141878c7aad5b2ffcb568bcead630c246c24b7396e62f541818c04962f0b5c58b56af9b5611146da56ad860651b2b55c2212c15280e4fb844514053c8e7918b36ad4f454c23f9136ad1716744274f878b523e1ab43c4391ba92d9e16982d716cd36fe07e811c828709f40a1827900da2c9e593844b2d152c9e6df843f1b69243e16b82d3121d050e13e81430bbe184c78c806d0ea613dc5938fbd0996037c3f682d72d0e112c2228b88ad0f2e7421f8b8e964f1fb427b8b271be6037a44ec89d0c81589e3a287531fe31a0c3654e359c6a133c5da4bd78b6e3bda5b9c30f060a31fa5b6d2c7247a421495091ad0b36213e120884e964f0b5c1698b6c924309048f441438bbe09f43098f1904f21d4c0a1892100da2c9cabb8ff1187d2486b35892116e6581c5eb881896e72ca440c830f29de2d0a593c82310e6526cabb8e5f178924861a883590ee25a9a0a1c06d0eda09e4b35827d0bbe184c3438f190ea6050c180872706ae208c4398b7305ae0b4c5938b6d05960a9c6f987530eda1d3415982cf1f7a0724235851728da2484a3e853b1c152dce78c84e79be65a1a0a1c76d04f259ac343827d0e9a1d143a9872d0a3a050c16b82d3056a2db40869607164e5aac1ab88230f82589ca49817f09ce027c5b956ab861e0c145994b27964e2c6ab13c8730ac1050e343826f04fa589c0668f190afe15ec3a9814309ee037c7de84ca8287050c0748fcd0561050e3b682792cd60d6440f88030f6a03a40a156a989ca2e220a1c26f04fa56ec3ad87591ed20ad415881d9021a0a0c09382c302862db2593c44b164d2db65b2844b16d95a9e61f830f19955a9659b810f192d5616655830f18552fe65fc840107de4b5a5fcd2e707da4b6a594cbf905a22ca27e6cfcd05491a660b186989aff35fcac2564394e62b629adc75b0eb217a411e9643010a0762685c66d09b214d4aac48bd9a164d6c45e8413081e4c5ab51caaf08662aaab50c43b1b5950b602b821a94eb1d84272942c94e729cc53a830d15855a7e1cc84be94e70c1c1898a72ad3b0efc2cd8f869b171b5c6c5569b823a0abab4ccad5088a2b3ab4bc10908d95a5655a8aa905ae295a804d57915d22b6a56bc29120120bea560c451088e36fa55cc04100dd29665608a5905ae0b5455c4ac195ae29a41688ac0ad271bfc18d5691aa0e081ab47c3b52cb52c5e58c82d3162d5a36873803720495a2e2228daa9f9b1d6c3ac81011f993da60b28f68ac870224b21568789ee037ab3ec03f007644d2addc36d2b7559ee222893d0a6e283ab3cc30717f9390672084e5099a2eeab38c65f054156ee1b795bb2cdf03342114d7f888a10e47024b8596da0b4c5c24d5f9afe357ab36cdb51bee0b5c5c7566b83da078c0f38b18accf3954ad35661969e037ab21c5e9047937ae29285371bd5589e2bb9626a95312dca54521b8b6e486ab15c2d716a53d667ac8439088a36eab13c5790c6956ee2c295baac43179c1f3407f80fe01f40ec561f809202c2b09c5e90471582604481d8a91b114ca464baf899a2ebab03c29120124012afbc015003e02e2af8c76109ca14e42b0417b821e150c3b284db02f53a3e36c830b1d1d57be00f83a8a7db14940a993ec915b0dc4ad78a4a900b17a411b480180b604ea3dbc2c3100a200443987b7115a231c0a384950d81579666883ccab9b1134a3f55cba762152aad8cbc9060a314aa6cc15d2b613ae617c8eb905f53f3ea6c8fcf168556ee2c58634ab631d34192958d2b36068a709c1e71c2556b60ae832505220beaad1c2030595566e2f4882682f707742b0886f10da1ed43dd817b028d56663a6874506621caaab8c5df0c252e8e3178ba2aabb0a5c17d555b97aa0c4c666554da2ae11cc89d5547803a00ac05c4f158eb61d649ed811c997f139c64f8b4309ba32fa273cf1509ce137c64b5541a5924a842089084aa4f011c08e550b8e8a1d4c33e86caa9ff32141688c6a896f0dc41b684b6a9df591caf854d989b23f3c59e490d921624342c9497992ee25e42c953c589b6079c08794af28f92cbe9e28b2ea953186425e54a38cba1a32a43c15f08d951fe5468433151151d6194872aa8df104c8535015897a405425b545b810a08e2a1ed4650a3520b60a887bb1059) (ReplayFast.packedGroup 6 0x5e9e07884830c9e118293fc03f007a4372883d27f221211fc883527f892e120493f57a58a7a078caac48618a525222429d57502ba517c42981a690ab218442a5525869a18c43af54c583c653120b3c1672a495d3e020974eaf471c8c30b57a18dd25dcc28c579f89ee13c41cc9780af3b5044ac293eeaf035e04213579b8b56183abccc65b0cba3802bcac16927c611acbca579782d25e5637882faaf275dc41e657918b56191abc7c88f2d095e361df94f0af1715fc2c88688af1309e453b578785520d7abb9c36f0b565dcabc2d7390cba19640e984baa86f1d143a19436aa4b058c0184355aa4a0d52bc1c42108461d4cbc0c1d1097d5dfe372851aaaa31084211874d2aa15df675a820ca7c705a49f146ed865a0d7a374c6e90dda164abbdc6270fc15de60668426aeef0ebc27b5775803600b408e57738bc6164abb8c04527a15dbe321875eab870f24ae1576d81ca5a0abb5c6272ed31dec32357678ad61712bb2c02102395d8e1e58732aec30f1c399575f8792558abaec0e51e215d6e07280b6aeb30204a185757810650c2a61c04729855d56041804701695d4e04180b4aea31944145574f810600c2ba6c07d01061f82ba5c0ff0061530e0cd94c2aaf30b542e554718cae0a32804c479113d180631394711b39115e37d859f0c01004615c820500221f342b684569bab4024abc843b1ba95d2640295090fc15d1e33d868117455d161a586a30ebd3c1e0468f06ae870cc439857418d421b2ab9fc01b005202d2858d0a721620ed4865573d9362269c3368ab4ae771994330875eae73196c32c875eae6f1b9c17f573586220d5a7b7c1e906060d5a7b6cf6f1eda0762b99c69f0d3a164a0a3c77303d654f40a357318eea5cbe74886ca96431794590572d8efa5c92b95c77b29421a7433d86caae531a84a1bc399286e074421352cba9764b2ab93c12b0d2a1db41ac881f0f6a215c4578cef2b52120c36044a3825613542515581ab020a02b92c32b10cd5c8e3bc8ff0ae430f7c214571f8732518ab8ec2d725955c6e72e84051ec95c6671f8591005a5192b8bc4b300c20eaab8ac3252b195c4e2c0858908da00841d457118b821d7ab87c5ad07115c360f48356a7cf00ec10593e7022153760f494dd01b95c2e32e8466add35ba499957099a260c4469757078db206baabec5770b021842a66c247237932ee6298cbb18c91fc60ef8315012e1f0a174c04b0e6506ce5909707047506be18182210ee218740d7825f036606dcabe41af8fe21fbc406881b05d206bca66404d809a01dab83c0890351387e70f8204ae0b1dbc3b28dd0ae0714dc28f8c3a9f9b3f3495283b125593a2e28f8e8aad7f16a4b5f48a9833a22a261ac5f3186910ae373842a9f7b1a8c7de500385aa400aa04c6e528115c063568fbcaaeb0ca4aba4f97855e1c8c1594f298e4e1c8415a4cc5998a3e5c79450bfa17e100c20583f121455bfeb7f8403081641f2b7fd2a7080a422ab7ec24f22f555063b58560a6a30fc494e51bfa64a43241fc93509c6b00dcaa04bafa75238d42728bae99735b7c8df4b3d967a133c65c4b3f8986136c59f5061a0c2093c124917ea0c341841219036adf7328c21c8caaadf3290c523845514755b7eb7c96dea62f321cb598bcea4db47cc93690d4a17f42fc1f98405262d42fe85683ed217d5be61288247049a40bab6fd6df206a090c82f56df849e5b7ab7bc44b087e10cc70156f5a5e20efc96c56f380ba3792b78c8c9293212342399158addf46f484d824124995bb6a3b8547114d460e1d883bf25c9419e0a594bb06a140f6b6790672306091481e847f208d419e125823f20ce11fc83854f18b5200fca7850a589064292b75c3ed20755b766de830f18495b3eb6e96ceadd34dc42409168adbb08fc1259060a9cf193c892484ba9ce212c87754e788fe125c87246798b4a00f424b94a70cf138cea7396dc977738cc5d984c3177538ce26d8e32adcf0a44a4256e599ae13c2b71cc97167a134c65c56e1a366422c1209242adbf0924128917ca9cf539c8c28249207d5b7693390cd048247b2b6dc40b07e242e2b6cc11d05655b5e34184f6ad0f5a1c6ed4f1380f23c4ab6ac47709124dbab69c48f090e11d48a956d196e63232b67d17f048a40dab66d097237209049245183a31a45fc23f9182a93f527c79256cb8b5a55c2a91cbf10b5200fca9156c98b4a47d2b63d10d223a11fc88956c581e2120460356c3856a36fc15856c18b3a4e12b5fc5a10b3647ca8efc3ed0806477ab5ec59d0b4616a499856bb807e3bdab5cd6b9092e120496156b9a552120c94f545180ae07ec03c9450909712048f342db90960b6ab5bc64f0ced5abe8e390e309064742b56c76f27895aa634396a8829b1d343a2872b029a5aa633f94809407280cb4bc43f08962862b13c42d1bcd578eb548ddc96d30b4c5b4526d848249b2a73c24329cd56ee11f92f2ab3300f424b9446ab0b19a4b4b554180e60904af154d980da13da78fc5a304153c569858b5d242d356e2d4884e98f30abc39282b2986b1684a1c4bfda46a090c8d24b299652302c64283091b052db6a778b348287589c0a14b438a4a382a594cb29061e0c1463c4b29979a0c0c5fe414384fa09bcadd80e30285243e16a8d5a8fdb53bc78f8b4288570c9c17e414384fa09bc13c814301b61d6c3a687590e8a)) (q (ReplayFast.packedGroup 6 0x178c1f44bdba5ba0ee496a4123824639425e5cfeb03b12db62c6857f0c2d2cc63a584be965b257483e83ed2101257620283f32539255e822823f20dd230e2018c309157094481947f98ff232bc1838c7a8ff30c441818d9e8fdb1fb45b647c98b52167495247b98b365b223cac4730916431a39fc40b0806429a37bc3f326bd1b7601b85c7849e5df22ddd6db219a0fcc9aa45678b1615f430743db990e32b416b8b3886eb328c21a8caa862f080413542d9849e1ff214ec6a305990a1e14982c8850b547c0d140f3a0c2495c8e782412159003e01b82050f9a4f2411482590baa168c3e888930fee4ecc3eb81fb109e5a140ef876301e6086c00780531d621f22079c56b0b760a3443f80f3037908963b3876105b1028618d80a1062e1bdc0f4944c82db3b441a5829d044a05b4143964d006e0dd474e82851e921fe46284285907e0d2c14243759da20a1c01b964d044a05b414e883f06920d2caaf8f49050b0dd462881fb050a083c4ab8e1e86eb0d346224287844a05b414e8349068e39942b981132be63d2479782df2bd63dfa112c29d1da21d440e6834b069a3b941ba8f7f1cca044c0cd95f3050e3cbc12182211f662f6c671813d1f5614642928cd882db0a74768883f067a0d2c1a68347044a3d241ed8c4718d205b473281132be6043479782df05c209647bf82ad03363edc5e585a70ca2078410381790f9a1ee43fb879101e60a320b6ced1006e08143e693b302da00341ed88c3107d05b63e687f71da200dcb26834706960f6c634895d069a311c1128f49053a20fc0fd833d051a1e0c22c85670ad61b7432980c500a63edc7b28faf0b8e3cbc16f816d1efe0ab474e45c79da200dc1a4945d2bda3e7c75a8fb282db1f3c9df87d310120b8412d816d1aa6171c09f8771289905b63b696470e7e4f9c0b6879487b70f6c112c29d1da220fc0fd834906960d341a395fd0ae63e8c01b836911563a74153963305563d947bf86490b123edc11b85a7040a3cbc3e687d311062cb4598822518912cc618382d30ce52cb61a5834718d20c1c3399647166122ae1a583492bfa3e8c7688573068e03c4b208f65165a53bc9f388ab02e2586c7db4b2d86961fe41a38c69053a1d243ab86cb05521a0c7bf830718e91fe61a583492bfa3e8c1b48ed1107e15cc01b964d01e207ec1a68347040a1f343c1820f18923d941688b2c853b0a741a48287068e31dc7b282d116650a1e41f83750ae60a1c7a4429d86920d2c63383750ae6044c14e8f4886eb3b44048824f2cca57b47d9429d853a0d2c1a48c671dca3dfc768883f06ea0ab41448fb70ff218ec9dc80011187230c10d437586960d2467f429d86960d246338ee51efe0a741ba8f48853b03ac1a4834b2bfa0a741538fa301e23a721baced1000a0d241a580ef1d3a33fc1568fb70b4e0dd4ba84ee59da2093411f8fb32bda3cba758c653289939ee2d19669041935361688b4098db31b464382d31959338e73294c302251fb61a787ec9863101420090d2941b039455c47fd8ffa457c994848126d11ff6aa6848d08ee4c823ccc5d50c0d1e36612853d1c210d9e1bd92211d5107fe2db82b90b9622149d987f70436003414640099dce1e347d68fd900ee16743cc81ff0ab200241d787fd088a5bea004c07706ce1e347d688951faa07fc2ae900700123b923ccca0d0c6e1e6403b87fd86ce1e347d688951faa07fc43d85c9110a22349e787d727260004b228fc7082e21d23ccc3670f1a3eb43ac8747075e1574323478d8b5200fc1b381ff0aaa156403b93930faa20c43c6837f284a1e623c6c3af076a1ff47e3436786ce3eb43c68bc31fa91e363c68a0d8b3a01da3c6ce7b00ea0d9c7d6803703fe07e49c987d52c8a3f1c1b280512f521e3402b804c86cf39ec01b81ff0b524e4c3ea8831141a39fc1b38fd4941b283480595d91fce12040284a0d892e11fcbd68eb086cf22e4a20900683ff07fc7e396750b020d9c7ea8c312c2239ec1208f3c86cf338c1b38fac83ff3c0c6718fad007e07fc03b804d00ae3d5479e8243141a401c6a68f1c9eab013402b80771e06338c7d6803f2c223c767ea83ed082e140c9fc88749e07338c7d68e23877e01da671cce303fe01dc1e195c91fe9338e0ff8ce3200e093412782431f1a39ec79e8081112a3f54aec8fe70aae1564b2295c91db23f1c7fa819b082e126c75884771c45338e0ff95d91fce0da40fc95451cf600dc120824b1e7a3e34b0885e50abe3f5431b8077009a014403a859d10f61724bd488851eaa1e0a0ffc1ff1e7a090c12090071cf615546e78fd506ce3eb42ae900b0e8e1d542ac80e5078e0f2c7e380771fea1b2420b86b92b2638121b3c5570ab20fb4a7883af07624fa47e341ffa016169cb088fd519c600ec0ff8e7b00ea0d9c7d6849729e639fa1b3c03b2f52169c0fc8f032c223f541b387831e3a3d5602b8fd883ff402c67197a91ee658447ea83672f56169c04097b11eaa5eccbd781feaf6700ec2d38f02af63020401d96111faa0d9cbd585a703f20bac11d85d12f5e1f2c78157af90f601dabd6d5a11fcd338e7b98eb100a2338c73d4f73a016169c7c6824b049a39ec803951704ae3c7403b887b2f5a3dcc35d93d71ded5eb61d783bf0aba3eb2506c243047e283480357a981e203bcbd457ab8ca2193cbd4cf551eee3f9a383c7650e0d) (q (ReplayFast.packedGroup 6 0xb6e1f682da85c347bc8dc82ad21cd0b6e20290b884b32ecc5bf422b87c21f82114c5a91029089e390979a844b10ec5d442158ca207fa109c5072b09084637782fe841f16dcb31416f84ae3e2a0aac08d0bde08e209fd73b08d904f642484608223141c23640f582a20c340be40a98a621f0a050c23501a25d22029c5790b121a3a027c2d12a39004e6888d2306063192008c34b068e1fb2007c00f1cea3b840098ff92bda3cdc120801080273b840078e75049e0042007c00f0023074c0eb8749038a07341a58757068e3db436887ec801f57cc79b8ee1001e05b412195451ff1003e1b9804f0022003c73a8113055a014a007cee1001e3fe400895ed1e6e09042d4803f27261f54418879d0f9a4f4c027801307f23c4cb0b843706fd004e39185ab19063f42008c04f1dc2004c7a8803f0b52003c7fc8f8900220284088824b27261f343fb93c900e60b7c11585f5289e15b47f08fd1051e197428380eb08d9004677080131ea23e240078ff9007e20fc0e981d7038a07341a68e752a2e3cdc16f823f00223db2050cff31dc2013c01f85a90ea20734125840f2726402471487d51fc23aac3ce95b708321464adf8f36809f3b840098f51007e16a40078ff9107e0cf47fe8651015204f47c4824b1e921f343e993c90fee220c40b804f0dea19cc088865105be3944a038227051e0c6c18c82bf058217642ed825901ea05bc746404f8496013c0078ff901420446af68f36814316a401f8f490faa20c40888ff30fa6205c3ce87cd0fee4f2412580131ea2194441f833d00e60b7c7289407044e513c14782bf058217642ed82591fa203d40508f7f0aa104f67fe803f0b52003c7fc8349068e57b479b824127261f5441881111fe61c9c09e84972c7e3aaa09ec00f1ff257b479b8241009d04462488bb681533b8401f85a9001e3fe41b98e75022602a47c4813d29863fcc7e8844309220fd45b140a9801e3fe41a695171e6e004c7a88651007e16a411f886505be1f343e985f52792220c7f0944f1fa2178c6e78efb1efe58bc7f9405386920d1caf5404f880a227a009c01306e615cc0078ff903a6075c3a481c5039a0d2c3ab83472bda3cdc7b686cd04821fb2009d5ff1fc20dcc2b985a906920d2c3358b1f0cbe3aac14f962909020aa47518f88801f0dcc1a484591ffa003c7a895ff0ae62c7c7708fe108223aac1278481113d003e770800f27921f340098f370b4200fca0f400f9dc2003c04880131e6e16841b9803f0486044c9c987d3102e013c0b5819b033a3e247f982df2d25013e0098f370486168401f93930fa2224c007809106e6044c22c8ffd17c6090c37a804f1f120b7c37f85f5289e3fcc7f087db1fa1013e1a4834702a9003e0098f371cea3b840398249007210442ea85a1107e074c0eb833d038a0734a0693c91cda08a417082e304b60834a6987d50f3a02a47b682b9001d004e00980392be639d2009c0131f120d341a495091fa20fdc22c8ffd0b42013caf98e751dc201d412885d3041a534c3e687d527a61e741ec80a909f20c34adb85f51fc1013e0098f89069a0d24a848fd11d5657cc1fb85a11cea094403a817101521e743ea93931dc1004e1a683492a123f441fb84591ffa16841b1883f03f60d2caf98e75007201d416d8eab01de004c3d587251fe605cc2498bdd17ee39fc10794bc802711647fe834d069254247e8883f2be639d416d8eab00260c040e981d7067a07140e6816b034a1c947b682b9066e013c1278ee0809f0ae4077807500720fdc2e985a106c607ec05487970f361e7c3fb93d30f961e0c3d68809112e0a241ec8e590db6194c029804f022235840ab8621027e0894a264013869a0d24a8482db1d5603bcaf98e7506023f441fb84591ffa20fc2de8fc104221c94009821504260cda009c34d069254247e8807500720fdc2e985a106c620fc0fd80131066211c639837f07b239647f083af09f21054b898236866f14741a4834b069a0d1c6698cdd19aa1b640f6955884233aac73a883f038a07341a5834d034a3fcc0b98bdd04222fda16dcfd108b23ff43a881cd066e14647f995b71fc213ec23c82da88b30d241a68ee108b23cdca8495f31fa21b7473a44599dc200fc45c84971d5612447f9847f1fc257fc7a886510b420d8c41f81fb067a175412193930f9a1f543e887f70f961e7444985b91f1a1164ba880f505c622a473a84112bce003c3034f8d907e074c0eb81c5039a0ae47b648b99f1a3cdcaf98e75117220cc3eb820d1dc13e362018ee10486227a7bfc47f09223f842838ff29ee7155ca884f65aa1a0a92679c09f19e50b960a882e49eab4f6c0904f5385da0a927a4c5a71ea53c7623c8f1c9e7b07bc0d34f2f9abe2f1278ec5a9176d2e9e021974a964b2e9c5924f0383920bea773c76702a614c46794ee58dd65572768c5770b061a3a758c77d10cd2ece5d9827914c52ece13d8bb29d3b057ca048547034e5d540d44bb388a22eca732c235010a5822728c65105be0a2a70fc6830d9d367e35186d08dbb168c36e4d53ad725b1a623cc4721b2100c8574cff879654fa4f3c9e713ca00c248cc919122e00c2671cab505ae2d520a4c14919b30794a9e4c7786d6159c85f4c758812101c8564c6981ee51c2633c59d040d31261f984052389311e202840b26693116202840b26612be657c8b5c9863) (ReplayFast.packedGroup 6 0x1a5451a52c383ce57c27fcc77f2e493f662be858b06d60dbc30b8fd89f5f0c34a484a2786da0dc44dd8cd7144d31de1b68371025604a47fc4a358d2e3fe24c6c36d06e2260466b898c94030db41b886950d2e3eba4fed71d11d9247e23b931c923b11c4899485b86da0dbc21c966f13f11eae1898ee68b0b1eac245847325850a3e32b828e89bb216c1be44c587864c2213ac4c504e9134e1b78c76898b13742698915098a2472269c4c909a627f226ec4c1244109d613a8a350982163c2be858b0b0a247c26e922114012496188896c896f11442238fd5143509d699084c1096e249426d8274a643139426c891ca62346d4922824121194c160e7875e9e6f093c8dc4e7586d60dc473a8f3708fa124c98d5149849e421273ac36b06de0dc489a914922a2456c27d84791ce91fee35182ca851f03dc16f828f0ff6513a97cc15d05ed4b8e97183b525e14a761d892f885b74a7416d83b106da4be61df933ea53b0b6c1b5836d24af4c141dc9326a3b347241d891d29ceb28e47a78a3d1cea29028dfd325267a0ed49ba506186d60dbc830932aa17346fc85c931107fa429a4b4c76527d924367d689a285b724341b6836f05b647648e9841712d23eb47ea88d908a225d216dc02b003a0dbc5f887d5106238e416d80b51f5a10b44b4522186d60db41e6490d86d647241b5890d0b3a4c9a486c36b242a0dac1b693050b7a163c2be858b0b0a081c3e687cf264e4a8448693b3277e55e480a50b987ea103c85c4f0385220b2c164874b1e05430e1f694f0a0c3433c1fc9356a08b0dac1b78371262211fc9a550158b7a50b2805c36b06e252649959009a2c212049b550078d963ff63a5872a9ff3272466b8a449feb10ec2238fd514153fce7ea88f7085a23ca7dbc51d0a7a148c7db4feb86860d144c04fe784f623b27d6c36d06de59ba4f9c36f06e25dfa4f5c4c12de123b67d689f31faa27ac21d827d11d93f8630b90be9f5b3f841b6836f08723eb27f0c45111d9395e29e81e30eca130c72b95290ac13f66aa390be9fab0db41b78ea29f5b59bc4f54fab9f563eb44a94f9f84de3e7a7e8c36b06de42fca098a1a9353184c85f40a9936226a43b185fb062a02a27e3c1bf06bd0b1640182c49f8323e429b851f1f6f235451e88fe9f6728cc2168a229f3f09b47cf4faf9266335c4a34fad8a4a292a7a7c36f06e23d3a7d5c53d0a46252273ac53d0a6a251249dce7512753e8e27584b78d4212da7cfc27111da3e344f5843d13e53e36319836d06de035c2144f89839207040d34f7fa6da12048b14f6da6ca4c9423f93789d773aec97c924b048646ea75dcebb277a47c279bc36b06e24d94992848122b53aee11f824d24d139d61d78025003a01ba51ec15f2aad27be29f8527149506ce0d98944934f1d3421441b3836605744ea836b06de28f44f78a11134e25b251ec36d06de28f447c8e7508762894751c627084139d651e8ea311f128f613f8a3b088a28424d3c30317f10f4680286e705561cb20d9c9a7123a06cc13a83d113aa403c80289bd1c9227bc79b8e750ee628f273ac6e70afa162c73a8730947b19ac3418a3d1d763dfa1e8c9a703660f4472489ee87a3555c51c83d11e93148450843d18ee6555c51c86df02ae0d044d3891d04ea06cc0f38f490ac221ac43b885f0f222094a7283d1028623e47b7896c84eb13942678275147a1a8451a4f4986da0dc4094812b1d190f461b6836f017a10a451283d1142109d626084cf096e28d20d9c9a7123a555c51c858f06da29042918f4913aa06cc51e972d13de0c1ca3684c1099e28d4350901483673d244ea955714722904291891d03ce1394aa08877104a06cc4f7830705ae0d4a0d9c86d113207c47a489d52aae28e452085230b1625b40d9830b2b12492c51d822104ea262a7a4c9a71e9227bc7b6802b0b1609b411c4f7f85060a4480189bc9edb0bf43a097249e93555c51c8a410a463d227a8c02b003a02d27a4ca410afa162c4b68a110c2e0c442fe92f89e6f269c16b82d1147a26f4786c6a31dc30a441654eab85220a72751c45114753a364de8cd7146939fe13882389ceb1cb43bb86129cdb58349f88105024905660ac8117034d201e0f38a75100e400a0c0c181056939a61838d0a9cb316ac3094e518ebe143c09f4d9f8e361c3c3af4d1189c213945a94d098d0a1b3a66ec2cf0b821ab477f4cd58e225872669c1510a760c2404f94c498e740342088e7c8e0b0c1c3824c338a4214ec2998c32988b022c1f54bed8b821a8477f4be38c4e5bca5eec5df0bc21d7a5dbc4010812429a5d9c4e502520b54ace4a7b88a229ea5d4cbed16bd2dfe3ba86d096c71a142d84a9d9e1a2a4245ccd0916be0b4468f4897a392478424090e6826704cc22c48658ea61d14368422b81a208aa423d6bd2d7e473c2cb91cc902b19ec34085929013111c55947cba3d61aec8f740ab81564dea3e1c77d1b3d1eb63bc8e688f574a7c23a92a88f3744f424391368f2b1e54861847f219d1e5e11c82350dff17b417d46db86f616dc7d3465d8b821a841d645db880a00e41bf45d98816413a2a8cc450aa24352230c40308c116e601c954e8aa3311420190aa8a9f529c33b446187e24c5222cc6a1097510de89c848f2665106634c854e87c333ac54e43d9880a422219ec40520650cde2cd85b71d850c668d886b92369)))) (q (q (ReplayFast.packedGroup 6 0x1a2407b8905005e00741b6836f06e219b424189e127c6292c22a8a452f0628cc08e91308367163c2be868901ee24141b5836f06e206cc98793190cda11ec24189e127c6292c16dc455148a0db41b88cd7139209d4494898703ce31dc16a94ae836702e407b836f06e206cc162d3e313a106ce2c7857d0d120dbc0d98371269e11e42a4835284ef1a5c4a041b384ee163c2be8689120a09d41b6836f06e219b43378491208a11fc1a9933703660ec42ed892909e220a424c8cd7130e4f3c4e4886f0fc60b1213bc02f003a0dbc1b8827708fe125c08e914684ef163c2be8689005e00741b78371269e120408e914e83670dbc1b8847f200502e60d9827705b6163c2be868901723f5407b890506d60dbc1b883d127c615247d983530cda0fb4997427781723f5407b836f06e20d841e893e30a962b24746802b0b1609dc11c43d1885a274a1bbc40508fe43021b0c36b06de2d841b080b90eee3f5407b8447085a274c47b837707da42a4aa3832902ba07bc42983d11e790dde05c8fd5085a03dc4e98361036600bc2be801d1c860d4c637957502390d8629981b286a70dac1b7837126264d3423f935c86831a5c16986c0817302e42168a2f1f5a12dc48140b9817215f42c5836b06de26a205cc02b003a02e407b83411ea20db41b7966f0056162c1a9953715910d4e21789d2868306cc482858f0afa0dac1b786890ace0d0433685f926c60fb499a4341805600741b6836f09a610bc519966f01690b6e460853f06a6254a13fd2b5210d08f63a5872c836706cc4b6890504fe1db411e8a4106e20dbc07b89d527c628e4015858b05b6251473f8ac885b7054c297830f19e509fe476827f11f23f54518423d86de00ac1b5801d0dea06cc11e88ed04fe0ddc05a90be847b03dc4ea8a1f120a1d841b081b31faa289411e843111f108f619f8fd5144a0dc41b793e3147214b436b82771316188443e88bb124a55a20d9ca3b06da0dbc2178a1281ef03dc381894505b624141a087610b1e15f4282868904ea14e411e973d06c20de4476832b03661524289874110cd0de6382947b293508f61b5823d06c20ddc99a423d87da08f41b0c5fd12d908f61b7837726c503de16d83410b1e15f4282868905ba2414017802b0b160d841b5836d06de0dc4336853f07ee0a944318f9f047a03dc482834110c623b428285490aa6144c3a0972505b614142a98341120a19b42c7857d0d1226621bbc57d0b16185a07bd35d26de4cbc9a2928524d6489c32b80f706ee0de42de85dd28a126662be858b06d60dbc7f0802f06d60dc40d0938b225e0c2c4ac43f785b60d0429f89050cda163c2be85050d1200bc1b5801d06e20fdc4cc8a3d13730474976499986da0dc466b82db06822414336858f0afa1414344855309e209d4830819d20150fde16d83410a7e2414336858f0afa1414344858b06d60dbc4cc935d265e0fdc30b9382933314142a449678be6191a16dc341120a0db41b88a1105b6335c526896685b70d044828a110cda09d401780250056007427882db1231259e0178025005600741b6837119ae26e448c894185aa384a431c6d903da39a2430d33110aa218216dce8f05b50d062828a230a0a0db41b8834119ae29143818953120a29041a989411496522422a886310ae56a449449418a0a25021a9c51d147a27ba1a0c3530a0a1c0c4a98967120a28d4520834106da0dbc3b589f31496147c4c3886b10fa186c4cc84211465266631089991f3e0c0c4be49f38a0a27ca1a9c50506a627ce5118941928210b451949418a0a1c0c4a9836f06e23a543a6836d08410d4e2828a4b13921c0c4a98967120a28d452083410ed6147c4c3886b10ee21f44a088251f3e0b4c1a94941928226624c3c8c703ce24a24b3c36f06e21b5436f8e9514952506310861d14663f54528493faf0628ca381c5050e061b6449f8a228e07141438188c1918215142a08a409183288c2a18a108e071414482893f144628443b0830d0cda1c0c45d88c1101620947238f9f130e56ac4b3493f82d614147ec48f3a11e0fd48494505927e23cc2828f4f0a3a09d413c88ed060a51b249fc50513e60dc471f893f03960db41b7842d08462502479c50506e238fc479893f088e2352479c50513e6072c66988f306da0dbc21d842314153a36223842d11ed334e482876b04ea111c66988d89c870dac1b7837126264d34240914a946310c45124a1f920a0db41b88a3094272894b37844911f1141650f8505142e284c22388fe94270db4721842d1451141650f8fe71e9209d4a4d886b10be284c2828fd52641284e7a4890504ea0db41b88a111d16284c66b8e8d13713d2628f8f48a643241413a8a251d164c82998c45527c94c865138e8d85a61172518c6950d2e3a3250fca31143e4c2650d8e9b88a223ca526c6971371287e482836d06de0dc42168a1f088a28ec5238e8b2f06290a518cfad143e10b421c8a1a943f28bc2228a0a920b241450f836d149a390c2168a30920b24142238a1e8a270dbc1b8851b1d36144a526ca4d08a2241421c8fad146144c620b836b06da451423f9130a007125c85b819d228d24de228894c925b23bc21d845113f23f54502415790de200c43588d52612055c3c880c1017e25047c6892c82af053c0ab8937200a403c141900312654c2619f83451f3e24b251ac36d06e2) (q (ReplayFast.packedGroup 6 0xdac1b790bf143610e450540a9815202e42c7802f018223b416881db0ff6053c15141db83b63f54ac043619f4602e20a7c02b0b1608ec05c84b70ff607240e081d1029e1d1413580bc829f02e4351821f06da0dbc3658b1f0552108c215836112da053c4be436188560c0c1b08ff51fe50d8613a857d0b1618441b0967b034d10ae474843b13a5030605480b90b1e00bc3be80c10d4612dc3fd86cb03825e1c15140c1815200bc2c782a504ee09ec06088e086c300ac00e80b11fa109de13d80b90efa00bc015858b06d600741b79725023a02c415982af0abe42fc984421f8eea3fc20edc9bb087623920a7c3072b1503de3a6872c817b1df43bd8280815302a416880bd01ee266c0ed88e504ee26041b0837106de4f8c4e081e5067e0b7405c8275137a389428f886f10d651b442b87ef10be488427589bf025611543c884a1093e053c39c873d0a0222c412f9015043e1f7421587e513920c44a2742779f1a26ec13b8271138909de21e88e483b702a416880f703b609f44e241db9f5a10e44dd40f781ee076c4708fad13462384219806d133d03de21d81db13463f54060c451135902f605482d1017202f47c680f7018213ec4dd40f781520b4405e80f704de239207bc0b91e1a02a416880bd04de238205ec36f01720db407b86a3017a09dcb03897f11c2031cb3789a2817b02f405c802b0b160db41b780bf018225fc4c48eab0522141213bc0f704ee134a282c1c908521d34a7044fb9e1a268a269c0b91e1a26c213bc0f704ee02e435180bd04ea0db41b788dd11c23edca3680c7060223dc4d38ad684ef03dc0db837106de4f8c13a8277131e2634291949b10d6217ca5b8455131509de063890d03b73c3405c40f786da0dbc4c080bf018e2394b3789ba81530dc41b793e305ba02e413a8f9f11da1df41fb815701ee02a41af8fab03b607cc4a284fb09a614144848277036609ec43688d91206226418a95888a0b02fc13d8451132d13ee05c877d06be07042c7857d0d463aac34786ca89a73e7c47683f701721df40ab80f7015225147f589bd025202e43be835f03e60dc41b793e305ba09d426984fb14964fb413d876f14a113ee13a896904f6114452344d384ea24244b48276896f1a8c1674361889a24b216dc0b90efa0d7c0f988d504f624da054c37106de4f8c47683f701721df40ab831f015106ce3b28560815324c40ee895904f209ec47089ad012e02a20abc32110cd03de1fb80b906e20dbc9f186b1005e0dac00e836d023a03dc1b0854d02ae043c89b91431efe3a5c874415784ea00bc00e811d07ee0dc41b793e311da0c7c2a68e7501721df41af81f303b6254c4a4893b273e13ac437894710ae115409584a10d363c0c49940f787ee02e4476877d0b1e15f434780f70d461b2a07bc58f07ee15f4347802f003a04741b58371054243d44cd82b91262441c08791048173241416d80f701720b5c25b40b986e20dbc07b93e309a60b6c0f389050ed606cc13a802f06d600741b680b9023a2514500894906c2231c43788af0d82526449884f709e2335c499812900da055a05cc0b9142203dc0d9957505061b9c1b8836f27c60b6c0f3890504ea13ec28995ad0a0a2704411851f10e6231a289c2750b1e00bc2be801d06da0dc4346812105425b94805450583660b6c4828e4913f913ee0f3876b0d2e04a43db40f7817203dc4e844d3817203dc4e8837106de4f8c48282db096e0b5c269890505b60b5c13a8a390a4a1172269c9050ed6486416d44b783660fde47683230ef23e7c373802b0b160d7c0df823905f90f460f9835e86c3147c29b894886a723442288ff512450b6e05c802f004a00ac00e8918858b09f4502427786de0dc447f93e311d106ce05c8a1105b60d4c24083f7058a09dc0d9858f0afa1a2407b802f003a0db41b783710a9a4f8c1e889d3082e04748a2435387ee0b1413b81b30b1e15f434480f706da0dbc1b8933b082e15349f189d31faa59bc1b042c584ee0b6c2c7857d0d1200bc1b5801d06e20b141a9847913710d4e017801d06e24dbc249811d22b10b16017801d06e2124423f8497023a454a13bc0b9058a288c1fb8a3d0366163c2be8689120a0db41b783710a6a4d149b7841704ee3f54b3797831d365be213bc27708aa28a2162c549017203dc1b7837105890b6e05c80f706de0dc41628353036624141b5836d06e212dc3368a4b05b64c0c20b8a331f5a3f54484845114a10b6e336851d09060b6a25bc58f0afa1a241b5837126460dbc1b6930d09a6115448284b71faa09da25bc905096e09de5198a2704ee246a25bc36d06de0dc47d69783096e23ea269c36d06de0dc45148fad1faa5e0c47f84b788a25be21a9c3530366163c2be868901720dac1b88a3d07ee4cbc99184fb142d0fde05c89050cda288a1a9c1b30b1e15f4344890506d60db41b7837106a60fdc25b84d30cda254c456852b263a4c1c22a8417127e2912269c36b06e24cbc99184fb1292150c45644b78b1e15f434480f7120a0dac4f089d70cda14a499743f78b1e15f434480f7120a0dac1b6836f06e24f8caa889e113a619b498643538b1e15f43448905005e0dac00e837106a64c8c3368953023a24a4087913286a7163c2be868901ee0dac1b6836f06e20d4c986854d27c6274c1e8cfad1faa0d86474845113b50d4e0d9858f0afa) (ReplayFast.packedGroup 6 0x88410084d30942096c2b387b70bfe5cfc13d905f11d61024a63924b0a8e23f23dbc27d11e1025618b84fb0dbe088410084d322fa47f4250863701b61134b9f905f012a493439ec59d0b6e1ec2382d5b911191b7e250827d12ca111c46b45ff84fa128642a831709f6088410084d3040648bc8fe85ff094201b491982b91386112c4db45ff84b61644101802d0afe504439c85ff0dbe11bc382819d271a1cf434684f1058a269239ec203055d1c162c6857f0c26159c101951505951b7e12d97190acd17fe12d84a103de159c2ff85472a3517fe10194110e7217fc27d84d3062e0d142bf858d0402184c65c896112e625bc4bb89710c3a1dc434a86df10fa206c40c45ff84f2128227dc2030402159ca42870489a7080c1008567290a134c2ff84fb06061f7227dc73d09a609f427d473d84f2134a2ffc96509a6111413e89728afb03343f044fb93e211144f244d389f6134c181857d088e2592269c57d09a6111c4f2457d89a613ec475830311ad13ee10182010ace52142ff44d384f612862b3825b281e1eda171c9cb02a224e212dc85f04b6080c1008567290a13ec2be89610ace080c25082ae84b7217c42d825a858307cca33425b90be24ac0f182030402159ca42895f02a2134c014801b11ae02c43f2886304b6218483a425b862e096c46b80bf068a0b8c39e895b05821dcc13d89608e7b0c5c1a28203282225bc13d89610ee6206439c881b0e7a25da431c01b005202c446b892b209a218604c896490bf134c10182010ace521418b82210e0b1c142ffc8e7040608042b394850bfd1c1613e82030402159ca4287048bff111c4e744d38bfe134c13c827b0fcb235c22889728bff17fc26987e510b709f442ac973088a25923f2c2030402159ca42831712c224ac46b857d02a202fc40c94cb10351ede18b8257050117fe26982030402159ca42895e89a7080c1008567290a134c2ff89cb0f6e1f7613e870593b2112c03689cc8bff080c1008567290a09e4473845104f62762269c5ff09a60394100830904fa15fc2c68613197117fe101802d00365a6c49744d38052006c05887b70bfe080c100830923fa48bc82f809711d61c1447182b909a6237a3dbc01b005202c410182010ace52142be905f0bfe025c360c09f11e117fe49e844711a5162e475843b13d1159e2c58567005208045b694311971159e2ff858b0d82080c1008311062a159c97c89388bff162c3608203040227d42ff8303061e277c97c89508bff26bc1018201062e162c3db822113be0bdc0ae85fe8f6f1b044fa8203040247f491792330572271c39c8a5305ae249a3c8c9b30e7227723b0c7672e1a391c469458b92aa1b044bd858b12c21d9c10182af05620434485978b03ca1fec1ab895b103e0b44094956a8b17258410182010b160c4c17b815d1255162e2c589608e7b1a5443e45f58cae4f1c2fa473984061fea360c27904061ce415886c12f151ce613d89ab08a2237a382c20305960b243a1870383820d7a360d72d0d811b5ea0884f08d83080c2ffd775055d13ee4aa899d061224ba18bc4fb04de17fc18b843b04e2240234dc02d0036048218bc31704e228b2160c2e3057e0b04a26452d8e0a352c296466f89b24e7a310d737066517fe27d83170bf3114421c88f48b1f080c1008e2a8b170c1c4af457d8afa24ac182895e8afb0c0c18789348acf25844fa830b1395157e51b894312d627b451f80971dcd14be0e8826a8a5b23f406088e6862f035c31983168a532154a4445138d362182282c7772875140613e861289f713ec13e84fb1326112c036898289f7236c223898489a7080c2bf858d04020abc13d91a3246612841218611252d1286a079774818305a4060449f84060804193948488e3088430e94b90c8111563a58743063e3f1c17d43f785f60bdc2f6882686e31b14363875e86df067404194ea86db15a42ff436b8b6e16742e5436188a22ac21a9c451088a2a2a16dc69f0b850b16a4c88c913d6402213bc48b08ea4c7213ac487090a11c499140c18406080437882fe817307840ef88ea805750dca1d40259a920c4c5f5401d84ee02e4015836104ea23b4060801d004a0b1447088fb11f21dbcb96812b278a2352162c451003909de060835284eb030400e802504ea11742288370825f16941c0402fa35a4b24121923c805700ac00e885b125900ae012836b06da3f3200ec01d004a0dac1b68fcd140a3f544fc802b087623ba015c01d004a0db41b58fcd058900761fb836105b609dc012827506de27145218a3b124604bc00e88ed0ee611749e285350a3e25345289409148d00764918a3b01720094017802b003a09e4b96890312ea02c44a6811d021e025c80e43f7935a0b6e13d88ed00da0fda13bc27705b609f41fbcff5004a09d422e83718a3a3f0216dc27706da0dc466b802504ea248c52181e502564b2c0a5427791da09dc13d897484ef3e7c015858b047202e4476877d0d4600942c7802f0afa09e436582770ff60a8cb929723055255b413d82db2dbe18444ed8309252d09de47682790b1e15f41fb868f052209da054c69b2661009622a83af004a0074037845501523eb448d827d086a248a22ac45500da02a448a445581520d4a215c7210c2d076e3bd86ca815302a4060c36d06de0394b37827d0afa162c30980c0829f5d0427786ce8183))) (q (ReplayFast.packedGroup 6 0x147c699452b83ee155422f4525a8662e6426d8e088a0b07dc28e874f0e8e155c2aa855906621cbc39695a1283658e43418f1b28e63ea47f186f91fa5127e70b851f1c19117e22f85350a3e386a22ac455185e148c614445f9c22148c70544558a4a14f470d44139a6e10e4698435183ee1554173c2e70a6e2d0a173cc290a3e309215dc5890af6184a0fbc1f707de0aea0fbd44103ed0aee15d84011f410aee15d84092a8a39ba171c331034d0afe00a967e857b193c3288fa51eee3d2a15dc40707de3f720fbc5550ab250945e181f71f6a104c73341f7881a103c74141bd89b251f20ddc7530e8a18bc31580c30d9905f6b3c8c0a82f3115456b82cd0e821c0a0a9c6452edd031686c824124dd030e342867d0b250306078848108bd02e62d4803f08fe153a00dc09506020c5c0dd80b9120e237c196849f066223ac47388d311ae07840a8801b1026208ca5f8d2c80370c5c06080c3018a02e446f80950376241c19888d3093e239c0a888d704420cb447581e10052006c05888cd0602080c0fb82010f82054c05c81bb120e025446f88d706621b044694153a05e416c0bc810d007603bc7cb878320de1f3478f40c18172237c04a81bb120e0cc4469849f11ce054419688d70ec20c5c11088eb03c20d1410182010182238c0a991f9245a0af40de4153862e0d1410081bd057e0aec8fd40c18172237c04a81bb120e0cc4469849f11ce054419688d70ec223ac0f08317068a080c1648127037902e605c8447134102e60dd8317017e02e404a83010052006c060832d093e0cc4058815302fa0b8c495893504420b9cb86881b0fde51144a58777127a026c33787e885cf02541988203005a006c3b6894f0d065b62171c1bb012a0304196849f066200a400d80b102fa054c18b80bf060216442bf858d0b0e0b8c4af81510a0a1fd440988232e1a0d4439a87370eda0b9c130897905721ce2282c095065a0cc40a988610f520c5c05f80dc85c706ec04a80c1065a127c1988029003602c40be815305c614ac28288228a570254180970d06a21db43c882d11221141618b80bf0f521a42171c09703760254060832d093e0cc4014801b016205f40a98317017e02e412b87e90be61414140417d82a60c5c05f83450406080429682e31272272c04b82210ec2416c82481bd057e049c16489b482a707a40ef8938818306ec04a80c103d2077c4fa832b12a103060dd80950a8a277c0608325063e25444bd8317017e1a44524895102a625ec04b809506021e8c3dd817d0a56157a2a2c1bb12f60c5c05f8095044215140a88951065627d43d587a10f4e1fbc410825f0e6e3dba3d5c317017e037404d8a208a8b0c5c05f8761062e0d1410181bd024e151416489c68ec30c5c110809506021fd4409860f84be1cec69645458252249a296c09512aa236c4b041bb8c1e14b4478890111ae17ec3b183170c3a237c04a830104ae0a0418f832b11ce234c2a281ba8a5b23c413d88eb0ece025418088190a7207b440e88990a5a17f446b466f8be650ea307c4470dea0254180831713422594337827b063e0cac30789cf127a1b640a895528cdf1bd45b680b9012a0c0418b8257005a008c014801b0502279c31381e90ece0d5c41188730c8e1dec50e866f141d183e4d5857f0b1a183c18b8257012a25ccb9f8281063e25022fcc24923ed163e26a94348b17456c9c49136817302e4223843b141102e605c85f904f6240205cc0b911d6162c48388f50bf224042c781e5119d163e46b88eb0ece252447380c10b1e23f43a0874d0a4623ac3b3809506020d5c40e889912ce14b205cc8eb0b16241c47a809506020c5c46980b911ae0ce4060876111fa206c29887ab1286352a2c5c0950b160cb446f458b91ea162c4a6894711cd25360f6877311ae252604a8301062e08845858356928f025419388de8b9b04a409585cc8e731ce44ad4945876642ca4a1c7ef0492582a4a0c317040228644ec8a4f0bfa026c110906e927f2cfc59e405f80c2017a3f8c5310fe124ee47b81a4926f24940d249338e8254aa40ac0d500611f7e0f58d0a8b9f59241c945cd8fbe40522b1c5cf0ac61732294c5bf2e2108669d982190f06095c6aa40a98a5202a200ec01d102924c600e8ba6925f0074bd0492d803a5d3a374c01d0dd1059e00e8166850b00741424929803a505a492c01d2a3d248e00e972a92370074b994919803a53b248ac01d2e8d243600e96a8829b00740a6490b803a3da2484c01d2a41241600e9666920700745d14065803a0192064c01d019123fe00e95a691f7007495e48f9803a516247bc01d2a8523be00e94a091db0074a4048e9803a4f72472c01d287d238600e93c0835b00740d640bb803a02ea46ec01d275d186600e8618806300740184593803a164a35bc6b71569236e196897a91b30efc2ed48d58486093c82448d1a05a09248b548c9a3fe090482c48c783ca419a460c039208122c635084eb1fb522b60e6930486f31d9c1bc486ba98e285213bc48704ed218e2ab978490bf2ba46ea485b89d65ca242ac2ad29611f960828f528f7316a43dc47dd8b3a3322376c77d0dd91ede041961e850f04c414346df8ee65c122ffc3272dcd08ae315822a81a7007412b831701a5159e1a78b1689f70ebcae644d385ae3d9a250c48f2da9096e0ee8a74812b025418b84fb0dbe) (q (ReplayFast.packedGroup 6 0x4b741dd92d492db0ecc1e092e492d7460c5ed49698c2e1b842c9496792361b2a064c1170191258694583ed2519257e94c92950d724a424adcac306162b6210ac6bb0b3208524acc7610eb2185a4aac605217d0fde04083f70469254eafa8d62886710cc56849518396069e0e181a6929f1d2c3a086ca928f253c4a38c0a929f0c441878c20929b065c0c581d89297252c188830f1871252e6e6831518210d861b08d46885716ac21549498e2a1b024a3c3151b71250e2cd8ec29283166c7d385da927733845a582d719d124e603f80b4926b166c1f6841727860dfa495cfdb0d9e16ac48d492781fa00c2073c0e701c20762488cab114ae043c538490783960744085490181761ca247ecabb15ca0b4c56644fb89f651fa47dc33b1ef60aca47bcd11156923d60b3851691e33c2c10248eb9abe2e1479748e79b8e0b446bc44fb89f610ec64a48e58b4e332246bc037041506d62e981b4919f233c21988cf08963502456c8d7115a42d4120925a915b090c12790628a23144445648e3ad422b3246fc24d11b7092c86648d7a072475c124918091a7461c820824923e1233e69584391a4d233612191a6916f14f42918c1a914b059444ac16100611b36366869d0541223e9df8562896b12d4a9c487b81160fa2430c2d105ae35d242cc0cb2bed05e6148831f02f1211647c80d381a609aa41cc1cb28324e843158426904303a40ec4813ae0211aa3fac5a529591fa60c181d88f571eac3f49159092244ca3f4c47908f644f23d5d6a722cd1ea604481d88f331b6418697a48f1f0f9c1f285eb0a2d196e2d58d7d00a6196432d81530c21081e35084eb0da1017e2d182068013002402f4529801214a23c1c0091275054e004815286e300241b8476180122f723afc0091ca104fe004813e8eb300246cf475580122f2a3a3c0091ea91cd60048e648df300247b246d38012549203fc00900fd1b26004973a8d830024b9c45cf80125d12065c0090195159600486d28ab300247504557801254322aac0092a95153e004958e8a5b002447d41038012040a281c00911ed13f6004950e88d30024a294455801222da20dc00911c90fee00493da87ab00243af41d9801207621aac1e1060a0d54a49436989862e0215ed199057245da0e3c4252a7501de61e845480a300dc01a90de809b0554a684009809a014402682bd0aae0da40048e4f28d239dca3984ef0d620ebc03b887b2d76394a004c04d038e00242aa8c3707a90da615e846906d2106c03b4369857a0da42cd807686d33afc15e8077077e0da41bd882b277e20a49e788951db621ec1fd44699ca6013423485651d0511a615e803f0b52071c004804d1c9e568473985550806229444f882f049a220c73184fd033e3a1c3c796b687a718f4a14404d87a60af401e81c700121554026944300ee166c28185db07020fb4af084970a9222547ee87211fbd0da615e83ed080615542ac8ef128363b6a026c82b277e20a49e7836907a60af42aa855900ee21ec2cd85c90c7a3bc4026941b1db60fee24e8ed71f223b8cb318eca87a7388c15e4369857a388c15e84430faa20c42d4803d2886176ca7883691d060fb444a8fdc86d315642aa81c70012506c15e822929e2125c1f6964f1fbd0af615e804507160da21c7d5931c0a10ec5794369871e0af43a383690eaa33fc36487590c8e01dc2ac83d30c7a405c35c8d7e87a70e3c15e874706d21d5467f86c90eb2191c2ab8e40871f0af467f807710f61d643a386472c8a0da42aa855907f63ffc7e18fe31ff60d94327863d08d23f4cb08889507c63ce473b85d104921b0215ec2bd0a9e0da41e9838f1ccd0f4e0e380090122159408683d2871f071c004876101ca3c4415a42bd8a5a3ea47c88f9d0e6a3e8420b86f906d23ee415e8fb50b3e173c3ac87470ab201dc32383b9071d173e1f885d3082e1d643a38559075e01dc323887b0c7a28ac3e385cf108a002c1eb47358a5a3ea47c886f906d23ee415e9611288222547988fb51cce09242ea807710f61b060fe888f1d3d153e03b854f06d23ee42cc887b0a5a3ea47c88f9d0df20af420b8fa12c22510444a8f311f6a399c124840b0c7a07f4bc7454f80ee14b41b48fb9038e155c2ac8d3f0a9e1aec5ab81e7025653e4aa0454f86d21d1c3aa86cb156914b61b484c10d810e3e31e8de686d30e3c1b48e67112a3e840e380090aae1cd47d4964f28e63e442778fb50d623e7403b804d075e165c43d85cb279a12721b4c369071e3ea42ab852d175d0da61c7854f00a200d41b4454f80ea01cc2a74369abb20e3c7d280f11f223e74026805700ee07ec1b487830f9a1f74769438f838e0e3c0044791893a105c72588388173193c05c4761838e00242aa8c368e9f10b45d247398986136c5c647379bd2133c5c547358e8e155c3aa84c10da22eba381c4c316b51be61b183651f391b063a385570eaa1b245d74691849e10447c3466f94ca133453445f580864ed22c6c2430f31157e0a08c068237010c08d437d85be17d208ac03d022a51241be449b89361f8a2a7cfa12c223cc20bec17d184114b63a387550da1129642c84a48a5734f421d8ab08a0b00ec77b4351802e009c09042e3960214d458641f784f60cd20e3c1c706a1073e6718d14838f14740e381cf03ee14ac28282e283ef07dc2aa852c8a8b09f442f452d9a6a) (ReplayFast.packedGroup 6 0x261e6fe843b15d51e6e62489870f353126992932b092a44d261acc351891282e13e801b141528162458a0498ef4ca4203932489af135c39c4c65859a568c46e49f38812100484743ef87de27ca4e0c47d13824c8a61ac401080e4a9a28dd46b0a352466ad18918972737ec5c982d71b7129a65348c35081241f2624d2cd08064a8a61ec10503b130ee14b82f8986f3a94a8993ea986b29a49514bb7976e432420293249787186425d4b61860a3662505c8ed141526fe97689bf291e1eaa3c6d5950f1904fe081813e8f1b1e3429a8537185d27ce5e18b6113e530ce3508b7e9853508c55a48ef8c1a1ddc47780bb1ee5308627b800e97ff301c9d149b993720f5259acc6517fe3152599cb3316691cbe3bb872e98370acc19382a4982f42e46568c87179e5acc4af4c0985de0a7a045c08b07c9301e05680af00612c5658a8b34925314242a44137826e24a2064c09501920ad210ec30504392ffe1898bc8943b1b9c50e4b458e9a1cba599cb45060e2cca5fdc117023200c258acb4506262c525e6cca106262f325f7c4030816423a310c62106752f9e35385c2947f249451f4be58c46189406193ba97bb06240734bdb8a52275a5e5cb39195e321cac58ca4978b142c2a44bc396c242a25d3c095128e286cb8481ef1d9e153c064c11901912e9604a81a90356010c492451582ce14525d1d041048a461a5ccc24b047e41aa5c8cbe706222fba5a1d5ed16852e361848be697170c0c1878bfe970b11ac1624b819ec23cac11f8ec896db0c0c1878be496cf41ec8d1824124652d969259099048246ea344c5ab0d11048e091811296b71bc4a1e4b57ad9a2d5c834823f207d2d5e122824b23092d2e1e482da898b16ac2624b439d9a39841208f2c967f059c43d4b3d804e3c9253acc4914ea40da58bc3ed21792c363b29482961742cc1209258961304a446343ef88120fbc20090a28de70fec08e42f585ea0ce40af86f29603136c6eb42e798660b9a57dc6011b3a2ba600f83ac898b1b0434443b7876e4a7492b43b7877a0edc26243838b360e0c1bd4ac3807a406255fd255048242aa55dc3bd28052a9e35485c2935f1aa44d74921a4c624848644a7598925baa534c401080a421a232c4650249299691a907d04824692521ca43049a290c121924c93bb066c4ee833a94b722dc6f58c2094af1d243ad864694a748cc8d18243252d2326464917894a31d0c7b84a4f9e2e383a526c33906760a4417f4a4b87e242f2524c03f066d291e121824f20d929165d78e32948753348c44a41928e057450d49dd854e27724abccb912ae0914125918a91bf40fc46f9096947f229419c4a3dab76499a03cc5dd00f2105cb2b849c9477490c11f929694730ec40794a238bda08da510ca2114462fec1858c16946f117468a48dba5e6236c8f64a358496422a519c24d049e41ea518cab509ca2d52517c24f254d28b68218249231128ae27b8e3294535b8451482492df928a6819824320b9289e964914923592896a088b4e94470c0c1888c088ff31fe46c2830b1b85288618783150612364250fc237046a1604af74a1b943636e41858d82943b1ddc3954a1b86220c0c6cc4a19a7964052509ca1317222d941698b78942f182c30680bb13992856350813a85330a6419a4a13aca60b4416b8d6890c33c3c4308b6716f521864308dc09423009c11a4a0b8be2164a504c5a50b5230d48fb46ef85fe1bac3774a05930e459a500c291067127f604185f08a4702047b195de870f0e1c29e8523187527b63a589ec85e30bc439a49f9a0020fd47eb49f59f8a0fd47dd49f387da42ea4f8c7230b561d8430849ef97da109a494c0ad12510bce2f682f293db17c435349eb9cbe2f142708b8e93d31bc47a649e79c624eac8ea497f832a25fa4f0c77d040d25d600f89748d4b14a41d586a511dd0bce179823693bf1b24a3249dd85fe0ce24edc331016d0ea64c28cd50751276686586bb219d275e00483aa93ab1b0434685770d5d274e0f781a48e3f1e3c45e47138e261c7a4e8c60b0eee183438889cd8d4e0f524e5c58328c92726351821e938f1dd42e749c5a34e105c8d449c387f6140a4e0c4930f5526fe3d5849725d926f65698a6305a22afa4ddc5e10dd6164a4dccf730d52164a4dacaa914ae0b445534945928a42841dd90aa928b0f044a249b39366470c1dd91cc93670f041d991d493635cbc27b436986d209642678dc892a7254c6e949af873e170a4d6c447135310ec6dd436989b60da2171c2e30a3e148c58349a783ce296a4d2c01d27750a6e14d82ff0ddf1bbc2c949a385360bfc3788466934310e457b40abab2e02aa4cfd0af0d7642aa4cec481092e431a4cdc10328c92666810902b08fe408a38fc71f07a9265e84286b92111218643082d51ab1264e4c98493092a4aa24c9d2a3092e4b3a4c7c491222d263624786bb26e9262e24b8495264926262728b04930f12342478489265d261629483a88d4f1aac35385928cdf2c24337498382ce14624c0c589054925f6a09897c92ff5a2405a813b00fd17ae2f583d492fb111c57d497ba76e1b3a4bcc8831d5125de2f2859292eb009c09d497384ae0c5c1a6823b0c320bc617881d88e3b1c4438e83d4896b0c545c3406180c212d24b8cc13061236324afc95f12e24bfc35e92f092e31aec35f92f492df00e44a1496d92da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x191a4bfc0b7016a007c4bf4bad9b8635dc1688ba0950b2a1452a4a6b975a10ec5354b2b86222caa543c27d00362f94bb44a85950a2a1a60ad4ff166d000e3ce800295cb344cb158ab4931f264c886898f2239297657282d714b92fce04b85678ace2fcc58c82d518293c3e04383e898ef31dc200840326ed3c3652c844d14253c2ea10837e92a70c54187895295272a1c54982d714a93bf604381d892932524384852919e53a1e743840f08224b32743d08b081a421a56cc27102a9256e4ad831115b1328e651843b15152ff62a988c297975c042784ad995b20c0c5654b8790c2111c52c47f98ff22f2a1b6c37f06da250a529cbfd254d01e68d3917b22de01e48d44a3ba54653c48d74997932e28ec5294b6f9d0e2e1c1858b6e949f293c26d84d9173d306e60d82b49de3067c4554ee78b4659a49c94ee38d92119a731c2b12c620ad24d4ce6313511ce600a83aa8e6f1ce439b4edb89b22ad276bcc4926a24a9a769c0d907f53b2e95b86b9257529e6765809f013629e2765cc25012e2baa761d2ab21113afe0ce80b693ab27541ea4eb78c4e09f4ba694ea846308c4135461f8c3e078a09fc13f03b128d651a910d091e4aa2752c63d0ac53a860cd80b6874f1a9c16743a5ae020e941d385c1059d3a7e6ce8b569d373cecab8826a9d2f093c8534e958c663a52030c2cb00c20b2273bce771d2e499c12292f29d2f094412492489cef41a48668247212d28f673b8a3d049a090c9244e779cee47b274ac0d704d53a36a8185928cdf19bc78d4e8786220c0c5bb4e8387aa14a43574e65802a5d92586c6a70595137626e84e88bf3411c2fc918c9477091c126917a946b122c246911c9027204cafe4a33aa4e13fc07d80f901ce53aa4cbca3b236522ae4558e65146a46ca455ce65146622aa3f8c5fb0ec61fc244ec99721191cee1cc8bae84b717ec0f3876b0a7a096c18a93f5161a21c435d873b113939ee13296129cef461412391b89ceb240c2be4e7384fa2aaa737c6a11fb5041608282fc9cd31dfc4334e67987a0a8a732d07b2346093c94b41f383e61df41af4e4b9206108244ac2f905f608b444a4dcd880a4b7a012c0251a31247e1df8f8e923b4f5c5eb458ba712162c244891c8b174e2448f858a940b28143cd4da5849643526afd24f25f92afe850824124a10ec61dc83b1157d300e2c48d5e91bf11746d548879b4a300c4438dcc877b5bd41de939491b7236c72588de98eb0c2c58648c3918631d26d2cda51805398e223842d15a119be223866e98eb31d4996840b2151212e42596ae9ca711d424790e49ca339449b8847722d1394623a848f22a938ae27883cc99d733ac54d4aff9c5610e42288afe977f130c26d8bbe8117059c0454e4fa3c2439c24191ee9c97094479b4cafa3c2195c8cc4bcb98f632bc77e8bca9917169c9c24bd38eda05224abd6df12ad2c5e31e91cc9297101458b4505a26a485428293268627252c6608c8b06262f4a71bd42b1c6d391e96b83f3211d390e38a87091399390678384249877072461d4a61884a5792286c199031a076214dc4232ef218ac286422594c21144112416182c20a6a718c203124906260ca818903b138beb8a82a493db1d4c4f64e2b962210ec7174cb3885a32ca713cc3d0061389630c84bb079212fa61ec10118792dce25984ab079925c65b989712da1388e6a386149b934fbc1e48cd6938326bc05d49bf8eae1d2436847ab937e1eac24a89c0936726cc8ec427fa56a09fc6e483f5210118462d587610e121842288c5e707c504467138589022104fe288813e9c37179c1f44e178eea1b2a470c7530e8a57522f5c8e10d9d179e2f385ea9c27112c6eb4e0b88ba3462701d41315e210ec7014e05adee5a1a6fecf8108a210e45574dfb86d6167475b45b98b72176a6a0c42d1a8137ae9f48eff0c5e15f26f4c2d71569348e18a830f1a452986533843914c1379e211842128c6070c0e8935a9bab297c2288b9c9ba734dc2288aac9b0b36140aa4dc9a56a41f26bac03f1ae9371e3ba8966979b2f346424dc18eea1cb24e6c34b139936ee864817122b5367e0a187589b33151c0d5421389e250441098cd69b23141cb8543838ad60e0a6c2d4630c0935e6993915d092e4df2561c039158535d601b803b204135a619281f486a70d4c6554d6388f24daa61cc3131b05304657584511c19300e6018c39060e3042569c45d15a5357e2bd86109ab34f34ae94d55a64a3e1c8f44d4b9206109a6a3c5ab0e2a1d843094d3f9b7a383c5cb8e090b1f1db42c74d3dad1a00d481f4d319a6234f48e583fd206d34f61fa83f9208134c681d91c5081e476a61dc1c1034524d61dc893492830efc4a043d38b2e0f4a2c7c2d70b1d0a1604a8284898f07942634b6d96da56c2604c5c127b1262e247898a8b1b168c2c643418eda0d02375c6eb1875199e3338c0883c7078ca174d2d8262538a0dec76b03793446283857907d2009c2bd846c9a1701ac033806d003600c2679c60d0c1609f400d859286cf16941b3437787da0dda429c32910a5131e263972699c7093c73d4065812a019247fd5a311fd053604a814c99c310ec5ca4cd399a610ec70284e51729334e52f84e515e526a64d48ace8a0b16dc2824cb9a5420fb495943d987b24a9264ac5b7240d1cfe39f9329080a4332624c40307da4ae2502c4851409) (ReplayFast.packedGroup 6 0x14d469d4c178a6614e46a4445b8bb6101422d494b888e29ca332c94b0cc9241e135890701a52e9e0438d4a97471674b4885ca823b13fc769811c942f58dcbcd86c70d8a1d82502c5210a7238ea1bccd491a1e0de468c490f8696285a42cc859057d239e48788e686fb08fc1be49a1898228122c5d6f71c090586260858a805b00b40b044c788d626821e9c40b07a5119616b84c682c7058c2324aa78c5e2a9a118c7672e69033e06782308f5b0c8c3d642698bd209a2493c203124d25de10089769357006c13e89aa84331b3c60b41fb83f608625adc301174d1a963a186a48a371ba428d497392e608e250bc777142d263624a898c8abf12342af492f8b5624ba584c16916b5276e1688b08934709f44ed49a1820e268a02ac05508a226825ccd2470482423a4ddc6bf0d7a435c12591f492a726ecac6456792a6159a487c2d7121d2e361ce8ab2953b4eb454e4b6597322e8c5b246198392074430c4a7b827605dc0ba901c908b5c0c29b851f14f50a5e14b884494c3423494c8245248923c601b88f0835324940d4452f8a5e0b3a31ac22d1a1504161508105053d04ee885929302e641ea08cd3972551021630a8809010a2e347248118810b2e3402180852d86202208cc0432d8502166a78b8d1012046408b9639010a0d4c09d82bb0c2a0ac4a4e83cd00ba23a4140413b8c2a08f408c96072e022ebc09d8f7f12f904eeba9945d16ad02166a78a61171a064c30a8547030e1c3c38d88092c72045c08c82bb003658f41588e631592179478383cd00ba021447481d102763024a67863494c32e340ce86150a8e0aec40481192dda58e46a7963527de2ebc1a98b5705023c1c5304b8b97164c5a7bfc4250501353e5c688090c2a010c6a78e492d85353e5c680430c2a006c7bf823d1a9e229c27884ff1c49353e30a8f7f047a0f245c6804310120aec08b84f11a165c046a79477097e4e8c7808efd0561353ea0486e51a9e398a7bfcb8d00862024b61861505762e3402196ed09e21c3c1e48809022e151c6858f7f2f0625f27bfd41b1a9e5602716ce2d12f90fd612596cf047e0fd48324f6381322a3a77ed689016e2b241524e419c823a521a9c353088e11145484ac195825a625c6c2b5101125d643d897518612db65b68d0d171a31526a2c09718b134d604d8a7098c341f4114903284d309a4a2d4c5f84ce0a0243dc87b1dfa30c2629cd351a892e665cc8b648a4f314c62f8c5918ba31842938c509db73b6c7b18b58968f2d1c55a4f3d8e863cf27bdd695088e073a22dc03908b53dde353859312063dce1cd85c29d971e34a364ccf9d964aca5a3cccf05ae2d1a539d64314e62b2c1828a7e9ca7394c8f3847721dd3dc60eb875b0fc1056e1cd862f0841023e0ad808e9eab5634ae54f4d8fc2108c31783aa89c7138c7a68d2a9c5b205448187e09bc73cd40d24afd95fa11242188e2c95fb2c3c2178afc9a03378c7aa40a99a1a347468080a91a353dbe9ab83f3219d391e8ad937909064d924b6c96d25c64b620c8c191030a11a26e9c0191f611ee66e987b923a216648e6413f895612a409f46b38b361aca5cfc445088e2c42559c815084d0dde1bb8e46870f112c1c348b38d2e04a445944e38896113455944e189c2138c5cf4bc389fe229c5e146638b82198a7b6c2951a153da62df8efe925b205449684229ecf151c6e741a7884e20e40d34f658fc225f26d0c451087636827b1c4e515690fe696d83f925cd3d567aa8445271d27064e089b89e4b3d2c7324e059c0a1114b134e03894e11aa4bec97d1c0530e60e581c303452d860438f2482fb05f45b08c3905ba0c340be481581a220527aacde32722376a7a9c039236d3d4621380d1186103de3a280f6987b30f437c423d8e8608f27a7d49f28352a9e1d08aa6967b119ca328b3d1fed3d362288aaa86ef10141f6837699e304bc2d28cf08e07136c3814f4b8326061c0ec46358e1e1d6429486348c33023c30c4665a62a0fcc855437786ee42da17cc66505f138f60b890d09ba71ee42d3859d266527063a689c08a4f149c054428f8d9251aa13bd27524a64c74147931284eb09d413b4b6196c236e26b1d1bb1f0e4b6a6a2cd450a4234ca1fec3fd081e4b5a13ac2751ac612446e94d6384ea358c9954d358a66147c69a46658cca121424392e08ccb4bd424892d885ef4ec4ac282f684ef3db413b932f08e64dba17cd2ef25f6122c96d42f785f20bdc3328fbe908b0a544224b05960a114471e4f49a7aa405279ec74b0ea61d5c4dc487b8bc621ea6e9c47b263520264048dd29e7330c42a583ee901311144044f3782721ab409f8cd6996f32dc644830718f93c2e0c789388c073c2c301499dadd24c7c8aa847f227126664cc899d214a42ba5c5cb8b2d623032798c777029a191a6b6c6bd0d7e435a55ecd6d08762af2378d5fd0de2561233bc5fd0ced021600481d9010a00c2746cd651b560b4c6ee4d938a6e11723d4c0850f512cae0b694f100f513f627e8e8c814f00640534b19a8b60bc225ac4b516562c6225ac30f09690bb617682c8979b14bc25b4ae98ff60a446c94ac584562ba24a3c9471799144e57a8aeb158a2af4576851315dd372e64382d7195935ee6bd82d11b953cbe254875e9e5b13bc4c284be934b1594311c27d0036188c31289a49e2f14342a94dc387360e842774d7797ca)) (q (ReplayFast.packedGroup 6 0x3c4df8625151a4ea40b6822900f5189603695cf0036074c3ad8749039a1d5c4318625097656dc454892f2ba12316af9834906960d1c65d8b4f1e8a3d847958b81118927d6702806d2b9e18dc1d795c907925d54b20809100f605b42218b2b0f9e4efc75f89f92d1e27d2702c04701ca5a0265dd5f3039a0d1c0cd86209947597c8064a8d8e921d5cae495d5175e003a009c0130dea32ec18583111a19225e7028896885b328c223842d151909a6210826908453ea63ab81db2b9d3d7e0e481cd05e1389e01b82412c2d37ee2f19018913718f48d84701840656fc0468e2684e709cc11b46b5806e37ea320c2b5156911c62fd87690c3a0c2c36c86410d6a11c2320c6d90ed256d444d88bb0c821aec3804f519aba1a9a71ac59311f2033a658c7251c2d2d2e3a68b4b28ad2b7e3278cb08bbf1c8421596192c3a177cb1289dd8b5620e41b849c39d8e0eda4d1cadf088e375a4b4cf51283520e62f089688feb268c4ee47b7804e005c11680d28f63125c3fa40019c6a4a1c00083bf077249dc93c8007808a405a000d1a10f6200fc01b927720f23ffc8d087b1006e41e401d9109007e49dc00080331c6a006c90092870b6e16747af863d0b9222149e793b3000e095c80b9279093a0e4c93d841501061edc7d48839031e270a80bc05d078e01ba3d8d201250e16dc8d0859d202e4a2431e87b0a02f405c83c8041234238d4ba9927b2a8a430c93b5017a3424a1c90085b70b3a405c3d8501b911a1f5c41a5017a50e18f480b9288a03316b43095017a4e6480494385b72342167441a8ef70faa1afc41892830bb649dc804c5ad2b8d38d690092870b6e46842ce80db201249e402b83b9202e20d43e687cf01ca4f3c9df9079072612742e4841524f610bc71a86052461405e8d0803701ca41e2804d01724ee01148045017a3424a1c1df80e520f2402e20294f0a01340241d78732a013400c1e3827924e60acc57287fb1a05400e1e382e89fff55149444ffd8d46385a7fdcf110e4e54ba410c0e310413fd61068ce30f9e15a4b1d4ff38b2e1724a7b9428907b56e441e4ff198ae11345414feb87aa0dc4a9881ac9fcf1304bce8bae9fc72d6455a82d71a313f8646e8e629fbf1ddc3234de792fa0e646f341a7834e50027eec7431ff93f662268aea9faf2ebc27880de919b48dc46692ae9fab006c00c80212d1224da6f1cde303551ce61c287330aee1ce27e9c5810af254c448041d9895607622f4c23b046a16042f4834d0835351e4a78728826f025409b93a281ef1d4c3ad80f71a8e2d12775c0372bf23baa7b1cf6319493f46120924086330c6435f86bd23e908665ab82189f8f519413a4fc5934e257a7e1c2812d12034a6c3c1ab1b0e29b2702cfc3091a38127e1d1c708ee438a301c63d077e180a7e0d2712b5e55925ead793070928562e78a14979f182c30683a694db2f3c222844717aa09f45364fbf88ba36d272cc5e31cb13eee11c86209d3f3a7c46d4a2fa34a28bc83e4fb98376109a2ecc5d9242d3ede52780de814700e405195049f6b406c814824320312b0e6ba8ac2947328e44564d4d9a9a31c27d9d1af113e4a8a206c40d270d34161688d049f634e9c95192bf08e64b125a2c74516891036206946f26511036207840d21993eb6210842703a221ea7d5d45b0fc12a2664e845115113ea602c80d89f4f3e9c90d933e86872a9c477433f86860cfc6ab4fa5954e1ba2784c4af09e917b611c82350bda3c226ddc27d14b71cd452d8c929b0f361cad28dba9b0f449c84b817325dd27fe2608fcf13fe24fa2ddcfa50b7534de85f815501e5316e2258c2a981f10fc2258d36886b318c62d843518ad30062be841294b7111464e4735887e112c6554387870e296a2a7cc3b0e6a30ec2a7404d809a27a24ffc6a113fd2f46aad8c8c86072f446c38c010606303a6c3c309061e361a255c4ab1335363e13e8445171d32466c78c909f4f16d42de92229f4b05547194ca98e8a1d343954c7b994e31ec6568ca91d1632926b1c3ef16ca358a7d1c257062e0b6c06780c2970b2e1415946ffa8b61bfc39a4fa1a3d618f48f6468f8d9e2dfc3474f9f8a520eaa13bc27725b53ce62a58f3911853e7623582b297b314dc29a8bd89f2f1c2438a8e8294132824a1c4c7da51e4a6423f928a98bb48fc8d7824325992f26a858f1912052db65b68c5d1792525462a4bd199122f441828c7c9f2351b468f4b35983a111460c46eba7c21baa4d3c9a716690ece4568e33076603ca7c6c5a528293e0613781548c231d2c3a0861093030bac4c094049a8335048f9859f23e935062ce85990b2e47da209c413088a3502375c6eb0b25291e1289042945b49b45238a2c9e3f16b479d4a47948e49b2645c20b1e3e322a659d6fb088a32ca1bac375192507b63da94da83d707b40f54dcd848641c2691c1b901b92fbe5f78dcd2139189631289ae97cf18343058be7121d2cf659e8f4e86f7166c1bd4b91a9a251da4d3cd231721261e57b898683d707ac4d34f0b816e011c7854f7f88ba3152769c45d155138ee03e80d89c435b3c8db4c758db231d25bec6c91d051b4e35586d296d32da45be4c43aace310c710456f8d7e15ba702c47321c9353e94a928b20f6480c2db89409a7707a4a6480dc95ef10b42238af69887559c29d8c42955f10b455743798f560de460bcc171a66) (q (ReplayFast.packedGroup 6 0x16940b68349069a17dc2e885d5046e3b042fec3bf0d2117de0b68411007216942eec59b0c0516960b68349068e3e3c8068ca30b423ba401f824d27261f4444985a50c0e1bd43fc45a5a01a05b463984110b49048e09185a58c4a044a2cfc24b16863e4a2bfc411089e50a22bac34906960a9caaf454f8b5624ac476837089a338e41bf859b2361091e123824d047e440a123d0ed048e436a250c5dd289e1f9c7c2447d892e16943ec417588fa05d40b9909a88fb38f497b4461906e128424a847d26d50ffe3cd898b1342124c9bc43fd8b2e0ffa1fcc3fd07f104be7c6812e88af166c36d43bb9e0e5e5ca2e439d9872153a1cbcd6702f2365210dc0ad03062374073400d8c76003410d43958b6a0eec2e543938816017e82180b5080e434402f90c5022334449e880170032044202fc05f21ae07e602293b680bf017c813803b080e43442d180b50be619dc24184f91e0e28b443487d50fa61ebc44193f31ce25ada02fc2e900be0f2c865405fa00642cc02594b3080e434417494b5016a34441c99077218a435c0fc8475072a21443eb805e872715fc05a80fd17060a9c84d824d069e0e4c0468031073a36121c9c5f3016a101c86885790afe2e0c153834f01fa021c6df857f0af639f47a583930a9227fc6548d5d043e5e7c8654393a7620f7c7f0434f996609f42164087810e20541f341f986ca168c0fc80b50be617f42fb824d145a426c302945d20ae105417585bd00ae41dc32885750f8e220c41d8673072613441cb431d8552583205ac3f101690c6e2a39584816b118452594f508c2292c2039359016a575c9b0859f1bd638848a6884902d64ba437d804923ba00ec12693930fa61f4440b8893063a0c6c1a782dd19824d4c1e28cb7173e18dc22b8f010baa497a65bc27d2cde32dc2178ccc9983292c05a848f198138860ce85529bd7292c203935903422126525840726b202d42a946778b3e193c24197a710a221243eb88a10cee21a205ac0e507e2118420393592bae17cc05a8f11195102d60248fdf0169292e2058a4a805300a471a41b58b4606d2693c1cb1ebd2f0e2cd968e80471894785401580460052502c53314092e9e0368dea8a5b189429642738a6a09ca561c373158518b60689720819f18b4067408984fa02225c6c04701621fa60c786250fd12d6e7488f2c86db165c1b64a4194822d6a352c7570d490a5e1018296962b5dd45e1492d808224b253dcf2f13bd13f604a84fc84b7139412d4015802a2e320d4c095035125263bb8948946718945194895812a225214dc1cb053512d625a8b1493873d245ae48019a4e233c21d8e7284e7079c26d81b284030fa45d383e2811318542f2808905820c8c1394089840220044858088900317941378236811302247108f3b2c6a185407286cf00da537c137815510020edc4e18eff0afa5c040a18b4f09cd20064008ae5201e284a400c0df165a578a044c26f100255f42f2823901120554af6806d10423d041348a72900301b427b85e50472022471080272bda1dd47fe97411002208209dca7b0276421c0b8911696331794af68b189c8707bc5d24e218b563cea56dc27915b609ec2288dda9977255c5a1807b048a3b025cccb991c420efc5ec4c83889623aa5cccb992d9e08fc12583bf20d92e66b7783bf17312f668219189048a5bba5b7cfd1236129ce036827d0b1527d602283cb00dd13b65368bd90a7a33021d3c5ad19050e8e3b587731b6d0e8688f8219877e44aa0beca73089a05f20adc21902b618bc21085c10afa370c7ed8d00843310945b7862f0fc203440e881c308420e842e083a30afa056c7b885870b0616042bb83a7070a50c44fa86130c2e09ec3ac871d1976159427684cb174a08624fad0bf1a0209ec4fa8a29145a03cc1df8e8c9977390c7cb4c95aac60ad25b7c62f0b0205547d54aff80aa14d457f48378942391a298c2b3030257f2266cc95227a13345b78f60882f3d9c05b43ff8c7a105c7358391112106d61ff8075041a06d42e983ff049e3bac29894d4816b02d4ba6897c899b2dbc2668837192a44f241bc6371e8a43bc65d9168899b54fc89e8373099a451441b8405205520de02e827d15711336877913d007e45a42ce863720365a3a1c8c5b5106e4efc1c884cd0b893d8668091691e8a43bc2ce80e52056176c41987d704453d161df91689c0b167431e840b27be338a599c59d166532ee52490f8992b01143998b6f875e2dbc89e83cb078e45848a28c95110a4f3c9d9911d21f21f8c24d901509322a548ac4c95a2d22dbc89e83c7228a16d487783af079645842ce85cb0d7e44725b7d0ef075e2dbc805902a96df45a487c806b21de01b488e803f075e5d4c8a78b6f22c21afc5eb4b6fa1f243bc8b483af0b3a0f248a28b33907a1272595c40329e12a5623582b900012a36020975295173e944dc434384fa006c1a14a578b32158c2e4965b0d7632524fcc8350b3a1f3c9df85c92cb616dc90f49f595161134649495b889a5a8a497c1cb03860692181ca7308760c0a462c95b1529218e09a82c88233218c08c92ce90c7218c95f847f2545218e9cb847b253d1fd65b78b328ea3253c27846258c4a59ca25ec1d30eae003c5d78df3078e12f2312c09114ae1894aa285728c4b09f43128fa9118a57cc3128751039a0d1c3fa82b08c4b38141d7809113ea) (ReplayFast.packedGroup 6 0x3479b4757801a3c5a3aac00d1e951d260068c3c8e8f003453d471d801a2702389c00d1dc51bfe00689488df700344a646f9801a2d6a36dc00d12711b260068e828d8300344ef46b5801a399a33bc00d1c351436006850c8c230034308465b801a266a0c4c00d0311179e00685e68caf00346cf4511801a144232ac00d13e1194e0068e228ca30034477463b801a1c72312c00d13710bc600682f08c0f00345ed45fd801a2f722fbc00d0e25176e00689d6875300341d445a5801a26122cfc00d12b115fe006885881cf00340734575801a196a004c00d001114a600685288ae700343c14153801a054a1b8c00d06e115be00687608adb00343af4559801a1d622abc00d0ea9155600687468a8b003437c407f801a01fa281c00d0d91138600686c0897b003469040cb801a032a234c00d0ab111560068556886700342aa4103801a040a215c00d0a05106e0068468880f003422a43fb801a106a1fcc00d07f50f5600683d483b300340ec43f587ea10cc47143f5889a238a1e9c00d03062fec0c78008874326f456942d389260b4a1c5cc9719322ef464d421d94420872027c1e5009d0876536821d19210d8e2a2858a869b07747f7434b801a072c13186fe83b700347ed89dd03b507860f08b7a8693341468a434796aa043c699430389c2578a144c10b0a325c2a134c48b091a133210cd46302aa09a20fed12b0432447c02297630432447c0229761224e0f0c144912d0c7a086488f804521c2168c89085b503fa1714145c6b9276e13320fec5b506ca0f0c144912d0c7a43842d18219223e22144448893051643f412182df07a607f41fe8407203e448c89495d70222539c266428b8432447c02290e105160a248968ea71e02407a176c40305d9086610c90e121e20a24896840322560bb631e8a4885bf090cb4242d389221332145c289225a0a2c20580e5203d0a2e0368289225a0a2c072901f049e4382145c2d304fa0a2489680e52256407c2cb863d193a0f0c89395c921c213341458ff485a70e8413e8289225a44ac31e8dda851b2a242258a9085130a3416994df223e0b7cbab828885bf0b4ca6f82df223d0a36b0183af05a6438488f803f22160a3488f82d305bf101480f42d385a643841d7806b071653c488f42d3a1c2537c88f83a129e10a36895840107da44a489185e308563bec26691250d76193c23f944685171aec885428987da448a12ccc571a260c3c5f44217842e09648e0824f26010966125825123ed085e82390d9049a427a0a2c1df02fe1ef43df87b50f4e348c0a241d797362e7458e8a5f0fe22e820e9cd3116ca0fd41fc88f2839b072417641c594f23d8c53641a386321f2c8d6412382463f945b582d304b1048e6bd8bb480f700343908a16801b00343a487572baa01ec091416d8d761332091cdf31841044e66c8cee8183239c5b48baa814b21845c3844504fa23aa03dc00d07961d243ab95d50979004602e9562801f16a401c93930d2210443e888930afe213a006c00d001e044c3128e7c801f068c0068ee9107e003c75985751eae3dd415c807b201a093c1a58c51055a56f4008407b801a20fc0078eb31eea068c2ba8f57057205b477484430f9a4ecc80a8fc900ba1f54418879d007259040e981c5069a2c6479f8073048210142ed80a5075e036cab1400f801a068c774816d03a60d240e2834d068e003c58c8f3f00e609042028e2911e240040b5878a801f05b401c8091001a068c7748301107e31cc8068ca3049e3e0c808800f1eae03bc5f88ee71c5253543e687630fee19547ba9455057222ec10b828d0512187432995b4801b00340e6800d1d9205b403d85fd1ef101ee048800d1d92068c0b681d3038a0d3458c8f2b2e360904b4e400f86920d2cb28400d82da075c0068039107e16dc202807b001e3bcc35d8122801f05b40068039107e16dc202856f001e166c0d182ad05523a2476282b90516030476a83b50eba4052060c16d07920304279428b907e16dc0b686b102470efc14540c18932129c76e8c690cae1ffc060407b82da0034202978c801b20fc2db816d0ae6048c03d8113007e20d431287cd1d0a396c9d982b900190a2e2cd8e1883af0d2c1a38b4f2b7a068c1a483350e4657441a5834704fa01b445c844b1a05068e1b195ed034605b47ba8ec9170200fc79987d51062180c0e6c1130c4a39720d1d64106c605b41a481c5039a0d1c0eb8f8f1e7e3ba411f803f27261f343ea87f710620a2caff8fe90ae63c740488011200256f458f87211d66068c240888685173cfc41f8f571b120ae416f856d0515075e2d280db02da075cade8123107e16dcae786371281075e0eb83630be60d2c1a38b4f0562048c2cf87ec83af0d8c2f9816d06960d1c2b9859f0fda02441a4875b03ae07140e6834b068e1ac4ade89bf0cbe57a49d28683054a068c6e985f70792109c18145f7907e3b3448f86b48b4b0d8c2f985a50b3e05b42fb834b068e2a122fbc34b068e01b41df8c148b4b0d2c1a381232b7a15cc1588b4e8b3f02442cf8cba86c70d8c2d280910bee167c77745f784a2093c76645a580f6044c3128e61049a3a021b1c83f0b4a16dc0b683630bee15cc091807b022600fc79986250f9a1f447428e611cb63a0444986fb0ca235840fe965c8bef05b401c85a50bee3bbc79987d51062180e2cd88d88bef)))) (q (q (ReplayFast.packedGroup 6 0x42e00e8ac92eb20074aba868315921b9c08593a506a239ec4e344d791f2061e4768280821700740ae8ecf0eea2b2404a868116fe219448d822f0c8e518200ec5570eea1a0ca07801d030e19849ff8c33096e149c46d8369021622ac26b88488217155c341877527fe00740c38661035617a461984b72bd25c2c432809500d6019c492810b1175149e49f85268bd300740c3834b812a0d2a2abc7750d061a0433d940f003a061c0d5870b012a1f4447c88ed05020d2e4848ece830f061c00e877527fe0254340868306a217a44ab834b168a4e6434183510eea19dc3f0834e869700743408095030e1a0c1a885e912ae1dd438583d5122a0d3a0c3cb1f003a1dd49ff80950d021a0c3a587530d42246ca8a86a3030e064cb1183510aae07441a589570be20f9452880cd06a50076bac867b0d021b0404a801d01ca503ca18807d130a18c2360c0e50b021b8ca188a8d019e282ca30467f8e321c341ea466198761c946ff462d8cfe1a1c4814625924e3192286c7751a8d0a36146844d15110ffe373947485d30f2c17443e780b6558a1f1c08509ed0e9e09c8331047a087c27842d3929e3702109c11f05a6060c10942d3823e255c0c28213ac46010ca99806f01f21f2a0fbc11f281e289427841d993421e6c1ff82d322b5067e26086cf1be506664d1813f887e3f62043c27d074e178c04383cd00ba06644cd8a8d0c2e587400d827b00d604fc1f183ad033e076428784b102a50766a8088f4833f1b3c09c8b7304ea048c1098fb6827f0e9c2f183cd13361b3c54686172c3a5864180841f0732067c618813f067207d432d95ae833f009c7e38660827f0c043f28433175e2edc06f8d3f170a073a043c19904fa2a34321801b079225a4043815f027e54b41ef8427038606944988bfb2b5e07da09fc5e304fa190c1f38a8d079225a4043819916c209ec013801f002e0e9cb0c899b0036191409f81c103b2067a1d0c9a9071e0b5c6708a5e833f1d1c0cf41d9804e007c00b8747166223d209fc15f04fa006c0d281d911621d6409f821310c204644c34213970e29a20ecd46b033f1d4447a408784fa0664321801b04f607d403385e300d62cfc19c83c91b0a586431289e92b5e042404381d88333154c321850d079206643128507033e13045e2851d04fa0e9c2f1899b075e17cc322827b03d6084c31683250d821d2422383a08e9332946cd8c751c211b0613e8a8d109626744c589988c5b09f454683010d8251b468a8c551a3218b44da46c19aa6382a109c5cf042514365e285e3074e185cb0e96190c86154c2a48507033e178c4cd82c5079a1b3c13d806b04fa178c4cd801b0c8a054c2868fe31db6037a286c199033e178c19282b30d820b1c14380870a191b06357874907322d82316c09b1331058e32181628c4b1efca0d41638c1a09f400d85e30c76246c38886250f161c8c393830104f618b4294879d0d923d3c36083df02c61f966858efe8d83178c9fe83e9002e007c9e887bd079209d4330cbaf176e34fa316c63b0e4e178c31686611e9e109c0e581251e1d18b613e801b0bc6183438887270f1618ec3f2827104f618944cd8201167a18b421381cb0386049414786c11faa0acc7dd47e59236189422a866308d61f9428b8200933716acbd1498b8c6e00dc2ce820b13f21f3c9df8a56930b0de43bd827d003619ec34088ed0c8d0de613e801b06f2261433d860b0a9f1c242a74985930a3f6c432869f0d42551423395e506c526161bc85ab0ef61b142b7861686f35514321877b04fa09c4a8b837908aa02dcb4486cb129e1a8c71782a086f3253c13895170c8609ec3bd827d02a61a7434f8cf306f2119eba6943086f35a2415f80b70d421a742e785f3003658b436784c100822494a1e82ff08ce28543c18e9900460ac41bc497f8bc61404ba949758fd2558a2b6c01b0bbd12a625483d4897f1a84363856d097d256639083710d112536390861492930f042cd83808fd3016c02c87e892734efc5e1419b833628ca284c503051e51dc254850907a9247e36c8d8a91e714944588a4e8bb31fdc2ec48f18c2a0aec34183311cc523be30a86531c2d239e05a8f9491c740cc20591b28823469420891b291b316ac2ba87150fa122ee00d8fdf12fa0d4c40a87e11772255a353c6a702a5221e499878490f7346468783071a9121a6a3182808ebf230c3af83ee90b3093411f8f9890a3189c42d447b88f62a7c2238cec88f709bc23d484996b20b44683447b80da11ea288c3d50dca144223dcce704fa112c67a446188f61184b6984cc907f2fcc52c42499f6a092412790da906b20d4645483ba2be409412790e6906f320410f46318c620a02250d0fb222e444c80e84a1222118c6318826a904314bc140447b88c2391c266847b22a1205e0ad8eff1d451ffe39184c48fef101420190588fe343ac01e91cc843729dc611843d18550036006821a8a9f00342a747e7801a2a2a3ecc00d27391bce00686f2868700341a14191801a06423d4c00d0f511f460068fea8f97003441045df801a177a3e3c00d13b904de0068136873b00341ce47bf801a3eb23dec00d1f3d1ebe00689d489570034255479d801a2df2262c00d09891e2e00689d08f0700344bf4761801a285a08ec00d02391d7e006887a8ebb00344ba413f801a04fa147c00d051d1d6e0068f248eb3) (q (ReplayFast.packedGroup 6 0xa7e1758323053e0a0431984cb1c6610d214fc627099638cc2164277943239e2133c27904ce0414154865f040629cc48185af09ce0edc57242679ed2086e356867f020a385415493ef27e21c9432f810908da534420e870d0e32169400f9620820b086c27b821b020a3ef4277421b80da086c116c2a90e46033c199827b1011086e10d83230e4604dc39280d91186041415487190e1a197c10181cf0d02135c2e7421b8e4604dc39280d90552230c1758a2918b10416391810504ce0aa4af4865f0542086c39182eb045a28a438c8725004e0ca416e8fc124e24e941018fd3165e0fa42504267855257a432f82a104361c8c175822d1452009c19482dd0e4a3f0493893a50e1a0dc45978ead094108b615495e906461c6432f82a1004249c477a870d04062d3c3408371120601b437c421b8cbe0aa477a8f350e4606d607380d8820b0aa40da87190e1a080c08287d104035e444be41058cbe0aa479a80d90e4a0a840139271026e06d438f95e905d64e9437a82010c6e31640798a2d15860efc08242018cbe0aa479a80d90e4a0a840139271026e06d438f95e906460bac9d280cf04060a0447c868118b2086c1a38b4f0492446a0dac65f05520a8401395e906461c947e087190e1a080c0da8d0105021094a31971f0c6619dc1b88662836b189cbc887d0830f197c154868c826f0aa432f8137030e0a8a0c4d1ad258a4b2484281b5256504de09b818780324eda09bc65f05520a8409b82a906460bac2d7865f1e6a1c9438c870d0406061c14086d31d2a0c5c2c985cf0be2528c3c741878b5e0aa439287190e1a197c10188ed0b9e3f4c4e64137864616bc38c870d0cbe080c09b81890a521aac0c385c28313080c32f85af0b261c3438c813705520c8c392828111da173c7e941378da600a206cc0b7019f197c101801d011e0cbc19887190e4a0ca473682a3053e009c0108131019e04dc0c480d90cfe2944ac08200826f023c19480cf0cbe0cc415180270e4a39b438c801d040604dc100cfd307d504de047832f06522c7c32f83310e4a378c0e18e6d0546009c0678ead28ba09ac1408719287504161b683371191036613380d918bd033e04783290cbe0cc41519689011e0ca419887250e320cbc00e865f053e0a8c098802700324fc4101868d1fa64edc11d88bd039e139c7eb8a290209023e00e865f011e15e434380cf27e20a8c14f80270262561c11d968912ae30a42738fd7020b1ab4b4f834e81b3189c06c40cf8dce2b2404785af0d0e15e400e865f0406503cab79535019e09c411681051dea0a849388b4f0032374c7eb8e252a2a1bec4558352820b15dc69697011a16519427887e509ce30a45728fe312da26cc12687fc819f503c3738ac90502209c11c87770e5e36640138ef906360a84a1d8dc91fce13c446d834e811f197c101808f11da3f7a047c0cf0e2e023a067c01d019e31bc0d540cf819e5d6456440cfaa2a197c58f8f89019e3c0400c82cf0549033e5a295150cbe503c4108efc811f03849ff808f0e160f54a078281019e04dc082895706a5041600e940f0502033c0708bb9020a197c1528019004e008411d85810d5e379c0374137803a31bc61c865f0d1a1c2c1ea8203159256b41178bb91e7a1b24214897c819f197c00e868d0e160384b4482bf019e010447440cf84063d4416380cf0df6098c06b83e513d904163568fe709e2236c1a9408f8cbe1d14109808e81c31c5438485ab001a0f540a99570811f0c5c433828080cb560456e400d820a1c8c390800d00ca4e643a98e591ec9019600687230e4207bc0d5945f011209dcadb93a3040204143a980950b561c2400e8e590c26023c070813711b20194b6b413780ba12e2070d4b31cb21c8c39084f116ae42e463d400d820a196439180950e4200742ab818f0306011c2f480e101ce003409b96350d5d17a62ab804704ee373c08286590e4602542d596891c59155e07281050b561c8c39089510e2a219c74d828084ef19643a98723012a1c84a048e3f2ee6178c2e086a92a32069c0d5408fa732023c0d5809517f654c2100c7210e4619842d581051e761d4c00e8e59149e3f3c0e980e50082503c7e141058cb21d4c39180950b56182c37f8f3d0e460254305827d0b561c24390801d09e2041404a94091d3a2cf40e18d4a820b09f41008ea32f26217a00ec681003a1c243918095020a182c48d8152820b007439180950e121c8433d86810d061dd42ab83d50fa2173ca078c330d3e246c4bb97730ba22b2408294092e1619842f48c530c6209da330d5452c7206aa318c52506e62fe45a4847324fa498446591e284ef4b6c13b91cb047e494a2f4cc5306fb4bbc99291e926ea4d9494092630b360df22abc01d0d0255c2109c27d003623b200ec6810cf600743a982130d061a3a293d77910d10076341801d0cfe2944194832f0a4e01b4ac08dfc8a4f138c46780cd13dd084e00e870d0cf61a041b88623062e51840728212862f095c18b88f884270074194870d06e2042c311868328c2149c34d8915069e01b41094527803a1c341b8862328c21c94194832f13a6057c29383172b92230c4b289cf10d62792293c01d0e1a0dc431194610e4a24244e94265802e3782085c2651009007633d86810d061dd404a801d0dce2b2408586c50fa2269447c8e7b2b3651841a881ef0739) (ReplayFast.packedGroup 6 0x4434028901d00921ccc0e0818d2219014686f81f72236102c88c85970c7a083467187cf0ad258541d780512eda4072119c3bf05d907060e090de83ef437cb01910d03830704a7883bf223107061f6840522225d5c80e4051a232446c2cb863d0816437c028824f1e66338c75a85d5222243ec56c8caa831b446c1d79119008a0f1c1e5806d221e445486f81c1203a102c127818c83833c0454690fb2222090c1fe418da22a446488d863d195629447ed828b1959062e32287fe82cb0b6416e8b1a829b33cc043413b8276051a09cc21d134e059477285930466540a09accb516760b5c64441318b820b2a060c43b0181039e16b8da8801b003400e80e704fa006c70b83b314a1039e006801d015e3ff470b869d0192518407383311cc603de5649575052a18d2073d40f001a00747fe88b9019211442228aac819301b4057c00d003a1b3c056c01d2e61023ebbc8a72801b503c056800d06623dea006c0ad085202bc006940f10f256044be400d801a02bc056801b08521ddc073808f0e1e182c30689cc811f3cc4057400da81e10a40068e55015e02b400d80c905021ddc20380e707aa1b8404780e10cc218345e79701050e3e241d395631f8e3ddc57b83a0811f0034ba1808f0595039e321814c8193003472a827101ee0322006d515001a08f2064c2cf0a5e07040e893a30a5a3e22057d40f1ef602b6214940f03de03247f181cf185214cc13780af01c254c40738095026202b44ab823906a20e72098c0e110a608dc75d40e781c21c9406c8434815f0324a07826f168e3f8c0e78533185207bc13e8429015e0c0419480e70a8e0684393818d1fce51b409885f7021638cc2788139097a3d62098cfe30d5a2ad46868d1b1d163472073c329060209f4a0780e719021ab40448baf09e2498ca368221088a3632073c32904de07bcad18e550262099411a82cf02722ebc2788920815f503c0648fe3039e14cc61481ef04fa10a40738731047a214c15d8e55015e25447c486b5059902be04483510c4a02bc5b240e7812a503c064826f1852073c7f184290a8e02b47f380e71caa0d2c1a8862500963a7c27b81f709e20c6c09c969f07ca0ddc85f80892079039e3568fdd09e202245ab40c981ce03841988429050e032411e81348193039c21480e10662195c15882c701924e6c79440e786620254214846d0a8e3f9c149941109e202b4165886305923d446ae8c3b296a2fec46d827d0e7e08ac0368374815b062c05780ad11ba039a24ac70b0e2e0f52149c429066202542368293092a151c7f3827d2e0213c446d806d14b512560c580af015a301c46e857e88db0cc40f781592a2a04d61678095026a2ffa21ac42910c607bc1649561039210d46038445135510d60d2957f118504c62fe8131180d10a6a078429085b23ac22288608853503c13e8b86883b038404243eb973a11440368a5e871714d45cb434182a2088430741478682303458e836d028e309c2328c2486835e242288340828f051c60c844d18b609f453b434184f630aa0a3c36d00da29dc1c58c0d163a0b5c272845108ba10ec6158c2307323a8c1a0814717ed0d061cc86270d5a335c173878d0a1e1ddc1ea414780da29dc1c58c0d06da2c74b8e881f115e0b5c272845d02520d040a3849518490e2e13d8c2b00da114453b436d86da30ac2288c5b166a01b453b436d84f60e2c1b68c23181a30b449e976b14da0ecc61783111d950ece491860b0c1a160c2a78dc687170db4611862704fa29dc6168b1d099e1134613885b18310db613e843b14ed0d6e22e8b50865f3994ab142dd821e2d4a16cc10f17d10a963678bb485471ae401d88e51dee1f4c2b588831f350a7e02c805b0eb5099e62b8d2f0bf634aa11dd5dd0d9d08b667987288437439c24b91ee84070f54374867684031dac36141b592ea3af20c4c2b3064a15120c3cef900822ae4793884d0835058628d93f6826f256c40041259156265c082c0812ad90366092806d01b20c8c11640d985521c8c32f8105024a061c09b806d019e2f0406c868d2e023f5c5d78e3318510366092872300da036209bc2a90e4a1c643918187026e0494082865f1e6a1c3477a95e9064606d4154865f0542009c7e092711dea1a3403681610f5e12e41cc820082c31d4c75684bb117a05820c3c681024a0aa432f820300da061caf4832309ae197c1548719020a049409b806d030e0a8439195e900420c8c3928fc10cfe0f3432e943b1c820a020c3c681020a061a09bc1250e4601b409b41878552197c0c3868c82c33c6c0e78188824b197c1548105024a1a040b081878d461a3a0b0c1250d020074392870d0e46041432f82a91e6a1c649d28ef52bd20a849388fc108b20bac00c80210f7a0e240b08dd3030e29b459790130715061e0738e3282c3049434087250e1a1c8c32f82a9054200641c495e90e32008408292711dea11643de82eb274a3cd40b096e3030e1cdc07383b2830f0aa432f8dd30541049608282a90cbe0494af483231be659843464125820a197c1548f350e4a1c8c10d81250cfe0b1c0c385af0f96033c06c8cdd0bea132c23585790476315c71982eb178252941ad86b4847726cc85891bf202605cc5f582d914d904963918267026e036410d81050cbe0aa479a8725030e15e42358125053e0a8c0138ead117a08ec62c83031c65))) (q (ReplayFast.packedGroup 6 0xab404a8d4a88ff10e4019801b00de374c02e962308fb2f24559446da7765de221ccac3006a11b467f843888db13045618035006625ea21cd68d007634f221ac9a70676091201acd75206e00d487143418fde202c1a0442d863e35a2214c30300e50ff613e818687ef1a8c48c43e59a023a8c42f43e389ee01ca1b5c21f1d22387a1adc76d0ed2323211fd6ef17b208fc125906c857f29447ed425f856a138a122c2452c7254fc036977104be0f2c2d786cf12be0f1c04a82bf2d1224b41c7425faa7e0f2cbb885af0d9e257c1e3806d04be255c10c838e865f36144ab42c7911e22420c7c09528f202040c1818f124e00c41fb826307f10916a9f83cb008a4edc12242c1aa7e0f2c14dc04512f5097ea9f83c7079601149db895f075e097c3678fce84bf3e9c9788ba323710916367895f0c81083e358909b20f640d4847803f048a083c84f8229033e3bdc23f90910b66570c84a4245a11e0efc84d420fab92426c122908f077e40d401f909d17de18f41078942848b5724847909b077e40d4ae4908f012a53c44f985df2131083e2db904c8413357c1048da523e508261268a4683e70504aed419f8d763fb20cbc7c50fe6097a0b8c3c1041e55244a4409b8136001400680c9065d026e0b8827b0192340204cc099013629b20b8c00501920594393809502e20ecc7864171819200140b28f291a0622e422789b482cb1c9c04a870f02ca183430586a682cb0324393872102ca021468041658e423ff209ec643121d032603680c90e421b3c09e85e300da16242bc8727012a39d41b1413d80da001439382c10e4214042bb813d0cae2b9421f81ce827b09f409e817102ca0ac20b8cc0f15c9059635682c70f963bfc14d8362827b09f421640f782ca34a204ecdf300e5001604e8721000a02e60cf8072813b1c8400286cf07fa1c9c03fc06d0109001638d8721136201b40028547013a0ff41b587270e361c3c39086f5010a4eec70b97410e2602e415f9689032e285403f94308173420c05c8808800b4024390809d01ee4234844859901920ff41b587270dea41f40b890830c9e11fc03680850d6219c4678854b1142001427c813c82e303dc04e907d01920ff41b587270e361c840f98171010907ce83d908d27765d04284846b00a241cc01e847c82e3152c2838727013a03dc83d808905820bdc5968b8a81ef032403680b6813b1c8438d809d2e8203dc03689b081ef0ff4393872107c5027604e872109e23ff49dd84c107fa02b40b881f30112518407b88f083e71c849dd8ffd02e20ff456488f082e3151ca0783fd0a3a28dc7bf809b1da607bc3ae8c00813b1c8427884c107fa0dac393851d0dea0274104811f00a21ac4048824502e20d6c0f9841c848b10a478f8b6681931c6c39089b0813b13c439093bb06d61c9c38d86f51e5258e4284809d25324a3c63e928b0c9e00e4097409d8e361c8427893bb1e5214241fe809d038a0d4c06481470136111453e40c9812e027c5768af114be04acb56409dac7202441b587270e421bd404482c1013a032404f8a61048a5b7491a847f24750276048814714da02745308245246a48ec32783e488534a6433c928a883b051c69a8a6c817340cc84680b9056a58e483e43fd87fa182c3068727012a1c3c0a98f3d076613c21fec0730c16183439380950e1e054c79e83b3175d0f9623f812e874f047c5a8805086d70ebc1b594df071301cc55d83c325490daebbb83af0e42385ca6f8bed1f99032606487212776156435087750e1e173c393870f01123d54390838903de151c3ae836a871309f415d8e6304110326390872704fa0aec9dd85590d421dd438785cf05820224064854b276224fc7318b6c86d715f41a74209965e047c02840df9b1e2e22039d2c7083a4a841fe92c7241201cc20e92a1074e500c1ce80df235a38e45248833087a1f5c1b59085041210a21b5c41d25420e9ca018e3910524f4c06f804112fe0dac9598f13247901ce31b841d25420e9c963940307ca46b2017c0df008a0e24039897d078e086421a8375005d10d6039835288533cec91e439d873a4a8420ec04501be4f421ced2c7073a0ff696491ad046648221cec3a7073a46b21d3c37300e632e42028a8d21090e7601f940301be134441493d3073a4214020897f25660e9c91e8f130872500c96383e5949248221d3c39d210a0dae5908073020a010406f897f280600fc268882927a60e9c41593bf258e4824524836b0c6e1ac44218add065210721ced403007e1344419879f258e037c713923d2412292431b8f3a80e74b1c06d80e5235a42141ce859d011248f4120807307ca4a84a0184050b710f9606f83e180da0e121ced1ad01ca421401b80db258e4b242cb863d07c2289c61b92b304de213c1ce43e1a592102c84243c5885e10f4b4543a7a56610542128f132a2e48f21cec155247904e610e81390dd622fc452879683af075c59c424984923ed48768241220506965fd81a486ef0f8467543759bf65b2c2104107820e521a1a8c3110ff2111c462434b8bfa0c6e0ca86da85db0f14a9f42dd83de24da16cc5771dfd0b3610695071c0904ee13f813a85270ad47e28ab4851718544a687270109099688090e90486459211ec05509be560a024c0492ea507de46a88c8838342fc0a3418d876a0cda028c051203a070488695450382) (q (ReplayFast.packedGroup 6 0x32343bc972518c5114e1ba8ccd001a32ac5a084b319865c74211881f0a42215c66384532b510dd65a08cab258621dc412971d191a0dd4250441d991a12cc6618b41099e51b420e842289672d041a984b304f2323225cc533197912ce2598ccb2e3a207c3da9701176631c2259ca5b09d6081ca1b806d153912ae16a88b2894309e4548434d85aa0d32211c45d197a136c5a040058e560014396441d991a318c4b88bd1083a403c6a6441d83922d0416b82d119963aac638437581b60d4a04fc447155d026620e8099013d02160428614833f02dc1f74085884202143938423039653040e881c328c60dd4140940f065a0ebc05b875f05ce051c0298347023e080c26690e922c6067c8a14085a776021224fc5b508fb16740af40f58a7a187c04b80f488a7114c71f446d8b022b1207dc8d301f6090c127906a87bf0f7c2a440abab2e02ac03944339caa23fa1f5c11f122207f45548a83061e29c216fc5a305bd063e00b818e86930ca41a44035958600d2049c58701250f761e38738819f038406741e183ba07820dfc1bf1a4d0056010801483db13540f6439187720e4208ece6502390e763a586a486fb02544a942ef85220b2216ec33b06720bbc1594199832239920afcf210fb9040e3908c030c222562057c76104fa006c2d5961d0c2e1f1c4514019913646ca004c19904fa0df41b1855b0a3a0f740af80af02065de42be83df00125a5c50389fb0a7e27da004c1ef001214743ec839d003203e407282dc873b301c1f541038a3a156c1be819907ba02bc0af81ef06c603343a6862f1c02535c08183df073a164407283eb83de15ca1cec1ef06c603343ec971709560d8c13e8a5b0c2a08640728e32815f057c1b187d903de033413e80db1c7e02bc08183eb2ef21d14317843309560e72219c57b0b225e6415d890087d712cc4e5971687bb066413e83dd0a7610fc59a43dd833209f40a396b50a6e384a1c5c4e12ee506661be83630a3a3404313838b0dca55541ee81990a6e14cc0a380e11fbd0f763bb872902c61cb21c5c38b089a111c6ef85351bad0e2e1c58539087e2b9a1c5caf50a6a2baa1bec38b04fa0df421f844b093d0e2e1be843f089a2bbc28f8aea86fb0df46ec851f1bad0df622384450a422b8413e8df4813f35145564099883a026404f8a8286db0db45c4820f08962e72101c147023e080a1b6c20f07d50d26aba827d019e2872107c27b06922dec5cb88f306da2e8429a820f28d90db61b6834911e62e5c5bd800d028e525c59c436d84fa297c48b837d08762e54313836d1fbe01cc1d9834309e10db65bd837d06da11721beca4f0a4a0d2413e8a5f087621445ca436d87162e821a4c27d14be11345c442fb99fe09f414ec2c12c060a74680897d078e293c039880905f60d4c10c8a3d1c660cac05b42fb9baa55cc16b8ac0853b0b0413d829d07420b6e5278072853b09ecb018a51058254fc1e3802b28963a8c10c8f1b03a22a3416780731c6631b2115d2ad0d724ac2108cf7b00e5083e1888b3884070d1c02841d7878e5e4a0ddc64302a6170c41c41ad990e32b46538ca508ca2ce20c7c0270102034a060c0c114b10616039848d00a104b60208105025a1fa40c741718b3605c209cc945216104ce2f28eb9046d048668f8de916bd03f61a48b5481f7434c120926881ab08444f483e8817b13846be40938aee1604586406f946a01ca029c053215200dc8e54053807e2302019c13900de03541e58439006601b400d83c90242014c08b946301f203f414e8133084e070c5b19769030a154c46180ff01f6009c27584c1021a0864358836d084e070c2109463003602f429382db06be080c37783010e96145c03b81d70a26024c0a2413980a601bc06a83c900da006c09984270386518c09c83b3030b1bb4140413980de03541e4806d006610e400d81210266108402980fd0c2a178c036801b05b6030c04382b080a701bc06a83c900da0f2c019843900360484099842101fa03ec0139463023e014c4a781391b3a0bfc0c2861504f6021c009820f006e3d4a0c2c01b0766518209cc06f00da04ccbb4880880a710e403780d5023e01b400d81330d8e007402984e11da2164cbc888088267006c313862b0c5e4eec0618808824311f409040d58d9e01bc033806d00360ebc21c803301aa04e408f95c11706048400e892502662194a2b85752ed20614a5884330a2e035ca5280bd0da206b42d788c30a4a117c7198d54830b3ac417d958082730354037806d0036342406181bb12363dca06ac06f00ce01b400d8439006608ac6858927126203ec0298bfb055a515c17d8e1f0456342c315885b0b1215e42c0806700da006c1d780d502720914ac083cd0ef6191c138977315f6154c34c80771ac50356315885b045617443be826d06be1e5c0e187e1084e0f741e385531e7201dc292837c80a7047c00e805280df10e4019818508da0354b11806e88ff15dc2c1869f0d1d035623f80d52ac511fe00d80111f7111b60c28439006603342508e1f08da2194367805d0fc20ab423f80e90de511fe04a8bfb03de0f7c2a48ba4830b10e4019847f019a0614250c11f03de15520c2c47f019a10e4019846d00ba2fb425084ef095e12e407487cb030a1bca25cd6c30eaa390a250c6c70cfa1a1415680951cea179c6e180c288db0334236867d0d0a) (ReplayFast.packedGroup 6 0x884073959116e905de8ce836f2c06464c2cd81f9231e0efc1bd8615080240c4301882f1056220c9df8417028e10bc3908723233605dc8c8442f8dea000435d84c8882f00348c7440183f201b430a842f231d0dee0fc837b1a020324004919a86f707e430a436f83f20dbc818840507e6464c6fd919486df463c1b7806d085e18521b7c55d2326185420083ed23364654064841683f307e48cd9603232610041df863708f246648b6848508ad07e623c9199078618dc8c786bf0ac6222c418827d0a1216ac39081f92326166c301903106f258148cb847306f60e041f6927f06de4652284c0010a12580c8c9450988f246641e18637231e1afc2b1888b106209f4284447984fa18dc8c7900923260efc23c919b0ada000435d8563111620c4284c7b10c06437475f903088f3464c1df827d0c6e10048b684570b6e0cdc248847912de49fc00091972062008c0da8b732a31141e20191df08023c148f8836f21d912ee2d384ba8a035de447080b088ef140423a913f091e4cea23ac47708ea1332280d1412686120c99c44bd9ca6393a21bc7fb0dad09a66bc8269086d086e25e821b239113eeb80846b2ac25192273d0bf06da139c6d58b0109f30024a3644e7a17e02c413e9697164e0d8c06687e10c5616fc27393bb0186303a273c36d04fa0c0cabd82d709c2276cb80844b1ae50096180887b29560092270c4cb09ea01ca26bc4db1f7d1226159818114222602243c489090e1332268cbbf1c6d0d6e3b8835b191d07de46481f711a110a60e784288993172c2b58672825b0394096428fa7765d0414744bf9cee361a25ec26921c6123c8e8449b91ee5982234c8e500a1118e15a82b3063e57f2073c0e716ed1046208903288933b5c04196fe887f28f4aef88da848f091c0fe442f801a02da112cafd044a10bc22482d715a1076601b977c81ff3f1c13a80ff03b1103e2b8939288130c9c50e43c59a5a342a1dcc3b1088a04521dbc45107630ec458183b5888e04521d8c06d1bda10fc08a437f823e2ea402843179e320c5a1b2d6a514d90d76865903f0e7a415214fc39901090a3630a80e1016d097e45282fc848301743de41ed87e6102492e824123b504fe3ba90068237047c4888050822b097c608827b1b7a0bec12f8aeb194a04fc6eb8a0f130e1dcc313827108f602fc146943b0c0223cc0f68e0911620e64213842100d6046c40a975706da05245328eaf01d60452146c13f1bae23cc652827b1b7a1ddc70883110e86097c4c38627027e375c50781ed28da382422f83992f02109c231828c83db097c57581e91a66329450781ed1c1e2f94543836d07663844b0e823103b6207c35187b5009e35ba0f6c1ed05ae0db20f6c25f15d607a43c9881f03da0db2146c06b1029097e09f806d1bad04fe09f844b1c1904fe13e813e842f1dfca1d410581ca04120f1c543012e507207ac1df03c6502c07a41fb853e558a0ccc40b214105662bc85890bc6392a058c3af076e064405894631ba60664313842703a23a8c083c46909de13dc25f894e81635bdc13896f7020e02c40c883b7075e3f340ac8ef91b3a39ec4aa9769023613d20acc3af0322279c05884fb076205620ccc10703220a020accb0b077e2afa083c27b016206441d78def051a086451c8b9906ba0edc1d78e910caa1b2c27b40b1820e0ebc0c880b10502518c2c540b1875e0edc0c88107036a3be402080b1003607c41468def0432279c271972506561d144b5825f156621640818158820f0ebc0c881070ef60de4a1d8a87026d06461d7827d0b1609f4bbc87530322041c32993ba8323039410c8a3902bf09f439a411bae022182083c3af09ee0eda065c43b1a2d016eb2a8f9c80b317e41278dcc80af374cab18191023500862db85b5243d007e8fb802109764e141bf801f00b2011486c803700b64d241b283b90b6a48ac02b8b33107a4d8c5ae80cb0036558c77c84cd0062057c66480eb087a0f143e68aab24de17bc0c081fa819709f4137815524de09041e2837480b70164176849a80b34e140109335188e5e32010c01f06fe283200fc01f099a00ec915805d2692126c1bf85bd270a12ec1dc883d1dee39343f1401f80b6008414f9383097a4cd400f90d9081e580423c95331cca06649b982b10cd2041c06584bd266a007c14f9383033201749a48217076a4e1200fc05900b6007c0728b8c897b0ba424d43b586fe0ed47c3840f036a436224dd37f270a0f0c8fb849b21b200dc9c280ab17ae48aa24dd38506fe039491585b723ee4dfc0da84cd078600ec25e938486ff47dc9c2837f0b6e48aa1bfc49b266a00fc1d7837f26920f2425ec0ab1ded0dfe915849b266a00fc50483af00ae20f443a84bd0faa1f3c41893bf06fe10bc2eb44bd8936088c99a449ba5a601b41d783cb000e4dfc0559349270a12ec1ca8885279e4ecc91587e30936405424c8a9526e512ee2d196c087c316b41f044b989d61b3a254c929095104ee0d5813a89672ebc03944539bee0b5c6da442384fa27aa20ecc831425017e02f90d486eb32ac1ba8cbd0a8205ac20e827906a50dd653683751996108c646972d18c5108e5368cab084600346668453197a29b4211800d199a2d0463182d118e2128463f83070966330c264946c89430c947814423995612e4211437586ea29b2229c53f19790dd61ba8ccd08a6))))) (q (q (q (ReplayFast.packedGroup 6 0x14e442888d279e1f5c11190a1214612748274023801200142d6806704f618342bd85770c8609f400d863700463a8c213821900de03540a680d12762353c3fc801312962fec15a4023801200142d6827b079a130430686450c8609f44d480230972261c1c7876b00a60db40a496b90952264a029c27d0b5a261c13d89a9069e183403b809b165a02744b0835105ee4ec4029409d9e223a844c7409b84fa002400285ad04f626a41a7860d0af615dc32186372c5a25a40a693b106a2353a011c009069e16b41d78637004601dc04d8a65067a0f64202803f0e7a412a04dc009000a16b41e6837909e101de138951702aa2cb2011c5ad04e209f4306857b0af2008c73f815529fa009c584846f130e014e2a481188047002400285ad04fa0f34011959f071d008e00480050b5a0db413e827b13520d3c1e684c10c8a190c1bc894f0b9e299498889871ae2125c4638051051e40f2004c05304fa006c03b892b000a37cc00494df01610026002864306c6109c0e8821904fa0f94029801b00ee24ac039809b04f63c8c004892107fa02dc01181a68137014c039827d003601dc495809b04f63c8c7be8447159a2b9c18884f880ef001413e801b02b20d8a037c0050c4e25a47514053800a09f41b183e50c4e109c0e88dd3020d00965f8820518ce00dc8554005804a0f240024025804a3b1c029961c804b00148048025000a0f24277402580ee001455397010c4e191403785e10e9609ec13e805d2ebe014c00d8025013a5dec40a804107de24bc30b81db10c204ec2d582dc813b00143228aa7094e189c037874b04fa006c1c5894f2f3d0096002862700de17841e4827d004a5dec77c850b07d1009628e8005094e189c037827b04fa0174baf83c900a6006c0e18815008217843a5801b004a1b2c06180bc804b1b542f984c5013a2d3c6a980251a322ac46a481e929f5027664a818905b901de002827d0792374a037c3c907aa12b4120405380a6189c002827d00360f241d9834309e5014e00282ed0eee09f400d805d07925a0c1d9975f07520e742d28de5074a4fa413d870f0e121444253813b0f56048a002c27d003604f40028053076600342594053800a01bc13e864300a60354b0e8e69027a006c322807718725dec2f1838b12560ad435b821080ef0014037809d04fa190c02980d52a5a5864b0e813d003601dc2bc85ab125602ea06ad74d1dbd02ee02183dd1cd2026405d80ff175e035205dc41f03260fe41ef87e4813309f4bbd81ed03a2034449382c880ef001404e80532a5a09f400d8043124a5864b0e813d00de185c41c85e308da5dec0b094311d324e62029d61d027a3342002c13d000a587466880052c32587413e80b7027a01bc00d83dd00a6515c41c85ab017601da029c13d07ba0014b0c806f04fa006c02985790b5624ac04c80bb8aa603fc13d8312813309f405b807792be310c2a9818a80a7027409e83dd0c8a0014b0e827d016e190c1d7806f0c6e3d0c30b85e308da5dec0e581c303a213f41af821d1a161a6420c80770ebe483c02992db066e4bda002c09d04fa02dc321813d075e01bc00d86f50c1a1ddc1d986ff02a60e6c67980bb0c92140c22a800507ba0ac455a809912be068c4cf87952a4600fc09789bb219d054e32186ff0eee04f413e805d07ba0eb42c185c10ab2144407f8152827b027413e801b073e04f43218650827b02741cc8e6f00de09f4b0c8689027a02dc2a9878d02c609ec1494163ac3209f4b1c827b03160c4c10e816304ea181417b418b85f2071484c4163862608745c8827482a7067c08a413d813a39bc037827d1cd20e641c796191cde1a2413e895f069e261c4d4970106222e1c53584df00e50276a6f809d05b24fa432286431dfe205c12085830b825874bab94570b3e1bfc07f84cb01ab2edc08a409d80de09ec13e8e6f2e02017404e85ab192a126a04ec06f00ba5c04737827104f609f41c280d5157202743f68b991d1a111c47e40d58c8609f400d85e50c02287c7a18f3d0ac901be13e801b00de0f1c03580d50eee0ecc39187110e4e058c294822d0c8609ec09e86510a061e0c13a812303150356037806b078e09f400d80872c32035473783992e0207e46048b7304a6186413882f302a5094eb0c827d1ff61a2413a898683f301bc035827d03f20c6c05b41f984f60354b808e6f04fa2e1c06a8e6f00de021c1e38b2d05b50356037961d010e01ac1e383af00ba09f400d8637075a5dec13d81cb0386074440a81eb0db603540f6803303f22cb4479807283f31b3c33594570d620c042f981f9175a03f415482ad0512149428e870683f329d4332859d0e0a158a0f6cb8703172cb478d807281ab0a1c14c956080df09f402e8ab903165c04737864517c609ec3ff806f169e02e2037c18b01aa39bc5f1805d04fa558c037418b8c8a01743de8cd51dfd0356258818b2c3a03520c5cbe30c750356b8084b11fb609f400d805d17c63b1c322827104f6054c30085030ade164ca6f899b05ea374c77c8ab92ac60b740c48335169e199c21480d5165901be9f794df04fa374c03786450ffe062416281c480df09ec03793ef03da062c162406f84f612c431d970103da09f4b0c8689170e01ba0f6c1230712318205cc4f70171027e036809e81cf07ac1c789a9069e0ddc3b5835705ae07b440e87eb04a6) (ReplayFast.packedGroup 6 0x39c7fc80c11ff209c4009806b098203f4002802b01ce09f40438f01151a265c19881a118ba0244002827d12660ddc1c789a900de1db417180bf1a75021e13880e7000a28a44558155064a08dc2bc809d04e2001451488ab064a08dc19880fd2e02039c4518086813b0274a5a827f149d041e002827d08923b7cb7f405784fa189c213821901aa074402b82cf170d03f600980e71ff2001413e84f1175e01cc5288107170e128414382cf0596204c07e831d03a20a9c08c8af708c209c40d085ba8233001413e862701aa512c1e3873e820f039c2788baf020e189c03980e71ff2001413e8b8701aa128413880a11c6503f600280fc820f039c2788baf00e63fe413e83a081fb09c421f40e78ef609f400d80051aed031e0398a291989027e04f823681870014bb4409f880e0ce202bc0051451004e04f8df3013e09f413d8057018601cc07e80128187027c27b405784fa030c0da809f000a28ac13e80c3036a0f9c04f827104f63be4002823509ee01cc46d805705de3c32061c09f04fa09ec77c80050c6e030c0c380c700263c34b8080e709ea132c423803501fa38cc73f85811dfe26cc09c820b049e1f3c9a0937b12724ca207ec44d1525039e13e827b013e031c7868ef9000a01145288918818f027c1f1827d0186061c04f82711df2001447b8cbf145208d40aa81bf085a106c7ad8fcb0605030e04f8df304fa09ec04f80e700263be46e980c3018e0ad4138801b000a294478689052e023c0c1678041008a13d411a8c3b01620ef425f8be3092a05f2073c0c304fa3be46e9809f018e0ad40738cbf07c5039e04f827d1df200144cb8e7b1cfe3f7c45140c784f6001413e80c709c23fc4b8089970542162473f40c784fa031a061c09f04fa09ec15780c3018f004c2269694818709f41388ef9000a3fc409285ed132d02f600282be8177001449940af800a02bc51640b3860208744d384b515ae159ca77409f8ef6027a057c0050c6e03cc456818d03ed027e002943b06c50276002827d1d7e3bc204dc0052875021e24482b480f303cc1e08a2c80ef03cc5168e3303ee0924246817080df006c4c194d701650196002861480470194509893b1e46024c30e807701362e4c006806f00f2008c15b8b79181607746c1822102a2021c14182e5101e204442b87f304ba582c4e19701094636c2043c2212822218c6d8812b010e36b404e80bf159a050cbbc8131075502761a28196810f0d1406396ab0fe61f12037c09b1726021c0328a13052217fc80283272c0e04cc0e4951500de31e204dc09300ca3c8c03b893b010e284c238802316f2360cad6825b1815021e0328a130e963b840434093802659b2043c93b068a3c8c36a80131426021c03c809308a60b5c30e87691b0608842388b930dca36cca74880d11021a54b808db0812736dc6fb8ce9035e365a043cb79171e06bc5b840799652003450d4077804636da037c06f00d2018c50980e30f9603a41648e310de501be0328013050101965728a13002609bc03784a100c901be509826f03ea5c0403782911e06073404982cb0bb61d4c00980230a4e0fd2037c013004656041fa405389b211ea009c02304fa004c566402380a60b5c011827d2aee37da029c0df00472974009c4471ef900263918095000a0024bc9836302b2184a004c0e1028e580c384866b000a130405895710ca60dc434980091bba2b6c27981e11b565c0474688b480130014ab88e59084201b44be8005ac06190c0098009000a0f340578009000a0f34009827d003616ac0dd86c500dd004e0098005004640245ea4023804601e4029801300120ebc002827d003618dc1e687b900ee130413d81eb037601bc349961d0c2e178c0ac8b2d069e26a41c780b70eda1e4c45a881f115e080404d888d0fae021c180837d06a1021e4ae8b2d04fa17cc4b082551d4211a2011c02300f3014c009864500120ebc002827d0036580c04383790766259c7a185e302b201e41a794f114c9021e13e80050012580c13d81eb0036004c1e684c106da014c1d7806f0c2e3d0c2f1815900f226a41c78793103e1ed4a78814b25361734902406f8c8a190c004827d0036182c38e84f080a7001400480532c0609ec1e680130c8a190c13e801b013a056403787e712ce13c2029c27b04fa008c5c380130c86001400d8be72e02185c2f18159071e19bc02990092a8a3dbc35d935307e6432a029c009004609f40028b872e0238aa011c0130c8a00241d7800504fa006c31b83790d9e259c80485e30f72014a009c6450c8600241d7800504fa006c31b85950af215ec30685ad079a1304035827b00ce021c04f802306f2253c2e780531b0a2cfc17e8e632b66305c009946c8047008c00480050b5a09ec1e6827d17962e1a04fc08700460024002827b00d615ec322864304fa006c04e8427043201bc55981d12762027c25b82871ef5027e73180fc813b0db404f89a8810f008c004800504f61834322864304fa021c75189a9013a0db404fc2d105ae0e3c4a785cf1579027613e8009000a16b413d860d010e3a8c4d4830103d6008c033827100d60f3426085950c8a190c1d7801b0c6e17cc04f80530a460de405b8e3b1e220d2c060838f032a0c9409387590ed60b5c07383570e9e145440f86952919014e53a86650136223402987d711ad026e2e48a570041)) (q (ReplayFast.packedGroup 6 0x9bc2608b7f001e0b0413c806d145201e4008402384f201b413e84f9164d004613e8c931bb60db46ef8dab19ca0b44692970715d23592007ca730022008c00780e500c209e4036802f006e147418188de806f008c07480e500da003c0178037007209bc031806903520ca40508a2901c202e201cc06d1b7500de008800f01ca01b4270970104f200dc01c406194d20324b7f403980da037a01bc06d074659ac01b8c0b183e2fd41ac94bb176500de03683a3243200e401b8c60807301b46d740379be611740b98148805f003c008806d09ee0e22007c27904de0394008806d001e0644031827d0072057cb8084cb09ea2e9c1d581552c6a38ca011ca73002201b413e8023016208640728279001e1384b8080610c2a28a2011c06d04fa039413c8023007200bc03080371bee2e3c6da8d671bf2108c094831109a500de07280370c7201b46f9827900da0cfc1d180e500e63c243e58a410112025403a89db1b6d0256031806900da355c4db8d6b08ba24240b388b68113018c034806d04fa244c5bc890902ce0e1c22e40758d2e018c034806d1766276c3d989e31b7221f44858167123d01861d18b37190a327c65f8ca118d6079c22e84ab0dfa276a017c06d005e00e613e841c804709e407280e900c601a453980cd00da09f4b80806109c2132c27a8f4d07561c04007957d1c661cd2008c03904f2008c008827d00ea112c0904075a9b20044072806d04fa09bc0a18a7302be15f46fd815500ea108c719403980da13dc137803904f209f43c0801101ca01b41f08a7302be02242258422811301b446d8e3301d20bcc0df82192e02181a03ac44b002100e613c8011004609f46414011804601b4008402381ca09e4011802f84fa00bc39a8037a1122dbc0448ec2805f01b41e183e2804700bc0728022805f01b4007827d05d237cc017402380da003c011805104fa00dc0b58039193a258c6428c9f06b624241c285950b5e01b459b81e506ae207c401858f19321f2cb80812718d63d7416184df03aa0c6201cd60303de09bc122806d001e09f40718a2905e2049c1c285790b5e08dc0c0832904ce34bc6958b531a262ad43b195971eb900de036800f0046091401b826f00a20114b8795dd070a03dc51482b30af2501201bc06d001e0d94028402380c603a41808095008a01b414289471652096448586e705fa57740c0401184f2003e0118ae4800700dc97e824525ba46f405e909b0d22003c05e8003002206ac01b820925fa426c8de86dd01b500de12292dd017a426c202803703fa00e497f80d5017a426c00780370356001412292dd080a00e497f87210b5657ec974807502d646f42d4845b108608fa01bc24525ba02f484d8405237a000c00880371f0d003e001800f01fa004406540fd801e001412292dd017a426c2028147237a07f401c817525fe089c03d85e5077a08fc7c3400f848a4b7405e909b080a051c8de92fd0412003c0fe81750dba3e1c06dc0db25d1003e05e800e81b7091496e80bd213610148de8003077a02c400881fd00724bfc44f848125d6129c6c840d5800a091496e80bd213610148de83bd01625804240849325d64bdcae185bf020500461228010819702f401b824525ba426c2028f87237902f600180b7017a4bf494a80cb001a185205ec0bd0082000c7808a42819702f40208003000a4bf4521804f0c1102f60208245000602f41d79677016102f68de824525ba3e1c1f6975725d102461c98049016900e60fe824525ba125cb0091bc8007091496e809125fa1684072909b080a0db406d91bd0412003c01c81fd2726227c3ea810f0005024696e80e52136101406d8089249a356c8de4037812208fa007d1bd25fa082484d8037249a003c12292dc806f4844096909b237a4bf410687cd2766168c10480371d6a4ba40aa82571f164b9412292dd017a1a441d7826f03f502f6a2e85ef011a4bf484d92dd07d21a441dd95af1c060ef2048d1bd025a0224b0192dd21361014a788011875e0044058406f80360104304825e80af00147ef404f809e02f4037804f00ae3b6c0394057809e01bc13e80bd04f63dea027c27b0122004c0028a510792013cbb58056809f09f40f5809101aa03f4118881f0f6a032c009806f000a29441e584c11ef6041c1b6804f0296049c1678abc81fb0354065827d03d60244009806f07920f2c26083af000a0e3c7bd8793020e207c40d836d0f6a1fbc0a581b901fa1ddc7ef83490c52186c402837704c2173446640fd9c0e10ec57a40d584fa26a2065c27d03d601bc06a80cb1551035600297690c4601bc13e80d51a8610ec55b40d5812208c441188730ece13042b0939f0a720452048c06f000a09f4048976b1b4502460098005079601bc1a782171852041c62c406f84fa006c7fc80e700de004c1a786272a5a035404e809109820f2c1e48107084e321c0e581c301a2117428e81a4812302446628072813b09f454984471b96083a048c0050055021e549843b026901be0378ff904fa03f4b8080e7170d01be037801300e60f2c083801300de01cc0028a510792039c7fc827d010e043402b838f13522f4c1b640879ff209f400980fd00de01cc0f5800514a20f241e5970101ce021c3358057071e26a41b6876d09562af2043c2b505660c94afe8d53022901be26080fd000a004c015827d2e02) (q (ReplayFast.packedGroup 6 0x1439740e1800a1e12042c177233d01fe184834080d3065c00a816080cb51b4609401b8a0a4722004c0050316006c8048065000a0f2403f85ab00d2048c72c83ef001101fe00d800500ca021403f8173015e049c196817a810b006c1e480851b0a001415d80650e4e1c3c0b28f551cc605ea042c01b07920014042817280ff0014169807e81a322746b689d880370014b1a80ff0af2006c15d960301c2062c0b981bf079a0e6406840ff800a0aecb0180e10c26178c0c581730d9e06fc0e680d181fe0342091c00503950386002818b000a16ac79d86151cb2253415d86110396038439181231866387cb018ff705ce2d9462c893f2171048e00286150e4603840e5894d1cb20ebc2d58f3b2c06048c85c8b57022a051c29b8d5482473f3c0e98a4e81f335fc16b8b2481a300141dc40c7848a46da057c3c928c502563508142808f05b4028403183b6048a015d375091e4e0200ac015000a085c52886271fbe00c4bb583af008e013c0158073012a026401a83db013b01cc02780050c6e38cc46d88fb06760aa416581bb06b90266ba68ed8812b119c39f402b800a5dac00a802b175d011e00a80050056085c52886271fbe5dac022804f078e10d40c480a70432009c0638433148a1fb200ac04f002a00143138fdf0aa50056002821714a2189c7ef80312ed6005403583c9034a013c0c48219004e029c48c88c3006a21841b680af028e014408784ed1f6500c604d8743000a5dac3138015013200c40a8979e806300c404d87770aa61e3402380950efe0014bb59437175e4bbc864937704a2102c0d6409989fe00c6023809501361dfc002976b0c4e00c400b802701a20624bbd8399011a00145d784f11cee0274039403181361dfc002976b0c4e00540d781910086189c00a81af01361d0c002976b0062570407c969f2f3e12ca023c6272e9a011ca13409581361dfc3bb8741000a5dac31380150086058c027827106760ce475b82a705fe055410c83c907320f1c04c409180760252007c00f012101be007806e83c7003c55e4087801e021a0f0c00f07410776007850683b7003c4c4401b803617aa0eac00f108907460078224839b003c14f41cb801e0a3208dc00f0235030600780c08393003c1f54085801e02120e2c00f0539012600780488387003c11e41bf801e0a2a0c3c00f030d033e00780ce826f003c09b41bb801e20fa0dcc01b0c5906d60078b04835f006c5fd41ab80360f4a0d4c01b1149069e0078afe834b003c4fa41a1801e558a003c00f000d067e00781ea832f003c2954195801e0d4a0c9c00f158106460078f7a831b003c271418b801e34020c4c01b156505f600d892c82f7003c40440a7801e029a0bac00f071d022e00d808a82e7003c4be4055801e01520b8c00f19a5059e00789a882c7006c51f4161801e0d820afc00f1379056600789b482a7003c7804151803624c20a7c00f2d11053600d891a8297003cac04149803624320a1c01b295104f600d89028277003c7934139801e3be209ac00f242504ce00795928263003cab9412f803610aa095c01b07f504a60078608824f003c1404125801e07d2091c00f14c504860078a66823b003c54c4119801e2ac2018c01b0061044e0078a8e820f003c52a4103801e2b1a07ec00f159503de0078a6e81d3003c54040e5801e2a5a071c00f1549037e0078a9a81b7003c58340d5801e2b52066c00f15e5032e0078aa28193003c58940c5801e29f205ec00f161d02e60078b10816f003c55040ad801e29fa050c00f159d006e007801a812b090c207858c8127457c866817326ed023e31e8392811311741d3407ba56e18f495c4079801e010c08e4075891a00f40b8406d88061772034c00500f501662fc80590189018e13e804f016d018600288868097001452840398026012c01c83b1171e136c0398e9100c2018c1bf8069043e37e2034c04b171e0184031837f183a0ec43b2817b278a0c34094839680c7018c01c406180960ec45c784db00e600e46da84d71b2614d460e80ad1bf1012e1d88b8f09b6018460e8069009636d2034c0390efa01a46fc8d2b0d06053a034c0390efa2e3c1d88061183a043c29b81e704e621b43dd8faf1b2a34ac18f83d115c6327418a81e280c300e40308063ae5a34aa030c3b1001a37e429a8b8f09b636d47b5946d1a560c1c2508d948097525c1ba40399bee01846da876d007230741d88b8f0126397c087846506fe044c0288df10252359c9fd94111b2a36fc1538b1f060a0d54025928b09224a62030c061007230746fb83b1171e043c16a8d2b1ace05e46ca815129160c241ba40399bee0ec45c78e5f007237e4336806101260b546958d6702f232747478d9480c32e3c72f83e2807300341f1403782aa1882017c24d049642b2011d1c502aa45fa008c8491a31003e0728011001e09e4036827d14e6023c52d8b271406105428082192cde21949dd8bc9122a037c72c84c12e12276c0fb89c31159004613780e901c60394008827d001e01b45f688ef14e6296c4ab81552a762e9c2be87a9095e2192008c27d001e01b45f688ef01ca0044036800f00460c0413c84e717da09bc461815501c632c401784ef095e1d5a017c06d2dfe230c007827d0d9e215421c807714b5008e176823a80230c04007806d17da09e416084e71f0201b40078dbb0046) (ReplayFast.packedGroup 6 0x26e00280bc8117001405c4089800a02da043c00519bd01e60028bde80ef001466d4065800a2652031c0051321017e0028c4080af001461f404f800a3742026c0051b01012e0028da6806f001467e4035800a3912011c03b0d7e3bda00ec01d00c1005e3c694d702c100560a0817e802700bc81b400584f6008c0098015002e02ec025804f1fb600140058435018202cc1658a010489001613880170026008c0278063024a012c7ed8015075e001403c8035006e3f3c03b895502e100de7ed809d010e01ca011c063002600541d7800504e2017c31b804f07960f240928037009a16d44a08057239e3c148b98ff30f22008a02bc63700be16d44a0800508fa0b3403c913a809b017c002804d23860b34985404d80be001431b89410b6e45d4348921c806f004c1e483cb00be001401b903920a242d411990a0806f001400983cb108e013c2608015075e017c31b965b110a222c9e793b3106200dc85f81c106da0d3c0b3830f13b64054827893520a500de009804f0792019c0358015002e02ec002827102aa0d3c197808b14520cec52680e70149005e3bb809b069e015c31180650eee026c025840700c602ec00282710112038407f80d9009e0ccc01b804d013e39fc00b93b707de073c101409f85ce03ea044c51d00ca1ddc04d8063000a0644514805d0c0a31245188a3680cb1ddc04d834f00ae05240a1810b0096087c3bb809b00c6017c0028a2900b21aec0ba4037806e0ccc0b48c4480bf0194002804f2eb6004c02f80150c0a0014516834e80bf239c05a86f700bd019602780a300260db400a82fb000a5d6c0328271009609ec0508209145a02240f082d1013e3f6c0f182eb086d028e1d7801281434a948d892d10d224222047c18500b901de514803500ed023651e82470282265a03dc0811eda577a02ec00b011e01ec046805d141a0024517408d80f64a94058808c811f002c03d8013001601ec8d287c9011e02c402e81a1141a014483e83750882113c0838d51021e044a047c00b254a01ec046c0390c7a0024953407ba54a0024953863d075e46943e492050bae0b34446888920fa1f5c449804102a648d452982df03623b5c61a960f00a1002e0508cff001601ec024953f078e0ebc0398045276e0c64068822b08160834166836d0f9a13549e787e3241501ee022807b276e01cc18c80d10dba333a03dc1c507e2575c667400b8142002c039804500120234047807b256e0f0c75282cd0072222484083c71126028c025804f1d463f6c094813305be48e2051c00900f601cc7a395d70d9d023e0508073008a012404780a3075e0f0c69c83930d9e02a2051c03901460a6c09840a380963f6c051408f811a18f40479089041a482c3e693cf0582033421e844f16ba37741e392ac811b002c039800923520234bab88e2811b46c41e18ea5110a4ecc04640a985f63872046c009003246c41e18039078e469c05485d522f61744046823904ae3e2c8b740a9a3620024b2c8049145245bc0b78154801701cc00485d307e202a400c91b10b2e0f0c08683c3079e27148d385b507221714420888507ae4f3c0058874815301cc00480a9049e035c761863d07863a94442904b279e127483f810d878e00e206bc0a9049a091412180730b46011406b863d0786158c44687d70336332402840d782a64902054c3f101521b3c17d8130815301cc05480d72bae422206bc5a303b102a631e83c3058e39aa050ccff0141028e00a8174814300248d980a3000e002490692af008a34e405040a380120f1c95791b3008a48349db80a180124b4403983c30b3a1b3c0558395110a4f3c3f18499175d024e0b580a28113028404480a1089a36aa044c9ad002a064a034c63301ae09ac212814b011a0f12032c015069d018600886ce801b1dd4006801d031a026c09b401d86d6003600684c101ce0184004801b065a039c1ba801d0a3a114403440618036003419684c100120c0403280610a3a01a4a3680d480d3006c180844528da0282032c3b70036003419683310982002418080610a3a01a4228806480d3025c004800d00c2147400d832d09820c040938069021a02bc0a28b2480d3006c3ba80110d961a744e48331064e306c15980a72bfa0f2c4cc4061802220da006c11900190076008850c801b0034034801d001200443ba851d0e52018437281d4803b00447fe800d0982006c180801d00ae3e44044806d88a2056200ec0112775003627584c100221dd4091800d00123ff4286851d0a8e382c22e80a880370044004813e8023006c02b868100221b1400d812b06e22d2c2c5801100360dc437286810d8a04ac3ba815b027219da00dc6810cf604f410981728023219434180090cf61a04347814d28ae007400880411db204a44fe40118d0200440eb838480231a0c33d86810d1e11fc02b8011029a1744619801d0316002446181470d620ebcaf2811f068e1494019915d1076024c036801a802319ec3408011042604f4341841280231a0c008811984f605ea061c4c309b62c8a008c01d0d061c940e4870b0eea0f5435083710b9e0044061870300e5030e341845100ae22e2008c0c30eea046434181630b9e0074008811b08a2015c1d841198d0219ec09e821300a9030e34181190e9a114406183b082c709ec1dc4161940a117a0a1c0050811048e00483fe81ff)))) (q (q (ReplayFast.packedGroup 6 0x19416a81230112114403b406580a611342728073004a00e2029c0e70196003c071800900ca03dc02980b9065a00ac074847b037a043c43787b5069a0394044c1792e0213c421f40659c9202e2007c00f0112111406f406389ca00aa007c0a70172003c228800901621394073832b023201c403982d500ee128421f400f801e114403c400f8172039c00780a708a2018c03280b1010e139407a400f863e05e400780a1014f114404e40a18246114404b8315209a02c403b907b0572201a04fd72d01cd015e0598057013e1b6418587de812700f405640918ede14dca3e8451005621b407e810f1059020e191801a80fb4ec40aa979480f7542c18b4071804a03ea002c0050171013e187804e800b03ec0028069014901b603680d480b3016451486bd1c6501be19680e6809f0c54027405f80124ca474b91c880bb0024810913b049e438a017c31f01cd004e004802f002609448e7405b8012031c847824f25bd0106020818f284d004e009908e80930abc073401781ce28cc01d81f10656219c0c1811728ce1d043a2826d002e01f40974017abbe005c0d5842701b1005e004819d0106005c75d8106807700ec190831f014e57dc007877d0092515c02d810505fe1f0cb3886cc80b701040d44049807600940c3400f80760c7c0078321014e1e22007c0490076003c0c3404980760c7c191868a80775d6c0ae81570e820bf4096975b04da05740ab874105fa209c758803b1146011e15a80e6807b114402f403b8ef20c8c37380090e5600ec067957480771b9c19195f700dd00ae015844706d900ae05b844506d9008e29b811a801b0034030402181c204cc16b80a0801f003c01283cd071a000410d8009034600641d780210152046a010c0210436008c26690ed03ba18f41c183668047008410d8d41004601748fb4023807a0e0441593bf105e21744418adf0cea04ac325864d1f4218f431c863f0abe0504776887f01da12942744021843635048f591cd23e643ac8fa87f10806157cacc81412d8a137407586492c964792007c00f004a00040d186cf004243ac01191f480432ad4004802121da007c011c48f0219008615983c70032009431e811b097a11ac70a846301ad003e01280010346002436791ed23d62ad431e80230235000600c8025001200840558047075e00ac00083c7009212ec022803b001e0452024c6bb0c7a127c9a1403b81264df436e83f10cda432c048815324c9000600c802500420ebc00480ab0056011c0a0800100e20fc41b640018032008435f83af004a0024055802b078e1af49a38047007612ec0f9883501d603c407787cd26e200049d9866924523e2c80a8257056e0a8423180b8805700ac35e86bf04d208a4999402b80b61aec595932a804300640128009075e0084015804900b709a41149326809359f477b8bd7106a15ac3e990f712f24892015c0250d9e043401080250d9e2ad4011c3c7008a0094004802302ea086471980bc80470acc15a80492eba04ec230810900b6561470a86f10a31008600c80250d9e2ad415982b50012008401183c70056121c03d8669102613ec18f81810fda0924bae826480f711d423b84611ca2455c753975d204500ae01286cf0219008e01084cd004a1b3c55a82b3001212ec1d78023005608a489c402b956a00241d78bb1227643cc2db8bd7174635d49eb824304ae01ec87f4023804a00242d886cf156a0acca4c8b8500d65c0440984630a620a5c05c4021803200943678ab5056a0ebc01d8023004209a45eb90f680430094004848f003e121c01d84bb075e0f1c0108e5100565d7408890d70b8e4d82011c01902820094152402180460a8c0104093a6fa4d4c4c6848302224d9a038c6bd0d7e3944243936102224e0202ec63d02350066038800902360064038805d075e08a2047c0d101b101c602e8373004a01cc00483af011e122c242807125a616148da92cf00ba22a4348908c80e30174012807308e61214047837300120ebc057806700e246cc96692c129e222a43ed8fca80e30ab402e837300e2024c51d94f1115246aa049c40300b901c602e85a106e622ac0388f870d223f2c74387db210501c6021805d06e646ac208903302a2229c0388092815f0094047805d00e611cc1b98009075e57149608fb12356571402e811f033a1a4484140518e7e1afc2a8404780a2133402386bd22b902a658b91ce804b002406c802506da02a41e483cb075e036420a8009020e08645148a2d01e622b40fb89c316ba0b546ac402581520f2c2ec83c91e0a0ebc20a80af024234dc01287cd279e2d740cc8f1482431014201844315f242d2054c0d90792019c0a7817c814304840548431014104ae75486bb2ecd04a604f85fb015900160028166824f095c05c403988a200e2091c11901f311440744005800a03e2034c00500d1048600281d0823700141d84119800a0dd2089c0050385043600281b4821700140d34107800a0652081c005032503fe0028da081f700140c540e7800a05ea070c00516490366002817280ab001402a40d7800a23aa06ac00511710346002814a819b001436f40c5800a3d1a060c005177502f600281348177001409840b9800a049a05bc005024102d600281028167001460240b1800a2d32054c0051b89028e0028cf68143001406a409f800a031204ec00519f5) (q (ReplayFast.packedGroup 5 0x3424432806100d602e400c8339024a00843db8263045e25cc32d8897076a057a003c001004a1b3c00c8007002247ac8f69177057a09dc8e9401f800247cc00f8085042a45e2010c0d3120e00b44d784c6802700047d0400b8026016a000c00101cd00161fb806c8003000400480212966001c174800b0d9e041c00280d90176005c10c80588043000407d802500320084136801700660ebc0048037007e53c43fb855100a22f5a01bc009079a041c06c80bb1a6e017c1cc8bc68067005c1d7802b0012387cb9686cf0066154c3c682ad11b610346aa4021804200d607d8023800a0062010c0b901f6019c012800100861b3ca2b82ad05562254047401d8d9e21947d1400181f6007402293b7000100461e39463008a19ac012801110ca3e8c04a819f127e1344060836904620c4440e889902163a4a00ec0fb00d600ac012800900320ebc1e68021004653c400e80570e7e31dc0a9975d147a041a00ec01d2e5a5d6c5fe4023804600d408386bf028202ec02e972d2eb500860158025001200641d780b904ae00dca788041014a01a4010404184ae211c35888650082176448e8550806f211c01180350d7e050448e90f2806b59f499492150c7a1cf2019c4db02c5008e9938141227100560118037004a0ebc04b81df02d6114400a89e104da003c43280bf01ba1e8403f803501b200cc060835c806b00ec04c80fe802b11440118047006e025c0ef826d001e00ac00c80bf01ba1e943d087a30f4e1ed403f87bb10e200d418a853d002a06ca01ac03500962ecc07381790099008e02380cd012e114402781031032537441181b70f82008c3c34047806e0094029804700321b3c002404780a600243bc87ad00de1cac023801712ae09b45114053802200dc00c800500de014c0b580d901ce06e404c4053802200dc012800912ae236c02980650432044a032c0110012255c01288db00a6015e5d783990225014e070873b043100e6136800e806f113401c401b80ae046a007c0b9003600bc03280b9006e003c37a8eb100a614f407d89e108f601f42a68079062a00ac01284db25dd01e66258e571899014e03c845101ed00de03280b900a600dc041845101c5019605c801b8056021c0328053006e02241808eb100362f841848c4e806f003401b408980a603ec044802500c102264f0808719f2133c073972d08f602445f0408780ca021c00780fb004a1b3c3358e8f08f5021e03280f9001e03ec4f080250d9e028c33584cf0f32027c03c4065823a1144043401b8036014e0298451013a02e4032800f00a6114401b40778656039a032c05300ca1144058406581ce0cb4029800909ca) (ReplayFast.packedGroup 4 0x54004800500ee00bc00d8092801f01bc002c001000a017a003c001020e005403880090d9e00343be809f01f6058c335802b040e030c01e84511d1e02cc01780058076236a001c5fb0065000601a812701f601ac012801900120014367800f009e019403486b100ce0ebc001802d000e211c008800100420074014839b01b10086093805d1db204944ab804b0de500463508b15135e00a402e4001805a546449f8001008601340ff80408007013c03094570012001400c81270092000c02b80270212014c08084590fea0044046804b28ba071c06c40118012046449f8012801f018403483f70ff612dc0368059010200b461d821d000700840fe8003002201d401b400781ce001c007406d979a003a034c00f00f6039a00ec0e7003a003a032cd0901cd017e12b843e80bb06bc07340298052003a000c001195d016e073800105c1016678180e680af23a40074053852a039a028c2a701cd013e33e80e6809b00048bb404b84c6003a023c00121d9011600091f2808700048f540418002466201fc00122f100de0009170806700048f6402d8556039a011c2ad01cd008600091b88023000406340058032009405c806b0022008c0308865066a1edc0024011804602e401286cf0552001c0088325011d004600080250d9e0aa43fd82ad0cfa))) (q (ReplayFast.packedGroup 2 0x2c1e3821900a90016023802300a2007a001c001001201c408380070072000c03980330002010c00286bb00ee00bc094801301161e6405a40038056004406480030135004600080390d9e027c0b1866b006600140948301021e016a003c001020e01c401c800700221144062401180020024007800108a2) (q (ReplayFast.packedGroup 1 0xac00284db0061001600780008007041c003800300c600ac26d811b01b617ec222800101f60ebc0048019028200fc0228047000a16dc00b86b312ae) (ReplayFast.packedGroup 0 0x401c800900e2041c0038003001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35828 : (runProg 6 (evenMask 217) (s35828,get4 s35828 0) p35828).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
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
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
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
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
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
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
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
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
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
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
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
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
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
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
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
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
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
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h40 h48 h68 h76 h84 h86 h88 h102 h104 h106 h112 h116
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u68 Z1002 68) 84) 88)
  have u82 := (R u88 (R u84 (R u68 Z1008 68) 84) 88)
  have u92 := (R u88 (R u84 (R u68 Z1013 68) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s35828 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,(R Z6690 u116 116),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4568,(R Z7331 u83 83),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 Z1935 40),Z5130,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z2775,(R Z5791 u102 102),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z226 65),Z3773,(R Z6974 u92 92),(R u65 Z226 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z4784 u86 86),Z7623,(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2145,(R Z5361 u86 86),Z2145,Z2145⟩,⟨Z3002,Z6094,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z446 65),Z4038,Z7078,(R u65 Z446 65)⟩,⟨Z1500,(R Z4884 u106 106),Z7732,Z1500⟩,⟨(R Z2316 u47 47),(R Z5510 u26 26),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3199,(R (R Z6248 u83 83) u92 92),Z3199,Z3199⟩⟩,⟨⟨Z697,Z4320,(R Z7193 u82 82),Z697⟩,⟨Z1736,(R Z5006 u76 76),(R Z7850 u116 116),Z1736⟩,⟨(R u113 Z2530 113),Z5651,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R Z3316 u112 112),Z6496,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3617,Z6891,(R u65 Z25 65)⟩,⟨Z1025,(R Z4618 u102 102),(R Z7387 u83 83),Z1025⟩,⟨(R Z2024 u104 104),Z5156,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z2826 63),(R Z5816 u102 102),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z268,Z3842,Z6992,Z268⟩,⟨Z1285,Z4810,(R Z7647 u92 92),Z1285⟩,⟨(R Z2212 u47 47),(R Z5381 u86 86),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u127 Z3050 127),Z6134,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4100 u76 76),Z7119,(R (R Z509 u76 76) u106 106)⟩,⟨Z1529,(R (R Z4914 u76 76) u106 106),Z7757,Z1529⟩,⟨(R u48 Z2350 48),(R Z5540 u26 26),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3220,(R Z6286 u83 83),Z3220,Z3220⟩⟩,⟨⟨Z717,(R (R Z4386 u26 26) u102 102),(R Z7226 u82 82),Z717⟩,⟨Z1808,(R (R Z5028 u76 76) u102 102),Z1808,Z1808⟩,⟨(R u49 Z2547 49),Z5684,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3392,Z6540,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3663,(R Z6913 u82 82),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1082,(R Z4672 u106 106),(R (R Z7431 u92 92) u116 116),Z1082⟩,⟨(R u40 Z2042 40),Z5191,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R Z2881 u24 24),Z5860,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z309 15),Z3879,Z7015,(R u15 Z309 15)⟩,⟨Z1356,Z4836,(R Z7676 u92 92),Z1356⟩,⟨Z2242,(R (R Z5402 u86 86) u106 106),Z2242,Z2242⟩,⟨Z3094,(R Z6174 u82 82),Z3094,Z3094⟩⟩,⟨⟨Z581,Z4160,Z7140,Z581⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z4949 u76 76) u86 86),Z7789,(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2366,(R Z5563 u26 26),Z2366,Z2366⟩,⟨(R u127 Z3248 127),Z6344,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4452,(R Z7247 u82 82),(R u79 Z743 79)⟩,⟨Z1832,(R Z5049 u76 76),Z1832,Z1832⟩,⟨(R u113 Z2634 113),(R Z5723 u102 102),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3456,Z6582,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3735,Z6936,(R u65 Z129 65)⟩,⟨(R Z1154 u24 24),(R Z4743 u76 76),Z7475,(R Z1154 u24 24)⟩,⟨Z2108,(R (R Z5335 u26 26) u86 86),Z2108,Z2108⟩,⟨(R u113 Z2952 113),Z6058,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u88 Z382 88),(R Z3996 u26 26),(R Z7042 u82 82),(R u88 Z382 88)⟩,⟨Z1464,Z4863,Z7696,Z1464⟩,⟨(R u48 Z2259 48),Z5454,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u127 Z3151 127),(R Z6214 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4270 u86 86),Z7166,(R u79 Z656 79)⟩,⟨Z1659,(R (R Z4977 u26 26) u76 76),(R Z7816 u116 116),Z1659⟩,⟨(R u48 (R Z2477 u47 47) 48),Z5606,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u63 Z3265 63),(R Z6450 u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4512,(R Z7278 u82 82),(R u15 Z761 15)⟩,⟨Z1913,Z5101,Z1913,Z1913⟩,⟨(R u113 Z2731 113),(R Z5761 u106 106),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3506,Z6654,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3585,Z6698,(R u1 Z7 1)⟩,⟨(R Z887 u20 20),(R Z4590 u102 102),(R (R Z7338 u83 83) u92 92),(R Z887 u20 20)⟩,⟨(R u40 Z1939 40),Z5137,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨Z2779,(R (R Z5796 u102 102) u106 106),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z237 65),Z3795,(R (R Z6979 u92 92) u116 116),(R u65 Z237 65)⟩,⟨(R Z1256 u26 26),(R Z4789 u86 86),Z7632,(R Z1256 u26 26)⟩,⟨Z2149,(R Z5365 u86 86),Z2149,Z2149⟩,⟨(R Z3012 u106 106),(R Z6102 u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z452 65),Z4048,Z7106,(R u65 Z452 65)⟩,⟨Z1508,Z4892,(R Z7738 u116 116),Z1508⟩,⟨Z2327,(R Z5518 u26 26),Z2327,Z2327⟩,⟨Z3208,(R Z6256 u83 83),Z3208,Z3208⟩⟩,⟨⟨Z705,Z4340,(R (R Z7199 u82 82) u116 116),Z705⟩,⟨(R Z1762 u106 106),(R (R Z5012 u76 76) u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2534 113),(R Z5656 u106 106),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3322,Z6514,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3632,Z6899,(R u65 Z29 65)⟩,⟨Z1046,Z4632,(R (R Z7396 u83 83) u116 116),Z1046⟩,⟨Z2029,(R Z5160 u102 102),Z2029,Z2029⟩,⟨(R u127 Z2841 127),(R Z5821 u106 106),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z272,Z3849,Z6997,Z272⟩,⟨Z1321,(R Z4815 u26 26),(R Z7651 u92 92),Z1321⟩,⟨Z2218,(R (R Z5385 u86 86) u102 102),Z2218,Z2218⟩,⟨(R u127 Z3061 127),Z6148,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4120 u76 76),Z7124,(R u15 Z518 15)⟩,⟨Z1536,(R Z4919 u76 76),Z7761,Z1536⟩,⟨Z2354,(R (R Z5544 u26 26) u106 106),Z2354,Z2354⟩,⟨Z3224,Z6298,Z3224,Z3224⟩⟩,⟨⟨Z721,(R Z4404 u26 26),(R (R Z7230 u82 82) u92 92),Z721⟩,⟨Z1814,(R Z5033 u76 76),Z1814,Z1814⟩,⟨(R u49 Z2551 49),Z5707,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3397,Z6552,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3697,(R Z6917 u83 83),(R u65 Z68 65)⟩,⟨Z1086,Z4706,Z7439,Z1086⟩,⟨(R u40 Z2046 40),(R Z5316 u86 86),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z2912,Z5930,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z328 79),Z3885,Z7027,(R u79 Z328 79)⟩,⟨(R (R Z1388 u83 83) u92 92),Z4847,(R Z7680 u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2246,(R Z5410 u86 86),Z2246,Z2246⟩,⟨(R Z3118 u116 116),(R (R Z6186 u82 82) u92 92),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R Z589 u4 4),Z4172,Z7147,(R Z589 u4 4)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z4955 u76 76),Z7796,(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R Z5571 u26 26) u106 106),(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3252 127),Z6410,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4468,(R Z7252 u82 82),(R u79 Z747 79)⟩,⟨(R u68 Z1853 68),(R (R Z5074 u26 26) u86 86),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2670 u20 20),(R Z5732 u106 106),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3465,(R Z6590 u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),Z3756,Z6941,(R u84 (R u68 Z179 68) 84)⟩,⟨Z1171,(R Z4749 u76 76),Z7484,Z1171⟩,⟨(R Z2131 u106 106),(R Z5341 u86 86),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2958 113),Z6066,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u88 (R u68 Z396 68) 88),Z4004,(R Z7049 u82 82),(R u88 (R u68 Z396 68) 88)⟩,⟨Z1471,(R Z4868 u102 102),(R Z7709 u116 116),Z1471⟩,⟨Z2266,Z5471,Z2266,Z2266⟩,⟨(R u127 Z3162 127),(R (R Z6222 u82 82) u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4284 u86 86),(R Z7171 u116 116),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4983 u76 76),Z7835,(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2514 49),Z5615,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3269 63),(R Z6462 u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4522,(R Z7283 u82 82),(R u15 Z766 15)⟩,⟨(R Z1922 u102 102),(R Z5105 u26 26),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2739 113),(R Z5768 u106 106),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3527,(R Z6662 u116 116),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3594,(R Z6706 u116 116),(R u1 Z12 1)⟩,⟨Z935,(R (R Z4596 u102 102) u106 106),(R (R Z7350 u83 83) u116 116),Z935⟩,⟨Z1943,(R Z5141 u106 106),Z1943,Z1943⟩,⟨(R Z2801 u86 86),(R (R Z5801 u102 102) u106 106),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z247,Z3811,Z6983,Z247⟩,⟨Z1262,(R Z4796 u86 86),(R Z7638 u92 92),Z1262⟩,⟨Z2153,(R Z5372 u86 86),Z2153,Z2153⟩,⟨(R Z3017 u106 106),Z6110,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4074 u76 76),(R Z7110 u92 92),(R Z480 u26 26)⟩,⟨Z1515,Z4902,Z7743,Z1515⟩,⟨Z2340,(R Z5531 u26 26),Z2340,Z2340⟩,⟨Z3212,(R Z6264 u83 83),Z3212,Z3212⟩⟩,⟨⟨Z709,Z4357,(R Z7216 u82 82),Z709⟩,⟨Z1786,(R Z5019 u76 76),Z1786,Z1786⟩,⟨(R u113 Z2538 113),Z5662,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3327,(R Z6524 u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3639,(R Z6904 u82 82),(R u65 Z34 65)⟩,⟨Z1065,Z4644,Z7422,Z1065⟩,⟨(R u40 Z2034 40),Z5166,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u127 Z2850 127),(R Z5838 u106 106),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z294 u86 86),Z3861,Z7004,(R Z294 u86 86)⟩,⟨(R (R Z1336 u82 82) u92 92),(R (R Z4819 u26 26) u106 106),(R Z7659 u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2229,(R (R Z5390 u86 86) u106 106),Z2229,Z2229⟩,⟨Z3071,Z6156,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z550 79),(R Z4136 u26 26),Z7128,(R u79 Z550 79)⟩,⟨Z1545,(R (R Z4939 u76 76) u86 86),(R Z7766 u116 116),Z1545⟩,⟨Z2358,(R (R Z5551 u26 26) u102 102),Z2358,Z2358⟩,⟨Z3228,Z6312,Z3228,Z3228⟩⟩,⟨⟨(R u15 Z727 15),(R Z4420 u26 26),(R (R (R Z7235 u82 82) u92 92) u116 116),(R u15 Z727 15)⟩,⟨(R u40 Z1819 40),(R (R Z5037 u76 76) u106 106),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R (R Z2593 u82 82) u116 116),Z5711,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3420,(R Z6560 u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3706,(R Z6923 u83 83),(R u1 Z101 1)⟩,⟨Z1096,Z4728,Z7444,Z1096⟩,⟨(R u48 (R u40 Z2050 40) 48),(R (R Z5327 u26 26) u86 86),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u49 Z2921 49),(R Z6034 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z341 79),(R Z3976 u76 76),(R Z7031 u116 116),(R u79 Z341 79)⟩,⟨Z1400,Z4851,(R (R Z7685 u92 92) u116 116),Z1400⟩,⟨Z2250,(R (R Z5424 u26 26) u106 106),Z2250,Z2250⟩,⟨(R (R Z3122 u92 92) u116 116),(R Z6194 u82 82),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z621 15),Z4186,Z7158,(R u15 Z621 15)⟩,⟨(R Z1627 u24 24),(R (R Z4968 u26 26) u76 76),Z7808,(R Z1627 u24 24)⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z5591 u106 106),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3256 127),Z6430,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4480 u102 102),(R Z7256 u82 82),(R u79 Z751 79)⟩,⟨Z1873,(R Z5080 u86 86),Z1873,Z1873⟩,⟨Z2700,Z5751,Z2700,Z2700⟩,⟨Z3491,Z6610,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z194,Z3761,Z6945,Z194⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z4754 u26 26),(R Z7573 u92 92),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2137,(R Z5349 u86 86),Z2137,Z2137⟩,⟨Z2986,Z6078,Z2986,Z2986⟩⟩,⟨⟨(R u1 Z415 1),(R Z4014 u102 102),(R Z7057 u83 83),(R u1 Z415 1)⟩,⟨Z1481,(R Z4873 u102 102),(R Z7724 u116 116),Z1481⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z5479 u102 102),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3166 127),(R Z6228 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z688,(R Z4294 u86 86),(R (R Z7177 u82 82) u83 83),Z688⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4992 u76 76),(R Z7841 u116 116),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2521 49),(R Z5619 u102 102),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u63 Z3273 63),(R Z6478 u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z787 79),Z4542,(R Z7288 u82 82),(R u79 Z787 79)⟩,⟨(R u40 Z1927 40),Z5115,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨Z2750,Z5776,Z2750,Z2750⟩,⟨Z3538,Z6672,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R Z6884 u82 82),(R u65 Z21 65)⟩,⟨(R Z940 u20 20),(R Z4610 u102 102),(R Z7361 u83 83),(R Z940 u20 20)⟩,⟨(R u40 Z1981 40),(R Z5148 u102 102),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z5809 u102 102),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z262,Z3823,Z6988,Z262⟩,⟨Z1273,Z4801,(R Z7642 u92 92),Z1273⟩,⟨Z2189,(R Z5376 u86 86),Z2189,Z2189⟩,⟨(R u63 Z3036 63),(R Z6122 u92 92),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z502,(R (R Z4088 u76 76) u102 102),(R (R Z7115 u92 92) u116 116),Z502⟩,⟨(R Z1522 u26 26),(R Z4910 u76 76),Z7747,(R Z1522 u26 26)⟩,⟨Z2345,(R (R Z5535 u26 26) u106 106),Z2345,Z2345⟩,⟨Z3216,(R Z6276 u83 83),Z3216,Z3216⟩⟩,⟨⟨Z713,Z4368,(R Z7222 u82 82),Z713⟩,⟨Z1796,(R (R Z5023 u76 76) u102 102),Z1796,Z1796⟩,⟨(R u49 Z2543 49),Z5671,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3375,Z6532,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3645,(R Z6908 u82 82),(R u1 Z42 1)⟩,⟨(R Z1072 u86 86),(R Z4656 u106 106),(R Z7426 u92 92),(R Z1072 u86 86)⟩,⟨(R u48 (R u40 Z2038 40) 48),(R Z5177 u106 106),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u40 Z2865 40),(R Z5845 u106 106),(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3868,Z7011,(R (R Z298 u86 86) u102 102)⟩,⟨Z1343,Z4827,(R Z7665 u92 92),Z1343⟩,⟨Z2237,(R (R Z5397 u86 86) u106 106),Z2237,Z2237⟩,⟨Z3085,Z6164,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z557 79),Z4146,(R Z7134 u116 116),(R u79 Z557 79)⟩,⟨(R Z1550 u86 86),(R (R (R Z4943 u76 76) u86 86) u102 102),Z7782,(R Z1550 u86 86)⟩,⟨(R u48 Z2362 48),(R (R Z5557 u26 26) u102 102),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u63 Z3237 63),Z6332,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4436 u102 102),(R Z7243 u82 82),(R u15 Z735 15)⟩,⟨(R u40 Z1824 40),(R Z5042 u76 76),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2607 49),Z5716,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3451,Z6568,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3722,(R Z6930 u83 83),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1141,(R Z4738 u76 76),(R Z7458 u116 116),Z1141⟩,⟨Z2095,(R (R (R Z5331 u26 26) u86 86) u102 102),Z2095,Z2095⟩,⟨(R u113 Z2940 113),Z6042,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z349,(R Z3988 u86 86),Z7036,Z349⟩,⟨(R (R Z1416 u20 20) u26 26),Z4858,Z7692,(R (R Z1416 u20 20) u26 26)⟩,⟨(R u48 Z2254 48),Z5438,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u63 Z3128 63),(R Z6202 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4260 u26 26) u86 86),Z7162,(R u79 Z645 79)⟩,⟨(R Z1631 u24 24),(R (R (R Z4972 u26 26) u76 76) u106 106),(R Z7812 u116 116),(R Z1631 u24 24)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5599 u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3260 127),(R Z6440 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4502,(R Z7267 u82 82),(R u79 Z757 79)⟩,⟨Z1896,(R Z5087 u86 86),Z1896,Z1896⟩,⟨(R u49 Z2713 49),(R Z5756 u102 102),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3498,(R Z6620 u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3765,Z6970,(R u1 Z213 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z4761 u106 106),Z7604,(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2141,(R Z5353 u86 86),Z2141,Z2141⟩,⟨(R Z2991 u26 26),Z6086,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4024 u106 106),(R Z7067 u83 83),(R u65 Z434 65)⟩,⟨Z1495,Z4877,Z7728,Z1495⟩,⟨Z2295,Z5498,Z2295,Z2295⟩,⟨Z3194,(R Z6236 u83 83),Z3194,Z3194⟩⟩,⟨⟨Z692,(R Z4308 u86 86),(R (R Z7186 u82 82) u83 83),Z692⟩,⟨Z1730,(R Z5002 u76 76),Z7845,Z1730⟩,⟨(R u113 Z2526 113),Z5630,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3294 127),(R Z6486 u92 92),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4560,(R Z7294 u83 83),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1931,Z5125,Z1931,Z1931⟩,⟨Z2767,Z5787,Z2767,Z2767⟩,⟨Z3555,Z6682,Z3555,Z3555⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3575,(R Z6692 u116 116),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4578,(R (R Z7332 u83 83) u92 92),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 Z1936 40),(R Z5131 u106 106),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2776,(R Z5793 u102 102),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z227 65),Z3774,(R Z6976 u92 92),(R u65 Z227 65)⟩,⟨Z1235,(R (R Z4785 u26 26) u86 86),Z7626,Z1235⟩,⟨Z2146,(R Z5362 u86 86),Z2146,Z2146⟩,⟨Z3004,Z6096,Z3004,Z3004⟩⟩,⟨⟨(R u65 Z447 65),Z4040,Z7080,(R u65 Z447 65)⟩,⟨Z1502,(R Z4886 u106 106),Z7735,Z1502⟩,⟨(R Z2318 u47 47),(R Z5511 u26 26),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3200,(R Z6250 u83 83),Z3200,Z3200⟩⟩,⟨⟨Z702,Z4330,(R Z7196 u82 82),Z702⟩,⟨Z1737,(R Z5007 u76 76),Z7851,Z1737⟩,⟨(R u113 Z2531 113),Z5653,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3317,Z6502,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3618,Z6895,(R u65 Z26 65)⟩,⟨Z1037,(R Z4620 u102 102),(R (R Z7389 u83 83) u116 116),Z1037⟩,⟨(R Z2025 u104 104),(R Z5157 u102 102),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2834 127),(R Z5817 u106 106),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z269,Z3845,Z6993,Z269⟩,⟨Z1286,Z4811,(R Z7648 u92 92),Z1286⟩,⟨(R Z2214 u47 47),(R (R Z5382 u86 86) u102 102),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u127 Z3051 127),Z6136,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4112 u76 76),Z7120,(R Z510 u106 106)⟩,⟨Z1530,(R Z4915 u76 76),Z7758,Z1530⟩,⟨(R u48 Z2351 48),(R Z5541 u26 26),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3221,(R Z6288 u83 83),Z3221,Z3221⟩⟩,⟨⟨Z718,(R Z4392 u26 26),(R (R Z7227 u82 82) u92 92),Z718⟩,⟨Z1810,(R (R Z5029 u76 76) u106 106),Z1810,Z1810⟩,⟨(R u49 Z2548 49),(R Z5688 u106 106),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3393,Z6546,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3665,(R (R Z6914 u82 82) u116 116),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1083,Z4684,(R Z7432 u92 92),Z1083⟩,⟨(R u40 Z2043 40),Z5192,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u88 Z2889 88),Z5867,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u15 Z314 15),Z3880,Z7022,(R u15 Z314 15)⟩,⟨Z1364,Z4838,(R Z7677 u92 92),Z1364⟩,⟨(R u48 Z2243 48),(R Z5405 u86 86),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3096,(R Z6176 u82 82),Z3096,Z3096⟩⟩,⟨⟨(R Z586 u4 4),(R Z4162 u106 106),Z7141,(R Z586 u4 4)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z4950 u76 76) u86 86),Z7790,(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2367,(R Z5565 u26 26),Z2367,Z2367⟩,⟨(R u127 Z3249 127),Z6346,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4458,(R Z7248 u82 82),(R u79 Z744 79)⟩,⟨(R u40 Z1835 40),(R Z5050 u76 76),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z5724 u102 102),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3458,Z6584,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z173 68) 84),Z3737,Z6937,(R u84 (R u68 Z173 68) 84)⟩,⟨(R u88 Z1158 88),(R (R Z4744 u76 76) u106 106),Z7479,(R u88 Z1158 88)⟩,⟨Z2122,(R (R Z5337 u26 26) u86 86),Z2122,Z2122⟩,⟨(R u113 Z2953 113),Z6060,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u88 (R u68 Z385 68) 88),Z3998,(R Z7043 u82 82),(R u88 (R u68 Z385 68) 88)⟩,⟨Z1465,Z4865,Z7700,Z1465⟩,⟨(R u48 Z2260 48),Z5462,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u127 Z3152 127),(R Z6216 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4274 u86 86),(R Z7167 u116 116),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4979 u76 76),Z7817,(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2509 49),Z5607,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3266 63),(R Z6452 u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4514,(R Z7279 u82 82),(R u48 (R u15 Z762 15) 48)⟩,⟨(R Z1918 u102 102),(R Z5102 u26 26),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2732 113),Z5762,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3517,Z6656,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3589,Z6700,(R u1 Z8 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4592 u102 102),(R (R (R Z7340 u83 83) u92 92) u116 116),(R (R Z888 u20 20) u26 26)⟩,⟨(R u40 Z1940 40),Z5138,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2781,(R (R Z5797 u102 102) u106 106),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z238 65),Z3799,(R Z6980 u92 92),(R u65 Z238 65)⟩,⟨(R Z1257 u26 26),(R (R Z4790 u86 86) u102 102),(R Z7633 u92 92),(R Z1257 u26 26)⟩,⟨Z2150,(R (R Z5366 u86 86) u106 106),Z2150,Z2150⟩,⟨(R Z3014 u106 106),(R Z6104 u82 82),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z455,(R (R Z4058 u76 76) u86 86),(R Z7107 u92 92),Z455⟩,⟨Z1509,Z4896,Z7739,Z1509⟩,⟨Z2329,(R Z5519 u26 26),Z2329,Z2329⟩,⟨Z3209,(R Z6258 u83 83),Z3209,Z3209⟩⟩,⟨⟨Z706,(R Z4344 u106 106),(R Z7200 u82 82),Z706⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5014 u76 76) u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2535 113),Z5658,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3324,Z6518,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3633,Z6900,(R u65 Z30 65)⟩,⟨Z1048,Z4637,(R Z7397 u83 83),Z1048⟩,⟨(R u40 Z2031 40),(R Z5162 u102 102),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u127 Z2846 127),(R Z5822 u106 106),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z273,Z3854,(R Z6998 u116 116),Z273⟩,⟨Z1324,(R Z4816 u26 26),(R Z7655 u92 92),Z1324⟩,⟨Z2219,(R (R Z5387 u86 86) u102 102),Z2219,Z2219⟩,⟨(R u127 Z3062 127),Z6150,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4126 u86 86),(R Z7125 u116 116),(R u15 Z519 15)⟩,⟨Z1538,(R Z4920 u76 76),Z7762,Z1538⟩,⟨Z2355,(R Z5548 u26 26),Z2355,Z2355⟩,⟨Z3225,(R Z6302 u92 92),Z3225,Z3225⟩⟩,⟨⟨Z722,(R Z4410 u26 26),(R (R Z7232 u82 82) u92 92),Z722⟩,⟨Z1815,(R Z5034 u76 76),Z1815,Z1815⟩,⟨(R u113 Z2572 113),(R Z5708 u102 102),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3412,Z6554,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3701,(R (R Z6920 u83 83) u92 92),(R u65 Z70 65)⟩,⟨Z1093,Z4708,Z7440,Z1093⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z5321 u86 86),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u49 Z2914 49),(R Z5942 u116 116),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3886,(R Z7028 u116 116),(R u79 Z331 79)⟩,⟨(R (R Z1389 u83 83) u92 92),Z4848,(R Z7681 u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R u48 Z2247 48),(R Z5415 u86 86),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R (R Z3119 u92 92) u116 116),(R (R Z6188 u82 82) u92 92),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R Z590 u4 4),Z4178,Z7148,(R Z590 u4 4)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z4956 u76 76),Z7803,(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),(R Z5584 u26 26),(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3253 127),Z6412,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4470,(R Z7253 u82 82),(R u79 Z748 79)⟩,⟨(R u68 Z1859 68),(R Z5075 u86 86),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2671 u20 20),(R Z5736 u106 106),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3467,(R Z6592 u116 116),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z3758,Z6942,(R u84 (R u68 Z183 68) 84)⟩,⟨(R Z1181 u83 83),(R Z4750 u76 76),Z7485,(R Z1181 u83 83)⟩,⟨(R Z2133 u106 106),(R Z5342 u86 86),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2965,Z6068,Z2965,Z2965⟩⟩,⟨⟨Z406,Z4006,(R (R Z7050 u82 82) u116 116),Z406⟩,⟨Z1478,(R (R Z4869 u102 102) u106 106),(R Z7720 u116 116),Z1478⟩,⟨Z2276,(R Z5473 u102 102),Z2276,Z2276⟩,⟨(R u127 Z3163 127),(R (R Z6224 u82 82) u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z671,(R (R Z4286 u86 86) u106 106),(R (R Z7173 u82 82) u83 83),Z671⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4984 u76 76) u106 106),Z7836,(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2515 49),Z5616,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z6464 u92 92),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4524,(R (R Z7284 u82 82) u116 116),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1923,(R (R Z5108 u26 26) u106 106),Z1923,Z1923⟩,⟨(R u113 Z2743 113),(R Z5769 u106 106),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3528,(R Z6664 u116 116),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3595,(R Z6708 u116 116),(R u1 Z18 1)⟩,⟨Z936,(R Z4600 u102 102),(R Z7356 u83 83),Z936⟩,⟨Z1944,Z5145,Z1944,Z1944⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z5804 u102 102),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z258,Z3813,Z6984,Z258⟩,⟨Z1264,(R Z4797 u86 86),(R Z7639 u92 92),Z1264⟩,⟨Z2154,(R (R Z5373 u86 86) u102 102),Z2154,Z2154⟩,⟨Z3018,Z6112,Z3018,Z3018⟩⟩,⟨⟨(R Z483 u26 26),(R Z4082 u76 76),(R Z7112 u92 92),(R Z483 u26 26)⟩,⟨Z1516,Z4903,Z7744,Z1516⟩,⟨Z2342,(R Z5532 u26 26),Z2342,Z2342⟩,⟨Z3213,(R Z6270 u83 83),Z3213,Z3213⟩⟩,⟨⟨Z710,Z4358,(R Z7217 u82 82),Z710⟩,⟨Z1788,(R Z5020 u76 76),Z1788,Z1788⟩,⟨(R u113 Z2540 113),(R Z5663 u102 102),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3328,Z6526,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z35,Z3641,(R (R Z6905 u82 82) u92 92),Z35⟩,⟨Z1069,Z4648,(R Z7423 u92 92),Z1069⟩,⟨(R u48 (R u40 Z2035 40) 48),(R Z5173 u106 106),(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R u127 Z2852 127),(R Z5840 u106 106),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z295 u102 102),Z3863,(R Z7006 u116 116),(R Z295 u102 102)⟩,⟨(R (R Z1338 u82 82) u92 92),(R Z4823 u26 26),(R Z7662 u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2230,(R Z5394 u86 86),Z2230,Z2230⟩,⟨Z3073,(R Z6158 u116 116),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z551 79),Z4140,Z7131,(R u79 Z551 79)⟩,⟨(R Z1547 u86 86),(R (R Z4940 u76 76) u86 86),(R Z7767 u116 116),(R Z1547 u86 86)⟩,⟨(R u48 Z2359 48),(R (R (R Z5552 u26 26) u102 102) u106 106),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3229,Z6326,Z3229,Z3229⟩⟩,⟨⟨(R u15 Z728 15),Z4422,(R (R Z7236 u82 82) u92 92),(R u15 Z728 15)⟩,⟨Z1820,(R (R Z5039 u76 76) u106 106),Z1820,Z1820⟩,⟨Z2594,Z5712,Z2594,Z2594⟩,⟨Z3432,Z6562,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3716,(R Z6924 u83 83),(R u1 Z102 1)⟩,⟨(R Z1100 u24 24),Z4730,Z7449,(R Z1100 u24 24)⟩,⟨Z2083,(R (R Z5328 u26 26) u86 86),Z2083,Z2083⟩,⟨(R u49 Z2927 49),(R Z6036 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3978,Z7032,(R u79 Z343 79)⟩,⟨Z1401,(R Z4852 u106 106),(R Z7687 u92 92),Z1401⟩,⟨Z2251,Z5431,Z2251,Z2251⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z6196 u82 82),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z622 15),Z4188,Z7159,(R u15 Z622 15)⟩,⟨(R Z1628 u24 24),(R (R Z4969 u26 26) u76 76),(R Z7809 u116 116),(R Z1628 u24 24)⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),Z5596,(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3257 127),Z6434,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4484,(R Z7260 u82 82),(R u79 Z752 79)⟩,⟨Z1885,(R (R Z5081 u86 86) u106 106),Z1885,Z1885⟩,⟨(R u49 Z2706 49),Z5752,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3493,Z6612,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3762,(R Z6959 u92 92),(R u1 Z200 1)⟩,⟨(R u88 Z1216 88),Z4756,(R Z7577 u92 92),(R u88 Z1216 88)⟩,⟨Z2138,(R Z5350 u86 86),Z2138,Z2138⟩,⟨(R Z2987 u26 26),Z6080,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4016 u102 102),(R Z7058 u83 83),(R u1 Z420 1)⟩,⟨Z1482,(R Z4874 u102 102),Z7725,Z1482⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5489 u106 106),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3175,(R Z6230 u82 82),Z3175,Z3175⟩⟩,⟨⟨Z689,(R Z4302 u86 86),(R (R Z7178 u82 82) u83 83),Z689⟩,⟨Z1712,(R (R Z4993 u76 76) u102 102),Z7842,Z1712⟩,⟨(R u49 Z2522 49),(R Z5622 u102 102),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z6480 u92 92),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u79 Z792 79),Z4544,(R (R Z7290 u82 82) u116 116),(R u79 Z792 79)⟩,⟨(R u40 Z1928 40),Z5116,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2753,Z5777,Z2753,Z2753⟩,⟨Z3540,Z6674,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3614,Z6886,(R u65 Z22 65)⟩,⟨(R Z941 u20 20),(R Z4612 u102 102),(R Z7365 u83 83),(R Z941 u20 20)⟩,⟨(R u40 Z1984 40),Z5152,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2806,(R Z5810 u102 102),Z2806,Z2806⟩⟩,⟨⟨Z263,Z3826,(R Z6989 u116 116),Z263⟩,⟨Z1280,(R Z4804 u102 102),(R Z7643 u92 92),Z1280⟩,⟨Z2191,(R Z5377 u86 86),Z2191,Z2191⟩,⟨(R u63 Z3037 63),Z6126,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4092 u76 76),(R Z7116 u92 92),(R Z506 u76 76)⟩,⟨(R Z1525 u26 26),(R Z4911 u76 76),Z7754,(R Z1525 u26 26)⟩,⟨Z2347,(R Z5536 u26 26),Z2347,Z2347⟩,⟨Z3217,(R Z6278 u83 83),Z3217,Z3217⟩⟩,⟨⟨Z714,(R Z4372 u26 26),(R Z7223 u82 82),Z714⟩,⟨Z1797,(R (R Z5024 u76 76) u102 102),Z1797,Z1797⟩,⟨(R u49 Z2544 49),(R (R Z5673 u102 102) u106 106),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3376,Z6534,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3649,(R Z6909 u82 82),(R u1 Z43 1)⟩,⟨(R Z1074 u86 86),(R Z4664 u106 106),(R Z7428 u92 92),(R Z1074 u86 86)⟩,⟨(R u48 (R u40 Z2039 40) 48),Z5184,(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨Z2870,(R Z5846 u106 106),Z2870,Z2870⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3873,Z7012,(R (R Z299 u86 86) u102 102)⟩,⟨Z1344,Z4828,(R Z7666 u92 92),Z1344⟩,⟨Z2238,(R (R Z5398 u86 86) u106 106),Z2238,Z2238⟩,⟨Z3086,Z6168,Z3086,Z3086⟩⟩,⟨⟨(R Z562 u76 76),Z4152,Z7135,(R Z562 u76 76)⟩,⟨(R Z1552 u86 86),(R (R Z4944 u76 76) u86 86),Z7786,(R Z1552 u86 86)⟩,⟨(R u48 Z2363 48),(R (R Z5558 u26 26) u102 102),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u63 Z3238 63),Z6334,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z738 15),Z4440,(R Z7244 u82 82),(R u15 Z738 15)⟩,⟨Z1826,(R Z5044 u76 76),Z1826,Z1826⟩,⟨(R u49 Z2609 49),(R Z5717 u102 102),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3452,Z6570,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3726,Z6933,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1142,(R Z4740 u76 76),Z7459,Z1142⟩,⟨Z2096,(R (R Z5332 u26 26) u86 86),Z2096,Z2096⟩,⟨(R u113 Z2943 113),Z6050,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z353,Z3990,(R Z7038 u82 82),Z353⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z4859 u102 102),Z7693,(R (R Z1418 u20 20) u26 26)⟩,⟨(R u48 Z2255 48),Z5440,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u63 Z3136 63),(R Z6204 u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4262 u86 86),Z7163,(R u79 Z646 79)⟩,⟨(R u88 Z1646 88),(R (R Z4973 u26 26) u76 76),Z7813,(R u88 Z1646 88)⟩,⟨(R u48 (R u40 Z2465 40) 48),Z5600,(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨(R u127 Z3261 127),Z6442,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z758,Z4504,(R Z7268 u82 82),Z758⟩,⟨Z1897,Z5089,Z1897,Z1897⟩,⟨(R u49 Z2718 49),(R Z5758 u102 102),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3500,Z6622,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z218,Z3767,(R Z6971 u92 92),Z218⟩,⟨(R u88 (R u84 Z1226 84) 88),Z4763,Z7611,(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2142,(R (R Z5354 u86 86) u102 102),Z2142,Z2142⟩,⟨Z2992,Z6088,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z437 65),Z4028,(R Z7070 u92 92),(R u65 Z437 65)⟩,⟨Z1496,Z4880,Z7729,Z1496⟩,⟨Z2300,Z5506,Z2300,Z2300⟩,⟨Z3195,(R Z6242 u83 83),Z3195,Z3195⟩⟩,⟨⟨Z694,(R Z4310 u86 86),(R (R Z7190 u82 82) u92 92),Z694⟩,⟨Z1733,(R (R Z5003 u76 76) u102 102),(R Z7846 u116 116),Z1733⟩,⟨(R u113 Z2527 113),(R Z5636 u106 106),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3295 127),(R Z6488 u92 92),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4562 u106 106),(R (R Z7295 u83 83) u92 92),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1932,Z5127,Z1932,Z1932⟩,⟨Z2768,Z5788,Z2768,Z2768⟩,⟨Z3557,Z6684,Z3557,Z3557⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3578,Z6694,(R u1 Z5 1)⟩,⟨(R (R Z885 u20 20) u26 26),Z4580,(R (R Z7333 u83 83) u92 92),(R (R Z885 u20 20) u26 26)⟩,⟨(R u40 Z1937 40),Z5135,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2777,(R Z5794 u102 102),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z232 65),Z3793,(R Z6977 u92 92),(R u65 Z232 65)⟩,⟨Z1247,(R Z4786 u86 86),Z7629,Z1247⟩,⟨Z2147,(R Z5363 u86 86),Z2147,Z2147⟩,⟨Z3006,Z6098,Z3006,Z3006⟩⟩,⟨⟨(R u65 Z449 65),Z4044,Z7097,(R u65 Z449 65)⟩,⟨Z1503,(R Z4887 u106 106),Z7736,Z1503⟩,⟨(R Z2319 u47 47),(R (R Z5512 u26 26) u102 102),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3201,(R Z6252 u83 83),Z3201,Z3201⟩⟩,⟨⟨Z703,(R Z4334 u102 102),(R Z7197 u82 82),Z703⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5009 u76 76),(R Z7852 u116 116),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2532 113),(R Z5654 u102 102),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3318,Z6510,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3619,Z6896,(R u65 Z27 65)⟩,⟨Z1038,(R Z4624 u106 106),(R Z7391 u83 83),Z1038⟩,⟨(R Z2027 u104 104),(R (R Z5158 u102 102) u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2837 127),(R Z5818 u106 106),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z270,Z3847,Z6995,Z270⟩,⟨Z1287,Z4812,(R (R Z7649 u92 92) u116 116),Z1287⟩,⟨(R Z2215 u47 47),(R (R (R Z5383 u86 86) u102 102) u106 106),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u127 Z3056 127),Z6138,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4116 u76 76),Z7122,(R (R Z511 u76 76) u106 106)⟩,⟨Z1532,(R Z4916 u76 76),Z7759,Z1532⟩,⟨(R u48 Z2352 48),(R (R Z5542 u26 26) u102 102),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3222,(R Z6290 u83 83),Z3222,Z3222⟩⟩,⟨⟨Z719,(R (R Z4394 u26 26) u106 106),(R (R Z7228 u82 82) u92 92),Z719⟩,⟨Z1812,(R Z5030 u76 76),Z1812,Z1812⟩,⟨(R u49 Z2549 49),(R Z5692 u106 106),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3394,Z6548,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3668,(R Z6915 u82 82),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1084,Z4692,(R Z7433 u92 92),Z1084⟩,⟨(R u48 (R u40 Z2044 40) 48),(R (R Z5313 u26 26) u86 86),(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u88 Z2900 88),Z5872,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u15 Z317 15),Z3881,(R Z7024 u116 116),(R u15 Z317 15)⟩,⟨Z1366,(R Z4840 u102 102),(R Z7678 u92 92),Z1366⟩,⟨Z2244,(R Z5406 u86 86),Z2244,Z2244⟩,⟨Z3100,(R Z6182 u82 82),Z3100,Z3100⟩⟩,⟨⟨(R Z587 u4 4),(R Z4164 u106 106),Z7144,(R Z587 u4 4)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z4951 u76 76) u86 86),Z7793,(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2368,(R (R Z5567 u26 26) u106 106),Z2368,Z2368⟩,⟨(R u127 Z3250 127),(R Z6402 u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4460,(R Z7249 u82 82),(R u79 Z745 79)⟩,⟨Z1846,(R Z5054 u76 76),Z1846,Z1846⟩,⟨Z2668,Z5729,Z2668,Z2668⟩,⟨Z3460,Z6586,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3739,Z6938,(R u68 Z174 68)⟩,⟨(R u88 Z1159 88),(R Z4745 u76 76),(R Z7480 u116 116),(R u88 Z1159 88)⟩,⟨Z2128,(R (R Z5339 u26 26) u86 86),Z2128,Z2128⟩,⟨(R u113 Z2955 113),Z6062,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u88 (R u68 Z391 68) 88),Z4000,(R Z7047 u82 82),(R u88 (R u68 Z391 68) 88)⟩,⟨Z1468,Z4866,(R Z7702 u116 116),Z1468⟩,⟨(R u48 Z2261 48),(R Z5464 u102 102),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u127 Z3153 127),(R Z6218 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4278 u86 86) u102 102),Z7168,(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4981 u76 76),Z7833,(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2510 49),(R Z5608 u102 102),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z6454 u92 92),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4518 u102 102),(R (R Z7280 u82 82) u116 116),(R u15 Z764 15)⟩,⟨(R Z1919 u102 102),(R Z5103 u26 26),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2733 113),Z5763,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3521,Z6658,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3591,(R Z6702 u116 116),(R u1 Z9 1)⟩,⟨(R Z889 u26 26),(R (R Z4593 u102 102) u106 106),(R (R Z7341 u83 83) u92 92),(R Z889 u26 26)⟩,⟨Z1941,(R Z5139 u102 102),Z1941,Z1941⟩,⟨Z2790,(R (R Z5799 u102 102) u106 106),Z2790,Z2790⟩⟩,⟨⟨(R u65 Z239 65),Z3800,(R Z6981 u92 92),(R u65 Z239 65)⟩,⟨(R Z1259 u26 26),(R Z4791 u86 86),(R Z7635 u92 92),(R Z1259 u26 26)⟩,⟨Z2151,(R Z5370 u86 86),Z2151,Z2151⟩,⟨(R Z3015 u106 106),(R Z6106 u83 83),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z459,(R (R Z4060 u76 76) u86 86),(R Z7108 u92 92),Z459⟩,⟨Z1510,Z4897,Z7740,Z1510⟩,⟨Z2330,(R Z5521 u26 26),Z2330,Z2330⟩,⟨Z3210,(R Z6260 u83 83),Z3210,Z3210⟩⟩,⟨⟨Z707,Z4348,(R Z7201 u82 82),Z707⟩,⟨Z1765,(R Z5015 u76 76),Z1765,Z1765⟩,⟨(R u113 Z2536 113),Z5660,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3325,Z6520,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3635,(R (R Z6901 u82 82) u83 83),(R u65 Z31 65)⟩,⟨Z1063,Z4638,(R Z7411 u92 92),Z1063⟩,⟨(R u48 (R u40 Z2032 40) 48),(R Z5163 u102 102),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R u127 Z2847 127),Z5835,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z275,Z3858,Z6999,Z275⟩,⟨Z1333,(R (R Z4817 u26 26) u102 102),(R (R Z7657 u92 92) u116 116),Z1333⟩,⟨Z2223,(R (R Z5388 u86 86) u102 102),Z2223,Z2223⟩,⟨(R u127 Z3063 127),Z6152,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4132,Z7126,(R u15 Z525 15)⟩,⟨Z1539,(R (R Z4937 u76 76) u86 86),Z7764,Z1539⟩,⟨Z2356,(R Z5549 u26 26),Z2356,Z2356⟩,⟨Z3226,Z6306,Z3226,Z3226⟩⟩,⟨⟨Z723,(R Z4412 u26 26),(R (R Z7233 u82 82) u92 92),Z723⟩,⟨Z1817,(R Z5035 u76 76),Z1817,Z1817⟩,⟨(R u113 Z2573 113),Z5709,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3417,Z6556,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z88,Z3703,(R Z6921 u83 83),Z88⟩,⟨Z1094,Z4724,(R Z7441 u116 116),Z1094⟩,⟨(R u48 (R u40 Z2048 40) 48),(R Z5322 u86 86),(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨(R u49 Z2917 49),Z6030,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3895,Z7029,(R u79 Z335 79)⟩,⟨(R Z1390 u92 92),Z4849,(R Z7683 u92 92),(R Z1390 u92 92)⟩,⟨(R u48 Z2248 48),(R Z5416 u86 86),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3120 u92 92),(R Z6190 u82 82),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R Z591 u4 4),Z4180,(R Z7149 u116 116),(R Z591 u4 4)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z4963 u76 76),Z7804,(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2397 u106 106) u112 112),Z5587,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3254 127),Z6418,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4474,(R (R Z7254 u82 82) u116 116),(R u79 Z749 79)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5078 u86 86),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R Z2672 u20 20),(R Z5737 u106 106),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3488,Z6600,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z186 68) 84),Z3759,(R Z6943 u116 116),(R u84 (R u68 Z186 68) 84)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z4752 u86 86),(R Z7486 u116 116),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R Z2134 u106 106),(R (R Z5343 u86 86) u102 102),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2977,Z6070,Z2977,Z2977⟩⟩,⟨⟨(R u1 Z408 1),Z4008,(R Z7051 u82 82),(R u1 Z408 1)⟩,⟨Z1479,(R Z4870 u102 102),Z7722,Z1479⟩,⟨(R (R Z2289 u106 106) u112 112),(R (R Z5474 u102 102) u106 106),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u127 Z3164 127),(R Z6225 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z682,(R (R Z4288 u86 86) u106 106),(R (R Z7175 u82 82) u83 83),Z682⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4988 u76 76),(R Z7837 u116 116),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2518 49),(R Z5617 u102 102),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3271 63),(R Z6474 u92 92),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z4526 u106 106),(R Z7285 u82 82),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u40 Z1925 40),(R Z5112 u26 26),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u113 Z2744 113),(R Z5771 u106 106),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3531,Z6668,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3596,Z6710,(R u65 Z19 65)⟩,⟨Z937,(R Z4602 u102 102),(R Z7357 u83 83),Z937⟩,⟨Z1977,Z5146,Z1977,Z1977⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z5805 u102 102),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z259,Z3816,Z6986,Z259⟩,⟨Z1267,(R Z4798 u86 86),(R (R Z7640 u92 92) u116 116),Z1267⟩,⟨Z2155,(R Z5374 u86 86),Z2155,Z2155⟩,⟨(R u63 Z3024 63),Z6118,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4084 u76 76),(R Z7113 u92 92),(R Z484 u26 26)⟩,⟨Z1520,(R (R Z4905 u76 76) u86 86),(R Z7745 u116 116),Z1520⟩,⟨Z2343,(R (R Z5533 u26 26) u102 102),Z2343,Z2343⟩,⟨Z3214,(R Z6272 u83 83),Z3214,Z3214⟩⟩,⟨⟨Z711,Z4359,(R Z7219 u82 82),Z711⟩,⟨Z1789,(R (R Z5021 u76 76) u102 102),Z1789,Z1789⟩,⟨Z2541,Z5669,Z2541,Z2541⟩,⟨Z3366,Z6528,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3642,(R Z6906 u82 82),(R u1 Z40 1)⟩,⟨(R Z1070 u86 86),(R Z4652 u106 106),(R Z7424 u92 92),(R Z1070 u86 86)⟩,⟨(R u40 Z2036 40),(R Z5175 u106 106),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2855,(R Z5841 u106 106),Z2855,Z2855⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3864,Z7007,(R (R Z296 u86 86) u102 102)⟩,⟨(R (R Z1340 u82 82) u92 92),(R Z4824 u26 26),(R Z7663 u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2235,(R Z5395 u86 86),Z2235,Z2235⟩,⟨Z3080,(R Z6160 u116 116),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z555 79),Z4142,Z7132,(R u79 Z555 79)⟩,⟨(R Z1548 u86 86),(R (R Z4941 u76 76) u86 86),Z7768,(R Z1548 u86 86)⟩,⟨(R u48 Z2360 48),(R (R Z5554 u26 26) u102 102),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u63 Z3232 63),Z6328,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4426,(R (R Z7237 u82 82) u92 92),(R u15 Z731 15)⟩,⟨Z1821,(R (R Z5040 u76 76) u106 106),Z1821,Z1821⟩,⟨(R u49 Z2597 49),Z5714,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3434,Z6564,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3718,(R Z6927 u83 83),(R u1 Z103 1)⟩,⟨(R Z1102 u24 24),(R (R Z4735 u76 76) u86 86),(R Z7450 u116 116),(R Z1102 u24 24)⟩,⟨Z2084,(R (R Z5329 u26 26) u86 86),Z2084,Z2084⟩,⟨(R u49 Z2930 49),(R Z6038 u83 83),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3980,(R Z7034 u116 116),(R u79 Z344 79)⟩,⟨Z1404,Z4856,Z7688,Z1404⟩,⟨Z2252,Z5432,Z2252,Z2252⟩,⟨Z3124,(R Z6198 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4258 u26 26) u86 86),(R Z7160 u116 116),(R u15 Z632 15)⟩,⟨Z1629,(R (R (R Z4970 u26 26) u76 76) u102 102),Z7810,Z1629⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5597,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3258 127),Z6436,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4488 u106 106),(R (R Z7262 u82 82) u116 116),(R u79 Z753 79)⟩,⟨Z1893,(R Z5085 u86 86),Z1893,Z1893⟩,⟨(R u49 Z2707 49),(R Z5753 u102 102),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3495,Z6616,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3763,Z6960,(R u1 Z201 1)⟩,⟨(R u88 Z1217 88),Z4757,Z7593,(R u88 Z1217 88)⟩,⟨Z2139,(R Z5351 u86 86),Z2139,Z2139⟩,⟨(R Z2989 u26 26),Z6082,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u1 Z423 1),Z4018,(R Z7062 u83 83),(R u1 Z423 1)⟩,⟨Z1483,(R Z4875 u102 102),Z7726,Z1483⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z5491 u106 106),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3177,(R Z6232 u82 82),Z3177,Z3177⟩⟩,⟨⟨Z690,(R Z4304 u86 86),(R (R Z7179 u82 82) u83 83),Z690⟩,⟨Z1723,(R Z4997 u76 76),(R Z7843 u116 116),Z1723⟩,⟨(R u49 Z2524 49),(R Z5623 u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3291 127),(R (R Z6482 u92 92) u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z4550,(R (R Z7291 u82 82) u116 116),(R (R Z810 u76 76) u112 112)⟩,⟨Z1929,Z5117,Z1929,Z1929⟩,⟨Z2756,Z5780,Z2756,Z2756⟩,⟨Z3542,Z6676,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3615,(R Z6889 u92 92),(R u65 Z23 65)⟩,⟨Z943,(R Z4614 u102 102),(R Z7368 u83 83),Z943⟩,⟨Z2015,Z5154,Z2015,Z2015⟩,⟨(R u63 Z2815 63),(R Z5814 u102 102),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z266,Z3829,Z6990,Z266⟩,⟨Z1282,Z4805,(R Z7644 u92 92),Z1282⟩,⟨(R Z2210 u47 47),(R Z5379 u86 86),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u127 Z3045 127),Z6130,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4096 u76 76) u106 106),(R Z7117 u92 92),(R (R Z507 u76 76) u106 106)⟩,⟨(R Z1526 u26 26),(R (R Z4912 u76 76) u102 102),Z7755,(R Z1526 u26 26)⟩,⟨Z2348,(R Z5537 u26 26),Z2348,Z2348⟩,⟨Z3218,(R Z6280 u83 83),Z3218,Z3218⟩⟩,⟨⟨Z715,(R Z4374 u26 26),(R (R Z7224 u82 82) u116 116),Z715⟩,⟨Z1798,(R (R Z5026 u76 76) u102 102),Z1798,Z1798⟩,⟨(R u49 Z2545 49),(R Z5678 u102 102),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3378,Z6536,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3651,(R Z6911 u82 82),(R u1 Z44 1)⟩,⟨Z1075,(R Z4668 u106 106),(R Z7429 u92 92),Z1075⟩,⟨(R u40 Z2040 40),Z5186,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u40 Z2871 40),(R Z5850 u106 106),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨Z300,Z3874,(R Z7013 u116 116),Z300⟩,⟨Z1349,(R Z4829 u102 102),(R Z7673 u92 92),Z1349⟩,⟨Z2240,(R (R Z5400 u86 86) u106 106),Z2240,Z2240⟩,⟨Z3087,(R (R Z6170 u82 82) u83 83),Z3087,Z3087⟩⟩,⟨⟨Z568,(R Z4154 u102 102),Z7136,Z568⟩,⟨Z1553,(R (R (R Z4945 u76 76) u86 86) u106 106),Z7787,Z1553⟩,⟨(R u48 Z2364 48),(R (R Z5559 u26 26) u106 106),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u63 Z3241 63),Z6336,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4444 u106 106),(R (R Z7245 u82 82) u116 116),(R (R u15 Z741 15) u47 47)⟩,⟨(R u40 Z1829 40),(R Z5045 u76 76),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u49 Z2610 49),(R (R Z5718 u102 102) u106 106),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3454,Z6572,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3729,(R Z6934 u92 92),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1151 u24 24),(R Z4741 u76 76),Z7464,(R Z1151 u24 24)⟩,⟨Z2104,(R (R (R Z5333 u26 26) u86 86) u106 106),Z2104,Z2104⟩,⟨(R u113 Z2946 113),(R Z6054 u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),Z3992,(R Z7040 u82 82),(R (R Z374 u4 4) u24 24)⟩,⟨Z1447,Z4860,(R Z7694 u116 116),Z1447⟩,⟨Z2257,Z5442,Z2257,Z2257⟩,⟨(R u63 Z3137 63),(R Z6210 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4263 u86 86),(R Z7164 u116 116),(R u79 Z647 79)⟩,⟨(R u88 Z1647 88),(R (R Z4974 u26 26) u76 76),Z7814,(R u88 Z1647 88)⟩,⟨(R u48 (R u40 Z2469 40) 48),(R Z5601 u106 106),(R u48 (R u40 Z2469 40) 48),(R u48 (R u40 Z2469 40) 48)⟩,⟨(R u127 Z3262 127),Z6444,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4506,(R (R Z7269 u82 82) u116 116),(R u15 Z759 15)⟩,⟨Z1911,(R Z5093 u102 102),Z1911,Z1911⟩,⟨(R u49 Z2719 49),(R Z5759 u102 102),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3501,Z6624,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3769,(R Z6972 u92 92),(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4765,Z7619,(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2143,(R Z5355 u86 86),Z2143,Z2143⟩,⟨Z2995,(R Z6090 u116 116),Z2995,Z2995⟩⟩,⟨⟨(R u65 Z440 65),Z4030,Z7071,(R u65 Z440 65)⟩,⟨Z1497,Z4881,(R Z7730 u116 116),Z1497⟩,⟨Z2303,Z5507,Z2303,Z2303⟩,⟨Z3196,(R Z6244 u83 83),Z3196,Z3196⟩⟩,⟨⟨Z695,(R Z4312 u86 86),(R Z7191 u82 82),Z695⟩,⟨Z1734,(R Z5004 u76 76),(R Z7847 u116 116),Z1734⟩,⟨(R u113 Z2528 113),(R Z5637 u106 106),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3297 127),(R Z6492 u92 92),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4564 u106 106),(R Z7296 u83 83),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1933,Z5128,Z1933,Z1933⟩,⟨Z2773,(R (R Z5789 u102 102) u106 106),Z2773,Z2773⟩,⟨Z3559,Z6686,Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3579,Z6696,(R u1 Z6 1)⟩,⟨(R (R Z886 u20 20) u26 26),Z4586,(R (R Z7334 u83 83) u92 92),(R (R Z886 u20 20) u26 26)⟩,⟨(R u40 Z1938 40),Z5136,(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨Z2778,(R Z5795 u102 102),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z233 65),Z3794,(R Z6978 u92 92),(R u65 Z233 65)⟩,⟨Z1248,(R Z4788 u86 86),(R Z7631 u116 116),Z1248⟩,⟨Z2148,(R (R Z5364 u86 86) u102 102),Z2148,Z2148⟩,⟨Z3009,Z6100,Z3009,Z3009⟩⟩,⟨⟨(R u65 Z450 65),Z4046,Z7101,(R u65 Z450 65)⟩,⟨Z1504,(R Z4888 u106 106),Z7737,Z1504⟩,⟨Z2326,(R (R Z5514 u26 26) u106 106),Z2326,Z2326⟩,⟨Z3203,(R Z6254 u83 83),Z3203,Z3203⟩⟩,⟨⟨Z704,(R Z4336 u102 102),(R Z7198 u82 82),Z704⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5011 u76 76),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2533 113),Z5655,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3320,Z6512,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3620,(R Z6898 u116 116),(R u65 Z28 65)⟩,⟨Z1044,Z4628,(R Z7394 u83 83),Z1044⟩,⟨(R Z2028 u104 104),(R Z5159 u102 102),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2840 127),(R Z5820 u106 106),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z271,Z3848,Z6996,Z271⟩,⟨Z1320,(R Z4813 u26 26),(R Z7650 u92 92),Z1320⟩,⟨Z2217,(R (R Z5384 u86 86) u102 102),Z2217,Z2217⟩,⟨(R u127 Z3057 127),Z6140,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z512,(R Z4118 u76 76),Z7123,Z512⟩,⟨Z1533,(R Z4918 u76 76),(R Z7760 u116 116),Z1533⟩,⟨Z2353,(R Z5543 u26 26),Z2353,Z2353⟩,⟨Z3223,(R Z6292 u83 83),Z3223,Z3223⟩⟩,⟨⟨Z720,(R (R Z4396 u26 26) u106 106),(R (R Z7229 u82 82) u92 92),Z720⟩,⟨Z1813,(R Z5031 u76 76),Z1813,Z1813⟩,⟨(R u49 Z2550 49),Z5706,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3395,Z6550,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3670,(R Z6916 u82 82),(R u65 Z66 65)⟩,⟨Z1085,Z4700,Z7434,Z1085⟩,⟨(R u48 (R u40 Z2045 40) 48),(R Z5314 u86 86),(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R (R Z2906 u104 104) u116 116),Z5882,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u15 Z320 15),Z3882,Z7026,(R u15 Z320 15)⟩,⟨Z1383,Z4846,(R (R Z7679 u92 92) u116 116),Z1383⟩,⟨Z2245,(R Z5409 u86 86),Z2245,Z2245⟩,⟨Z3109,(R Z6184 u82 82),Z3109,Z3109⟩⟩,⟨⟨Z588,Z4168,Z7146,Z588⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z4952 u26 26) u76 76),(R Z7795 u116 116),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2384,(R (R Z5569 u26 26) u106 106),Z2384,Z2384⟩,⟨(R u127 Z3251 127),Z6406,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4466,(R Z7251 u82 82),(R u79 Z746 79)⟩,⟨(R u68 Z1848 68),(R Z5056 u76 76),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2669 u20 20),Z5730,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3464,Z6588,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z3741,Z6940,(R u84 (R u68 Z177 68) 84)⟩,⟨(R u88 Z1165 88),(R Z4748 u76 76),Z7481,(R u88 Z1165 88)⟩,⟨(R Z2130 u106 106),(R Z5340 u86 86),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2956 113),Z6064,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u88 Z393 88),Z4002,(R Z7048 u82 82),(R u88 Z393 88)⟩,⟨Z1470,Z4867,Z7708,Z1470⟩,⟨Z2262,(R Z5466 u106 106),Z2262,Z2262⟩,⟨(R u127 Z3154 127),(R Z6220 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4280 u86 86) u102 102),Z7169,(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4982 u76 76) u102 102),(R Z7834 u116 116),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2511 49),Z5614,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3268 63),(R Z6456 u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z4520 u102 102),(R Z7282 u82 82),(R u48 (R u15 Z765 15) 48)⟩,⟨(R Z1920 u102 102),(R Z5104 u26 26),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2738 113),Z5765,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3524,Z6660,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3593,(R Z6704 u116 116),(R u1 Z11 1)⟩,⟨Z934,(R (R Z4594 u102 102) u106 106),(R Z7349 u83 83),Z934⟩,⟨Z1942,Z5140,Z1942,Z1942⟩,⟨(R Z2800 u102 102),(R (R Z5800 u102 102) u106 106),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z244,Z3810,Z6982,Z244⟩,⟨(R Z1260 u26 26),(R (R Z4792 u86 86) u106 106),(R Z7637 u92 92),(R Z1260 u26 26)⟩,⟨Z2152,(R Z5371 u86 86),Z2152,Z2152⟩,⟨(R Z3016 u106 106),(R Z6108 u83 83),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z472,(R Z4070 u76 76),(R Z7109 u92 92),Z472⟩,⟨Z1514,Z4901,Z7742,Z1514⟩,⟨Z2338,(R (R Z5525 u26 26) u106 106),Z2338,Z2338⟩,⟨Z3211,(R Z6262 u83 83),Z3211,Z3211⟩⟩,⟨⟨Z708,Z4352,(R (R Z7215 u82 82) u92 92),Z708⟩,⟨Z1783,(R Z5018 u76 76),Z1783,Z1783⟩,⟨(R u113 Z2537 113),Z5661,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3326,(R Z6522 u116 116),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3637,(R Z6902 u82 82),(R u65 Z32 65)⟩,⟨Z1064,Z4640,Z7412,Z1064⟩,⟨(R u40 Z2033 40),(R Z5164 u102 102),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u127 Z2849 127),Z5836,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z284,Z3860,Z7000,Z284⟩,⟨(R (R Z1335 u82 82) u92 92),(R Z4818 u26 26),(R Z7658 u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2224,(R (R Z5389 u86 86) u102 102),Z2224,Z2224⟩,⟨Z3068,Z6154,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z531 15),(R Z4134 u26 26),Z7127,(R u15 Z531 15)⟩,⟨Z1542,(R (R (R Z4938 u26 26) u76 76) u86 86),Z7765,Z1542⟩,⟨Z2357,(R Z5550 u26 26),Z2357,Z2357⟩,⟨Z3227,Z6310,Z3227,Z3227⟩⟩,⟨⟨(R u15 Z726 15),(R Z4418 u26 26),(R (R Z7234 u82 82) u92 92),(R u15 Z726 15)⟩,⟨Z1818,(R (R Z5036 u76 76) u106 106),Z1818,Z1818⟩,⟨(R u113 Z2575 113),(R Z5710 u106 106),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3418,(R Z6558 u116 116),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3704,(R Z6922 u83 83),(R u1 Z100 1)⟩,⟨Z1095,Z4726,Z7442,Z1095⟩,⟨(R u40 Z2049 40),(R Z5326 u86 86),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u49 Z2920 49),Z6032,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z340 79),(R Z3974 u76 76),Z7030,(R u79 Z340 79)⟩,⟨(R (R Z1392 u83 83) u92 92),(R Z4850 u102 102),(R Z7684 u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R u48 Z2249 48),(R Z5420 u26 26),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3121 u92 92) u116 116),(R Z6192 u82 82),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨Z618,Z4182,Z7151,Z618⟩,⟨Z1606,(R (R Z4966 u26 26) u76 76),Z7807,Z1606⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z5589 u102 102),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3255 127),Z6426,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4478 u102 102),(R Z7255 u82 82),(R u79 Z750 79)⟩,⟨Z1871,(R (R Z5079 u86 86) u102 102),Z1871,Z1871⟩,⟨(R Z2673 u20 20),Z5750,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3489,Z6608,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u76 76),Z3760,Z6944,(R (R u68 Z189 68) u76 76)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4753,Z7488,(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2135,(R (R Z5345 u86 86) u106 106),Z2135,Z2135⟩,⟨Z2979,Z6072,Z2979,Z2979⟩⟩,⟨⟨(R u1 Z414 1),Z4012,(R Z7052 u82 82),(R u1 Z414 1)⟩,⟨Z1480,(R Z4871 u102 102),Z7723,Z1480⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z5478 u102 102),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3165 127),(R Z6226 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z685,(R Z4290 u86 86),(R (R (R Z7176 u82 82) u83 83) u92 92),Z685⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4991 u76 76),Z7839,(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2520 49),(R (R Z5618 u102 102) u106 106),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z6476 u92 92),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4528 u106 106),(R Z7286 u82 82),(R u79 Z786 79)⟩,⟨(R u40 Z1926 40),(R Z5114 u26 26),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u113 Z2745 113),(R Z5772 u106 106),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3536,Z6670,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3602,Z6712,(R u65 Z20 65)⟩,⟨(R Z939 u20 20),(R Z4604 u102 102),(R Z7360 u83 83),(R Z939 u20 20)⟩,⟨(R u40 Z1978 40),Z5147,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z5808 u102 102),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z261,Z3817,Z6987,Z261⟩,⟨Z1268,Z4800,(R Z7641 u92 92),Z1268⟩,⟨Z2156,(R (R Z5375 u86 86) u106 106),Z2156,Z2156⟩,⟨(R u63 Z3025 63),Z6120,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z491,(R (R Z4086 u76 76) u102 102),(R Z7114 u92 92),Z491⟩,⟨(R Z1521 u26 26),(R Z4908 u76 76),Z7746,(R Z1521 u26 26)⟩,⟨Z2344,(R Z5534 u26 26),Z2344,Z2344⟩,⟨Z3215,(R Z6274 u83 83),Z3215,Z3215⟩⟩,⟨⟨Z712,Z4360,(R Z7221 u82 82),Z712⟩,⟨Z1791,(R (R (R Z5022 u76 76) u102 102) u106 106),Z1791,Z1791⟩,⟨(R u49 Z2542 49),Z5670,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3372,Z6530,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3644,(R Z6907 u82 82),(R u1 Z41 1)⟩,⟨(R Z1071 u86 86),(R Z4654 u106 106),(R Z7425 u92 92),(R Z1071 u86 86)⟩,⟨(R u40 Z2037 40),(R Z5176 u106 106),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨Z2859,(R Z5842 u106 106),Z2859,Z2859⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3866,Z7010,(R (R Z297 u86 86) u102 102)⟩,⟨Z1341,(R Z4825 u26 26),(R (R Z7664 u92 92) u116 116),Z1341⟩,⟨Z2236,(R Z5396 u86 86),Z2236,Z2236⟩,⟨Z3082,Z6162,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z556 79),Z4144,Z7133,(R u79 Z556 79)⟩,⟨Z1549,(R (R Z4942 u76 76) u86 86),Z7770,Z1549⟩,⟨(R u48 Z2361 48),(R (R Z5556 u26 26) u102 102),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u63 Z3234 63),Z6330,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4430,(R Z7238 u82 82),(R u15 Z732 15)⟩,⟨(R u40 Z1823 40),(R (R Z5041 u76 76) u106 106),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u49 Z2598 49),Z5715,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3437,Z6566,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3719,(R (R Z6929 u83 83) u116 116),(R u1 Z104 1)⟩,⟨Z1129,(R (R Z4737 u26 26) u76 76),Z7451,Z1129⟩,⟨Z2089,(R (R Z5330 u26 26) u86 86),Z2089,Z2089⟩,⟨(R u49 Z2932 49),(R Z6040 u83 83),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z346 79),(R Z3986 u86 86),(R Z7035 u116 116),(R u79 Z346 79)⟩,⟨Z1413,Z4857,Z7689,Z1413⟩,⟨(R u48 Z2253 48),(R Z5436 u106 106),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u63 Z3127 63),(R Z6200 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4259 u26 26) u86 86),Z7161,(R u15 Z634 15)⟩,⟨(R Z1630 u24 24),(R (R Z4971 u26 26) u76 76),Z7811,(R Z1630 u24 24)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5598,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3259 127),(R Z6438 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4496,(R Z7263 u82 82),(R u79 Z754 79)⟩,⟨Z1894,(R Z5086 u86 86),Z1894,Z1894⟩,⟨(R u49 Z2712 49),(R (R Z5754 u102 102) u106 106),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3496,(R Z6618 u116 116),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3764,(R Z6968 u116 116),(R u1 Z206 1)⟩,⟨(R u88 Z1218 88),(R Z4759 u102 102),Z7596,(R u88 Z1218 88)⟩,⟨Z2140,(R Z5352 u86 86),Z2140,Z2140⟩,⟨(R Z2990 u26 26),Z6084,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u1 Z426 1),Z4020,(R Z7063 u83 83),(R u1 Z426 1)⟩,⟨Z1494,(R Z4876 u106 106),(R Z7727 u116 116),Z1494⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z5496,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3190,(R Z6234 u83 83),Z3190,Z3190⟩⟩,⟨⟨Z691,(R Z4306 u86 86),(R (R Z7183 u82 82) u83 83),Z691⟩,⟨Z1729,(R Z5001 u76 76),Z7844,Z1729⟩,⟨(R u113 Z2525 113),(R Z5624 u102 102),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3292 127),(R (R Z6484 u92 92) u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z811,(R Z4554 u102 102),(R Z7292 u82 82),Z811⟩,⟨Z1930,(R Z5118 u102 102),Z1930,Z1930⟩,⟨Z2763,Z5786,Z2763,Z2763⟩,⟨Z3553,(R Z6680 u116 116),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3616,Z6890,(R u65 Z24 65)⟩,⟨Z1023,(R Z4616 u102 102),(R Z7369 u83 83),Z1023⟩,⟨Z2016,Z5155,Z2016,Z2016⟩,⟨(R u63 Z2824 63),(R Z5815 u102 102),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z267,Z3830,Z6991,Z267⟩,⟨Z1283,(R Z4806 u106 106),(R Z7646 u92 92),Z1283⟩,⟨(R Z2211 u47 47),(R Z5380 u86 86),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u127 Z3049 127),Z6132,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4098 u76 76),Z7118,(R (R Z508 u76 76) u106 106)⟩,⟨Z1527,(R Z4913 u76 76),(R Z7756 u116 116),Z1527⟩,⟨(R u48 Z2349 48),(R Z5539 u26 26),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3219,(R (R Z6282 u83 83) u116 116),Z3219,Z3219⟩⟩,⟨⟨Z716,(R Z4384 u26 26),(R Z7225 u82 82),Z716⟩,⟨Z1799,(R (R Z5027 u76 76) u102 102),Z1799,Z1799⟩,⟨(R u49 Z2546 49),(R Z5679 u102 102),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3380,Z6538,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3661,(R Z6912 u82 82),(R u1 Z45 1)⟩,⟨Z1081,(R Z4670 u106 106),(R Z7430 u92 92),Z1081⟩,⟨(R u48 (R u40 Z2041 40) 48),Z5190,(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨(R u40 Z2876 40),(R Z5851 u106 106),(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨(R u15 Z308 15),Z3875,Z7014,(R u15 Z308 15)⟩,⟨Z1355,(R Z4831 u106 106),(R Z7674 u92 92),Z1355⟩,⟨Z2241,(R (R Z5401 u86 86) u106 106),Z2241,Z2241⟩,⟨Z3091,(R (R Z6172 u82 82) u83 83),Z3091,Z3091⟩⟩,⟨⟨Z577,(R Z4156 u102 102),Z7139,Z577⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z4946 u76 76) u86 86),(R Z7788 u116 116),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2365,(R Z5560 u26 26),Z2365,Z2365⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z6338 u116 116),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4448,(R Z7246 u82 82),(R u79 Z742 79)⟩,⟨(R u40 Z1830 40),(R Z5046 u76 76),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2632 113),(R Z5722 u102 102),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3455,Z6580,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3733,Z6935,(R u65 Z127 65)⟩,⟨(R Z1153 u24 24),(R (R Z4742 u76 76) u102 102),(R Z7465 u116 116),(R Z1153 u24 24)⟩,⟨Z2107,(R (R Z5334 u26 26) u86 86),Z2107,Z2107⟩,⟨(R u113 Z2947 113),(R Z6056 u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u68 Z380 68),(R Z3994 u26 26),(R (R Z7041 u82 82) u92 92),(R u68 Z380 68)⟩,⟨Z1452,(R Z4861 u106 106),Z7695,Z1452⟩,⟨Z2258,Z5451,Z2258,Z2258⟩,⟨(R u63 Z3140 63),(R Z6212 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4266 u86 86),Z7165,(R u79 Z648 79)⟩,⟨(R Z1655 u92 92),(R (R Z4976 u26 26) u76 76),(R Z7815 u116 116),(R Z1655 u92 92)⟩,⟨(R u48 (R u40 Z2472 40) 48),Z5605,(R u48 (R u40 Z2472 40) 48),(R u48 (R u40 Z2472 40) 48)⟩,⟨(R u127 Z3263 127),Z6446,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4510,(R Z7270 u82 82),(R u15 Z760 15)⟩,⟨Z1912,Z5099,Z1912,Z1912⟩,⟨(R u113 Z2727 113),(R Z5760 u102 102),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3505,Z6628,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3771,(R Z6973 u92 92),(R u65 Z225 65)⟩,⟨(R u88 Z1228 88),Z4767,Z7622,(R u88 Z1228 88)⟩,⟨Z2144,(R Z5360 u86 86),Z2144,Z2144⟩,⟨Z2998,(R Z6092 u116 116),Z2998,Z2998⟩⟩,⟨⟨(R u65 Z441 65),Z4032,Z7072,(R u65 Z441 65)⟩,⟨Z1499,Z4882,(R Z7731 u116 116),Z1499⟩,⟨Z2304,(R Z5509 u26 26),Z2304,Z2304⟩,⟨Z3197,(R (R Z6246 u83 83) u92 92),Z3197,Z3197⟩⟩,⟨⟨Z696,(R Z4316 u26 26),(R Z7192 u82 82),Z696⟩,⟨Z1735,(R (R Z5005 u76 76) u106 106),Z7848,Z1735⟩,⟨(R u113 Z2529 113),Z5650,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3299 127),Z6494,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4566,(R Z7305 u83 83),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1934,(R Z5129 u102 102),Z1934,Z1934⟩,⟨Z2774,(R Z5790 u102 102),Z2774,Z2774⟩,⟨Z3560,Z6688,Z3560,Z3560⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35828 ok35828)
