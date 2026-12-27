import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s35318 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506487) (lf 115461874925636) (lf 57349)) (node (lf 102815948431499) (lf 8264925050528321617936) (lf 102815948431499) (lf 102815948431499)) (node (lf 61028197556295) (lf 7822257252446690033710) (lf 61028197556295) (lf 61028197556295)) (node (lf 136904835899593) (lf 1004411581708681284) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13624500363) (lf 3408225) (lf 8707746011679214305340) (lf 13624500363)) (node (lf 31339772796967) (lf 837764092583575580) (lf 31339772796967) (lf 31339772796967)) (node (lf 48933972254741) (lf 1008926169741606964) (lf 48933972254741) (lf 48933972254741)) (node (lf 1657395039200706664) (lf 12348489736) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 14295408773) (lf 13086654492) (lf 1099005860212703320) (lf 14295408773)) (node (lf 33539064504365) (lf 1117015860944044060) (lf 33539064504365) (lf 33539064504365)) (node (lf 138003542139091) (lf 8265069196502723313736) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905775554745) (lf 7748479264659274694668) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1826967) (lf 963880284506996808) (lf 1826967) (lf 1826967)) (node (lf 56630151012359) (lf 9150593959243499175976) (lf 56630151012359) (lf 56630151012359)) (node (lf 106994141370981130044981282) (lf 1004411577950584844) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657969249) (lf 1062930883168370708) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 873778601320824964) (lf 3178821) (lf 129755928952906) (lf 873778601320824964)) (node (lf 15906218155) (lf 7822239221555506102288) (lf 15906218155) (lf 15906218155)) (node (lf 16175079631) (lf 8265096203806836424750) (lf 16175079631) (lf 16175079631)) (node (lf 15906726091) (lf 990900776048754758) (lf 15906726091) (lf 15906726091))) (node (node (lf 94567463469188) (lf 3441009) (lf 1098981670956761148) (lf 94567463469188)) (node (lf 1515577) (lf 1080959575597105180) (lf 1515577) (lf 1515577)) (node (lf 134705007206597) (lf 8855364996966898057270) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443662515) (lf 1098979471933243400) (lf 16443662515) (lf 16443662515))) (node (node (lf 10738647188) (lf 1080971124227833896) (lf 10738647188) (lf 10738647188)) (node (lf 105565801365676) (lf 7822203205952626606120) (lf 105565801365676) (lf 105565801365676)) (node (lf 53332555816989) (lf 7896161339924160348238) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007675) (lf 8707754992490189996044) (lf 1007675) (lf 1007675))) (node (node (lf 319523) (lf 1008923977362178134) (lf 319523) (lf 319523)) (node (lf 8486430125394151096454) (lf 1116987273641361452) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852630117) (lf 909808494965243924) (lf 7852630117) (lf 7852630117)) (node (lf 3326211) (lf 134151559610406) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1543577607) (lf 3162443) (lf 134156257230956) (lf 1543577607)) (node (lf 1071961176664260750) (lf 8043681215233716191248) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102158438020456222141603906) (lf 864793387331960884) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 132507057873069) (lf 115455096979538) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1187857) (lf 3187075) (lf 8707809066472044118084) (lf 1187857)) (node (lf 136901614297257) (lf 1116992771199516700) (lf 136901614297257) (lf 136901614297257)) (node (lf 103367511432038939215052822) (lf 7822320309438543102010) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136355885498596) (lf 127550328864776) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 14698373275) (lf 119859854393396) (lf 14698373275) (lf 14698373275)) (node (lf 11806492703664705601592) (lf 8855256902879259574312) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 123709890978005) (lf 8855446078252865290324) (lf 123709890978005) (lf 123709890978005)) (node (lf 14020074998952721350716) (lf 8707908114877520871436) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 96218610196615) (lf 900799095143366672) (lf 96218610196615) (lf 96218610196615)) (node (lf 12101532535098123534344) (lf 7600959372857044434988) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7449927751) (lf 12819251250) (lf 7449927751) (lf 7449927751)) (node (lf 3375389) (lf 11409227818) (lf 3375389) (lf 3375389)))) (node (node (node (lf 79791760605864921497911300) (lf 3391829) (lf 8560172056890246201400) (lf 79791760605864921497911300)) (node (lf 133053390676114) (lf 774711497837576220) (lf 133053390676114) (lf 133053390676114)) (node (lf 8929206034056095482002) (lf 927851479636181044) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16175194343) (lf 801717702841434120) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013707411) (lf 109964249595939) (lf 8707908146763358076998) (lf 12013707411)) (node (lf 103916399583387) (lf 981894675969933340) (lf 103916399583387) (lf 103916399583387)) (node (lf 66526963769429) (lf 7822347334334842257472) (lf 66526963769429) (lf 66526963769429)) (node (lf 16577781975) (lf 108861046964236) (lf 16577781975) (lf 16577781975))) (node (node (lf 270351) (lf 954870335869190202) (lf 270351) (lf 270351)) (node (lf 1614019) (lf 8265042157312772997160) (lf 1614019) (lf 1614019)) (node (lf 1843297) (lf 107758515421192) (lf 1843297) (lf 1843297)) (node (lf 2056431) (lf 134150351650836) (lf 2056431) (lf 2056431))) (node (node (lf 57727112241161) (lf 6420241635954756255760) (lf 57727112241161) (lf 57727112241161)) (node (lf 1053962173196812426) (lf 9150593961442522431532) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129453998121) (lf 15570108511) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162411) (lf 12348751928) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 286739) (lf 3391803) (lf 129755526299716) (lf 286739)) (node (lf 1053944579064430763) (lf 837748699420852240) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 12322920488879339913230) (lf 7822284274044454305838) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 132506789159081) (lf 107758515585092) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1140957195) (lf 3514795) (lf 8560181066288524214332) (lf 1140957195)) (node (lf 101717107957927) (lf 954857684640038940) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327672045589) (lf 1117015860944044084) (lf 64327672045589) (lf 64327672045589)) (node (lf 141303419347177) (lf 13556596744) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1237139) (lf 109964249595932) (lf 1237139) (lf 1237139)) (node (lf 4094124061) (lf 6715389554328785485864) (lf 4094124061) (lf 4094124061)) (node (lf 138003542139035) (lf 8265096218100487585864) (lf 138003542139035) (lf 138003542139035)) (node (lf 136905641238713) (lf 9002857861673805905932) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 2214830097) (lf 1117002671837872200) (lf 2214830097) (lf 2214830097)) (node (lf 98531217821732469624815622) (lf 7822203208151649861676) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876163) (lf 76972190007308) (lf 1876163) (lf 1876163)) (node (lf 17249018081) (lf 93469628776486) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630585349) (lf 3342661) (lf 127557442535506) (lf 4630585349)) (node (lf 15906349229) (lf 7822257235954015617040) (lf 15906349229) (lf 15906349229)) (node (lf 15101141137) (lf 8855419035764380090414) (lf 15101141137) (lf 15101141137)) (node (lf 16846250187) (lf 945866978798223434) (lf 16846250187) (lf 16846250187))) (node (node (lf 5301739535) (lf 3539313) (lf 9003056046445689634876) (lf 5301739535)) (node (lf 35737953558569) (lf 105557411659804) (lf 35737953558569) (lf 35737953558569)) (node (lf 1098999269653364932) (lf 8855401025763917086774) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16846315699) (lf 990895278289027080) (lf 16846315699) (lf 16846315699))) (node (node (lf 12349341844) (lf 878307492130979886) (lf 12349341844) (lf 12349341844)) (node (lf 12685099180) (lf 864783491727261736) (lf 12685099180) (lf 12685099180)) (node (lf 6241869853) (lf 8265105228598277226574) (lf 6241869853) (lf 6241869853)) (node (lf 16846250203) (lf 8707773006888699510796) (lf 16846250203) (lf 16846250203))) (node (node (lf 15369347241) (lf 1080983770423492698) (lf 15369347241) (lf 15369347241)) (node (lf 48933166964805) (lf 8855256905078282829868) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443580645) (lf 990873288258060308) (lf 16443580645) (lf 16443580645)) (node (lf 3293449) (lf 7305757421183091310630) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208351879) (lf 3457357) (lf 7305757431078695960632) (lf 11208351879)) (node (lf 32439284441139) (lf 7896134284241535614992) (lf 32439284441139) (lf 32439284441139)) (node (lf 102158438020456222074355730) (lf 963872580610506804) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1080994218402152620) (lf 1062964968028889170) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1224996691971784716) (lf 3416479) (lf 1062957271447437380) (lf 1224996691971784716)) (node (lf 16711688377) (lf 1008908577555300380) (lf 16711688377) (lf 16711688377)) (node (lf 1108007568553951430) (lf 8265096210403906191418) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136355885383892) (lf 1062977062656868360) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 33537050976269) (lf 136347495456820) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115557171361) (lf 7600896320263237877800) (lf 106115557171361) (lf 106115557171361)) (node (lf 15034196186) (lf 9150566962934502342742) (lf 15034196186) (lf 15034196186)) (node (lf 1007735) (lf 9002758786880050085908) (lf 1007735) (lf 1007735))) (node (node (lf 127004935774343) (lf 1080943082922541072) (lf 127004935774343) (lf 127004935774343)) (node (lf 15638012101) (lf 9150485875051465343020) (lf 15638012101) (lf 15638012101)) (node (lf 15638257863) (lf 13154115652) (lf 15638257863) (lf 15638257863)) (node (lf 3522845) (lf 101167015591986) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1138699) (lf 3178841) (lf 8707773031077955321912) (lf 1138699)) (node (lf 33538661834773) (lf 837761893560287260) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327403610195) (lf 1080973869248479284) (lf 64327403610195) (lf 64327403610195)) (node (lf 16040943791) (lf 909804095508938760) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013756563) (lf 878301992559493136) (lf 990902974870650954) (lf 12013756563)) (node (lf 138001260109995) (lf 963883575726948380) (lf 138001260109995) (lf 138001260109995)) (node (lf 12691792317210438565960) (lf 8855392024062220468288) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2039929) (lf 120955675049996) (lf 2039929) (lf 2039929))) (node (node (lf 86441664369572614215221262) (lf 1080971125435793466) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1613893) (lf 7896134297435675148328) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517664) (lf 122609103093768) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2023615) (lf 8117414150532183326740) (lf 2023615) (lf 2023615))) (node (node (lf 1333122668064743432) (lf 7084324422609508073488) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 7315628107) (lf 864786790262145070) (lf 7315628107) (lf 7315628107)) (node (lf 108807751456828358694338600) (lf 15838576735) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3506477) (lf 134152767569976) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 13288276038) (lf 1204357)) (node (lf 1417261) (lf 954842291477315600) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 7600959373956556062766) (lf 16040714439) (lf 16040714439)) (node (lf 8855486620552901755048) (lf 1044942872669577284) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1946296333) (lf 3309923) (lf 8117477222917199183932) (lf 1946296333)) (node (lf 135802102669479) (lf 1080958476085461020) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726246480931749908) (lf 7822284278442500816950) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1153054011731837160) (lf 15570108424) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12282159251) (lf 119859854393372) (lf 12282159251) (lf 12282159251)) (node (lf 35738221912093) (lf 7895981175048344272936) (lf 35738221912093) (lf 35738221912093)) (node (lf 9224371956933029675210) (lf 8265105225299742343240) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153058410315284664) (lf 882782498684698636) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6509830161) (lf 1080977173353726030) (lf 6509830161) (lf 6509830161)) (node (lf 113812943986823) (lf 837764092583641132) (lf 113812943986823) (lf 113812943986823)) (node (lf 1990891) (lf 1062972117002059788) (lf 1990891) (lf 1990891)) (node (lf 17248821441) (lf 107763280150566) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 10000375941) (lf 3260743) (lf 15570108504) (lf 10000375941)) (node (lf 1433647) (lf 9150422809263519252496) (lf 1433647) (lf 1433647)) (node (lf 123159128375440) (lf 837769590141796404) (lf 123159128375440) (lf 123159128375440)) (node (lf 1941613) (lf 990902975072010314) (lf 1941613) (lf 1941613))) (node (node (lf 11745239183) (lf 3252619) (lf 8707755023276515573828) (lf 11745239183)) (node (lf 66524816023605) (lf 117653515960348) (lf 66524816023605) (lf 66524816023605)) (node (lf 9003002017000365523092) (lf 9150593966940080570422) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121131093) (lf 990899676335603720) (lf 8121131093) (lf 8121131093))) (node (node (lf 3959660571) (lf 1116999921649516590) (lf 3959660571) (lf 3959660571)) (node (lf 516151) (lf 1008898681950601256) (lf 516151) (lf 516151)) (node (lf 53332555767837) (lf 9150593980134220103758) (lf 53332555767837) (lf 53332555767837)) (node (lf 7852630109) (lf 8707809035685718540300) (lf 7852630109) (lf 7852630109))) (node (node (lf 15302197380) (lf 1117024662070427760) (lf 15302197380) (lf 15302197380)) (node (lf 48933166964745) (lf 7822257251347178405932) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676933) (lf 12819152934) (lf 15906676933) (lf 15906676933)) (node (lf 3457297) (lf 9002893904764476096550) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13356032135) (lf 3440975) (lf 8117414170323392626744) (lf 13356032135)) (node (lf 92487031319405306755432466) (lf 8265096187314162008080) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 133605361361107) (lf 900825483422728244) (lf 133605361361107) (lf 133605361361107)) (node (lf 1957999) (lf 129749620613208) (lf 1957999) (lf 1957999))) (node (node (lf 10805715085) (lf 3539325) (lf 9003002007648207601732) (lf 10805715085)) (node (lf 33539064487979) (lf 954868679756480540) (lf 33539064487979) (lf 33539064487979)) (node (lf 9076798001593970114710) (lf 9150666026733141884986) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986896951) (lf 91268860657676) (lf 7986896951) (lf 7986896951))) (node (node (lf 85835946946058649289785356) (lf 900827140072210486) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 9445602264933595545760) (lf 7379562412976084877352) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 794719) (lf 9150666044325327929434) (lf 794719) (lf 794719)) (node (lf 909375) (lf 107762072190996) (lf 909375) (lf 909375))) (node (node (lf 819750800968704134) (lf 6715371526736136437776) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 99740291233317385788735498) (lf 8265096202707324796972) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577781959) (lf 14966931530) (lf 16577781959) (lf 16577781959)) (node (lf 3490079) (lf 127555295051826) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9597722763) (lf 3342681) (lf 8707908139066776682552) (lf 9597722763)) (node (lf 64325524332597) (lf 954855485616750620) (lf 64325524332597) (lf 64325524332597)) (node (lf 51132995624981) (lf 1117005965339246644) (lf 51132995624981) (lf 51132995624981)) (node (lf 8855513644349823500462) (lf 1062926485121237000) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1220629) (lf 954870333050617872) (lf 9003074068540780544074) (lf 1220629)) (node (lf 9224227824150620029082) (lf 1117005965339246620) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1794139) (lf 9150548936441364922432) (lf 1794139) (lf 1794139)) (node (lf 70926621024345) (lf 7231952416195958210572) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1564833) (lf 954870336271843392) (lf 1564833) (lf 1564833)) (node (lf 1026937276696404162) (lf 8855392010868080934952) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 17248821469) (lf 122610311200776) (lf 17248821469) (lf 17248821469)) (node (lf 2105473) (lf 8117450179329202356244) (lf 2105473) (lf 2105473))) (node (node (lf 15637881001) (lf 8264916043329066860560) (lf 15637881001) (lf 15637881001)) (node (lf 6241689613) (lf 963865983540690990) (lf 6241689613) (lf 6241689613)) (node (lf 132506789404873) (lf 1062947375842844722) (lf 132506789404873) (lf 132506789404873)) (node (lf 3522863) (lf 115461338054716) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1597575) (lf 3473729) (lf 134153707094086) (lf 1597575)) (node (lf 59927477723149) (lf 1080943082922737680) (lf 59927477723149) (lf 59927477723149)) (node (lf 8781650092016033906830) (lf 9150485876150976970798) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7315742763) (lf 909835982755938374) (lf 7315742763) (lf 7315742763))) (node (node (lf 95117487743109) (lf 3309929) (lf 8117513251714218213436) (lf 95117487743109)) (node (lf 9076653869361651925158) (lf 864786790262095900) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510330785941) (lf 9150449851752004452406) (lf 121510330785941) (lf 121510330785941)) (node (lf 7718199347) (lf 882806686598234120) (lf 7718199347) (lf 7718199347))) (node (node (lf 14429905047) (lf 136352529055772) (lf 14429905047) (lf 14429905047)) (node (lf 4094074925) (lf 783718697629237288) (lf 4094074925) (lf 4094074925)) (node (lf 9224371956382669815962) (lf 9150566955237920948296) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056315) (lf 9002893890470824935436) (lf 2056315) (lf 2056315))) (node (node (lf 1843361) (lf 1008922877850550356) (lf 1843361) (lf 1843361)) (node (lf 127008023109831) (lf 954857684640104492) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876069) (lf 9932890132) (lf 1876069) (lf 1876069)) (node (lf 3219847) (lf 11140792358) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221666949) (lf 3408201) (lf 129757136912476) (lf 13221666949)) (node (lf 131403384971431) (lf 9150449830861283524624) (lf 131403384971431) (lf 131403384971431)) (node (lf 131956429357200) (lf 963870381587218484) (lf 131956429357200) (lf 131956429357200)) (node (lf 925805) (lf 1062960569982378058) (lf 925805) (lf 925805))) (node (node (lf 11745222791) (lf 3449251) (lf 8117477227315245695044) (lf 11745222791)) (node (lf 106115288719529) (lf 864791188308672540) (lf 106115288719529) (lf 106115288719529)) (node (lf 65426915254355) (lf 7822284280641524072506) (lf 65426915254355) (lf 65426915254355)) (node (lf 112434528969722038816768052) (lf 1062958370958917640) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12550627475) (lf 109964249595956) (lf 12550627475) (lf 12550627475)) (node (lf 1564855) (lf 7084369471799921393704) (lf 1564855) (lf 1564855)) (node (lf 761941) (lf 8855401042256591503444) (lf 761941) (lf 761941)) (node (lf 14020102023849557459036) (lf 1062926485121859596) (lf 14020102023849557459036) (lf 14020102023849557459036))) (node (node (lf 30239724199943) (lf 79168327090192) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729259970569) (lf 7822284272944942678060) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876165) (lf 1004423674323501094) (lf 1876165) (lf 1876165)) (node (lf 3195157) (lf 1098969576328855590) (lf 3195157) (lf 3195157)))) (node (node (node (lf 22541129293829) (lf 3162451) (lf 7305793459875714990136) (lf 22541129293829)) (node (lf 133603213598867) (lf 8265123208911926280208) (lf 133603213598867) (lf 133603213598867)) (node (lf 133605361344659) (lf 981890277923356724) (lf 133605361344659) (lf 133605361344659)) (node (lf 7449960527) (lf 1062977062656868447) (lf 7449960527) (lf 7449960527))) (node (node (lf 5570207763) (lf 3473791) (lf 1062958370959065158) (lf 5570207763)) (node (lf 94905178124558541550600218) (lf 1116998268757737500) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332287348809) (lf 8043681241621995257920) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712130775) (lf 97865930522636) (lf 16712130775) (lf 16712130775))) (node (node (lf 85837127663780156267462668) (lf 1116999922186387510) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 565315) (lf 8855301938875533361192) (lf 565315) (lf 565315)) (node (lf 1843423) (lf 81370235961352) (lf 1843423) (lf 1843423)) (node (lf 2105583) (lf 9932832788) (lf 2105583) (lf 2105583))) (node (node (lf 1035927981531652230) (lf 7822176171160722800656) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 129207314768011) (lf 8855401020266358947884) (lf 129207314768011) (lf 129207314768011)) (node (lf 1908841) (lf 14765514844) (lf 1908841) (lf 1908841)) (node (lf 3375401) (lf 107764488110136) (lf 3375401) (lf 3375401)))) (node (node (node (lf 11476787339) (lf 3490139) (lf 7748515319844572790844) (lf 11476787339)) (node (lf 11363716799950966136882) (lf 1116985074618007580) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 51133264076869) (lf 1117009263874179124) (lf 51133264076869) (lf 51133264076869)) (node (lf 13577380161132323242088) (lf 1062940778772611080) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10182981059645083369476) (lf 1080971122617221136) (lf 1044956066809086040) (lf 10182981059645083369476)) (node (lf 35738222026805) (lf 1117009263874179100) (lf 35738222026805) (lf 35738222026805)) (node (lf 104576584825608357357961290) (lf 9150666030031676768320) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 113643749955258445950812216) (lf 8707691942095406694412) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1564827) (lf 1080971125838446656) (lf 1564827) (lf 1564827)) (node (lf 1026937276495052932) (lf 9150548923247225389096) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 843877) (lf 9396019212) (lf 843877) (lf 843877)) (node (lf 1056833) (lf 945837291514511380) (lf 1056833) (lf 1056833))) (node (node (lf 90068884532266470469812234) (lf 6862972500923845558288) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1495245658788495372) (lf 7822239238048180518958) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 128108608430249) (lf 990896933999181884) (lf 128108608430249) (lf 128108608430249)) (node (lf 3424565) (lf 129754989428796) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 90117) (lf 3522871) (lf 13154058308) (lf 90117)) (node (lf 129205167038635) (lf 8855220860888101011472) (lf 129205167038635) (lf 129205167038635)) (node (lf 43435743043599) (lf 8264979110216524578862) (lf 43435743043599) (lf 43435743043599)) (node (lf 136904835899561) (lf 909834883244310596) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7453250302387237781643) (lf 3440993) (lf 9002893916859104002108) (lf 7453250302387237781643)) (node (lf 93694038668630720082395158) (lf 864785690750451740) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327403610133) (lf 1080983764853276724) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507192107241) (lf 12616957960) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 116558232961156) (lf 107214597963804) (lf 8707908158857985982556) (lf 116558232961156)) (node (lf 33539064504349) (lf 1117024657037197340) (lf 33539064504349) (lf 33539064504349)) (node (lf 121510733439131) (lf 9150512912042392404040) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905775456441) (lf 846753701665669132) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1564815) (lf 981894683016511560) (lf 1564815) (lf 1564815)) (node (lf 98531217821735768226848834) (lf 9150666016837537234984) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1892581) (lf 909804096918732812) (lf 1892581) (lf 1892581)) (node (lf 8657969217) (lf 8560280123490093989908) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1089541) (lf 3195205) (lf 134153975529546) (lf 1089541)) (node (lf 103915460059277) (lf 8264961079325340647440) (lf 103915460059277) (lf 103915460059277)) (node (lf 15101190289) (lf 8855392014166615818286) (lf 15101190289) (lf 15101190289)) (node (lf 15906726059) (lf 1004423676470984774) (lf 15906726059) (lf 15906726059))) (node (node (lf 94567664820356) (lf 3457393) (lf 8560280145480326545468) (lf 94567664820356)) (node (lf 35737953558581) (lf 1116988373152940060) (lf 35737953558581) (lf 35737953558581)) (node (lf 121510330671253) (lf 8265096208204882935862) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880275) (lf 882808885621522440) (lf 16577880275) (lf 16577880275))) (node (node (lf 101165808402580) (lf 927848737165393964) (lf 101165808402580) (lf 101165808402580)) (node (lf 105565801365676) (lf 9150368779262130241576) (lf 105565801365676) (lf 105565801365676)) (node (lf 6241869909) (lf 8265096221399022469198) (lf 6241869909) (lf 6241869909)) (node (lf 8255135803) (lf 7748542315054057996300) (lf 8255135803) (lf 8255135803))) (node (node (lf 352291) (lf 1080981571400237142) (lf 352291) (lf 352291)) (node (lf 8486466154191170060422) (lf 7084369473998944649260) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693637) (lf 1004413777510744084) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 7231952430489609371686) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 3244363) (lf 6936804531906789441586) (lf 2617319431)) (node (lf 1071961176664227982) (lf 8265042144118633463824) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102157552558725185994768402) (lf 900822184887795764) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 132507057823917) (lf 990907373118521426) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9346855575561) (lf 3219847) (lf 9002956971651933814852) (lf 9346855575561)) (node (lf 16711622839) (lf 864793387331960860) (lf 16711622839) (lf 16711622839)) (node (lf 135804116164807) (lf 8855337977568157040698) (lf 135804116164807) (lf 135804116164807)) (node (lf 136355885498580) (lf 129749620555784) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 981886983751221386) (lf 123158389325876) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 96718788228421268288241696) (lf 9150404808059149271080) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 123160135155924) (lf 9150593983432754987092) (lf 123160135155924) (lf 123160135155924)) (node (lf 14020102020550485573692) (lf 91269397528596) (lf 14020102020550485573692) (lf 14020102020550485573692))) (node (node (lf 127005338443943) (lf 927820693310242832) (lf 127005338443943) (lf 127005338443943)) (node (lf 12101532535098123517960) (lf 7896107278036934131756) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 6912794663) (lf 12819300408) (lf 6912794663) (lf 6912794663)) (node (lf 3391773) (lf 127554758180906) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9740205152082650513412) (lf 3424597) (lf 8707746009480191049784) (lf 9740205152082650513412)) (node (lf 1089973376620322962) (lf 783718697226534940) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1744981) (lf 954873077803057204) (lf 1744981) (lf 1744981)) (node (lf 16175194319) (lf 828739301008310280) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161191059) (lf 107212047613968) (lf 9003056051943247773766) (lf 14161191059)) (node (lf 138001394393259) (lf 1008916274136809500) (lf 138001394393259) (lf 138001394393259)) (node (lf 66526426865737) (lf 8265069192104676802624) (lf 66526426865737) (lf 66526426865737)) (node (lf 16577781943) (lf 111060070252556) (lf 16577781943) (lf 16577781943))) (node (node (lf 221207) (lf 963877535123947578) (lf 221207) (lf 221207)) (node (lf 1630403) (lf 8855337967672552390696) (lf 1630403) (lf 1630403)) (node (lf 70925010313305) (lf 122608700391432) (lf 70925010313305) (lf 70925010313305)) (node (lf 2056383) (lf 8117369114535909539860) (lf 2056383) (lf 2056383))) (node (node (lf 57728185999369) (lf 774698304234946576) (lf 57728185999369) (lf 57728185999369)) (node (lf 6241738821) (lf 9150666019036560490540) (lf 6241738821) (lf 6241738821)) (node (lf 66527500509225) (lf 15571083368) (lf 66527500509225) (lf 66527500509225)) (node (lf 3309867) (lf 120958627840056) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440955) (lf 134153572876356) (lf 77978150488493595035746308)) (node (lf 1053937981860438154) (lf 864770297587728400) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 13893198023) (lf 8265006131814288850990) (lf 13893198023) (lf 13893198023)) (node (lf 136904835670185) (lf 122608700555332) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 15944059559941) (lf 3539297) (lf 8707755018878469062716) (lf 15944059559941)) (node (lf 101717107957911) (lf 963864884028997660) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327135043605) (lf 1117024657037197364) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175177961) (lf 14093533192) (lf 16175177961) (lf 16175177961))) (node (node (lf 1237127) (lf 113262784528412) (lf 1237127) (lf 1237127)) (node (lf 35738221977645) (lf 7084324435803647606824) (lf 35738221977645) (lf 35738221977645)) (node (lf 138003407855819) (lf 8855392028460266979400) (lf 138003407855819) (lf 138003407855819)) (node (lf 141303956185273) (lf 7305793435686459179020) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 4362346525) (lf 954876383787122766) (lf 4362346525) (lf 4362346525)) (node (lf 98531217821735768159698950) (lf 8264925065921484406828) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925351) (lf 122604942458892) (lf 1925351) (lf 1925351)) (node (lf 17249018049) (lf 97867675353126) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1409392645) (lf 3162439) (lf 129756465823826) (lf 1409392645)) (node (lf 15906218125) (lf 7896044212248988041232) (lf 15906218125) (lf 15906218125)) (node (lf 16174882961) (lf 8855446057362144362542) (lf 16174882961) (lf 16174882961)) (node (lf 16846250155) (lf 1004418179181199434) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301985295) (lf 3178869) (lf 7453376426261984362564) (lf 5301985295)) (node (lf 66524816023607) (lf 109955995041820) (lf 66524816023607) (lf 66524816023607)) (node (lf 990909030104334484) (lf 9150548930943806783542) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16309182643) (lf 1044938474622779400) (lf 16309182643) (lf 16309182643))) (node (node (lf 1269787) (lf 927848737299611694) (lf 1269787) (lf 1269787)) (node (lf 12886450348) (lf 900812289283096616) (lf 12886450348) (lf 12886450348)) (node (lf 6241869853) (lf 9150548944137946316878) (lf 6241869853) (lf 6241869853)) (node (lf 16846250171) (lf 9002920912068589207564) (lf 16846250171) (lf 16846250171))) (node (node (lf 11544100996) (lf 1117012567442522202) (lf 11544100996) (lf 11544100996)) (node (lf 57729259987013) (lf 9150404810258172526636) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 1004423673115541524) (lf 15638241477) (lf 15638241477)) (node (lf 3326217) (lf 8117414160427787976742) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355835527) (lf 3490125) (lf 7453331383668640809016) (lf 13355835527)) (node (lf 32439284424723) (lf 8043708236831480463376) (lf 32439284424723) (lf 32439284424723)) (node (lf 120410953392339) (lf 1008908577555300404) (lf 120410953392339) (lf 120410953392339)) (node (lf 131957302050988) (lf 120952655151192) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 1224996691971784712) (lf 3441021) (lf 1098986069003272260) (lf 1224996691971784712)) (node (lf 16711622825) (lf 1080966172666970140) (lf 16711622825) (lf 16711622825)) (node (lf 999917328870719638) (lf 8855392020763685584954) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2023543) (lf 1099005860212703240) (lf 2023543) (lf 2023543))) (node (node (lf 51129237020685) (lf 136352529055796) (lf 51129237020685) (lf 51129237020685)) (node (lf 141300197728441) (lf 7822257249148155150376) (lf 141300197728441) (lf 141300197728441)) (node (lf 14832845012) (lf 9150593984532266614870) (lf 14832845012) (lf 14832845012)) (node (lf 1007727) (lf 97866467393556) (lf 1007727) (lf 1007727))) (node (node (lf 100617059360903) (lf 1116971880478375952) (lf 100617059360903) (lf 100617059360903)) (node (lf 127556839325892) (lf 8265069181109560524844) (lf 127556839325892) (lf 127556839325892)) (node (lf 15638257831) (lf 14966882372) (lf 15638257831) (lf 15638257831)) (node (lf 3359007) (lf 103366038880306) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2885787659) (lf 3211609) (lf 1062950674377670712) (lf 2885787659)) (node (lf 64325524299827) (lf 864783491727163420) (lf 64325524299827) (lf 64325524299827)) (node (lf 48933972369429) (lf 1117002666804314164) (lf 48933972369429) (lf 48933972369429)) (node (lf 16040911055) (lf 945832893064773640) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161240211) (lf 878304191582781456) (lf 1062960569982320714) (lf 14161240211)) (node (lf 138001260109979) (lf 981897974504865820) (lf 138001260109979) (lf 138001260109979)) (node (lf 12691900403601495457864) (lf 9150539929242110165056) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 66528306077785) (lf 127552744914956) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1319067) (lf 1116999922454822970) (lf 1319067) (lf 1319067)) (node (lf 5704851525) (lf 8855364989270316662824) (lf 5704851525) (lf 5704851525)) (node (lf 106390194929471084095537184) (lf 115455096930312) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1958111) (lf 9002857866071852417044) (lf 1958111) (lf 1958111))) (node (node (lf 12416524455) (lf 7379472327789397770256) (lf 12416524455) (lf 12416524455)) (node (lf 6241738765) (lf 900815587817979950) (lf 6241738765) (lf 6241738765)) (node (lf 108807751488355205487591464) (lf 15839518828) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3359023) (lf 107764756545596) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597573) (lf 3375425) (lf 120959567364166) (lf 1597573)) (node (lf 33538124898317) (lf 963849490866274320) (lf 33538124898317) (lf 33538124898317)) (node (lf 13893165199) (lf 7822320302841473335342) (lf 13893165199) (lf 13893165199)) (node (lf 9150634525732254580904) (lf 1062957271447494724) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 3020038157) (lf 3342691) (lf 8560199080687033729084) (lf 3020038157)) (node (lf 100617327796375) (lf 1116987273641295900) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974726248130400518164) (lf 7896071254737473241142) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1990771) (lf 15838576648) (lf 1990771) (lf 1990771))) (node (node (lf 14429642899) (lf 123151745048604) (lf 14429642899) (lf 14429642899)) (node (lf 4362575917) (lf 8264916056523206393896) (lf 4362575917) (lf 4362575917)) (node (lf 8191345281055680184474) (lf 9150548940839411433544) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1121531563521933496) (lf 8117450174931155845132) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 6510092321) (lf 1117005970372755534) (lf 6510092321) (lf 6510092321)) (node (lf 127008023060679) (lf 864785690750517292) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925315) (lf 1099000914021089292) (lf 1925315) (lf 1925315)) (node (lf 1157561459784024256) (lf 108862791794726) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 1155205) (lf 3293511) (lf 15838576728) (lf 1155205)) (node (lf 11142112669538808283150) (lf 7379562399781945344016) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 131955221397648) (lf 864791188308672564) (lf 131955221397648) (lf 131955221397648)) (node (lf 7584194667) (lf 1004423676739420234) (lf 7584194667) (lf 7584194667))) (node (node (lf 13892722831) (lf 3375481) (lf 9002902928456405270596) (lf 13892722831)) (node (lf 66524279119913) (lf 123151745187868) (lf 66524279119913) (lf 66524279119913)) (node (lf 1098999269653250196) (lf 9150666024534118629430) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8121131061) (lf 1062957271447273480) (lf 8121131061) (lf 8121131061))) (node (node (lf 6107144219) (lf 107214597963828) (lf 6107144219) (lf 6107144219)) (node (lf 516143) (lf 1080956277062271016) (lf 516143) (lf 516143)) (node (lf 794717) (lf 9150666037728258162766) (lf 794717) (lf 794717)) (node (lf 7852630077) (lf 9002956940865608237068) (lf 7852630077) (lf 7852630077))) (node (node (lf 15302230148) (lf 756683904920027152) (lf 15302230148) (lf 15302230148)) (node (lf 57729259986953) (lf 8264979109117012951084) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941733) (lf 1004410480183771174) (lf 1941733) (lf 1941733)) (node (lf 3490065) (lf 891803991590617126) (lf 3490065) (lf 3490065)))) (node (node (node (lf 891803995751956615) (lf 3457359) (lf 8560136028093227171896) (lf 891803995751956615)) (node (lf 102816619585683) (lf 8855391997673941401616) (lf 102816619585683) (lf 102816619585683)) (node (lf 120410819158163) (lf 927847081589604404) (lf 120410819158163) (lf 120410819158163)) (node (lf 7584211047) (lf 1044956066809110620) (lf 7584211047) (lf 7584211047))) (node (node (lf 87970662170764) (lf 3359103) (lf 8707908145663846449220) (lf 87970662170764)) (node (lf 32439015923739) (lf 963875879145439260) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332287348821) (lf 7600959383852160712768) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986667575) (lf 6789149493632830849036) (lf 7986667575) (lf 7986667575))) (node (node (lf 85837127537679366701088780) (lf 954870335600754742) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1153027620231151776) (lf 7600923341861002149928) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 778331) (lf 9150666047623862812768) (lf 778331) (lf 778331)) (node (lf 115457138689183988937637950) (lf 108861583835156) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1035927981531660455) (lf 6862945479326081286160) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 129207314800843) (lf 8855392013067104190508) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577781927) (lf 14093639762) (lf 16577781927) (lf 16577781927)) (node (lf 3522847) (lf 129754318340146) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10403029131) (lf 3359067) (lf 9003074058645175894072) (lf 10403029131)) (node (lf 64325255864341) (lf 981877083783626780) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135158341) (lf 963886874261880884) (lf 64327135158341) (lf 64327135158341)) (node (lf 1974385) (lf 1098955282677071880) (lf 1974385) (lf 1974385))) (node (node (lf 46732801187861) (lf 963877532305375248) (lf 1062964968028831826) (lf 46732801187861)) (node (lf 9224227824150619963546) (lf 981901273039798300) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 51133398278219) (lf 8855419045659984740416) (lf 51133398278219) (lf 51133398278219)) (node (lf 66527500640313) (lf 7453313345080875483148) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1826977) (lf 963877535526600768) (lf 1826977) (lf 1826977)) (node (lf 954873085387358340) (lf 9150539916047970631720) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15101304993) (lf 127550328922120) (lf 15101304993) (lf 15101304993)) (node (lf 1056889) (lf 8707745989688981749780) (lf 1056889) (lf 1056889))) (node (node (lf 127555698237606) (lf 8855211853688846254096) (lf 127555698237606) (lf 127555698237606)) (node (lf 7315431437) (lf 1008901980485484590) (lf 7315431437) (lf 7315431437)) (node (lf 132506789404841) (lf 909828286174543928) (lf 132506789404841) (lf 132506789404841)) (node (lf 3162419) (lf 12617187388) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1204363) (lf 3506497) (lf 13556711498) (lf 1204363)) (node (lf 1351139265865949196) (lf 1116971880478572560) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 15101190345) (lf 7822347324439237607470) (lf 15101190345) (lf 15101190345)) (node (lf 7181262891) (lf 1004413780866187334) (lf 7181262891) (lf 7181262891))) (node (node (lf 774698310208405636) (lf 3285391) (lf 990895278289256508) (lf 774698310208405636)) (node (lf 9076653869361651925142) (lf 900815587817930780) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704470319301) (lf 7822320307239519846454) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577896691) (lf 891813885987192840) (lf 16577896691) (lf 16577896691))) (node (node (lf 12416376981) (lf 878307491728326696) (lf 12416376981) (lf 12416376981)) (node (lf 4094074909) (lf 7084333443002902364200) (lf 4094074909) (lf 4094074909)) (node (lf 1810525) (lf 8855446071655795523656) (lf 1810525) (lf 1810525)) (node (lf 1007731) (lf 7453376395475658784780) (lf 1007731) (lf 1007731))) (node (node (lf 12953329809) (lf 1080980471888609364) (lf 12953329809) (lf 12953329809)) (node (lf 127008023044231) (lf 981879282806980652) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315726437) (lf 801722103908155412) (lf 7315726437) (lf 7315726437)) (node (lf 3260675) (lf 120957419880486) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1613957) (lf 3424585) (lf 134155183489116) (lf 1613957)) (node (lf 131403384938639) (lf 7600959357463881646096) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728595) (lf 1008906378532012084) (lf 1728595) (lf 1728595)) (node (lf 7584194605) (lf 1062972121162809418) (lf 7584194605) (lf 7584194605))) (node (node (lf 13892706439) (lf 3473785) (lf 8707773037675025088580) (lf 13892706439)) (node (lf 12953526455) (lf 900819985864507420) (lf 12953526455) (lf 12953526455)) (node (lf 65426915254343) (lf 8265006138411358617658) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905641320661) (lf 990902974870536200) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14698111123) (lf 113262784528436) (lf 14698111123) (lf 14698111123)) (node (lf 1564847) (lf 7379517376979811090472) (lf 1564847) (lf 1564847)) (node (lf 6241820701) (lf 9150548947436481200212) (lf 6241820701) (lf 6241820701)) (node (lf 14020102023849557459004) (lf 8560280119092047478796) (lf 14020102023849557459004) (lf 14020102023849557459004))) (node (node (lf 56628540203047) (lf 819734300642738192) (lf 56628540203047) (lf 56628540203047)) (node (lf 57730333745161) (lf 8265006130714777223212) (lf 57730333745161) (lf 57730333745161)) (node (lf 1892455) (lf 1044926379995160614) (lf 1892455) (lf 1892455)) (node (lf 3277077) (lf 8707908129171172032550) (lf 3277077) (lf 3277077)))) (node (node (node (lf 40134925950981) (lf 3195219) (lf 7453367412465659838520) (lf 40134925950981)) (node (lf 102266796662930) (lf 8855446040869469945872) (lf 102266796662930) (lf 102266796662930)) (node (lf 8043744303020015894674) (lf 1008911876090232884) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7449927759) (lf 666609712007053320) (lf 7449927759) (lf 7449927759))) (node (node (lf 5570453523) (lf 3506559) (lf 8560280150977884684358) (lf 5570453523)) (node (lf 103916399648939) (lf 927851479636181020) (lf 103916399648939) (lf 103916399648939)) (node (lf 66526963769431) (lf 8265042170506912530496) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130743) (lf 101164465455116) (lf 16712130743) (lf 16712130743))) (node (node (lf 85837127663781805736230924) (lf 878307492936286266) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 581699) (lf 9150449844055423057960) (lf 581699) (lf 581699)) (node (lf 1827035) (lf 1564680) (lf 1827035) (lf 1827035)) (node (lf 2105567) (lf 120956211920916) (lf 2105567) (lf 2105567))) (node (node (lf 1384489) (lf 8264898028930557345808) (lf 1384489) (lf 1384489)) (node (lf 1053962173398212802) (lf 9150548925446248644652) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 66528037642343) (lf 14764728412) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424553) (lf 108863999754296) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13624270987) (lf 3539291) (lf 882808886963765308) (lf 13624270987)) (node (lf 93091568025198314593337364) (lf 783720896249823260) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327672078421) (lf 1008923970718318644) (lf 64327672078421) (lf 64327672078421)) (node (lf 1657386792662171752) (lf 1098969576328445960) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 83418980840616371454885892) (lf 1116999919636250640) (lf 1062970465587003480) (lf 83418980840616371454885892)) (node (lf 35738222026797) (lf 1008923970718318620) (lf 35738222026797) (lf 35738222026797)) (node (lf 104576584825608357357961242) (lf 7822347338732888768584) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 113643749955258445145505848) (lf 7231970430594467725324) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1826971) (lf 1116999922857476160) (lf 1826971) (lf 1826971)) (node (lf 1630279) (lf 8855419032465845207080) (lf 1630279) (lf 1630279)) (node (lf 942181) (lf 14966423564) (lf 942181) (lf 942181)) (node (lf 8658034801) (lf 8117513229723985657876) (lf 8658034801) (lf 8658034801))) (node (node (lf 102816082665643) (lf 7084333429808762830864) (lf 102816082665643) (lf 102816082665643)) (node (lf 1495254456089526284) (lf 8264961095818015064110) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 136905372803301) (lf 1044938474623066172) (lf 136905372803301) (lf 136905372803301)) (node (lf 3506485) (lf 134153036005436) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 155653) (lf 3326265) (lf 120959433146436) (lf 155653)) (node (lf 129204227498123) (lf 9150368766067990708240) (lf 129204227498123) (lf 129204227498123)) (node (lf 12322848423038629232654) (lf 8855274920576303972398) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 136905372803273) (lf 1004413780731969604) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1155085) (lf 3473761) (lf 7453376421863937851452) (lf 1155085)) (node (lf 93696104730989123407855638) (lf 900814488306286620) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327672045637) (lf 1117012562409111604) (lf 64327672045637) (lf 64327672045637)) (node (lf 16175194349) (lf 13153894408) (lf 16175194349) (lf 16175194349))) (node (node (lf 1237015) (lf 107214866432028) (lf 9003056064037875679324) (lf 1237015)) (node (lf 4094124085) (lf 6420241649148895789096) (lf 4094124085) (lf 4094124085)) (node (lf 138003542139083) (lf 7896161336625625464904) (lf 138003542139083) (lf 138003542139083)) (node (lf 141303956283625) (lf 8117414146134136815628) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1826959) (lf 1008916280780783688) (lf 1826959) (lf 1826959)) (node (lf 98530627489893313900199942) (lf 783720896652492844) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925349) (lf 1004413776973873164) (lf 1925349) (lf 1925349)) (node (lf 8657838145) (lf 9003001981259928535060) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 872488965) (lf 3260741) (lf 14093582418) (lf 872488965)) (node (lf 130304812884139) (lf 8855256889685120040976) (lf 130304812884139) (lf 130304812884139)) (node (lf 16174932113) (lf 9150539919346505515054) (lf 16174932113) (lf 16174932113)) (node (lf 16040943819) (lf 1044943972181205062) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171471) (lf 3482023) (lf 8707854098070271393852) (lf 1171471)) (node (lf 31339772813353) (lf 100059182432284) (lf 31339772813353) (lf 31339772813353)) (node (lf 134705007206549) (lf 8855392018564662329398) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577880243) (lf 891816085010481160) (lf 16577880243) (lf 16577880243))) (node (node (lf 12349259924) (lf 1008913530458210348) (lf 12349259924) (lf 12349259924)) (node (lf 12886450362) (lf 819747494782468136) (lf 12886450362) (lf 12886450362)) (node (lf 51133398294557) (lf 8855392031758801862734) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846315739) (lf 909804096448970764) (lf 16846315739) (lf 16846315739))) (node (node (lf 417827) (lf 1117010368419266646) (lf 417827) (lf 417827)) (node (lf 8486466157489704943750) (lf 7379517379178834346028) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852564549) (lf 945837291984273428) (lf 7852564549) (lf 7852564549)) (node (lf 3178761) (lf 7453313359374526644262) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764803079) (lf 3375437) (lf 8117414167024857743410) (lf 4764803079)) (node (lf 8781505959233624260750) (lf 8855337954478412857360) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438002440724053245970) (lf 927843783054671924) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 131957302051044) (lf 1004423677276291154) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 10035172900632860393480) (lf 3375485) (lf 990899676335767620) (lf 10035172900632860393480)) (node (lf 12953526441) (lf 900822184887795740) (lf 12953526441) (lf 12953526441)) (node (lf 118211661586583) (lf 9150485882748046737466) (lf 118211661586583) (lf 118211661586583)) (node (lf 1117027414004498644) (lf 1044956066809085960) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 33537051025429) (lf 131954482479156) (lf 33537051025429) (lf 33537051025429)) (node (lf 11806492703664705601568) (lf 7084387486198430908456) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 123160135155924) (lf 9150666041026793046100) (lf 123160135155924) (lf 123160135155924)) (node (lf 1056891) (lf 7231871355800711905300) (lf 1056891) (lf 1056891))) (node (node (lf 100616656707719) (lf 963849490866077712) (lf 100616656707719) (lf 100616656707719)) (node (lf 13490512069) (lf 8265042159511796252716) (lf 13490512069) (lf 13490512069)) (node (lf 16040927463) (lf 12819333180) (lf 16040927463) (lf 16040927463)) (node (lf 3473693) (lf 129753781469226) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9740205152083120300038) (lf 3424599) (lf 891813887195267128) (lf 9740205152083120300038)) (node (lf 33538930286643) (lf 92362466721820) (lf 33538930286643) (lf 33538930286643)) (node (lf 51133264076883) (lf 963880277192015924) (lf 51133264076883) (lf 51133264076883)) (node (lf 16175194287) (lf 882782497342062600) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013723795) (lf 878296495001272336) (lf 8707809069770579001418) (lf 12013723795)) (node (lf 138001394393243) (lf 1080973869248479260) (lf 138001394393243) (lf 138001394393243)) (node (lf 66526963769417) (lf 9150512907644345892928) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577650871) (lf 115458116829196) (lf 16577650871) (lf 16577650871))) (node (node (lf 221199) (lf 981891933633462330) (lf 221199) (lf 221199)) (node (lf 1663171) (lf 9150485872852442087464) (lf 1663171) (lf 1663171)) (node (lf 53332555800609) (lf 108858027065352) (lf 53332555800609) (lf 53332555800609)) (node (lf 2023663) (lf 7231970434992514236436) (lf 2023663) (lf 2023663))) (node (node (lf 1333096278779019272) (lf 6715389541134645952528) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 7315480645) (lf 819750793317351470) (lf 7315480645) (lf 7315480645)) (node (lf 108807751488355205487820872) (lf 15838576703) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3326251) (lf 127555697705016) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1106053) (lf 3506491) (lf 111063962566726) (lf 1106053)) (node (lf 1053944578930204810) (lf 900799095143563280) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 16040714443) (lf 8855301942174068244526) (lf 16040714443) (lf 16040714443)) (node (lf 9150666052579048063176) (lf 990899676537126980) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1140957189) (lf 3162467) (lf 7748542341442337062972) (lf 1140957189)) (node (lf 135802102669491) (lf 981879282806915100) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974726248130400632900) (lf 8855274924974350483510) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17248952557) (lf 720904) (lf 17248952557) (lf 17248952557))) (node (node (lf 1499287) (lf 116561319460892) (lf 1499287) (lf 1499287)) (node (lf 35738221977629) (lf 7379472340983537303592) (lf 35738221977629) (lf 35738221977629)) (node (lf 120410684874907) (lf 9150539933640156676168) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153058410315284712) (lf 7453367388276404027404) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 6509830173) (lf 963883583041880142) (lf 6509830173) (lf 6509830173)) (node (lf 118211393167559) (lf 8855220876281263800364) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990887) (lf 990868890211549196) (lf 1990887) (lf 1990887)) (node (lf 17248952545) (lf 101166210285606) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4630618117) (lf 3211591) (lf 134154512400466) (lf 4630618117)) (node (lf 130304812884109) (lf 8264979093723850162192) (lf 130304812884109) (lf 130304812884109)) (node (lf 16175079569) (lf 9150593962542034059310) (lf 16175079569) (lf 16175079569)) (node (lf 15772246187) (lf 111057050468426) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731956875) (lf 3309941) (lf 891820484265033796) (lf 9731956875)) (node (lf 66524279136297) (lf 113254932578332) (lf 66524279136297) (lf 66524279136297)) (node (lf 1098999269653364884) (lf 8855419040162426601526) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9224480056519836713138) (lf 909834881834975240) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1946378259) (lf 963877534318641198) (lf 1946378259) (lf 1946378259)) (node (lf 532543) (lf 927833887449972776) (lf 532543) (lf 532543)) (node (lf 6510321749) (lf 8265123242996786741326) (lf 6510321749) (lf 6510321749)) (node (lf 16846119099) (lf 8117513225325939146764) (lf 16846119099) (lf 16846119099))) (node (node (lf 15302230184) (lf 1080987068958376032) (lf 15302230184) (lf 15302230184)) (node (lf 40136939708425) (lf 7084387488397454164012) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908965) (lf 1044916484390510612) (lf 1908965) (lf 1908965)) (node (lf 3375377) (lf 9002857875967457067046) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208417415) (lf 3359055) (lf 7748479288848530505784) (lf 11208417415)) (node (lf 63225878470707) (lf 8265069165716397735952) (lf 63225878470707) (lf 63225878470707)) (node (lf 133605092925651) (lf 1080966172666970164) (lf 133605092925651) (lf 133605092925651)) (node (lf 130307833233580) (lf 122610311200856) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1224996691971768328) (lf 3473789) (lf 8560280149878373056580) (lf 1224996691971768328)) (node (lf 1116998273120780456) (lf 1116994970222805020) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1108007568553951382) (lf 8855401027962940342330) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121147479) (lf 81373255860236) (lf 8121147479) (lf 8121147479))) (node (node (lf 51131384569877) (lf 878304194132918326) (lf 51131384569877) (lf 51131384569877)) (node (lf 869299194305118368) (lf 8855274917277769089064) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15034196180) (lf 9150666042126304673878) (lf 15034196180) (lf 15034196180)) (node (lf 974959) (lf 101165002326036) (lf 974959) (lf 974959))) (node (node (lf 127005875364007) (lf 6420223621556246741008) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663051) (lf 8855364991469339918380) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 13557555274) (lf 16040911047) (lf 16040911047)) (node (lf 3408159) (lf 107764085456946) (lf 3408159) (lf 3408159)))) (node (node (node (lf 5033271307) (lf 3277145) (lf 1098979471933505592) (lf 5033271307)) (node (lf 64324987412501) (lf 900812289282998300) (lf 64324987412501) (lf 64324987412501)) (node (lf 51132995625029) (lf 963883575726948404) (lf 51132995625029) (lf 51132995625029)) (node (lf 16040911023) (lf 990868890009567240) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161436819) (lf 878307490117713936) (lf 8707854105766852788298) (lf 14161436819)) (node (lf 7010609527555859234970) (lf 1008919572671741980) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12691900407449987498056) (lf 8265105220901695832128) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 66528306077753) (lf 129751768203276) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1319063) (lf 900827140743299136) (lf 1319063) (lf 1319063)) (node (lf 97926681115941660810297348) (lf 9150512894450206359592) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12987084341976450695200) (lf 6376062984) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1958079) (lf 7748515297854340235284) (lf 1958079) (lf 1958079))) (node (node (lf 15637749927) (lf 7600833256674315042832) (lf 15637749927) (lf 15637749927)) (node (lf 7315480589) (lf 927837185984856110) (lf 7315480589) (lf 7315480589)) (node (lf 108807751488355205353373736) (lf 16376127604) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3457327) (lf 108864268189756) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138823) (lf 3408193) (lf 127556637229126) (lf 1138823)) (node (lf 59927477723179) (lf 981863889644191760) (lf 59927477723179) (lf 59927477723179)) (node (lf 16040714383) (lf 8265042160611307880494) (lf 16040714383) (lf 16040714383)) (node (lf 9150666052579047833768) (lf 1062972120760156228) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 3020136461) (lf 3178857) (lf 8707773033276978577468) (lf 3020136461)) (node (lf 135801968418983) (lf 95661001654300) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510330785989) (lf 8265006136212335362102) (lf 121510330785989) (lf 121510330785989)) (node (lf 7852679251) (lf 16375513096) (lf 7852679251) (lf 7852679251))) (node (node (lf 12282159239) (lf 123158389325852) (lf 12282159239) (lf 12282159239)) (node (lf 4362575901) (lf 8855211866882985787432) (lf 4362575901) (lf 4362575901)) (node (lf 9224371956933029675162) (lf 8265123239698251857992) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058410315186360) (lf 8560172032700990390284) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1319057) (lf 963886881576763476) (lf 1319057) (lf 1319057)) (node (lf 118210990497927) (lf 900814488306352172) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990851) (lf 765693306889125908) (lf 1990851) (lf 1990851)) (node (lf 3162371) (lf 111061815083046) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221601413) (lf 3342663) (lf 16375513176) (lf 13221601413)) (node (lf 11142328850567594852366) (lf 7822284257551779889168) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 131956429406352) (lf 900819985864507444) (lf 131956429406352) (lf 131956429406352)) (node (lf 7315742765) (lf 1044946171204460618) (lf 7315742765) (lf 7315742765))) (node (node (lf 11745222795) (lf 3408249) (lf 7748542345840383574084) (lf 11745222795)) (node (lf 66524816023593) (lf 131948911951900) (lf 66524816023593) (lf 66524816023593)) (node (lf 1761367) (lf 7379562422871689527354) (lf 1761367) (lf 1761367)) (node (lf 66528305913909) (lf 909835981346619400) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 6107127827) (lf 107214866432052) (lf 6107127827) (lf 6107127827)) (node (lf 1581247) (lf 1116985074618105896) (lf 1581247) (lf 1581247)) (node (lf 6510321693) (lf 8043744303011894837332) (lf 6510321693) (lf 6510321693)) (node (lf 7852499005) (lf 990868890010189836) (lf 7852499005) (lf 7852499005))) (node (node (lf 1368103) (lf 774698303697944592) (lf 1368103) (lf 1368103)) (node (lf 57730333745221) (lf 8855274919476792344620) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547845) (lf 909818390569893926) (lf 16443547845) (lf 16443547845)) (node (lf 3522833) (lf 8707755006783841157158) (lf 3522833) (lf 3522833)))) (node (node (node (lf 22541129293831) (lf 3490127) (lf 8707709980683172020280) (lf 22541129293831)) (node (lf 133603213631667) (lf 9150539902853831098384) (lf 133603213631667) (lf 133603213631667)) (node (lf 120410953375891) (lf 954868679756480564) (lf 120410953375891) (lf 120410953375891)) (node (lf 7584211023) (lf 1062970465587028060) (lf 7584211023) (lf 7584211023))) (node (node (lf 1204243) (lf 3383707) (lf 8707773038774536716358) (lf 1204243)) (node (lf 67623924949035) (lf 1008911876090232860) (lf 67623924949035) (lf 67623924949035)) (node (lf 48934106603593) (lf 7822320312737077985344) (lf 48934106603593) (lf 48934106603593)) (node (lf 16712130803) (lf 8560036924712169029644) (lf 16712130803) (lf 16712130803))) (node (node (lf 85837127663781805736280084) (lf 963877534855512118) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1153027620231119008) (lf 7822284270745919422504) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 778327) (lf 122608700391487) (lf 778327) (lf 778327)) (node (lf 2105595) (lf 111060607123476) (lf 2105595) (lf 2105595))) (node (node (lf 1035923583082487942) (lf 7084306408210998558736) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 120410416439435) (lf 9150539918246993887276) (lf 120410416439435) (lf 120410416439435)) (node (lf 15503777959) (lf 1564760) (lf 15503777959) (lf 15503777959)) (node (lf 3162407) (lf 134152364916786) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11476770955) (lf 3391835) (lf 7305793462074738245692) (lf 11476770955)) (node (lf 64325524299797) (lf 1008898681950502940) (lf 64325524299797) (lf 64325524299797)) (node (lf 46734814781461) (lf 1008922871206674484) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129856946281) (lf 9932275720) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10182981046450943836164) (lf 981891930814890000) (lf 8560280157574954451026) (lf 10182981046450943836164)) (node (lf 9224227823600260169882) (lf 1008922871206674460) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 67626206978123) (lf 8855446067257749012544) (lf 67626206978123) (lf 67626206978123)) (node (lf 113643749955258445950943320) (lf 8117396131735627300876) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1269911) (lf 981891934036115520) (lf 1269911) (lf 1269911)) (node (lf 1026930679425286276) (lf 8265105207707556298792) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 17248821409) (lf 129749620613128) (lf 17248821409) (lf 17248821409)) (node (lf 1056881) (lf 9002893894868871446548) (lf 1056881) (lf 1056881))) (node (node (lf 1400875) (lf 9150359758868735950864) (lf 1400875) (lf 1400875)) (node (lf 7315628045) (lf 1080959575597154350) (lf 7315628045) (lf 7315628045)) (node (lf 136904835915977) (lf 101161445818424) (lf 136904835915977) (lf 136904835915977)) (node (lf 3309875) (lf 120958896275516) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1597579) (lf 3522881) (lf 120959835799626) (lf 1597579)) (node (lf 12684992683) (lf 6863008529720864587792) (lf 12684992683) (lf 12684992683)) (node (lf 16174932169) (lf 9150512897748741242926) (lf 16174932169) (lf 16174932169)) (node (lf 16040960235) (lf 945864779774967878) (lf 16040960235) (lf 16040960235))) (node (node (lf 79174300680324) (lf 3375473) (lf 1044938474623008828) (lf 79174300680324)) (node (lf 9076653869361651826838) (lf 954858784151683100) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 117112149942421) (lf 8855337975369133785142) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846332147) (lf 101160975794184) (lf 16846332147) (lf 16846332147))) (node (node (lf 12416458901) (lf 900827139132686376) (lf 12416458901) (lf 12416458901)) (node (lf 4094009373) (lf 7379481348182792060968) (lf 4094009373) (lf 4094009373)) (node (lf 6510321755) (lf 9150593976835685220424) (lf 6510321755) (lf 6510321755)) (node (lf 1007723) (lf 8117459182130410602508) (lf 1007723) (lf 1007723))) (node (node (lf 15100813457) (lf 1117009268907638868) (lf 15100813457) (lf 15100813457)) (node (lf 8486466157489772093634) (lf 1008900880973856812) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7852597349) (lf 882786897200971796) (lf 7852597349) (lf 7852597349)) (node (lf 3285391) (lf 127554489745446) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1105927) (lf 3457353) (lf 129757942218856) (lf 1105927)) (node (lf 855780147877691534) (lf 7822320286348798918672) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 50033618231379) (lf 1080963973643681844) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584194605) (lf 1099000918181838922) (lf 7584194605) (lf 7584194605))) (node (node (lf 13892968591) (lf 3506553) (lf 945863679793578052) (lf 13892968591)) (node (lf 136902151184567) (lf 1008906378532012060) (lf 136902151184567) (lf 136902151184567)) (node (lf 48934106488855) (lf 8855301948771138011194) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905641205973) (lf 1044946171204288520) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12550627467) (lf 116561319460916) (lf 12550627467) (lf 12550627467)) (node (lf 1581121) (lf 7600878305864728363048) (lf 1581121) (lf 1581121)) (node (lf 6241820701) (lf 8265123246295321624660) (lf 6241820701) (lf 6241820701)) (node (lf 14020102023849557327932) (lf 8707854071681992327180) (lf 14020102023849557327932) (lf 14020102023849557327932))) (node (node (lf 88859811120682653817520134) (lf 837748699420655632) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12101460469257547055112) (lf 8855301941074556616748) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7047274567) (lf 882798991828877354) (lf 7047274567) (lf 7047274567)) (node (lf 3293461) (lf 103365502009386) (lf 3293461) (lf 3293461)))) (node (node (node (lf 40134926016521) (lf 3277139) (lf 882806687940509752) (lf 40134926016521)) (node (lf 133053390700723) (lf 9150593946049359642640) (lf 133053390700723) (lf 133053390700723)) (node (lf 8929188018558074372242) (lf 1080969471201902644) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7449731119) (lf 747674506507681800) (lf 7449731119) (lf 7449731119))) (node (node (lf 10134659219) (lf 3539327) (lf 8707854103567829532742) (lf 10134659219)) (node (lf 103916399648923) (lf 954873077803057180) (lf 103916399648923) (lf 103916399648923)) (node (lf 66526426882121) (lf 8855337980866691924032) (lf 66526426882121) (lf 66526426882121)) (node (lf 16577880279) (lf 103363488743436) (lf 16577880279) (lf 16577880279))) (node (node (lf 270363) (lf 900827140340645946) (lf 270363) (lf 270363)) (node (lf 614467) (lf 7822320299542938452008) (lf 614467) (lf 614467)) (node (lf 1827031) (lf 778248) (lf 1827031) (lf 1827031)) (node (lf 2105535) (lf 127553281785876) (lf 2105535) (lf 2105535))) (node (node (lf 31338833174537) (lf 8855193839290336739344) (lf 31338833174537) (lf 31338833174537)) (node (lf 981897982089117834) (lf 8855419034664868462636) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 66528037642313) (lf 14967079004) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506473) (lf 111063023042616) (lf 3506473) (lf 3506473)))) (node (node (node (lf 11476885643) (lf 3318163) (lf 8117450201319434911804) (lf 11476885643)) (node (lf 11363716799950966136852) (lf 94561490010140) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 51133264076821) (lf 1080981565829988404) (lf 51133264076821) (lf 51133264076821)) (node (lf 1657395039200723052) (lf 11408850952) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 10182981059645553156100) (lf 107213658325020) (lf 1098999263142838360) (lf 10182981059645553156100)) (node (lf 35738222026781) (lf 1008926169741606940) (lf 35738222026781) (lf 35738222026781)) (node (lf 104576584825608357357895706) (lf 7896134315027861192776) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 113643749955257345633878072) (lf 7305757406889440149516) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1237135) (lf 927851487487967304) (lf 1237135) (lf 1237135)) (node (lf 47834058006599) (lf 9150566937645734903848) (lf 47834058006599) (lf 47834058006599)) (node (lf 942183) (lf 882782499154460684) (lf 942183) (lf 942183)) (node (lf 8658034785) (lf 8707809040083765051412) (lf 8658034785) (lf 8658034785))) (node (node (lf 96218878664843) (lf 7379481334988652527632) (lf 96218878664843) (lf 96218878664843)) (node (lf 1495254456089477132) (lf 8855256906177794457646) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 132506789388489) (lf 1062954528037240892) (lf 132506789388489) (lf 132506789388489)) (node (lf 3359031) (lf 108864805060676) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 155655) (lf 3359035) (lf 127556503011396) (lf 155655)) (node (lf 102816082649227) (lf 819734300642934800) (lf 102816082649227) (lf 102816082649227)) (node (lf 12322920488879339945998) (lf 7379562416274619760686) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 136905372803241) (lf 945863680263340100) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 15944059559947) (lf 3490145) (lf 8117459208518689669180) (lf 15944059559947)) (node (lf 93696104730989123407757334) (lf 927836086473162780) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51132995510293) (lf 1080987063388209204) (lf 51132995510293) (lf 51132995510293)) (node (lf 16175194345) (lf 13288128520) (lf 16175194345) (lf 16175194345))) (node (node (lf 5838921751) (lf 107215269134364) (lf 9003074078436385194076) (lf 5838921751)) (node (lf 33539064438813) (lf 774711498374479912) (lf 33539064438813) (lf 33539064438813)) (node (lf 121510733373595) (lf 8043735289215570313288) (lf 121510733373595) (lf 121510733373595)) (node (lf 141303956283577) (lf 8707709956493916209164) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 8191210140627507527822) (lf 1080973874818842696) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 98531217785703672605851654) (lf 7379481350381815316524) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990885) (lf 1004418175020449804) (lf 1990885) (lf 1990885)) (node (lf 17249018097) (lf 9003074038853966594068) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1409359877) (lf 3293509) (lf 120960372670546) (lf 1409359877)) (node (lf 12684992653) (lf 9150404794865009737744) (lf 12684992653) (lf 12684992653)) (node (lf 16175079625) (lf 8855401021365870575662) (lf 16175079625) (lf 16175079625)) (node (lf 16040943787) (lf 1062958370959122502) (lf 16040943787) (lf 16040943787))) (node (node (lf 3154255887) (lf 3506545) (lf 9003002003250161090620) (lf 3154255887)) (node (lf 66524279136309) (lf 102258474123292) (lf 66524279136309) (lf 66524279136309)) (node (lf 134704470204565) (lf 9150539923744552026166) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846315731) (lf 103359999082504) (lf 16846315731) (lf 16846315731))) (node (node (lf 12349341846) (lf 1080971124496269356) (lf 12349341846) (lf 12349341846)) (node (lf 105565801365676) (lf 837761893560385576) (lf 105565801365676) (lf 105565801365676)) (node (lf 761947) (lf 8043744299713359953998) (lf 761947) (lf 761947)) (node (lf 16846315707) (lf 8117477196528920117260) (lf 16846315707) (lf 16846315707))) (node (node (lf 11611218053) (lf 1008926176385433690) (lf 11611218053) (lf 11611218053)) (node (lf 1646665) (lf 8264961094718503436332) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 81370236518420) (lf 15906709733) (lf 15906709733)) (node (lf 3211529) (lf 8117396146029278461990) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4765048839) (lf 3391821) (lf 7231970454783723536440) (lf 4765048839)) (node (lf 1466419) (lf 9150485859658302554128) (lf 1466419) (lf 1466419)) (node (lf 102158438020455122562727954) (lf 954865381221548084) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1080994218402152620) (lf 1044950569250971730) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1224988445433233416) (lf 3391869) (lf 1044942872669519940) (lf 1224988445433233416)) (node (lf 136902151184553) (lf 954865381221548060) (lf 136902151184553) (lf 136902151184553)) (node (lf 135804116066455) (lf 9150512904345811009594) (lf 135804116066455) (lf 135804116066455)) (node (lf 134706416615636) (lf 1062970465587003400) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 51129237069837) (lf 136347495333923) (lf 51129237069837) (lf 51129237069837)) (node (lf 11806492703664705568800) (lf 7379535391378320605224) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 123160135155924) (lf 8265123247394833252438) (lf 123160135155924) (lf 123160135155924)) (node (lf 1056879) (lf 747678907909849108) (lf 1056879) (lf 1056879))) (node (node (lf 127005875314855) (lf 1008885487810871312) (lf 127005875314855) (lf 127005875314855)) (node (lf 15638012103) (lf 8855337969871575646252) (lf 15638012103) (lf 15638012103)) (node (lf 16577798375) (lf 13154902084) (lf 16577798375) (lf 16577798375)) (node (lf 3490077) (lf 134151828045866) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9740205152083120300036) (lf 3490135) (lf 8117477220718175928376) (lf 9740205152083120300036)) (node (lf 64325255864371) (lf 819747494782369820) (lf 64325255864371) (lf 64325255864371)) (node (lf 48933972369477) (lf 1008916274136809524) (lf 48933972369477) (lf 48933972369477)) (node (lf 16040943823) (lf 891789696731021320) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161207443) (lf 107212047810576) (lf 9002956974950468698186) (lf 14161207443)) (node (lf 102816351084699) (lf 1117002666804314140) (lf 102816351084699) (lf 102816351084699)) (node (lf 103972048137830297584173128) (lf 8265096213702441074752) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 9150697582724241866934) (lf 9395961868) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 188431) (lf 1008913531397734458) (lf 188431) (lf 188431)) (node (lf 1728707) (lf 7822347321140702724136) (lf 1728707) (lf 1728707)) (node (lf 12987084341976450695256) (lf 111057050353672) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2023647) (lf 846758099712180244) (lf 2023647) (lf 2023647))) (node (node (lf 10920940896786378440712) (lf 6862963493724590800912) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 5033730061) (lf 837765192095268910) (lf 5033730061) (lf 5033730061)) (node (lf 108807456308923179341512744) (lf 15839256684) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3391789) (lf 129754720993336) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138821) (lf 3522875) (lf 115462009143366) (lf 1138821)) (node (lf 1053944579064422538) (lf 927820693310439440) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 13893197967) (lf 9150449847353957941294) (lf 13893197967) (lf 13893197967)) (node (lf 9150666052579048063144) (lf 1004423676336767044) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 24740957921293) (lf 3195235) (lf 909830484728037436) (lf 24740957921293)) (node (lf 101717107859607) (lf 1008900880973791260) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400632852) (lf 7379562420672666271798) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17248952553) (lf 14764703752) (lf 17248952553) (lf 17248952553))) (node (node (lf 1761431) (lf 117660831105052) (lf 1761431) (lf 1761431)) (node (lf 4362575925) (lf 7600833269868454576168) (lf 4362575925) (lf 4362575925)) (node (lf 138003407790235) (lf 8043744296414825070664) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445854497302812360888) (lf 7748515293456293724172) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 4362346513) (lf 1008919579315667022) (lf 4362346513) (lf 4362346513)) (node (lf 127007486189767) (lf 819749693805723692) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892547) (lf 1062926485121916940) (lf 1892547) (lf 1892547)) (node (lf 17248952513) (lf 103365233573926) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4630683653) (lf 3227975) (lf 14764703832) (lf 4630683653)) (node (lf 1062952877763674252) (lf 8855274904083629555728) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 131956429406408) (lf 9150666020136072118318) (lf 131956429406408) (lf 131956429406408)) (node (lf 9224444023324234301610) (lf 122609103208522) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731956871) (lf 3342709) (lf 8117459212916736180292) (lf 9731956871)) (node (lf 35737953542185) (lf 116553870114844) (lf 35737953542185) (lf 35737953542185)) (node (lf 1098995421161226388) (lf 8855446061760190873654) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2007157) (lf 107758045659144) (lf 2007157) (lf 2007157))) (node (node (lf 1946378251) (lf 1008913530592428078) (lf 1946378251) (lf 1946378251)) (node (lf 516155) (lf 963862685005807656) (lf 516155) (lf 516155)) (node (lf 6510321749) (lf 9150566958536455831630) (lf 6510321749) (lf 6510321749)) (node (lf 1130536563082215610) (lf 8560235083095773691916) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 125355869667460) (lf 1117015865977405536) (lf 125355869667460) (lf 125355869667460)) (node (lf 57730333745223) (lf 7379535393577343860780) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443613413) (lf 1062930883168428052) (lf 16443613413) (lf 16443613413)) (node (lf 3408145) (lf 882796792335859750) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13355901063) (lf 3408207) (lf 846777890921480248) (lf 13355901063)) (node (lf 92487031301390908245950482) (lf 8855364976076177129488) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 118211795902611) (lf 1116994970222805044) (lf 118211795902611) (lf 118211795902611)) (node (lf 131957302001836) (lf 127550328922200) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 9731956877) (lf 3506557) (lf 8707854102468317904964) (lf 9731956877)) (node (lf 1531963) (lf 900825483422728220) (lf 1531963) (lf 1531963)) (node (lf 1108007568553853078) (lf 8855446063959214129210) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121147447) (lf 8559955859918876213260) (lf 8121147447) (lf 8121147447))) (node (node (lf 51131384569869) (lf 878307492667850806) (lf 51131384569869) (lf 51131384569869)) (node (lf 1153027620231151800) (lf 9150422822457658785832) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1826911) (lf 9150593986731289870426) (lf 1826911) (lf 1826911)) (node (lf 909407) (lf 103364025614356) (lf 909407) (lf 909407))) (node (node (lf 127005875298439) (lf 756683905725431824) (lf 127005875298439) (lf 127005875298439)) (node (lf 6107553867) (lf 7896161321232462676012) (lf 6107553867) (lf 6107553867)) (node (lf 16040911015) (lf 13556768842) (lf 16040911015) (lf 16040911015)) (node (lf 3473695) (lf 11946098738) (lf 3473695) (lf 3473695)))) (node (node (node (lf 5033517067) (lf 3293529) (lf 8707854095871248138296) (lf 5033517067)) (node (lf 33538930286613) (lf 927833887449874460) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327672045651) (lf 1080977167783411764) (lf 64327672045651) (lf 64327672045651)) (node (lf 16040714415) (lf 1044912086343319560) (lf 16040714415) (lf 16040714415))) (node (node (lf 7748434236364146507923) (lf 927848735286345744) (lf 8707908148962381332554) (lf 7748434236364146507923)) (node (lf 9224227824150620029098) (lf 1080977167783411740) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12691900407449987481672) (lf 8855401031261475225664) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 66528305946681) (lf 134149814779916) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1319055) (lf 927848738507571264) (lf 1319055) (lf 1319055)) (node (lf 117111478853765) (lf 8265096200508301541416) (lf 117111478853765) (lf 117111478853765)) (node (lf 12987084341976450662432) (lf 120952655151112) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 9445859000902036996286) (lf 882786896731209748) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 128105521160359) (lf 7895981161854204739600) (lf 128105521160359) (lf 128105521160359)) (node (lf 7315628101) (lf 954858784151732270) (lf 7315628101) (lf 7315628101)) (node (lf 136905372803303) (lf 16375513183) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506479) (lf 111063291478076) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1204359) (lf 3440961) (lf 129755660517446) (lf 1204359)) (node (lf 59926403964941) (lf 1008885487811067920) (lf 59926403964941) (lf 59926403964941)) (node (lf 131405532717255) (lf 8855337970971087274030) (lf 131405532717255) (lf 131405532717255)) (node (lf 9150666052578913616040) (lf 1099000917779185732) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 95117487743115) (lf 3211625) (lf 9002920938456868274236) (lf 95117487743115)) (node (lf 7010591510958326464662) (lf 837765192095219740) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134705007206611) (lf 8855301946572114755638) (lf 134705007206611) (lf 134705007206611)) (node (lf 7852679219) (lf 1062947375842476040) (lf 7852679219) (lf 7852679219))) (node (node (lf 14429642887) (lf 131954482479132) (lf 14429642887) (lf 14429642887)) (node (lf 33538661785629) (lf 9150359772062875484200) (lf 33538661785629) (lf 33538661785629)) (node (lf 9224371956933029609626) (lf 8855419050058031251528) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153058410180968632) (lf 8707745985290935238668) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1581217) (lf 981901280086278228) (lf 1581217) (lf 1581217)) (node (lf 127007083520135) (lf 927836086473228332) (lf 127007083520135) (lf 127007083520135)) (node (lf 1089999768121016514) (lf 12819005460) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3187075) (lf 115459861659686) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1220741) (lf 3375433) (lf 127558113624156) (lf 1220741)) (node (lf 11142328850567594819598) (lf 8855301925681393827856) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1080987069697294480) (lf 954863182198259764) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 7584194661) (lf 1062960569982206015) (lf 7584194661) (lf 7584194661))) (node (node (lf 13892706443) (lf 3424633) (lf 909834882774548548) (lf 13892706443)) (node (lf 11511308765289750364200) (lf 136347495333916) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 48934106587207) (lf 7600923351756606799930) (lf 48934106587207) (lf 48934106587207)) (node (lf 7852433461) (lf 108857557303304) (lf 7852433461) (lf 7852433461))) (node (node (lf 6107389979) (lf 107215269134388) (lf 6107389979) (lf 6107389979)) (node (lf 1564859) (lf 6863008542915004121128) (lf 1564859) (lf 1564859)) (node (lf 6510321693) (lf 8265105231896812109908) (lf 6510321693) (lf 6510321693)) (node (lf 7315628093) (lf 1044912086343942156) (lf 7315628093) (lf 7315628093))) (node (node (lf 30239724216359) (lf 783705503086903312) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933166948361) (lf 7379562415175108132908) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007269) (lf 990883183862710310) (lf 2007269) (lf 2007269)) (node (lf 3178773) (lf 1044926379995103270) (lf 3178773) (lf 3178773)))) (node (node (node (lf 40134925950983) (lf 3539279) (lf 9002857885863061717048) (lf 40134925950983)) (node (lf 133602945163411) (lf 8265105194513416765456) (lf 133602945163411) (lf 133602945163411)) (node (lf 133605092909203) (lf 963875879145439284) (lf 133605092909203) (lf 133605092909203)) (node (lf 7584210991) (lf 1099000919389798492) (lf 7584210991) (lf 7584210991))) (node (node (lf 3422724115) (lf 3408255) (lf 1044943972181147718) (lf 3422724115)) (node (lf 94905178124558541550665754) (lf 1080969471201902620) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526426882133) (lf 7896107289032050409536) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130791) (lf 93467883945996) (lf 16712130791) (lf 16712130791))) (node (node (lf 85837127663781805736280076) (lf 1008913531129298998) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1597507) (lf 8265006128515753967656) (lf 1597507) (lf 1597507)) (node (lf 778319) (lf 76972189384712) (lf 778319) (lf 778319)) (node (lf 2105591) (lf 115458653700116) (lf 2105591) (lf 2105591))) (node (node (lf 1035927981128999046) (lf 7379454313390888255504) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 129206509461643) (lf 8265105209906579554348) (lf 129206509461643) (lf 129206509461643)) (node (lf 9076870068535266164902) (lf 778328) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309863) (lf 103366441533496) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13624254603) (lf 3473755) (lf 7453367414664683094076) (lf 13624254603)) (node (lf 11363464596172608782356) (lf 1080956277062172700) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 64327135158293) (lf 1080980466318344244) (lf 64327135158293) (lf 64327135158293)) (node (lf 13577380161132323242088) (lf 11140382728) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10182981059645553156114) (lf 1008913528579162128) (lf 9003002015344788996178) (lf 10182981059645553156114)) (node (lf 1548349) (lf 1080980466318344220) (lf 1548349) (lf 1548349)) (node (lf 51133398212635) (lf 9150593972437638709312) (lf 51133398212635) (lf 51133398212635)) (node (lf 113643749955258445950943288) (lf 8560117989505461846028) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1269903) (lf 1008913531800387648) (lf 1269903) (lf 1269903)) (node (lf 8412670170696942895236) (lf 8855401018067335692328) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1153045214564941984) (lf 12818939916) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1056865) (lf 7748542319452104507412) (lf 1056865) (lf 1056865))) (node (node (lf 90068884478223274941366282) (lf 783705503489703952) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1495254456089526340) (lf 1116988373152989230) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 136904835915945) (lf 990893079467360312) (lf 136904835915945) (lf 136904835915945)) (node (lf 3375413) (lf 127555966140476) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1597587) (lf 3547567) (lf 127556905664586) (lf 1597587)) (node (lf 11611234445) (lf 7084369458605781860368) (lf 11611234445) (lf 11611234445)) (node (lf 13893181585) (lf 7896161322331974303790) (lf 13893181585) (lf 13893181585)) (node (lf 16846266603) (lf 108858027212870) (lf 16846266603) (lf 16846266603))) (node (node (lf 94567664820362) (lf 3408241) (lf 1062952873400926268) (lf 94567664820362)) (node (lf 9076653868811560468630) (lf 1008901980485435420) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704470319253) (lf 9150485880549023481910) (lf 134704470319253) (lf 134704470319253)) (node (lf 16443662547) (lf 1044936275599491080) (lf 16443662547) (lf 16443662547))) (node (node (lf 101165808402580) (lf 1008913530189774888) (lf 101165808402580) (lf 101165808402580)) (node (lf 106115557187757) (lf 7600842277067709333544) (lf 106115557187757) (lf 106115557187757)) (node (lf 6510321755) (lf 9150666034429723279432) (lf 6510321755) (lf 6510321755)) (node (lf 1007707) (lf 8560181039900245147660) (lf 1007707) (lf 1007707))) (node (node (lf 15101075617) (lf 981902379597906006) (lf 15101075617) (lf 15101075617)) (node (lf 7896134315035445444742) (lf 1080958476085526572) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7047258181) (lf 891794096455729172) (lf 7047258181) (lf 7047258181)) (node (lf 3293443) (lf 129753513033766) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1006706695) (lf 3539273) (lf 134155988795496) (lf 1006706695)) (node (lf 1071961176664260774) (lf 7896107262643771342864) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 63227757748243) (lf 1116992771199516724) (lf 63227757748243) (lf 63227757748243)) (node (lf 892973) (lf 115461539430482) (lf 892973) (lf 892973))) (node (node (lf 7600842263877932630150) (lf 3539321) (lf 8117513256112264724548) (lf 7600842263877932630150)) (node (lf 12416639145) (lf 1080963973643681820) (lf 12416639145) (lf 12416639145)) (node (lf 103367511432038939215151126) (lf 9150449853951027707962) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1117027414004498644) (lf 1062960569982205960) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 14698111115) (lf 117660831105076) (lf 14698111115) (lf 14698111115)) (node (lf 11806208975238779568160) (lf 7822239234749645635624) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 761885) (lf 8855419056655101018196) (lf 761885) (lf 761885)) (node (lf 14020102023849020457020) (lf 9003001976861882023948) (lf 14020102023849020457020) (lf 14020102023849020457020))) (node (node (lf 100617059377319) (lf 864770297587531792) (lf 100617059377319) (lf 100617059377319)) (node (lf 12101532526851584983048) (lf 9150449846254446313516) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7047274535) (lf 891806191083634730) (lf 7047274535) (lf 7047274535)) (node (lf 3326229) (lf 108863060230186) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9740205138888510980100) (lf 3342675) (lf 8117450199120411656248) (lf 9740205138888510980100)) (node (lf 133053122240658) (lf 9150666003643397701648) (lf 133053122240658) (lf 133053122240658)) (node (lf 8929206032956583854226) (lf 1116998268757737524) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16175194347) (lf 9395339272) (lf 16175194347) (lf 16175194347))) (node (node (lf 10403094675) (lf 107215269134371) (lf 9003002008747719229510) (lf 10403094675)) (node (lf 138001394393267) (lf 963880277192015900) (lf 138001394393267) (lf 138001394393267)) (node (lf 53332287332425) (lf 9150485886046581620800) (lf 53332287332425) (lf 53332287332425)) (node (lf 16577880247) (lf 107761535320076) (lf 16577880247) (lf 16577880247))) (node (node (lf 270359) (lf 927848738104918074) (lf 270359) (lf 270359)) (node (lf 680003) (lf 7896107275837910876200) (lf 680003) (lf 680003)) (node (lf 1827023) (lf 103360468844552) (lf 1827023) (lf 1827023)) (node (lf 2056439) (lf 129752305074196) (lf 2056439) (lf 2056439))) (node (node (lf 57728185999399) (lf 9150341744470226436112) (lf 57728185999399) (lf 57728185999399)) (node (lf 1053955576127045770) (lf 8855446056262632734764) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 66528037642281) (lf 15570821224) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522857) (lf 115461069619256) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13624369291) (lf 3375457) (lf 8560172059089269456956) (lf 13624369291)) (node (lf 1499191) (lf 819749693805658140) (lf 1499191) (lf 1499191)) (node (lf 64327403610181) (lf 1117010363385823284) (lf 64327403610181) (lf 64327403610181)) (node (lf 1657395039200723048) (lf 11945787400) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 14295408787) (lf 107214061027356) (lf 1062977062656868440) (lf 14295408787)) (node (lf 4362575931) (lf 1080987063388209180) (lf 4362575931) (lf 4362575931)) (node (lf 121510733439179) (lf 8043708267617806041160) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905775554793) (lf 7453331359479384997900) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1564823) (lf 954873085252239432) (lf 1564823) (lf 1564823)) (node (lf 43435608825863) (lf 8855446054063609479208) (lf 43435608825863) (lf 43435608825863)) (node (lf 942115) (lf 1004410478438940684) (lf 942115) (lf 942115)) (node (lf 8658034753) (lf 9002956945263654748180) (lf 8658034753) (lf 8658034753))) (node (node (lf 129204361732267) (lf 7822203192758487072784) (lf 129204361732267) (lf 129204361732267)) (node (lf 1695823) (lf 7084387489496965791790) (lf 1695823) (lf 1695823)) (node (lf 132506789388457) (lf 891820484734795844) (lf 132506789388457) (lf 132506789388457)) (node (lf 3424567) (lf 111063828348996) (lf 3424567) (lf 3424567)))))))
set_option maxRecDepth 524288 in
private def p35318 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x752939c5b106f149c60cc8126a4df01441e5423b8ede08ec0c3526d80a217541d2526b817202d4010436d86b20db285ec58f003207527d7c3390db6043414d4f798aa21e142b54f6f9eb63fd40a48ee89e8f3d1c234848308fe3db27a3cf4708ee11cc7b74f479ef2122c85e445d86ce11727a2cf451f5e122c7a34f45890611fc7a25269867602c48b05267821e4912932c18b05fa498e0988154a4c311dc85f525f831a222c0aa87c9903e1f2291ec193247949760ca811ea4b706540698049016207422b7c5510add49662e58612a4af198432f8596a4ab0ce40868296a4a7220c45bc8b9116d49462a8818d0a6215aa927c5cb0c1d47ae2dc91eaa49b3dd4865846b2185492e7c290d108ea43da924c359005e03e48f6836c88bb1aac22e524786ce0d8425752458aba1b841c984cea487402c7b08475205949060cc812288bb03b422e4d4f8a4a14c46a7523f8796102c1d2523d8aa21e142b59193068948ee019822b035d0bc619b82f0912705ac0ba811e8fcb06642bb41f78c3201ac2c081f7112620443f2523980760de291bc0e308bd48d62e985cf0edd48ce0fd82ee849f0694127523186ce038c22e522f86ce1172916c5bd008a48ae2f4922980c6489e44c87a990fa1ea2912c10d0539488e2e581d2908340648938fa08fd721043f55221814e08da179c33705e5487e3168081041948763b986b30e79090e19d82429daf16dc0d942159dae3b7410a8eeca43708fc90bc66d0cd2165a275c4b709d5476e0d1806b03f1431e1e58411074942b68ed90c7076642b28edc3b9075a435a794c79106a93c5e64591db19093c4e7948f171e260f9479e4f179e52485c1f18f16a4330ee42cf836ca42f0fa4794cf291e4e0fbc78652158ebe1d5438a5213a416483c0f0921187e640f2907c3f31f3d48363ba873ca4173e440f09006a413043c2665207866e1a7435082f4a40b0fac1f390cea40705ac0ba8120a4030cdc34e86a105dd47fe0d1806f03f147f611391f0a3f747d4361869f0955209e43e8826a3f305ac0ba8126a3ef16e401d81b0a3eb16dc36051f3806606aa8f8c033036547be2d786c0a3db20a43dfc8110f7d47ae01d81aea3d30fbc1f88e70a3cf162c2c6872ea24f175489351e581e605528f1c4e10ad5478619a8791033e0d428efc791033e0d4a8eec6570666029c11a51db8eea1c7c31c85270e7e476633e91d7918e232444f51d58ef20d0a8e9c5510f0215b28e8c19b06a5473e76f82271fd547363f987b6a3970d8c2af855d07494726381870b0edd471e24180f88fe723043f94129806e06c2092c12502da04a28e2c0ed08c10a161988284a3871c5c411518f865a463a8e0c363009602f41d242578042044412b829aa37f00cc0d751bd80ee0f728ddc32d0f0246448ce91b9902646de46a87eaa36b15442b68153236722048d8c8c90f8546be0cb91ad821e049a8d5c8411099028e3128670813f027c00780a2a35301dc1ef51a78c520f6c3928596a34b0cd41aa51a382ca03228d0c13309f9467e32b867ea33b195c0db8236a33701dc1f051998e4a114428a51978b4e188432451958aa2064c8c7856d2327206c443c889110d464619882a9231f064c1a3518d866206dc32b823702ce0a1a8c5c031229600828c4c10d032e0aec09351878e4604dc16b5185866e1cac32f876ea307156c19b872d0edd460601c8374a2ff06c401d8037096545f60cf8354a2f71aac076825ea2f302c48bbc19b01a545d6136848b01ae03ea8b9c5c3008e0e223d3c195024d1c5e46187a68e271c5c3ab87128f771e5c410479d904a1e743dd80f4a2e31b9408c829aa2df1aa43968260a2db11dc06c80faa2d71b9408c84cca2d3226c3dd47cd82d221d446487cca2cf1bfc382876ea2cb00d41ba516382de05b41218765053945863328242a2bf1bec3fe88d5116545762d681aca2b701d404d514f86ca453a8acc5cb03de455e1479155809a075a8a9c11d22a3046c0c3514f8c5a02041ef514d8e560bba8a5c0df01ba061a8a4c5b3036545063f988c111551f562f491410fa9451e19d8240a28b157c3378418906740141f48ffe8faf1f5c43e88329083235444e482b918221023cbc7971055450e415914191822252424c8a5109144de1b091368fc323043f0513f87d24012402c10f030d1e8e3d1880490bb1e7442e48978bd21e663cc8896905b1e64416513586c216e489a513d8b7206ca89cc5ab227144ee76e82291dd944e61b083c906e944de2da84a706f108f619d823ca26b0f141ba513391821f52898c5bf0bd13c562d685b91e2944be44287b1914a1ec2327c113022e0082325c64f0b0a192a088c11502220082896c10b021200821a9c33506a544ae05380caa25318fc04983faa24f01440eb4345865a0d12892c0e104bd1b263ae875903fa0902361c6c90b0e1b0a5a1d12505620a8c1578b42a24b449464c82a516b5449615382b316710c061808cb8a2470384890c6a104bd447e0868126a23b447483483f320b544761f683e720c5446e1f990769e0b3c1478383f121493c161f983ef1e093ade1d583b9076a3ada88cc58d04aa076288bc0e1004216541305115809201340c35113857e04340925111806a0de2887c0310205443623384791ef5086610c82151dad442e8858f3907e243ea885c3f307de3cd2884c1930685) (ReplayFast.packedGroup 6 0x16648fb81ad036204a4114831f001a2adc627872102620cd415091c71436062415d87ff1f3e168c7c847dd910e1f728f1c00d002e040a8e3c429238e063464451c78e4210a464487770a6e469c46791b5910e0e228d3c73d0b421cfa8d0c33b24e908ee19d823aa32b00c404d519186ca48fa0fbc1a303ed095e19c8256a2fb16bc3225175867248928b1c33b243544261d9922c91bb06348da48db9e8e493246cc027238d235e3be91e291ab0cb48ca48c987da4812463c0292431230e199922091830cec91948b98aa64682458c17122c522963c6917c91131e148c8487d86ca469a43cc02f22e90d1e1968346846b0ccc11a41f9834607e21e8c35d07a115b60c7912a871315442b6438386b60e0a143c35b07110a0e1988286837b06840de4237866608da119c333046509461988282834b0694128481f865a44221a1c32d06850d061968340867f0cb419f444586be11121c2c35b07090e1e1ad838687170d6c1c5444186be1102224c35f0891110e1af844289fb154c27e44078aae101a27cc55309f11f2e40f87ca903b207c40e480f903e203a401c81f10051fc640f87f08fbf207c3ef47b5903e1ed20b4c88902d11f1e44487c690972224425485591122152408c88910f11ece44487b28017204400547ab90221eaa3cfc87d0f3d21be43e886e914722944514853914a214a41ec8a510791fb645287ec90c722e443147f991721fe2432c8b910c920ee45c883a913723244634875919221d2430c8c910c1211e46488469013232440447e791921f9a446c8d511191e8646a87a090e72354439484d91aa2132403c8d5100d1ff646a87fc90db226c43648439162210a435c8c310d51f4e46087d28f2b23043ca4859918221623a9c8d90ea5234e46e87529123235c3a9488f91b61d4a446c8d30ea5160644785808fa722342c047d1912216020b4c7d102d11f3e3e781688f971f4c0b447a18f9605a2005c7a100151e7e3cf800a8f371e6c00547958f2a002a3e1c18d0aa215b444088c90f8604c40aa88c70e421cf443f88d5100e09b416b52378072128c1bc42d7865e0b5a16cc32f05b113ee2a984fa897f155425f44c18aaa1302202c557080910262ab8408888f0d7c223456b8aa215aa2b3c5510acd15a62a88568a21b1204886521386c249ca7bcc1931ef13ca60cf8f288fcb15643f2511186c24442904c361247147fe2ae9208a3f70d9c91b51d58322474a8c7c785231d471630d91fea37b0d948de51a98d5647128cdc3652335461e1979186a3330d948d4517386b645ca8c0c361230145961b09164a2e3156c8cc5161867645828a6c337229908fe19d823e848b0cec12244198abe10621bbc36106ed0dd61b083748a23156c288437386c20dca1bcc36106f10dc61b0837087bb0d941ee43db86ca0f6a14cc33905310a7619c829c853f0ce414f42f5866e0bd2177c33705dd0bb619b82ec88c30d9c230445b86ce116a1d1c363074513462ae84d0899f157426744cd8aba133214bc339052d0a6e19c829a8d9302d436443a586c60e921d0c36307410e761b1839c873f0d8c1cf43df86ca0f7a1f0c36507c1117e1b3845e8993157426444cb8aba132a1a7c335069d0d4619a8350869b0cd41a645778ab215da28cc55b0a3114562ad85148a27156c28945178ab6145a8b5c36324d93ebe1618faea27316cc91d51378b6e04a27dcc55d22d53ec619c91709e9300d489c4f45807244da420c5a90d810d56082810d021e0d5461f47ff987e0cc49448c7f0aaa1b4c083828710021ffc44488b90fa2202c0b482d9014a07d4120c1d103ae173c12047dba24e075c2e583ca8fb314ac29b8c851912156c3f2435598fe1b4c143424b81c6040a0f2c5830b5a49bc0ea40c3a3ee4754635824b0d8647d42db84630d4206b409491fb2502146c09280c303c9092e8ea87db25020cd40cb835518d647dc94082bb1e8a31e425784b322f6146c06181e522ba0f2c1bd884083cb0aec61f831f189e3d0c7c88f8b04964922061c2bb187e0cc40cb928903ca31fc2aa86d3020e2adc14387fd1002235444487c10fb21f440614f45a3ee484c7a28f491f7212047d85213a5020aec61f8331032e4a2463f85550da6041c14387fd1002235444487c10fb21f440f28ab70a7a030a0f2d12723ee45741e540c3857630fc19882f7166a089c18f925b189e286c098818902ae05a406181e48fb747dc8ea8c6b006e06c40d585b30b5a089c3ed8335032e0d5415d83cb06f6449c420ce77252a21023edc58305ee2cd462f832d0ef20d0440b88b90fb607949098fe91fb249f47f0521398d62cd44a582cd07960ce490992931f424a567c8927d1f314a4e19c811d24de0a440ea91cb020649d6071914b24124702909c3cb023a03fc192927524263b4293ad27524de00848e5813d22a14a46017836ca51f47b41b647bd90fa1ef407c528d8b52183c941c58d0d8147568ea85b702524a0a945c8b90fb54a26087812090cf2224433528791721ffa8a0d141049d475659a927718be47dc55b832d062a062c8ea881711721f6c0f28ff31fd63fec93ec47f24f94a163328690a50749dc940cc5f250204341668124a5032adc1968779024206646448537232949fe0e881d3001a160c0d8527d805222b635c836d104e22b293dc0d7249149e61669277832e0d4a93ac04924d6)) (q (ReplayFast.packedGroup 6 0x3222969c19501a54b46086829aa57714dc3bb818d05ee18e49698388914b195495d423b80ae4b4411d88a50655252e008825e84774b443c68ab70ab2015c17b894b25d2317c1928779031610b450d809104764bd605392f084772fdc33292eb02de1994975817d02ee07ec11f81c325ea190432185970e4e08ec35282f4a5eb199411f81ed25094bce018809ca5e30d1496580c8a5df1c9c09c825905e94ba602b88a5866a0b1445252d1956e0bdc64587750c724b443ac879118be0cac19292ed17ee07ec8a380bd25d14bb632b92e6a5d707ec8a352d1a5a2322a972d17b05e94b4631c8775156e14fc17b92e525a2317a974cc710caa4b9e96b87d90cf94b6631c87750a7e04cc38f83cf0e7e4b6427e52e580ae067c951c2c523492cd639f88ab8f92234238ec1570e374aa40644057966a322402b8c5f03260bdc299929a870305bc097c17d024104b63bb818d0a6e0e24440889b108e46c443f884d012a18fc95183fd02ae056c1fd87430e961c7438f871b02ca04b4097848b0d7222ac41587d30f2a0f441c08408a5471ddc299863f23474a8c1c44f17a346055a02bcf170f1e015a63cc5cb03a92cd659a8f17085a286c2138c6b084231c40548ab700ba0bdc29f8189012203143d787b12362211c40c8157025604cc0988c85189e1cb463c8ba1063e317c894c779068931e631f912907fa0f341b585170a8231e2971c5b303594b8632a8406a5bf17541d152dd826614ac96dc71f09f94b6640888cea5a34b5c40a92d110314b160c692c4a4b7050439685168d030b640fa91468cf71a043a3867a9e2f2cd4645925b18d617843ba86390d02229c44f88a9110e212c44d881d156e322c31c877505ee14fc39f87190e961c8478b8c4f02824b5c62f831f174202541fe83fb06d60f3463c85170a8232240c68388a5af062c967525b9916496c644878105ee18e429992d307124b560c68ab6a5a7220444292d19136228c96652cf8f060d1292dd25b156d4b3639f874b0cf94b2e3d9881aa59302c48a352c78f0a0d12962d1d52366055a961c8870fdd4b0605886d0a5371e1494d52bf821a0b3295ec10d02454aee0548406a573228c33f52b780ee028295ac15723660e223ecc81d115106760ce857686ab30fc2b740c38162034a02bcab70fb22adc061805718be0cac192877903160d5294ac1330e3e10f427d435585ee0d1440d8887071232240cc82f7068a2064451881b0f660d5494a8a1b0ada032c5fb80a5015207ec8a3866f18e14a5659a842d0846322c63885e124e7195433f4355966a089c1aa405780ae49ca8cec389187f221c45347df909a1eb23eec0b103f61b46332914684a319bc8a34057956e015c62f832b0fb20bdc0c582a10ef20d0c40d888704a20e24644425183320bdc0c582a10ef20d0c40c88a310361ecc40b928b01862cd4956822904a20d5602e8a1b01a610b40588c8b17ee17848cf425183d21f7c2ec85e11436322c2b6928517ed015e55b834900ae146c29b85771911015e55b80c3233a015c644405b8cba08da02bd2ad23ee06343bb82bb187e0d241508b3505ee015c7428e8d076a0e243ee81e880af063402e805700b6286c8bc8bf7036e0e241988949128e220c440928723620d5409080f102aa058c098812d025e0944141879f0da21fd40d2519d81862adc95691f7057630fc1a48b3505ee15dc8ce92950d864ad463c52439e8e490a95ace8d1d0a11fc74a47df885a108c6458c710eea178431c865503d219e43ef88a8a33b0cc402e8a1b085a45e40698c8b17ee02943ba85e1233e1fac8ce52ad844e47ca94ac541190a04cc38f92951436062495652b38b560dc2958c0cb255f471c33f52ad81224aae0ab80cd25531ec43e252a790ba2092952c71f09f54a562168423191631c43ba85e10c72195433b91d70e7d030e63580c3252a317a061c0c324e54a8e39f92a19136220294fd1d5243744bc06540c3956e4a7c64485370eee0a8406188d518bd030e94f80c30d2631ac15d91f7254206ac008825f057606ac00681ad0b06075c01b800f0b0a0ca461f8ab7191214dc59a921b24062fdc10582f5036e1cb42a48f9aa54330fc349831f044e08a4627825d049a3b647e683f31fa54a7e55b925b18d53ca619a8f28a53b146c2bb40c38186317c94a8c6aa5370d1494cd1b510354a5e41387d0a52b2adc0c5877905ee1f641a2925b103646d46445293806e4a062d681b0a4fb3f9c7ec83f31db549d63cf87d08187030c939c197234949b60b4888ea4b7106c213842918e2322c50d924d81521954048923f8c721dd40c4922d819219f48e3c7b5115122b62d288ac818731ac0618c5f05ee0a843bc834110361f1c44382cd021a0cac55b8325043a062c3ec922d156e1f6409080f1006e05540958133190a1cb41c482f5191203848e38102a4770e3426747d98a361f6291cc71f117148ce05480caa45b066446a8c88a44b1ddc29b856aa443397c74982171cf93f0e775903d042e3f0a061cab7018606d46358b35057630fc0db8bf724370d248fb894b243608740d6915d174247cc2d9928522f2322c50d863b011e3bb290dc23d047e06140be87650cda048401b812924d616b48d083caa433228c33e52058cca08fa8e3c5770a82106c2138c711916195478b47ff81da1aac13040c386920a8463582f70186) (q (ReplayFast.packedGroup 6 0x4f9e22b84d0a7cb1e1c30386908d4b1aa435253e38e421cfa9afc02124d64d7a9f0c0910312055a0e1d147048607fc0e18596a7bf066408785770eae133a9eec6cd09ba1bd29edd3db18814cc60559330a7b70c6c56153738eae1d94348531d8a3e1c7c3bb818d263a0c6c9b953d9832e0d329ebc1410e5a14529bac77726e94f563c48710a7a702b40578020a5974b2c1a353d182621c8416b53cf8dc60a7a9e6c7770a3e0e229e5c19117414f260c8856ea78f1b4c0838282a77b0b1c9de53c58a6e055a9e1d28710154f0629f8b34a77f4a843a153bd8f16469259ac30916694e161849384a31701d48c553bb80ea02829dcc4970a314ede28f8537151949ce2ef9272a76b046426853b38e3e468a876c6cd0df142e678988c921720fcc87640e781d6039c0c353b188a615229d7d0eb1e720f9c86453ad889613229d5c63921fd442e88590c4a753003400a80a0a74f1de438f8527261d0a4e88c8292a74b06fc122536b820e4daa963c193258d289e1518a26a747063c8ee8783236e204c1a352198a7e18e43ba818d263a48648d1461783121dd40488c4e8c2b18542c186169e2f06243d987c71e2d4e7e048939ea74302a49cfc189273b4c749cdd12f01914e6605c81cb04854e5e07f810100411f3e3e780c8a72b112c2665381a70204ec12d5393808606f29b6c66f26d94e068bd938104b94e463c88576a71f18ac106538d8b7248da9c5c18d26394e2638f873ea70f4d840aa53858c722cd29c1c5330a7e2c029c0c6a90a294dfe3af916f0535214e4298884852f0a5c36f8260a30f09248c3537d849233129bdc8a70cf94de6070825aa6ef046426753758ad64dce950873ca3471ddc8d15371a4d6090a9b7c36706ca144a9b6c0bd04854dae3698284a6d3049c092810122594d9e3ba81890c76023c9165305a60a21429b2c2b9234a4d6e3ab875926b54d8e4558156a6c31f1c4064b3582621c8459a8156a43322143a592188f8714dc3e1535f83fa451a9aec10f24754d660df823f047a1d949ac535b837e090c9acc17d05394d5e2258fb8956f0c7c55b535583f6094605e8250a6a706d42ec81f2a6a31cac10182f2a65f0cdc9974f67a1423d9c245907aa69f4a842b5534d8ba20e8a9a5d12d024d4d262c285910d894d1e24f8514a68b16dc0d65343835606b400793418b0a082a98ac86511054b9e43a8880a5ab0aec8f04c89868a317e0ab8bf78f8e206a5d0c0a901912ade98c81fb06a605ac0b7931484771d84975405784762e842168c8900ae31c462f819317ee2ada645c5ad0c252fde11d8ba1085a322402b8bf718e31e3c8e84ba1956e322c96a8c5f0f0608ec5d0842318e2195431c831525cd4b565d0805723bd0b6609882d89743322496a8c8b19122adc5d08bf798be14d418a929a974308ec55b87810a6a0e2444088851136228c0cd805706a61d6431c867d0e96195432b873f18e22fdc184831d01662e8299fc10f099d0b6618482d885270a4c12f47cf8f621f3a427c875109d4cf62f0805d25614c263bc831326114cee7748edf07c63b8a99cc1ed226d4cde1f39008a66b1b743b75333879e4cc632e8406a65f1c9c17886a58d4a1dba996c78f06a54cae32e8234a65300dc0d953279036221c2b75325a64a0fc41f58ffea64b40141f3901ca63f1cac1794c4f8c72286e0538657245908ee6278ab7143608ec645842118e2286c054805723be317c55b8091031203243d8881922530c54894423b81224c7c29f823aa63f015c8ef831518bd08ee02b91df18be1e0c0c492f11fea05942b8823a989f2adc6448535143602440c4931f189e4c7c02b93238f1e49da1e0c83b07814ba60c4931d06124ba2627cc5f0f0a0e2444287b126422fdc33281890f0a0e2444287b126422fdc94d80c906220bf40528ba197424bac6275321814e032298fcab71912286c645853523aa221445187b1110246c43c080910c72062478b80c90cfa0c7418480a5014e19445d08c4f25d62fda98ec53726371ddc1c4531983f61d543ac82f302ee4baa98bc88511461ec443f91b7014e195c8cf88c303c2032a98ad2eb26271d8417942d98e420b62402c55d10094c463bc930f868a4c3639f930b91362052984c18f01264bc2983c855111d4c1643284c0a6071e441fe52ff83264a6a1aac3550cf94bde22591fea58b00d41b952bb85420492951c16525e131ae897856e8e471c8c1e784fc8fbb02ac204423ba5ae206c3e3818b0122055c28d87e4825b14dc6354057956e015c11d8c890fba2e84195812d191625263c783fc928f1cb428c43fd832e4a8a096c2f70a6e18ec3bb818d1292251c1c48881110a46c4423889b11461cfc3a1874b0cee167404a83fd025a00bc0ad4c6b831a023c8ea92c5110a05943d880c88fbb08ec95d8c8b25ee4bfc19287dd18d62fda642c6430b2d31fe04c8097004131ae215842518d631c455b8c890a6e06343bb838910fe213432e80ab080e10241e683cf06fa321463f872d02824c0628c85170896153297fc0570f1e066c95152f7a576322c55b823b191214dc3bb818d05ee286c97b8c5f064a02441c492f51102222c5fb91b1103a19940ad833f25d603c415092fd82de05f408f52fb86fa4be6369810709814bde29b8777031a0bdc18f8c4f07124ba60988537031a22048d8809102ad4aee55b823b2576) (ReplayFast.packedGroup 6 0xbe417e8ab2a883092413d541d8cce165a9c8c0a72736475246ac78511a949b60548655081148ae0cf9390a41301fc28383e0a2831e2ca594e578a3a4752340c12b02ee1a02726c1331c6539160c681549c7b06449e64e33831a055a717c77d21d938ae0f594be9c470eac9484181894e060270dc6a10d81385e2db81eb0361383e000836c9c17035c34b91412839380607081029bd716d48884db984e6513a3dcc1eb23ed1c5e38b87b89b67534c04f4dab8b22161c3264da380ea082a6b8c3e31b9535a63d588349ac716c48b24d2ba9be34aa6aac79722e5352e0d1859b2881352612f82f49a5734ac0c2855b0abe35ec6f58ddd07d246f46e84d2b830a1006a098d7a830b1004a5c81849a33076c8fb4c6b8c6617922b2c7c911a50616042875b0ed61a440c2855902e6157c2b247678036040a2b2c0d30869153e2dc92088803153c6f584010302539c6e583e71ba1158ea7c88228a9f0fb46e844f78c46083227ac6a1097b1294a3f44bb87560db2200cda31a5636ac20083eb1bc638f425e84bb0dd638ba25ec75b0ece1c3225dcde31c5e530471584bb097a0eec6b444bd8ab2156c68c851f1a3912ee2ac855d0ab60f1470d84b71a92147c6a544038152064463580ca880334ac6d58d711c0a378c70b8e0b0dd635543b3875b0e1a15642ae854f0ab6157c6b18025077636e46d9916b1c020f2c6818d1d1a32344c20184010aca158c27b84f5097a12ec9364db99c160eec70b86eb0b3a16fc9154d7187e234ae6d58e3329f6383c6f18e570b3a1d6c3b394c11c8a1c3472686eb1a560eec6b84d2ba9ee15742af8d2b096e388c8b58db91ae248ae02181e1245534ae2ae855b0abe35241e78d2aa9f700946b852138072484aa7bc55d0abe16fc2de8db922d6388a6d5cda31e8a36ac70783eb1b5753dc7194da39b460fac6d554f98f321792707c3e71c1d53de1f88e04a9eb0b448e254f38d4253c60708260a9df1e5c42c8445088615f41e78382a9db011c2e183868f3721743cd54eba4a61beaa74c2270641516e2c1945aa9cf16c491b54c1893a5302a72c55d0ab6157c1ee83db0036164423054e38d420982a70c0f10301537e2ac855b0a9144d601d9134a9bb156c2af83dd07b6003c2c28378a9b71d1c1c443218b6e47c216dc2db06414cae055932a9daf00dc76b54d9a99a0e22a6bc4e929ab21ac41154d38856534a93ac0d90d2a49d2a69c18502e616c48b280d2830306040b98120a9a31e0c32a818f25734ae41a354cf8f024754a66cc3f0cfd532e3c18340a5734ae440c54c983261e1438f851f061e4fd4a63d30b0e795316006858306e9530e2d98128a98315742ad80e308b546a61b391a8a97f08a497154bd845252ee2d99328a973156c2af92a38c420f6a644c53f012206243ba831525463222a5bc72d02820bca99dc57906d94c3e3bc871f261d4c96992933aa96b3b347aa83e71ea152ce0cb82c923494b7e02892dea963154429786b111ae52be92986f8a95b1e1c38a51cd857e0a720d2d1cd034952ae2e483a0a95350dc220516d84ea05248b654a78c46089432654a58c461922a51c62107bd528631c85e4a93f18b41f0549d87da43a2a4dc5bd076601141c354998c32085c8ed54978512075a9c9c5bf27255256144825ea927043c265549180fe020417953b58dca4ed2a47c5850b06102c1d0948d802a0f7aa45c201027a0bb2a44c0310206521e00d80a0a90b13fc8fd54838efe0d0ca3d86f8864f08b419b8335064d52060c58c88888f036c34c8446a8ff16bc36342b785020adaa3ec5af281951ee40e88bea8f31dfc1a347bd81ae00bc3de5477a82a37b419b833904ba161ca3b91fd1aed51dea3b87331b8951de6f394131aed51d6008801b013938fe24084751c7d51862d39460a8e70cdc19c9378a45b18e491654718086018aa37c06128db489c2f3546b8b7a179aa34c69f245d519ea2391c3a3860db2a32c02906da470c03054618d1618326d8cdb128c207aca00546382520482a30c339067649faa2fc1d928bb00340d9545b8b161932a2cc00d035d515e2c58644a8ab16bc35f94538b221912a28c5af0d7d49ee245927aa89f1bb402b544d8b221b02a25c69f01c6127c9175449866e0cd419253fb86720cd49fd5447808a018aa17c045285d511641494438f56018aa20c6190fa550fe0f58128a87b162c1ef5415866e0ce4a0a541d8b3a09b4a0e543b850e15f42225439888a50de42e8830a86b16743759108a83b1a5ca0e54338346035ca18c795285f1e94031542d8baa01440ec542b8c0a1c32a14c3db07ba162c00a81d8a84f005404e54258b5648daa11c40b229d50862de8382a83f13fc8cd541d8dd6120c35c541b8b6a12848884263866e0ce407686ab04c550663108644a82f1fc446954158d420972a09c5b3045647c2a08c2cb0e29503e34f85a90d89503634f86c6a8172aa417f8aa6a8130ecc2de9407808a0a1aa02c5c907451fd634c80db08891ef612787bd0fe9500e19b833904ba096c2c3801103614fee9fd82cca80305fc0b88126a7ff1a7c8fd53fd82fe05c409053fb8eba1da438653f98b6e06c29fbc6570cf94fd6187833ea7e70cbc390888ca7df4fbc9f8cc5105fe310a9f7c305061e32d29f6c2ff020e1b4c12482a3050a0cfc3fe8812a7d71e0c978c18f25e14fa655583091885)))) (q (q (ReplayFast.packedGroup 6 0x58462ca825eabfb1db43b0876b0eb257f2b07c2f50649437e31283dea1a3434488283ab21bd5836059842eac1725b4484830d1271582635091f4ac0f01cc0388186ac0b003400780beac07012c1d0555f8d9a0df4aaf84c0ac03038c88755ff84924daa5bccb8109b22de2afed23503b1567e0c6959eab331394acc55fb8c4a4662afcc4ab09661a7c36055f7916212baafac00f0415481e90386c0abcb1c7c29581332bc956a604a95a8abe714d446e55f1885a2c4aaf7c1b7278d57b63ac8765285557ae42a881aabd30df42b788530fb904be09792d2ab97043415f87a6ab27066421386610cc61d643b2933f0aee564cae555e783160c341a14f7d83160c5419f947b1ef919c62c685910ce157960aa88ab915648725c8ca7d05fa2e42af1d59714fd113622684ccab6714f4ad955998ee65662af0c10b0f4d54963bd86b30c72549437b5599831a5662abdc6392af5577e098830323c9368e3138da2ab330c6cacc55dd8ffe3ee2accc5370d6656642b55387a7a20c240989386a83b19aca0e4f7d8ee61ac437c4f07a12a3c1c8404f739efa119c7b955db8026007405055d986362a0aaebc2cb2bad4d961b38363099122c61b386ab0b2d0ae615c9365037e22c2aebc7590eca57563058714924b24942cb55d3855654c2ae8c10d05861e9aae7c2b1160d2f6eae78be109b22f6aae7c4e509ba2f5a5e7cbcf09ba13545ea4bcf979e138c5ed440981521022ae6c44d23fd572e3b2839d074247fc94480170932040aae4c2cb2959571e0488f10a533064c3c285332532571615793f4ab7f1ddcadf54118eb21d94a0855c385fe1c84358873caae7043cab955bd8d661df4ade558d8a660c3cac655c18d6e03cc24755bf8a66159aaa5c6cf0efa552aadec5672b33220c44088b711361be43a4921c8ad356642b455bb87ea3c42adcc0790415213e427872297371c8c5cd55b7815610260838408ab6b1c7c09995b38e7a22ac0aa55afab5e3094ad8c6b700ad3e1e35b8f86ab5f1acc3588beea69f4d3c9f155ad8a721adc3a1440986fa1b4c20455ab9b46082c03c80d2ab13226c3b986b12b1122d645a86f8ab530c5c3b986b30c7e14fc0ac88ab0e85569e3be856eab4b024454255a38036005c05f55a182320a7aacfc31b2ae156763be86b3277d566e08384bea77f14dc9c5831b277d497e92f8388ab3346cc719530582d61452204d3050811565e29b83152a8956568d88158ab2700341d055918a2e144409d922eab1f1e14ac6d299103d22d644d88b4ab171e042b7555f82ce1022856d0ad2abd5506022954128d5562629c8742a23b0ebc8584ef3a23a3be477883e51de5561e548830d173d3af67648ebd07da39baac2c1410272117aac1c11905391bf627186b10df9457e8af93c6ab030b24a9f557fa1de3d041f390d2aafb062c18a833eaaf70dac864487590ea2052abcc0e708bd55de1d48eb8a1b304cc9b193889d8705747618eb907523aca0aec15d21620ec4864415d875a0edc86c415ba2822a4a0acc15902ba056a9e2c5510aca4f12abac44b27ad55ce1bd84ceaae314dc9c591b302b51f0e3bb87c2aadf126488751c1a2d6470411e556d874202e411e556b943e0a9c50547bd8d2e1ef2ab4cb4105462ccaab3c541245554de3be9536aacb050417a556380a20752a57c6b3295e15baab0c6cf2961557e7608eb71d5d55763ac87650e29556e3b986b30df155668ac8186aaaf49bc0eb554daa9a2eac1518bbeaaab1ea43f15553858a0b2430a55438326550aaa8c07301410f061e08850aa9f22cc45f87fd103a0a0c0af8342aa9b0a9c1588ba2a88b010ca22554b831a54daaa4c19309ca550aa92d5251175551e0be80d2aa8b3de48c9881eaa871e14993881eaa83489c030553f83364692a9ec66f086954ee0738460aa731d643b2870caa6f1394a9ad4eb0add54ce0df91ccaa631b3c37d552fa4a615baa96c639177954ae058823caa530c6c5cf5527910a54964518676aa471acc1589056975b0c3c1828bac9dff3bfc1f28efa9e0f0f9c783552182d605dc069551f81ca097aa8ac63f162949ee136927aa9fb00dc0d541c3a42e070a0fbc21703ed095e2ca82568c9f1b7432754b3831e52caa58c77329614ece28f93b28527013414953c5831a4f12976c78325d94bd60c792f483cb16e40f247c3860a1f0aa3fc47f2a294e462e294fca66703a4a3f529b83224e42726c5211c99388e2cf8e229c1709b4705516d805645b2391c0ab266504de09b8722825b0c74096529583224a6a292c5252529235e2a888d6a8fb125ca3e551d8f1e4692a7bc11529ed4e4e0f09392a39b04348e653e78dba4f9a9e8c30927a144a60c59128aa3706648d648c786b2231a8c6c2ad0d9e463240fc785103d4ffe24f93feaa3316e48fe5517876e12041b655158b4a0edc1b6551389fe0f82a88c0370205193e2ca864f00420e54267550fa296040a9bbc6e526ed54362e285c70edd542e2d59164a9631384a5842858d9e0a12a84c5ad03e5541e03a8071228d54161c488530811540e00d801101a20272a80c58f0b121832a7fc04f073d53f630e85a70b2d53ee2e683a0a9f3012c0c354f7838a0a72a60c0a9080952ce19f91b911854fee89b81290b5a4feaa3fc17b02f2424635282609c5f136c7175077a0ee0fbc1f29090a0ef41f41f49076a89f) (ReplayFast.packedGroup 6 0x4b2ab7cc2f723bd5bde1619174adeb1b6438656f38c0a52b2965d2cb01955bc636d9532addf1e049e443d587aa1062b76c2c92a355bae3a6867e88b31b642674067862a5202032c4590a310006033800100c95ba632b80a726793ade75b8e8d20620ee48014eb79d6e0eec1da8e84adcf0e74b1896e58ba21dbab5ac6b32d695b8e81a826b1f9d0c0626e8300adc34b7c121866f2c615b7e3c48576ad6b015c35b8b72ad0f1774599555f831e0d12a0bc721260e1f723f5c657046e1fac5dcc77b2d0d03f632e933101fa08da5d8c55706661974a0b8236860319543bd85dd0cfe2284453886506012e6696580c886032154aaf42fb86020bec5cc82f917610bee18582fb188d0c065dc830118a95a562ee86faad275ad4b4a9692adbb5b64b6dcb95061e2edab6cc31906263142b6bc4d513395b5626e9662ada71634b0156adad5a401481d848b1eb55b462c1858b0c8d5b3e0c4831d011e4362b66c03906e55b2e31483daad931d843aa8690abbb57747d856898ef65a22b63c7550ebe1c32b62c10d053d03f642a87ee81ef03f400280f6ad87169c2c5861f2392183aa6cc781031a5362b60c3cf0caa1dd431c85270e3e19dc453881110aa13f4b5fc165080d053e0a5814f1e9d590653583091689513ea279640ad7b336c18a8ae2ad6f178433d56a3a00e3bac1f3901eaa2f009ca8b429381ca0a4a226c6dd08991f7632e87dca8ff00a4a3f55cd8dba5732ac1c6e52b05558e2ea9562a7cf044c9f350c7acf6431a689cfe51fb20eac7ed4b79ad6e2de468e84d31a252d7eb5196bd055a0ad46474417882e2d7ab5ecc9f0552337aa7dc41129f55aee3be856aa18b431479a83e721d15ae6b3f86ef0de640fa5bcd6b709c22de2b5bcd091a1a136c68256b5ad2611fc2408f60ad6740cc7af903d1fa6382c82041e783ce4a2c40b4f478c4a0f6a46dc8db1e8e12042338f7ead63169c3244d3d82ea1452294c5290a6a34f2b57c07f0a1a050a0d7c5b3035d5ab6b568f61090a3d42b56c489090e402ab55c2a9056a32c2b54cced09ba33dab53caf515c6138c58045cf8b9e074a33cc6792d0946763c0919d0cf95a9624a854e966f2cdc17e8a66ad472d445b282ab16755a06b409684aa4f1e04a938388ab573a047f281e11f1917162e285ad0c21397673781df1cb93eee0ca80d3016256aa73ccfbb1d92077c73c4fbb83c607747dd56a1aa8e1e9a3ecc195025d19e63ec8678ad3f5a04967569d9fca3f641dc8e80ad031f64b4050f788d611f487b569b856a0ab45d15699832a0482b4bc0d908ea4922b4ad03509163d62b49d00b2006120c7a854878022521ab48d01120060eb4746568fa0223a341d99030ad173a3481881e11f3115a60c6856896f3135c6884b7585fa5a2a5afcb6516c2136c5af441796f213742728b748147105c0514fb5808a010c7da568d805e122c456556b808a010c7c94fc58d5655aa5d7d0ad175e3ade74883b7200d2ebe1dd8eb71d090c1e5d78acf176e0c1c65a42199f7a085c7fc4213842608647e2485390a64cc25d7d68d06220bf45d7568d950a0bec562568b82625202b44d58b0bba5332b43c5dd0cfd3dee7bd84731ee15a163c18346ad073b9c80183e720355a063c1867c987f30fc33d5327a64e463ab3fcfe120621bb481a43558f020d52963c1930f0a15bc8c992c68cf31e0c33c567d8fb24b3ab3dc36306c20f2ab3cc227119159de38f81330a5613eab3ac58704c159ce07186acace34e542a45637827658dab37c2ff062a2b32b25c7652c951146228854cacdb16bc70d566b8ff25102a57c77d295d4ad63598e2f8efa136ca978e2ea23f05d40be80832259203e0cc82bf223d200e19786cf054e09244698803101e0a16142816305ad42ee0788124a173064495a4f138d621384297937491933c4c85c88c907ea0fc485d5669a542487295ac0910a6a4ad2b33d47b2ab5224618d8a0a90130924448880927a1599602381bca0ab18e49f1504ba08e41541f2904aabcb0c6caf24ea79d463a9ab31c6b32cc31dcc0c782b127ea597ea3d90ecacbb1874322565b832615bab2cc89b0e7156360c987852b194aa695480c4aa6b1df436684db2a69595e1c69376acab0434938556b81da117a513ca272ad628e2513ca2705620aac5034a27944e015ab19c10d2c65594e3bb9504aca30c3c18a89b8ac9f509c1d0564d9156055ab25c411267d592607184a8ac8f0c145625427801a509a9a7c537269d59161008082ac871dfc1a1564195aa0c2465d563f85fe2b12b1ec5cd074958ee31c93b2ac6f58dc28c56398c72468ab1bc51708a61532b1ac0af00a558ce02695fca0ff1b343678ca89d4741fc1da83bb1d4541fe83f83b71d553a9e84e907b07723a9ab18c5cd0739551e0b69546822b02bc08a8052ac5f005400681c50222014a12bd4f704ad513ea278ac90636312a7d9c5bf1f6557de35095f6ac4f589cb12d6252c5e136c4c05627ac4e26bab17c4e52c4958b61588c9eac571dfc3c18d1ea18f431c2e683caac535894b1484dd09ae4e5c6845629ac4a344427193971a6d589e4d284d9131158964d084dd130958460709610ac47139426d8cd6ac4333dcb0fc4d919e158760c69570ac2358449e9561b8d9a30e2a91c30f2a4558660c5830d2bce585e5fb8150ac2b062c1868c5f2bcd584e18682f91599)) (q (ReplayFast.packedGroup 6 0xe4c08984cd08ae165abfec7890db21c521b9c03b06e55fee0c6852107115fe62e5928eafef0ab461955a78322569a947c10d22a906f634b8267037903de94780f684270bdc1098214ab431b94ad057f5a0823bbc10b8fc6a57b065c95e53c383fe458a8c3c3050492461c9e1936aab4b010cad2443f808a0d7c3cb8795087e5022a54d4a92811002e235800aab4b077403149ebab4a27aabf6c4972fd95fce20594feafdf18a428283e0ad97102cb8d54a18bf65c02a47d49f04a20f72635c07b081e0f722c0cd69288d0a1e2c685870c19021e28296ca801312dc2de835b0dd611a434a80870012001c1438797105a22546358580a87b128cb66485fa91e102c1ba800d001e50f41d040878d2a16f42d084b70dd6111442d87992941002e06c835f005601141d884b710be15fc2be8287106a1efc3d5800b01ea021c02f485f81b200ac02284b7088a5fbc42f57f188160e82bb9c045076212dcbb98442afdf1efc3d580f50122017a959c3c92565526e3cb949aafdb1a7cbf5c4ff08bd5fa6298902eafcf05f40b7810102415bde36d96f6afcb14c446a56958d9a1374b4a57e3858a4f6250dc1890122286abf0c31b0d661d0a17ec2fd25ad5e16098830902ad436629590d88f171e2cbc2579b8b0a5e6abefcea32159502e250854e9587502c187830515850c8e19b833504520c8abeec5a70d161912bedc4ff27fd5f662c685870c254cd612490428abb157499a57d78eea48b2beac5870c895f4e2d78648afa31284be7c5b506f1058626383a4819b0ca41a940c7818e058406656eb8ef6205c40c88b711465bac37d57cd90c22202be5c779026614aca4053eb81524faa27ec51d079e0e2497384fca27f0f9489f57c9863e477a1a7c78f069d41563ba9054af8f025431f821aaf8b1e3ca9f54658b3e0ee4a3257c38b0616343634c3f987e4752be0c305050946d63c091b4aaf302f43519578af7f195ca66c781299a5bba301c62107c117de2fb86030b2d5ef63af84d0a6cb4d94266818701c64f4a799c46708fe3ccabddc5a70c8a183e2c585850c1d5ee62c785890c1d5ede2c985890c895ed62ef96c0af674ddcab19582af630cec3c686650edd5ebe303878705821c52adbc6db22e943ce92b86909f0316fc2f34f739ee63e04864847521e53dce7b9848108d64302999c10d06721dbc14f82eb26651fce32e95b6849f0aa40db8f8c829f053c766814d1db906f62df828103be17a444a91330fe606f4003824eaeab00ecbaa41a3834601ac3ca57ad8d16192abd5c4b728115ea62d89418af4f10c471584328fef00d404e4285854e092439086b3050a1fdc13c57a583320482bd1c78f0d210a163fe8807050959ae12493d101e659ac40553758a6e06349ba5193adde464cb4257a1814e1f3a35ec6d909911aee35e86bb0b2d5e7e19d866d0edd5e762e4839caef302449b1413f827e5de2bcdc5910d8d5e6603d83deaf2f1e5c1c15363a6c61cf2bcac19b06995e4e37486c0af231cf49859642868b4c2c1a2578f8f121b0abc6c2ab1ef95e1e0a0894708ba5e1abc5c54d27ad5e260a097878e5a0bc2bc2c2c9069d5e0e72484751c255e0636c923aa8f751ec37b577f8b6a0dc2bbece4f090636b2bbdc03906f15de609d8020a61b57342cb4343a61a0d0abbbc0912901251e0a08946aeeb1c94394859686ef00e41bb5773a86e0e12bb1c5a52ec55dc603f83e0aedf18e4709576d8b8e1b742cb576b806a01dc04e461b806606c21e8d75b2ec101be2ab855300de186c1e856f58f0e5bd2bb4c7892de95d9e24c91faa90b1264a42576388e65d8abb2d2a706d95d8e1b692a72ec3154c2aa869508815d7e274804510d21e5c1c2575d8aaa154423584e92ea65d6e42c8868aeb350dcba944eda84213b4babc86d10615d562dc8374a843155c2aa9420aea7154c2aa80d908855d4636c91feae9f01141c2445b8a06117c22d86dd267d5d3601d913cae9745742d693292e9307c409257478dd21ac43619100a62b562c98a84c0ae8b14dc18a9294ae871e243f240fd815603f2ac7c1932b1d514e2d7945323dd5d0619c86db0edd5cfe365876505065cf60da8242990b190464256e98f065ba2a4fc081293d5cee21280b122c25c6e028971aae7317ec2f78596a22b44540ec55a581265692b8dc5d5074138ae3c7971b250a3ca471591deae6f0b24794538f8dc2133a227c367089e49aa171c2e3271d5cd62c585850c255cce352825cae630ea4743572f83ae0a443b7571b8cca477c79484272e354d8609882d926c24f82686d5b118c61acc686571bae365c7ab96d5b1133a1acc49e5559aab24582b95c015016a075c8b055b18d6256c2b94d14f294e0f7ab93d039203a0fb477446a38d4e1a8c3b757258dba1dbc35384d0ae4716c41ba54a7816a451a715c6651c5616cca53823eae3708742d6971aae4352ac2e4960300a24582b8fc1f122b95c762e581d6ae3708fc8a3804903de172cb8a82bd03ad5c6634e869b0edd5c5e1f38eeeae2b07bc92c5713844e027ab88d0412e1f0fcc805565f831e1dfcb2f8346ae1b062418e808f02ad5c2e2db86c6a337466c395862d05e55c260c7970786260d1202dc0ab00b55c1632e81b711855c0e2d3860ca64f064c99357018dae1b542cb56ff8f0615b48e3919eadfb31c411192c0adf7195433e52cb831e) (q (ReplayFast.packedGroup 6 0xd9c13f833103ee04ac099813112ca257c28c91410e321d543b0893512d60ff493b831b0ee61b3c90e82a70d66075c46588c5047e22dc44682250dee19542ec928512d109361b183670aaa155ca49898c83ef2adc0c4879f111645040fb8105020e09348a087d106120b64142938b12850b669c589ae849b0d8c1b384cb12c507de2ca85890d820cc43d081690f8220340fb8935063647940aa896101e2491a0fbc8d10662611411883570e420c24bc282d927a20924126893b00ae1dcc3679849234e234c32d81f68f3f0cc455b81890f96041408391410f3e24fc4b197c113491f468a08107020a477c17b879f127e258c14289a48f3f0d8c1b384ca8d0324fc3e189628137033404d8091308a248c05481890b2a16242c9858f2742249471589270caa5f5a04dc0cd003a004c04d808f0b12164c1b083651dc63b7c32683e51dd9191e1b2836712ba251c4c140cd819a23dc715984511de1e7c471801311ca477c17b88f90b2a007c2c485930c761a0432388f111ce040c36380f31f0d1e7e06688f723be0bdc79482a11c5623e4c2288ef156e238c47588e70d0223c435b966b057623a2340c54125b223d2066c8e3019a2adc47587c311cd03363cf88f90f1e00742c98681041a1b440b780cc8d031a04440938b11c51a0647188e50fa20d9c1b2894711ea04cc28d91b10d011e7e3cf914111f51f4618b88e68f3f1e0428d88e3031a61144778389110e19542ab836306ce1e7c475832f0e42223c36786cd11d24ed4479479f91c62adc472836706ca251c47a81330f02146c0c68389110246c4473851b062e1a0604a8e328acf53ac2b34173811a05cc34098350d021e3c93b914111f61624009879f156e06ca3cfc2f711d223ac14288e68d03611491584348cb319644d78781136119663bd877d1359170636084a889e70d841b283672d5a408c81d902d09e6265a0b9c08d003a004c04e81728a871d5428844fd8eaa0d4a0b9d83d0a8618c42c485930c9a5edc55b86651c5605cc17b82250b821b440bb936f09f905ce3c78665156e0cec2ca80190b26163c996834f02d605bc0b9936f22c21cbcb9745c1831219644b393b30b822594095936e8cb3611432c898f0e42609a32cc131012206241b285c10a7e04d43908f270f820f3c40389a70d024dba2e0c7772171150ec1e89492f6d13f648a8901120a24440c8981e89a313442958537134d134648a851f122104de09b853d0a6e266209bc90d0a5e2452046c08d0cca611a046d84512de23b41b28367308e02344bb813712b6251c4ba83cf30a661441bfc36106c60d9478d8f0d084e25b41d48f24826f04dc476984512de007400983650e42241c04e8189012214fc18481351e4e1f041e788070d024dbc4ba4137811a25dc4769847309e146c197984512de02a42ab836306ca0d9c3908907012204c41849361026a07d43e087c5100e21cc3d087b1026e041406289750d0208fc28c875f09a225cc083894f037e109c48d805d12d904d60489784811b1ddc476984d0a36064409a808d12ea0e2444091b106ce0d944a3895b0a365e144834135b0a223b2046d84d0a3623b40c88561308a25bc05488df06ae13c41e788b90c6221141fd83f7011202342a18777279a1c7c231887f110213f44268873113604d4a60840709f21ce42e086590d2a16943e888270f3e0dfc1b64845908a2124426888529b6101a45cd84512de613428d88ed03221584c2380a9086225ec1c488b910fd25ee3b8877d250a18144bd48b9b08a25bc1e7884d10e6101c3a588b9120d614e00e80130139613600e8013013a0d841b29324ab6703cc35b95b29c9b25d449b831b1c99611ec228433308e246cc22896f12f21954476984d309e614c45386390cf9614e05487b3019261460488906b09f0624483584d8ef625ecc25c60b2cf55a262729688b08f61144b788ed308e25e43ba836106ca5edc31c8eb31d7e5bec1f388a70f66031ac23c9790eea23b40ed984512de19541b0836306ca0d9c02e896d308e0f2c2ec97b90c725b0433f974312ea227c28d89471136241c4ad984986124f8ac23c435308b19bc1b18365017a1062c21c5950b121b1ac20c36306ce524ac1fc36709be138c26a89af2ea22682c1ec36106ca23228a2c0bd228960ee2c1858d0bde43cab7ac6052de960e631c919cab9f573c58b5597ab2e2a4ac1bc315158560d60cb878f05764692c19c4e509be33aac18c76f0a1660a2b38d6710a9960be112832ab03716bcc0d582d89ca31d2c15c40b294560a6351845eac8b1394158954287830f043ee4bb3827a5912533ca692f82299a5a3d7c1168d2bce5d997c1174d14b628e85350a5a2bcac13c537031a468ac12c36b077912c628584b0b047187430f876eb04302ac32e9504afff5ffc1a954578b06515ac0fc305276560763ab91a4b037485c2cb8623228d60663aa86acb02f187431192c8b0274db486f9812a89b1614a26581585c60d2c3b740ed81da3ee2c09d14f047d60465ac980f85622cca7b5c69f08bd3d9e03c807b0c5d333ebe08cce9ecb3d9cc068f6508fe3daac06c4810906420ac05c33b016a01fc0c35809864a08bac03c5d10db20e92c02ced70e25600e2a68549300313fc25753b1a7621532b1bd6370a914f0e2c893c2a61b0d8c1c9930cafff05bc1214457816602b41ef411386c6) (ReplayFast.packedGroup 6 0x11fc800495f859604924aec30d0135256e94c809a8f2b0bdc18a8794925f0cb4199808d125d25661be87dc929f1e0c33f494d8caa195c4c79845125d24c61b0836306ce253c49888e107da2534787494f86c60d9c49b88eb07ce3cc425b8f2091e323c4211898a929b12dc785493b8c722642470c36106c60d941b388e092630fcc1f28930926f0d841b18367218212dc858493586c20d8c1da911c9267242426a890c92630d8c1b283671e3612dc79149298f422652493c427134610a4479924d08362632492c0911247195405497d69237243c48bc9a10ee6146c1b28367031a15244a3896302621c8485c88f30856468c31c89a292171dcc17b851b0a82243c4cf871f0266241c479818901224d8c359893e920f10b44d192d90846263247cc2a312a923d61f3909691df1de418a836506ce092415189632afa251c40d8815133e1f1c44d871f108a09b439e48e3928e1522469c36106c618141e547c591c61f1426b890c8f8b238c2ca858911de267435f88d311b656c43e248ef9172238c1b283670a961e2c4a3809b05fe2412476c99709aa260a475c36306ca0d9c47548e38a82238c48848eba1ca12dc86a48e38e3e22e42aa836511be246426e86cd0ee6242421389172f6e18e4214841b11c6242c0548655079e4b8471b930691bf1e2c04d830f1201232e46588de91d302441b083631dfa3bec21383a91301239ec228423084224b447986171345239618d893e8f8b0d841b283670f8a439a46dc36106c6119c23484b72165234e1b083671e663c3c2348f18917322e446d88d291c342d425b90aa91b70f9c1b0836306ce236a46fc36106c60d941b389a7128e259c18488b911a60f9c46dd079096e41d2469c36306ce3bf425b8f0091a3024494d48cd862a1e140c6813324be0e240788881248e226c35787d0919713c42a448b986c60d941b39085096e4232447c3cf247121264a38960908b062c09981548fa31c7c3bc873c8f9706642a447c587ce430a3e0c08f29011e8600f836100260d9c3d0810311b51e86231984282f705ec3b7456b894a15aa3cfc71300ad11262aa855308911e563c5809a89734ebc25c90b707da3c42391d141013514968628525216e0fac788465bae861b022b5c01f0026040a25cc3e5097114961f183f11e4912e61f98f2486af1b6cbd7434d8972165400f858906ae0d84009836306ca0d9c7469003204a5a44808901b008a00a4470834d03b614944a881b31272097c7e780db049250bc10887e10f2a47140368fc1043e3b9a292ce8d06c20d8cb48834d03b6400c014901106ce409429285a508e6519a292c4b906c20d8cb488589002606cc00f8365206a14948c4960b02063fcc25282292cf11496889834c89730d8c1b083cb0b2612e4bee903289f7195c32a8993308a24c225cc36106ca400c1f2901a86ff1eec1b642d98ebe1d54388424d821a0b0c93841738b86599204dc09b120d033625c84fa818b14dc0c6877709a61494973856a8137026cbdb80cd018a10b447640c586ce0d94066809b2f6e10844b780c5128e256c0468929015614fc0c480910e3604d2066c09b2f6e18c429f836506ce25dc1268777031a10944768091166a0e244ad8881128e46c4726409b813605cc12680cd084a25e2126c977031a1ddc29f808d12520d941b3896f071221fc440884d2362226c391933112ea251c4ad978507da61220b9c09b12ee06343bb853f003a0d84009836506ce23b404e88c9071215244408947236204d44ad40cd813625dc0c687770a7e0234494836106c60d941b386570c2e18e48e988ed2a4e220420f889b12da61244ad89470a9243741d590ce81370234494836506ce026c184895b128e03144b7842112f2185c21188ec818b25d429f808d12520f3c42792388137026c4bc808d125210844b780ab0a7e00741b0801306c60d941b3842d084e23b404e896d03120244464837f079e25d44a3854112b625c409a836b0f8a3c2c78887b10762031204dc08d1252185c476809b084625ba04dc08d1252185c47686390cae1dd429f836106ca0d9c96c8975128e256c82a88cf119a215445187dd0cee10a44b683ab075e4322046c08d019a24dc04680cd120e0d9c1b2809b128e25d4099871f02e625dc3bb831b031a56cc4b8852b24be4c7407886af248d05ce046842d011a03341b383650136251c4ba8907063661144b792d912f1026e04680cd120e0c6c1928173011a03341b08363085a5edc4bc86392116427c84083a9013505ce04680cd12b6241c3e18976819b165400f80cd156e098405880190b1e09340b981d72a56090c3ac91d1044645e20b9c0b107fa5f8c969875904464b22066d5db22f1026e214896c811b02340b9809b019a0b641a6c589002606c216cc2c51202146c794891506ce065c8d293bd069a1d5c48c82f7054e56f426d91ff121d0a163bd8284819b026c066808c85731ec44428388850b02a432a85df2561089614881d683ef06448ce40cd8b12004c48182b90361026e046817301362adc066984503ee02a44af9141044a24ecbe0899283ef026c55b80cd0a3607dc112c1890a36165400f914104c208941268959126625343b986b30e420c24bbc424d832e0aec086981d0535089600f836506ce04ac099813112ca253428c82bb021a4dfa0fbd845049a2adc00c858f06ca))))) (q (q (q (ReplayFast.packedGroup 6 0xd5e0c684fb06ae1e1439144fb8606134c00c836106ca0d9c2548997128e14444b082d905920b0c04d893d27da254a1abc6af003216542c4836106ce1b1c25580f109f614dc1ab44fb831a0c0c4a09571277e0214318893086af03c4357836506ce4dbc288812b0e3239143e388cf0e790c0e00c836106ca0d9c4878303132a12a425586af01e224fc1ab89a1031a13ec29b8777063656d44cf894712c653cc9c38faf0492255227dc303132a0d8e1b3801906c212a42ca85890d810d5e1b3801906c212a42ca85890cb50c0e48780190b2a16241b2836708c60c0c4d0922b033215dc04d96df0ee21d540c589a50a221afc4cf83150a7a1ac487b95b48607118c487801f002614c4059c10300320d841b3910d1ee211ac85f401d8caa5a7a00cc303003a004c04e864700320d5c4c298410a8e0d8c0598425131e0df41b08ffd076e3a1a1abc0b30c8e610400c96270a8e13648a0809b09f624e42c982af06ae247227dc51b01361e140c98389111620749fa89388167610432380192c4e151c05984d90e46146c19e960b25fd02ce32380190b12163c4c280b30c220d841b18bae8167191cc2080192c4e2614c1f8999059602cc3b28759024a129438840198c8e61042a383030d0200644d6894d09f626bc36686592cf61764bdc95cb1286255c153952489f70074009809d3096247c4a6967b2ba217644ab914101361e0c154867f11522074b42818b1229006634098410a8e136c00c89b130962514490914112b50066c20854709b60c0c27d87a10f02146cc29967b019e17648a08019013619fc0c991b5114d1e86c20854709b6246227dd8410a8e136c181851b003a004c04e967b019e1764a6c8019883e00642c786510caa195c27d892b309657440eb82428d0310ac32cd8530605191e1818647085a614a323d8410a8e0d8c32387a12a025edc32c84dd136218e449b89350752438232cd8410a8e1e84bdb801d0606004c04e8659130e18e447583cf084625f232cc6470606007400986813082151c32c85410f8a262426b897e8f8b1374b6b4659935613744c14647b082151c181801d06c2004c1b186470a825edc04e8429084622e432c898313520df431c815d1d711966bdb836306ca0f3c32c88e1130e0ea43e248b9af6e0d841b1897d127624dc0ae95768cb30f3c31c88ea8c8f61042a38303010a146c00e801306c60d943d0809d126603048a0809b0316191c4cd897f11e21e0c1be865911da0f3c47087c5876e3ad232cc36506ce251c9c289608c8f1e84c20854712660c0c00e8013013a450404d818b0846021428d84d512fa261c3c18659270a191a32cd8410a8e007c00981030cb11e86181801d00261a06214809c8cb30d941b3843d079e23842408f768ad73f647ee83e51fcd151e2a389a1121e0d941b38549128e1a022a3c547011a24b404d83030a36007400987912bb6027421691d10852268cbdb82f7063e26043ba86390cae258c49a93e323ae19da2a3c303010a146c49f85470ad626922a3c659134224fc28d8595003e0d941b3830f0f4225547d78261128e267c48788cd0a8d1e86151958e8cb324fc181851b0cb224fc2ca801f003a0d840098363121e0274214842d1302268cbdb95d10c72097c4aa815d11de3a5a32cc9a50606021428d856b921e0c3c35982b10efe0d941b3818b2c2a5e4409581330e3214644cf4445862a4bfa181c56b0ac2610418184db2c4a243c472891686070c0c2228589002606c4c2087a10f16612c04d890f0f4215ac26c8939061e22e2222c9190607162400981b10ad6146c2ca801f0606097c22280572b9623ec8c4809b061a4a52222c595003e097c2c4801303621f1416096f703da049425287128607162400981b130821e842b5844506061e2c7d7809b3096164c26c88f9127d164e49c82a312a10c0e22282a10ad606342c48013036261042b0851b06ca0d9cb1380570606251c4d581332cf6049430480f10cb20c6c92f44458b12004c0d898410f8a118c3d0856b0ac2164cb1380572cf607c422297e312b9164e3d087c508c61e542c4801303620b2c222c36106c60d9c8239043209241342c984eb096e036c34c975b08890c0ec2087a1134a015c4b5830311711f162b58965119661043e248cb89a6136c4ce47c5932a13844d247a18ad6007c2c4801303621f14a8887a13082265426d895f13391f162c48013036608740d88595003e1f14165914111961c4c0f691f92b6e097c16c960e81670d8c1b2842f087202cc20c48cb8b12004c0d882cb1093129409247c58b12004c0d9822905ee15ac2b098412c4e1f1449889a48f8b61042b5856109b6246a2c9c3a9076e3a922b5c8490ad62454424856b3082268449885930b12193411488ca8ad715043e2856b3082236c487899f01360c5448388f311d232244d1456b85ee1f142a0858900266104485890f133e06c44d28927120e0b2c4738125086615ac30387128f8b162400987c5036608a449847c58f8a22e246dc1990b12004c3c88351058a06c23e2c7c5033216242c989310c8a4cb418a809a9093236c49487a112da25a445c836506ce152c184884892d324a42c4859312d125b649485890b261f144b4c931045219324b2c01f0b12004c0d8810312bd24a6c20892891b7236cc2089a091b716542c486c713320d841b388db205a) (ReplayFast.packedGroup 6 0xfac71d418587ea0fa46c241818b0a162c2ad855f29ca46f41ee8d7f001e00541ba94dd23960e9c0c0818507ea36046c98d870b420f246f180091b1506166bf851b1b220f240c280f1095906060c08d7f9e1a38541fa8d7e9e1b0fbc1f88d909e03181ca568713024a3ae476b4efd90aa200275cc6d70daa1d944a793e49d6b13849284e4d8a662352722c66f0abe0cecabc44b18a0a12c23e6c1330aa602a43e6888e9c6f58fc5674e338da6566a660c5332b1d326e19a878f0d453216ab19376990312dc06c84e910d21e5c42c943a92fb16b44be4c7f816e02ec49c4c4f8b724ca259ac5a90e12386a4d8c1410e5a52dc1788081135f45ec4a349ad956614ac64049ab81221de497a49a9811e4e724d3c3f5201126963ba863927ed268e0c880c8934318e4b4049818a56260209ac1890a7e04d2468c53511a1267e22584ca933b195c4cdc19112e526668d8970c932f14cc97f499581224bd2427c84f111d264e4958120932316a43634601809e53e22fac6010bea165a4c7c52b2d9d26360488f168e771dd435982b10e764c2ca65498b82821cb49eb845d05e12626158818f0b25261e04792f08417424c1f490a281030204316820a930b02ec010498383223c4a470c72111c1260609992a510ea55f24bfc191253d25f60f881288d8b16a424f869f0e121b124bdc49f281d25e602980208fe72fa46288c5318661fcc62b408d8a4e195404649778eea18e49c4470f8eca1d6438749758a8215dc0b6939492e714ccc1c49718b9616a438291672e3218ac2cb496f8d4216dca71825d002206fc0d845ed80521604a0445eb8bda15e42f5496d843a5d324b5c02700c525a62e696e492cf0ac4b3393f48027004cc0d4965802660ea4b1c01326e1258600994a092bb004c9e145f7802617da35dc0130d75256e009977492af004cbb64955802643ca09fc013027d254e009970092a3004cb9c494f802632124a6c01326952516009911e9287004cb1749418026507249fc013272124f6009935e9277004c9e941c38026070a49cc013272d24de009918a926b004c90b4933802631fa498c01326d124be0099256925b004c8b1411180260442495c0132259008600980208b2f004c2cb49298bba4f72493c3152afa4c2c3a049218a4e195431c87750e3e02344678738923f453ca478f47294d2476353850108c1246e00991670c561aea48cc6b70a5e1cf20bdc17902f523de0c688f691e7161c47949178eea313a48ac18f068d231618a88c489a30634268488f8a4e223a488c657129d243e19e9836921b0c54be5490b8ef65a52484c1932325241e215973a920b063cb74490389b21fca480c7852cb505862e8816091ff0aec95e48fd831e5a1209dc5592f61019609d806485c701d4171485f878a217a47dc01324d523e60c6925e91ef1ddc9a748f38b1a57da478c2a12d71095e36f82568137136404d48ef8ef2570a37ec7730df914a629d852891db181cae448eb8efe574a474c2512381239e3bb93c485f30be4151933491cb4e6c1c448e1826256ca46fc10f08b1236e3c08655255e4f2a469c7792e11233605492ca91970ad42ef8592803b063c00e48c58a561f4245cc53525fd13f6176816b09fa0bba422c2c90d851d0e16491ae8e831d0c3a28740903f1df4a98480b80ee4bca404c6850d1a5c623efcae30a5634523cec02f0f391f1601780d90f3b1e741b647a19a0e3304682918719351e56b6681208e471de4a6383408d7f1e149654681a5e64a2232dc0130e4e1cacb9c414f829e3dba32cc30927b5191e2a685128b830c3c18a8aae8b2b3b8c7ff83f32041164e3c192b88b1f169c32245898b4a0db22a3c787250914863c3958089f71e1ca1544f38f0a4c9a171c22305c5134629895de86cf182c0f943658fba1f7c2b643638f1257521b0c6b52cc10d3681c913f20390c0e83b909521020f8c85242a582fa10620aac59f1c4616f494b41378cc61a42066c30f0562207a059c1912435026e32e95e8811b215440883cf2d7e4b6a00fc30924c5004e009834c803359644404013b08200641b08367011a0d8cba18915002612a425586af01e2250c18d80b3135a007c26889a701361f1c46787d10e45026e0998787108a055404d8189059254fc47b401f811a00641b19743016626b4009891512860c6c1b38361095603c425486af0b2a007c1b289470a22259c1308faf12ae09249e8880b0ff2510415082a5242a181c48f40b3811a00641b19743128624bc48a83030aaa165400f836506ce25343ba80b3128e14444b382610e323ebc4ab86d3101102ce046801906c65d0c0098775129a24544a1831b06ce0d8425486af125e0c0c2aa84d1134e04cc38f920d119e231440880cd1119004e009801f011a00641b19743133204dc05943638032165400f858900260d8c36281032e5a480c9b784f2811b0c0c00c85950b120d841b384d309b602342e0899c86af0a94af7408d86061364269801906c20d941b3835712122434c2584a9095623f435780f1120213ec290808d013623fc85e82c92dee240c15281b71f4e3e941f18fa28a430d941b381932b8a0abc40b94c90ff2244413d8947048e24147d78249120513ee17b88de86af1e5400c836106ce0d5c27d84a909561abc0788521031a1ddcada44fb86ae063418184d909a625fc469963b1335)) (q (ReplayFast.packedGroup 6 0x17da076c0ed1f614e1e2e4938ea25b0cdc3b78dd19ba244b29c2c76902fe133a9bac75f26e94dfe4a9870ca6eb18bc371537181ca439a9b7c72d2ac94da64a984faa6cb16bc40486c6a6c73c8c05053619e4247ba9afc65f0d7657b29a7c601074948be351922ea69b31443598cdea69705c40c180d2a68357748b5533d83e616cca2f53359e4247d26a9c29305e9333e30083a2995f354c6678caea667006c05f532f821e4a247918939221d4cb602681d0a64f4b647918142a6174b9c6e55307801a00549a081b29e33381478c5049a0922322973c0372c214b86367978ca5b303440678186a5931b8c3b740498092075a95ec93902414ae60069192a563449c1e544f7885613da957c66506761e1c4a9876ea54b38140eb529f890e3c9a94ccf270916492a94bc61f225b1c9c2cb455d8aba1b842cb4cf7a25a33da948c6cf054e52ba52ac5910419260e0c889830e9252c2514cc5119b6336428f95bc9443284452a8a212f8228a293dc3cb083a45aa935c17d02de049a931d2c90eb254fa92fc72b0b2d495e0cb8f0ea437162c90d515b8066456a928c03702414936351924781ce48ba57ccd430a6e2be28c9c96907411b8e37186df0b2d0b8619d820705c2464a336c13f0a2d19a6336866924731aeca9c52358c521dba90dc5910dcd485e38087070edd48368bd9492a3db1b9c3b751e58c46165a8ebc5b3302e1932854cc8f054e337a263c04f098d414e82991d721521bbc84e51d78dda1bcc85051cb8eba1db434851c98052167caa051c5812a024c4e05085811e2b3a82bd55d27c9414e82b90530dd6413a0dec6ed0b3a06f24a5c94b03650d761ad835d21091c3e38793e4844b174c11251c1b00a257a8daced70249469ea5d8124a34b06d46d886a5052a3e9c2cb51a1a2d60f2a8cec1ed22b9464e4958186a31754848494d718902545c3ce8829000e35c28c3c56109cd461607090e6a16f51fc37590b71045096612c8596a2f3106421a516784fe12d437351638022439a8afce0503b1454ea5687130b5e254a8a8c5af0c99452e07080208e6f1cc439b8ffaa27f04cc38f9362a26316d424d940ca25b0a9c64a4b8faa9a2e3c5c9911f8556015a88ec13f0a29445604180208a23256c288510d8b16083a87ecff3206a1ccc81950f7aeae139a879c86d09cd31966328056a01f0d6c1af900e9b0f1aec6c350b18d9e42c2873c6a504bd4396b7b90ab0c26171c7b741e783ce0d1a870c2e9045d362e4ad8d8a8cb70cdc32d876ea19f1ffc92d91a8a18b12dc06c869528721562632cc6509ca137463d50c1866a1e3c7864bdbad565aa25e1cbdb17922f0c26d8bc4a17f04f409c8020a17b1c4436a825ea16f1e642f544c7898e4d3285ac49b2efd214e429938aa1671ba4ad884e10a5e43f2858c1b7055a457a855c339021a061a84bc32b05dd42561659654a12706540588186a123081c09e9313228d42362a093950eae15da281c4c30a02140c845c76f0c0253ea83cc199021e048a7c2c8fb04893dfe205916a809b013402481868977167424584ba9ef716748984f758b4a4a4243cc48b10f247b42c44f6d894a443a793cf271eea3dfc2428f6c9eeb11b42378f749e4f3dec7c244f78cca0cd40cd97c5016249a427b81871e4e455c7c3d45b2f4513de96097c518e219943c7833505c201f47c384f7041a4a143819734a0ef01f40c350758e420c249ba50558152195499e504d8c7e18e45e3504987be0f743148514a08f3bac76f83b91cbd410e0a082f305e2453c4588946a03b1a1c347876e99372d0c592805705562ca20c0c181193518060c0860092e306044b84969830225a2404c1811011246e0c0891aa0030604b994fff8302602a7d3c18130453e960c098309f470604c144f87830260527bbc18126c93dc60c0979e9edf06049994f3383025c92798c18121213c9e0c095589e470604b0346a383021a8a790c1812e313c6e0c096e69e33060488a4f1383025b0a788c1812e813c3e0c0950e9e1b0604a8646a583021a9249bc181126d039e0c080e69c7706049974e1583024682702c1812469378e0c091c89bbb06048b34dd1830246126e5c18122a536ce0c091509b2706048a5476f83021dba0c3c181030d3646098872126c5362e0c086a32a75361e4a987109b0b060430083a081fb06dc07e4009875e16740044c6598ce136c6324d3b89b234ea6c0c4e109ae31ea639cc7509b631ca6bfc5a524f535ee2d292489ae31eac4b54d698d2a352a695cc5706fa314a0c0c18129be37723facd690ab11c5e1d787168ed700340ea475b8b5a07b40944717896e1564a1b87f48abf172c308455b8776018c07ac71701e903de01780f68ab312dc8b941858b22161c324418183021d6c0c28d811c0a38ec1f894131b0906162ad83c9030a15642af842e8eb706142ac855f085e0f8c6e583c90ab7538469541818ab6157ca5c818107b510062d88648830b06142af855b1ae20f6c6e841858abe156c6b883db07d20f8c200875b0d160614a858e148eb710041f1876b0eb61a446e585590abe534c218440188020f8c1f4876b0eb638541e4869088030fac2004d719afe18846b88dd0990301146404d7187d635ec2c8858b1afe253c6d98d709aff1d6c0c081851afe360471d83e31c2936061f783e91c0935fe2c285911e9225520c2c1851b22) (q (ReplayFast.packedGroup 6 0x10ac2168b0d2b322c4a45fd269054200045d68425085610b45d282bf11ee2e9c5ce8be117761b3c3b986b31362176437b88bf103a579c54749b1800210b49348425085623dc5ce8be1174e2eec18786cf178a5d344d8896703162a3a4d8c32b1d4523de75288f717462efc5c986cf09ca56fc929955a91ef3a948b384e52a92240417b830f11ee21fc5c28b97136221345cd5167ab1a015a752cbb72db633025d2c42d00b600045d24bc1821e267a5d6c2a100b6000421682cb174b2c4c583958d16152e467528b9291ef2eb45c8476b8a66523a154c30f2bb1093e18488f6835f4a3c0ca804d21260752097cb9309e62e7202dc05b032a076c8df80a1a9fa04ba02dc05b036a36c40ed80a1021a1dac8f9918a8143076c0d7866501624b4ca838033014106be0e993ed03a1016e02d819503b60004215842d049e5f145d581af26e645d41548fe0849f076c0ca94fd22ce093a5c3cbc509e62eda127c1db049e1a14000876d0ec21d6421591eb24d2109495c8bc1170e2e940db80fd1f3e0f947c8424f849e076ca7e94af832a459e0868120849f076c02d824f2f460b32127c1db29fa065489c812e80b7076c127805b0bde4a3c3d381db049e016c2f7928f036a36c40ca82c302425c74057804d27364b4a02dc24f0f0e076c02d81af250a1daa0d7d139035d016e12781db0586016c7ddc6650b9d016e16187870d22016c0ed824f01624b4ca2d93a903ad016e0ed824f058610ac89382a1228210b4212800122ce2ebc02d424f8f0e076c127876d269646fca57424f849e076c8ae424fadee49a48a0842d0f0e10940ed80010856531c1278fbb0ec24ae27ddc1db295e1a440d7d5471f7606baa63d1410f0e076c15081ad0b665b2495c805b80b62edaa62c75f0ab9093e5d28b87049e2edaa60c07f07b952e602681d4a95f076c89c8690a94f17f42cb54a185be3cc295cd1eb03564ae45d74f878b9e3e1c0e94bb18d9e02ae3b980ab036e1c845d851b9855e0ad402b405b978a2e1c5d28bc1231e06dc02d4ea5862a29f25e1ceab075e3a9202dd1b900b52eae8d68bc285535a6c5df82a9175538166d88e04a79f53fc9e7548faa8a2efcade8b92a79f558c9e7839c990b1aecbbf4635990a5682000c001042218d4971548196c214dc536546f827e144aa33c17501060442a2fc31906262aa2a20c5332881517629b8adca8b30eec74354418a7e29d25edcbdb09ca136465582a919e13cce799938f0b2d1b8637085d6a85f0cdc0c34c9b9686326aa07c0311e1d4ece027810f074948f62c583a4a23701f4402476b835a06ac2c1876a9f534ecc4a64023808a010c7d440018002574401144bb98ce48f462842158b6e1c32011c635042247cc01140619fd60edc741402380021ba421584250c6a084433980c123d60854a0781ad0356160c2cc85b7001a008c01b81d7074249a49a197f524423f0cab585bb0bca22643d4882700c207847c88f9309763d0a77fd11b1dfd503e10a8635042247ac75b511b87da446a9f6c58328b14eee0d681ab0b0a003c1ef5307ab424726b8d9376a2cf074ca6281d09937326c02b82b52fed422e5a88b6114da086629a88d4800318d410891f30001066e7fb8e8303c23e3a000c219258208548e596c926e618d410891eb0856109433980c12a4248847e191670f1e5e8c0cd908b0cbe19840698baf015e115c0ea85bb283a00040f08f911f2a0f947cf5167842247ac7e1941d2442551c0609167035a06ac2c18587001a004401183a103aa2ebcab5829f0b760984167805f00021e940f087e11da23e24a4c8f9ea2cf551c10881ab059a3eee01b925c8433084410c80332775086631a8211035a16147dd42158c6a4fb2109c213043208526adc91d095d241e2e386e684135cac10447d39b8e356c1dc8dde8c6b1f4c345842b2eaa3adc215940f18e25b6431a47d388565d5431a940f18e21f4c75b96d88fa71f4ca17842b084a241c31a821104264c1c1d085830b1657d40d947d388565d5431a940f18e25104a17842b2eaa18d4a078c71288208440f89547032a4e8408f4635a81e18d43038ff7018219cc0ed842b084a5d547f5859f22ce1f4c7fb51738b72459231ad40f018219cc0ed842b084a5d547f586351fee167c3e991679fda5c6c7c785bf1d0600a41dc804328dd1f4e06081db075647247414635a81e10acbaa84250182076c10885ff0be607b434586870d1e18d4a2e83a08c6b3fac7fc85a31d0600a47c7804303420d646e28fed286e170c1d6887d00c21dbc3d286350f2e44cc3e9917302e61a4c8b35441975e5b62a1dc3e51fdd50de7fc8fef07ca3faaa17c033042217fc0d947df8a661f7aa15caab0a6a319a000d46d000150762cf859b201116ee2dd85bf0b7a0e847c9540f92920844195540d80ae60b463151959e464652a04c1972a394fde37192d085c7171c2e58f7105c648128acc17d22b2090a9f6c21122b94f9e05a8930a7c754248fe53db80223cc29e9d18102494f16261876ea78718bc2cb464f8c9e044c9f3445188a215222fac72b0e4e17d29dfd259279d4ece0188124a37f16b48df53af8ef61bea92fc2f50e4e497a6a7c5a91e421b0257ccd4f15f14e862d6932895732b6455482a715714e7679086a3095d4e6e0189550a72f16b48fe4d8b9b161dba9c8c7650eb21c429c4c7270e56) (ReplayFast.packedGroup 6 0x35da564c7870e21050e5648001012e050c0688fa8974b1a84b854ba3a2c606c2584ca6d062a2d42580c01b027a352257cc64122a52b26aa381430f4d2af6087933f0ed23cca55dd3730e29019e66d8ae30ef214fc033470f87d643c21a1c18b0685173e55e97c115910d0e3bc83428acf2fdc0ac439b87ca423a0a1c70f03e21c3c2168143054200042e78c71032a10942b38085012e02644c9892b01e22be421593732d92472c06792d91e1e04ac49c8abb03d6087c0d497552c6a3a9c1cd944f073a0bbc2c6912495f3000411585678e1e065421285cf059610b40a182a1000210ac9699547015a02bc09089390a9a1e542b3822f229e23222b3d547032a048449c8795085a153436195212696109463880010c621904321868529461a342b38ea7289e38ec92d91fb16120e7c44990ac8acf34342b345cf8002089c2e74abb9576319a4d8cc6515762be44d896a895f32c0426e8afa95772b8c66d89b18ef258622e7c5cf23965b243878195058a0004a90954702420c9410e930b05e9224eb538b792c522be46a195b121a11c3e00081950e1e224c04b80992526264a481cbfb185a2fccbe08c0290cf1dcc35986f68fe73a541db900a8e1f1fcc481870e8fe71fcc387cc710e1e0b323f9c195085a173cb6487f30cbe551c9698121015a02bc22b91f7006e0084b1b88c88fe75e8c348878705991ab64ad86ac8acf2b8c66d853f124d1496c198cdf09c2335212cc20304b20bc2284c5090a9111364478c588287219c6388143054200042b38525010a025c04c89b1085606544958121084a03c406781f103d6087c0d4975526e65b248e59269030e3c3c09589392c6a0e6c78d839d15761dc42c687f3224a0bbcaf98ac28737033c6c9844d272a0e6c2cb9125229a4c9a55dc0f10ac2319478d839d0ee2163489282ef15752e765ce84e5061e2b625cecadf09b62b9a55dc533157623745cb8ac31d4d2e6e2c8862b120e1dba4d8c001045614962b38143000210ac29281f1034e06a49a595212a8e4dcc2128375032a4b4c0908f77015a02bc49c86ca8a4b050c2b380010c82190c9a595470d0a1a340ca92d30242158405680af12721534215918108ae00040d3893b01c62c244d88524961353148ff4af1ab1e0c5471b486790ce240e1138000917f24bc9e14867828607c443347f3aa861fcc29995bd19be303c64c8cf112063392433c42b084a551ca90934b0ace050c00085cf26e606549698121015a02bc49c96cd0d96069c7bb46cb8d860e7c4d88b108b9f08a400045678596050e45f8b090b9e22fc21585d9032a0a8400082f7084a219c04280970132542c111892b2582488c343868f019e0b34a248d4f063e4b64095812101e2495c6c98939028658d41bd979d272a112c36584a90a362bc43be856715771df446e8b8f09ca2b14be08aba95e31544b0e8aa315e22b34199865d0eee505a5cbcae70f8633125c7c0570efa139446e8aaa90cf065443385ce970b2c1c73483e51ce12c1e1f983e71d7d04be60c81b7193d016e097805a8b9f065421288bf00022c1c5c28097013224ac5c7893901fe0b3405783350f1e474418f96fd0856061c11681432d924dccbd193951e36173c0294b8f80022e145c3c097013224acb4c4b85960e2c4e0ca92d32a8e02b405792bc961f492c94c92611e4d2c1e2159755032a000458391cb103e2c1c8e593730856065421288bf25a65484aa380af02422c3c09491370b060e84588d0ad1a1a40d2587c9b1006e3dda583c8bf00022c1c1168b0998e20b32583c0010c860654aa39462960b0cd416649b18ac22de426f84e51a7523de6ad84b2917f000438785fb112602640d84893832a219eaa3929302411c3e3c381950e1e1a44a9c913727f2048401995468e1f1e1c00086410d0a190c89c870f26fd207e067809701323c3c4c947a195560c54628476b921e5902387c19526964b4caa38f21015a02bc09089390d8d14862a68501095d072e3d08c62832708540d8412f8b2a0f941f691ce80b7165499b913a80331ddc00c83888003016cae5800081632edc5e482b117290006000812f2f8a14845c7812f00b61e1c30381f30ed64f9438792852c663b5c92e405b80b60004af8805b000204bcbe28b0b0a421e1440f95cf021a0ce4000812f2f8a016c5858193032a5bdc36d96f3161a1094587971b11be2c4404d8b05258202c40e5909325a624dc449481f80b6000409797c51616148458482a3160d148621685210002207c43395cb174d219e0ca8521084a10b4000881f179604bcbe28bbb11ee2f844d88b130c122eac2ec88eb117a219c97d91ad17ad207e29095cb1362000458985210c12065409788f7085a2eac2ec97c5117e207c5d1954b1505207e4809253117e207caf14b1391ee065409780010a4207cc212842b085a5d545d5971b215a26c60008195025e10b447b842b17565f145c348f7825e3c04290476ba8b6475c99e4521825e5f145d244f7a392560a097c001054214840da8425085610b4b8d84f703de0b2c16282bf13622c4c47b84e5025e0aa43b54b13973a2f845dd8ba70ee61b3c18786b32a9e1bdcaad83bb06562f0a2aec55d0edd26c67528bc489ef14844d882bb09ee488c7c349b185422e924b2c78712c923de8b38bbe917f565c5df45218542016c00088bf0a4225245838b1714c2)))) (q (q (ReplayFast.packedGroup 6 0x47441848cbe8b8317046a18c54a3d70c3c18d8ace921f1c1c790890e9973337c2ef8cdc85ff47ac17f8309197147268e483a28a3f336c28f8cd8a43f335418a8adca3d70c5417f45298a522bd28ebc13f2981243e3979216868731546238c75155e243c390853706854746b378ad8a393479c4b451bf8c4248228c5c13f0a31459e4ad8514a2c71d949ba4f278b064a0a5d6cf4f1ff609b47e540e581ca2eb2752c0010c952d1e33085d6961f2cec5a38b6489132c3c79384891d493dbe36d870c9ab7356c7b74ef387be3bca4e2ca2b138a1f0c52b515b9f4e45f288bd06707b543c6a8985912fd53f467ae903f04da3f42872c0e901ca50bc12e50d180ae434459585df18d143462f19686a1972f6c37596a2a187419c1f050b79e9a3fa41368fc8a153471cb7d50939a2a34024d3d0931dbe269c8025093a1260fbc1f88eeca12740e46c5c3f31dd116566c585948c1f18943148de30c1d424635086c6a0d7600425950678c4a48d275ad0df1d6935c66b8802f005a3b3282cd79b22f9413e78892a48cf3195c33c4fdd88a212ba7bbc3390db63e9a5cec70717392b1e563858e9ab7178c6ad8cf89edf356c5ac4f338e964c4278dc7890e193c4e7d386449b17362c99b8eec9e035e242a44eb590fa1dba6c5c3e51b1538de86f83df07ba1ca490b4e0b8ef6286a702d7ef0edd362e1f68ede95a3094490f9144958f162c2c2861085ff2b1c17f8ad091e323c4b3f8fe50dd63fa26b8cedf00563d426b1d3991279356e2f085dd16b535267058ffa9a2b1644bea4d01896612bc2a084609933558c2ea88e8982b3fcc81a82751eb11edea7787b697b7402cb8b90228ac7167c2b1836c973b1c047d386ba972f3f7476d83e71fb12d7e1db8d7096230ed485b465b8f0e196a4c3c311130d246629e95c091c30c14470436189ae0d823e2c4750f8915a63bb891886331adc2b442a986320aa2578c66126bd2b0e0bf937090f300bc43c49778a4e25da494c77b125125762c2895c94530c74be348f38b2223ca4d8c0371edd24be10f915a8f83063491247a7816a4242392c33b212505863be8eb4809f013c0b040658e4a019232cc4ff092a16141f0801b0b0e117a30ec1b51c0915fe2319746887f15fc21f4569861259aa25dc77b24e5116e18887c0885b1dccbf0442b81d6116a212c61d1e250b96321894f125e175a12cc5330a7e2bd20e6cfb1039a22c209cc13904b108b6835906d0e66413a10ad07b21961ccc86441afa96e46a20c9cf9f202e15648154143921e1964561412ba066400c1f98ee6822b2f6c5af4001885a0002033cd49061e0c5455940018286064c7d78c99000244e40d7400180ce050cc1a8195021a00040d7808503260ce410a842508564dccb6481210f4e4b64983829f01e20a840958c652e3626c408a81cf043e5d5417797df172e14cc5789622839f0c6c5ce411585ee0c940a08cc12c46587c7bb4067835e050c19c810d25b2033c2158425032a000404c819302424c1c06f89331e1e019c32086430d1a1a146b186e326c205ec71b8509039e362c2544067800204540d781430672043496c91f9054204ac2158425306a02140c9821526e65b2414f971b043e5d5417790ad27de019a10ac143021a064c2158c990429019ebef80672fbe15a208ac001035e088c960822d05ee050c19c810d25b210ac2129835032604549b992d1053e0a84192971b02825a3c25d4115800206bc11192c102860ce408692d908561094c1a81950326326409091f90c6a037c9e7832512660b9408a82910d0e1a3c0bd48938a72339a2b4c5330ad22aacade8ae68223044414d46cba6de0c920d7c1af0002551c32181951932518a181c339259106be96980ad015e54840a183392a8e065421584250606064c64c93732d920a7c0d7971b0b06162c2c684570d8228a4090933f230224e4365854d2b22224a514d2d3015a02bc0ca95470242460449c8b10897728a43ef9543097634041e78d14971f146428b84950a990c0e0c98c990286551c21582158b5a4efc309419382860c0c6ad8b8f19321e1c36d819304aa08544aa44bb8ef212ea0c9c6db182a00440c94c158db6538c3864b8f82860c0c36d878719320ce4343865b27b64a02181cd5b1932050c19c8001021a60d4212842b1e025d5478d8c15010a026496c8227036204ac0a085b7237a47e4150920301e215241819059171e3cca82cceb72d792e3e2998b8f11aa3ddc2728f8786362b627bbd34d19b24c745674f338a9240d439a902e982b050c086800119323c6c129819525a6494449d44bb8976336c6808c1515c64cc4af595e69e37043419c8f3301323c6c96c4f6fa9e2161c0d84f33832a043496980af015a048401b91169e3703a4b3a81b09e0310ac0ca8d5b1932050c19c80010d0e1a3cbec85ad0c26496478690e5019e4a04008826129424382752c471253e430a751c01503a938de19c868d0d0a3dbc96c4d5b8002050c64c8643032a0434a314d4998b60c6c56a4d4386362b4269dc6ab2b0a1ffa514ca2919bd33963b99790998b40bc77383eb20353266ae5814298e342a4151962c985b314c9988be897f70ec482c4bf78d4613325ebc21d2c1d2f263678966978b080417a4bc39d7252b25dfc53f0a722bd25ddc3e520cd096612c82f2975b03a40c34bab812e3ea25d3cde707e6) (q (ReplayFast.packedGroup 6 0x73c0f99409022a3974ad58e9b10a626a6320864320c6326a4a1c1cf1de1214e1f98e788fe727c40488a8e8c5f06444d445ff83321e342bb45f3839e3a6208ac1cf03e644e408a4205801e069cb9a83e0839f073c08692710d0e33dc0e78339024a4954070868f1e62000477d85ff22ea1b8c101868b0ebe18bc0d381031d3e0812116cc5b1552314c4298be8840b49ac21883d70816250c49c41cf824a33dc77d81a70be617fc0e782052a361a2c74f84212f3a1a1c0cc94090d1e0004a0091f924d615dc0938f0f1586129492f8325045e202c1168c712d220c946788cbf0dde1fca116c9bf17f608b2102c1cf084233dc8a7821f0d1616520e7d409040a1a2c74f81cf024a33dc77d940123f241bc83b93e3025541de34586870d1e353c87e506fa0e231c4343868f20de13642728057195617cc2ff86870d1e043c84050719962015c62d82ab187541be2f985ff20ed08167f0926b23f2500410281cf024a33dc77d85f30bfe50243458e9f0d0e1a3c837908521ce41c2842c01701fe0e8c5fd8b78a0df1a2c74f8687000208bc837843110161062102c1cf024a3bec102810f0be617fca0486870d1e50048fc908197ee16448929071a4be0c92102c12519ee3bec0d385f30bfe0812265d475221d0816345822f021e1a1c347800128022fdc2c8820523fe419c3b7895b2ece132a0e7d40921021a2c74f8c7120e23bec67b821d0be617fc343868f280247e49358b9b1c764584107801507465a440e78060a1033f848388cf7043a50243458e9f039e3f5a838d4090d163a7c8388c712102043c77d8cf7043e17fc343868f28022fdc31684b8a1033bec67b821d0be617fca0486870d1e47e483bce3b00c232fc2728066a0e3043c77d85ff0d161a1c347940117ee18b42b54e638efa54bc3be86f4986f015c62a82ab186d08163af82049c7738ec9b88e62a0df0004a13940499ef4e840924cf19d063fac1d68fec995732ac1518cf080f318040c38079004132c667b82a3056232c2475c8eb14fd41a64958052a0c71b8c8ba4c7198e2418a832c07920ed418e02b8c3505563142731ce3b1cc541860708f30a0bf0e741cf858b2919417676d83f11fc53bc60f9925693d747144f54e9d9d3a3bc482e505b881e061a7c6d08514653c1617492c89df71a2c08a4ef99ff63fe43988ff49deb181c08a4eb187e63ac2778c3ad20c926fe825933127dd2246b288891137d3b4e7eb87a1a3d61e8274fc60902293a660f98114977705f4a334b3b80f6061a58ecef1163a0fc41f9906e963b3be41f78ef493d32a0c04889e88ac73c1477d908107ea41f2265c4cb20b60fbc5dd44cba0c641bc1f19068882f05dc0294115a6ea2c740da8db126e65b248fc8e99281249ac09291f9022a4dd49b994ad2d922cec58e9257082e1b440fe8fe109964b7c8568b64882f558c8568b651fc104569ba96c926e62c740da8db123f23a64a04926b024a47e42b1937526e652b4b648b3b163a495c99b86650da24bac0fe84cb082e26c496881148ac74dd4b649373163a06d46d891f90ac63a663c6819902764b022b1d40924d604949ba8e9926e652b459d8b1d24ae158c33292eb064a3a7a265c4cb267e014489396cb12724b449808fc48ac73a6433981172ac62de47ec8e811fca3f6c23180290b7a44dc47885629d3f4fbc7eb4b3b963a4dd492b83cb083a558c893866524d64bac9a04b1da6ea4dcca56940922ea326c74f926b22c24dd49b991752d3a56ac3398b1d16763f647408f8d1fca06ec769802900863bce91485e69d3f4dd49b99175281252b464d9375083a04940008e9f0252160c2c29071002a509c7794e9fa6ea56ac9b99175024a47e492b91ff01c645eca889373021e1074a0496c9272a04a45eb858505e20f6c3b5904a898b12bc262925c9d333a7c83083bb1d313a7e1da83b71d3d416e82f83e920b54e1e791809c9de3418c82f83f51de1319603d80be97ef4e1c2cb895717ed073e63281cf00cd4dd69498124840b081404e53718406165a74dce8503ba3e425fdce9b17f63a62102c077040a18ba9afc03325014cf69b78548a37319944b14b65a3722d4459582b116c94cde64d97b318ca105c15982af2c4246e26c0c053266e25e2639c0571b0231ca4bcc083128a25e299bc20500414cc619b912d0ebe22fc35282ee997f59bc65f53278b62460250dc78314354c467a28124a617112c2619116979f2f3c85653098c722c5297dcf45079540861f19020a59318ac39752c18c3a52e295cc0e504bd4a96213864aa53f02a4984528fa18e4a3a94cd80502494a3e77b83caa5074ecc1e544c7898e1062939c197129949a60008430810302042ca5261872a014a598cb2f00ae136c59851b9a372337c1598c50a4af53f4092491b9236495a639cc7300ad3b5633780bd0489398e98f85969cbb398c72e81e303ba3b5292ec4af0966130cb385071879610741d24ef78ede25a4373405f8052017a769c59f0b4641c2731cef71cc6078476950f3904a1bac87951abadf646ac93652598c761dd44c75155a24e455422c52578e0a3c844c852518b6a12841b845d38bba40c2265cfb9224e132426585d322a93a6e1db83a91d35492e31d867a822f5ecc0e8956303a6045c9c743558cae0d5291ac5c90c2148960728260a3a318f4a8a4d43a1ce45ec07084ac997f) (ReplayFast.packedGroup 6 0x3bc01c85b106f2539c31897a90c8a345431180ff057e097c115914d028644ec7fa83eb1fdd4fa61e29178a7b724f40ec53cf9fee1bac7fd525da4ba0b329e1c011277f52542c69496a7330a3416f876ea0ff0cdc12d4ef583fa41fa077c0ef13a64e6407783a70b923bd4b8153999d6e03ba9c7c34b0f253bd607783a705963bd29b8ca232859274eb4889d3076e5cc27fec6cf2c35274e74283b11ff927464e897c113a54bbe254906908c1288e1288a22a1975b8405c80bd073d421649692ef20fd288e842971b0b0655b24e2c1710aed255e4ab933e935f271451184db219510964d7825c81df03bc9b8897d27fa1092354c25b0d520bca025c04b017d4dc60f880eea0d359242594c7998f20034940452da0d2008209cd3f10a5903be07781390452477a9a0c6b312414a5e3e3917781220562533ca6714f104e61148138a197272c3e18a30a0ff23ec11e4acd86360c145664f69831a15ba7b1cb810a6e29e209cc22b01de04e4bf1907f22ed093e6248c7b049e2ac209cc139087130fe2998c3e96bf4214ab1413981de0aeca2b8d1502720f2c21a840b045603bc19a878b05765f8c68a825d23d6530cb418f6316be2eb27b1d0cb00ad28b69a0903b1ed209ac7b14a2394ba288cbe08a2c827308842d9929709fa04e412f5341a07609d41369044a6671dec33e52bd801e06c2705d6e31fe523d602b8bf31566321c7058a16897b58d449940ef81de23d48f58d150eba4ff425e87e491eb08a447a495d94f202444ef48f584562574077819901a623d483fd4c3070123d6077895d2a8e066406980af015a286c21194a308520b2c3d08d0d11e9286e0cc92bc92bb08ac4ae80ef20fe4ccca618a1aa66703bc0cc83cb08364ccc090945727654ccea61907f834e08842d982bf01de41fc68a8645283244948a690838286420a849d1e31e1e4ccc0814a1b833218c409092892d2604248498a1aa0ff0664a0c907e99c31a8c67050e580624e1a4aec95d0b664d024aec95d01de43941108251086543960cc90e529864a224aec1eb12ba16cc322534184423a6c1c0823ca1073b747f583e71fdd23d647a9082a63f1e249bf4f138ae23c4a972c53f15554b26128949f228926b629989ac81df088411580eea3d73454a2b91eb20b114b66288c672856563a294d2df1f7250b2291c52d0a4614a292ec6e320f5352664c8d48a10b0944b8d892d2da608f274dc037287e4cc26a4c92d0b1a23a265fc5c102863a6c2444b5fa96a09d45ed441383b20b040ea4241a38a37120bcc413079503be318925d07024b4c11480ef02f2076c16581eb0d8609040a185c11d36490a120cf651e9e44ec7fb8ff31d063fac7c780430b3e2d7c048946482f316cc1c0920327fa18c40d8800d02f2090482c9692848317040cd92c882f30a8412082c305121b0c17681431eca2eb41a140efa4ba16cc1c092d3197e0afc0d382cb087257e4a0c89452682480c1c092d302f242140774cbfa4ba08a490185b327fa06c40088d49059a4b943838cbea5cb12bc972917b02863f2c7a78feb1afe3fea6a4d20304fe0b0c3228d1528a64c7c13081431f963d3c7fb8d491fe54d06b36917b095d42161e5908508694b9625796c725c9497692e85b30452530c15f82cb0d8634543229125229a12162a68143090a4cde12c8ff4a66308fc496823d0eca1d8447d80e12ce54b265b789d916aa5d14538525d81fe040491a925d0596530a960c669253323ec8a3525d81fe0404a6182bf0b6610e40bcc79307963454b2e8645086a187c1c6839102f23bda778d1ff0ed23bc291ac93b25a548a603d94a285d72ac40488a1285170a2c14682eb02f6061a8f5cb9d23dd47a69f4831b2c8d471619a8337028529a618d8a68a22b337418a8ae49f0f0c3c7c350e588364682534c30514d142860e8922324dd26164c28418a10b4ec41c84985816e2612284c5490a12148408e8186a10306bc3ff507f928a048283dd6c5059941de83f8cb30da63532370c3990dc12c7e32b8655163d416e57384d715bd3c26904905a899b329c266406580ca096a47ac8f51e113bd62d3923499d733ac7dc4ce1aece14049e28ef49923302464880fd19c1286e56e8cd51a16304c50d8a3ca0df52dc17f4e9f886a0e461c8841308164452242c4851d3d0bae0c382eb2449105612d900104ba039420a86709df7005ca4b4ef58d4648c2294c52d0a511216242847908f6420a242d0a1090a41ea779d7511f720b32778c10f099a39763ab8e5c9d3752dc7e28e9a9d3f426c853847f20f93a6e17782ed0d4e561274cc5df0cf539e62ef919e8a47148c29d8afc9cbb1d7c3b2855c99ef449412f8109024133ae7e294b70ffd03ae07596ae8faf0cccbd0458f8122031a0b9c7d702e51096212858e997f1c048ad4ca78ebe1d943b4855c95f31884bb849a9a1ca097a4b0c5830b161634a7893f6928747a475983f51cc904564a18961022a2be44d44c3795ea023c5284961822a4a644a1c1150f0e17bc67b89430d0619044a789610e22500479049bf92b614624d4ce9912873bd408a4431886230dc15882a3194d10c661b8c91054e33aa09bc1370861214e6338d1d0562336a2f9c0430b7e3bca0e7ca6b0122275208ac1150be650240e781f31352250a08ac115039e19cc09281f31fc23f947408fd9162244dc7f441159286))) (q (ReplayFast.packedGroup 6 0x1a24341869d045a353a0e4c1c900a64ff49b241c9884e0722116c30316090726116805327f2004400791f7044244e412086410d1a1a1420e880926c20f7c4a783cb09560e4c23094b7039108b602993f9001e47dc110913904821524a5b83cb0d1a1a14c15936103930b2484141138a7e14cc2938afc81073f742a6405381064c8c041842700a6044c3208643058e072409293fd059a1b8c11685f10d121a0c4a786a50d460964256422d80a60b1c0e48125059a043404184270226190432181b123ee00341e584c5218e08b43468302845b0e049fe81250a1257e20e4d4c300a708ac02941c5942e136c509405380a6480c8898083084e114408981c5092a45ec0e4822105da050c5d689ad1fe90726041864300a60e0434693fd0d0a071435181c3222645ec2288113087619041e28abd083a04941509203084e0dbc30482c70c62114cbc481430f7208844bc83cd175a050c02b822d0392423c0c79643102e206c4328887279e093c4808e331875071604186430d0a1a3422883c5083a014c09282a127fa480c88984270c12044c16384ad0a36152411087b9240a52dc0a19001038a1d7c5c783cd175a07260a180570ee608b4ac78ab31206265450b41c58ede175c4ad40538456020c089860908a210741e286850d1a128c24e864300a60cdc9eb92a3038a0afc08d8d43291624e411087b9082e0bb20e2d1f924d607cc71d8bb3039224e2029c113058e020c304845106de109c20e83c50d0a1a34251849d08c6190432181430d5a0afc3dc937900a6071438b909a80a7046c08e814308c6015c02980150a263c0c38b946f13591c5e8229099210e428c38b8faa8a27475c91483db1b661d8c28a405392720f7c0298f0302ee144c4d6903b0dd6428a356c143280207cc829906119d6015c7eb90710a66142e81d82672089114604186090226190432182c70d1a1a14213841d07964c345f282bf044208ac12084512bf212bc9ce85490a023bda228c2410d0a1a3432080ff08a212a435184611dee142c992445184821524a5b9083241248a46e542598a92114435641138a9e020c9918113084e190c11081290a9a32fc7b29336829f46949fb41138a9e020c089822b129218240ed84270ce615341108cbf1eca096485390a31d5241f4588814e8227020c342841d0226190c08e81a704423a6c12090928227190432181a71c16088408943438a9a0d0c12c8a2c99d74fdc0e391a48227182408a83cb17ca49bc2ea848519d6044c9ed408381060b1e16386430c824da2163c2c7282e3a7a163ce9f0c160b1c8a686430c821e1c9bf4e9f824a360494987129c17484c0924d818c161c4a640c46b190123d60ef88f4995708749a14c0f8eaa303a370c66b0dc1329e3bc970699271294361464f8b0e193a38ec1890e392e8ea018ba29737189c5cd4c158a5644fa3e6c72d20851cee0c487cc8bdb0c3c39d435b875e17b20aac35b02a907360e69582981f1d84a504be5a34207ca0a7cc15029d2cee1e38052829f053cb568aae929716cc4a54af9a7fa2b02484ca83151e2a4448489b48107020c3254ac1a4060f2c944934e92af2be459d8602926b06fcac148f58dda3dea373c935228d173ea4d8820890b1d5c653439189a632aa175c1911415020e175808323ee03bc9ec42ebafc6020a0e2c5330b9e4e0a041d14d0106530c09240838dce45348fc82eb222649ac0d4822b0442069c1c8833928ae1e4cb2e94191c7641840419255038a24e21c8c2210a9e040c07082ed09090bae8f086e7229a049493580ff020206a411582211e9a0bac6078fc923c21b9c8a681250442303c07f8101035208ac9358f4d05d6382c373914d23c247e4092810101fe08846079071144e10d4115839105da2f941e5849d292623d44ab82a32c2622e45604be5844208ac0d491e10bf207b45f24c0f9a2a44925f2ca270dce4534092810101fe47e49358be5021e57342cb94191d3e36025f2d07111ea255c15197451581255e8388ab9181e234467c48f5854e0ac426d8c9285d7015c47881ed00ae23c431888f523f249ac4ab8fe11db6136c17549578c6223d402b8be50dde136c77782eb886a0e444bc82eb0c42255a7a6c1a91a2a070a137c26f1e992f9647a8057144e06445f282ab157250fc5f44be597ca0d5461e51e18dce453409291f92426515c68a91250352088492f8484a2ff024454c4ce18796106c1d2498589323382373cd1528ae06648bf833523c248ac96a80ef130a16c494486e71e2545fea4b97bb28ae453409292830b6248dc8bf9212a507066420d9283024d525e0cc94970f220d4aa4bc199229a049c0d4822b0442069ca0c8944a91f04a4092548da46e0492a33c0371e1d3f267eb8fe904d63f22675cceb1f6109bea338f6104de3feaa33c27104e63d3a7a6cfd71fd209d47a6546381ca096a4c2c0ef0b625dec8a694e7245600e4bd4965d01fe26122e7c53f0b9d513e04e807300e2372a7c3cf8700ad27164e28fa6a8930ce41468fa6a87f234462e542f931a206a471c8e3064950ae16591f69e8707847a153e9a7d210e2a0bd1f701dd45e60488eeaa29b03bcbd480ef045645342d8965d0c8a188c01d9755128a0f14bd2838122f1423e4dc8535142d3c0e781908f07d6426a9f8c199251126161e28985086945368a694c2a7db070449e514d8452) (q (ReplayFast.packedGroup 6 0x4e2030c0611fe50ca6589822712561f34589819506560cd4af0926b024e47e492b893707fa498c9f187551aa60ca24bcc2a3056232ca499d11f187924ae3e68124920703bc32548e38fa64b6202fc05f0052470a43cc2591d6d1f36589822716264ab4162832a8a27144c5c84671a57219c41a547178a0e5302383c54925dd1b8e00a923c8b9f173c46346a9a5be091476a96308baf3bfc783441180021042227c92b1272048a12cc44f006a44f4227819504b22eaa25ec6f32211096612c80ff0202046cbaa83c5246a313c3dc84bc88c33a441d89014889f096407f8101246910fe1fa83eb21d5105e2ee96ea88235834069439b9ab632e21a4c6a919ed09660ca8121021604241c085b900760962178c43f1a950b760ba832b064a0bd4100892a84b306cc49980d283df40248208fd310f23d7a0c0c63913b9020e8058733201101e6041810100f251cc0f78181064a0b746e58c7f023a046c2138343270e25f41e593730c02452c03d8259057e45ec47184a884b304a42c183a523fe112cb38844e80f3109c04181ef030210741789069023604740808325068610442548337270e096430483cb089e0cdc0a0807926dd0966080811d02360b344be825885e3126420b914f11c5060620e81ef0692109c3c7833506861044041811b02020aec9c382f10be217f434383c7073612a40c0846125de232463594c110091186225895b23d90e6e24c85492926256c3b789070b22165428383df00f6372a178c083023607bc1a4833502024e1c20e84270f1e0d0c1e596c92f4625a417884a90736112c227c113053d0e6e1e583a5002a437c46442f1866a020c1e5878f06864a1408d81ef069204049c384270a9216542838dcb0c0231fc63241ef81060d0c213841d0236047408080ff03de4c8c17882bf22f6096c12f84a90b1a16442c387cd0a910bc6a39842708220b3414682f10a9212a43ff91a926ee0e541e380212d9204f403c82f285e345bc80e83cb1362050403c94b683df020c1cd86090796076c99185d7095203fc080811d0236107421386730686472cb64938703de112c1ca811300420bc40a1949111910bc684d907d214e3aa458890a283df0d0c30496c923960f2c0f791b9089e0bc409e86e31191113e46480eb0e0d0e6e99185d70952020c07f8101023a046c1a18411059a09641e3937708c1096619c83cb04b20e6c31a83950eb2113c94c911b0041175e04180ff0202047408d841d084e12642a497892646175c30483cb0a920d0c8e59373270e59c40f791b92106141c383cdcb0c0231922ebc11b26463bcc230c34308220b344be8258873709649428634853f40e46c59004810712cc2138549010641ac1a1809f0b2909669b9927b053d08569bb8460810712cc213834301061824c01935f0b29020e38380850686472cb648411073612bc259851b083a109c15080830a924ec4a13844b12f2085438b82bf079645ec947837b043e1dc49b78143130a26bc12c81910bad096648192f504b1175eac785d7217204c45ff9821196d26161b781c525ea314c62d824f304125e6a138665112700cc49e4215884e600c2a483430e2e0afc8bd81a9043e47f49b78143042a427a38bd427083a0f2c1d285830c351c1e1a184b3084e600c2ca470183c240fa1cdc343073610463028700873712cc25784270a9214043c783350686065c15d839b08225e8a380d37309f50e6e34385fd0be2109c25984af273a600c2a485970736112c5cd46e38a1a0f721cdc5f10bfa0e6a290ce830e663a521cdc0830a92148445f421587360852356ceb31d5a0fb4732469ba6ee4832344c1bf26d9144e18e945e83df07bc8d0450995e62f82262cecd1dde09b476c4343868612aa261c53311250d0e28482cb06850d2e83f90e686871424304834b0d1a1a1420e84c50796014ca2d85090b6607ac32681b3001a0e9428980530b6606cc008864d0c3e516c6d591e5297647bc95286310542097c19584c3212e490c1a144c580a61424304841d254a0f2c6d591ef28b616cca5d81b3001a13141d246838da2012411f45d795b22b5426d8ad28a275124ad040bf80e202fa261c61f07964ff47d384c31ded142602992e288230f2c090896908224eca1a5c0530c961a2c342841d0576014c28492a506960d2419a85d702360f2c8ca86831b560ca428993248d0736ac4c283290a92144c4a345d78d16014ca2d841d0a120d2457c45138c42453c1ed94a30e5a2c02284d3230957014c325445383c23e5a228ce5f03c23b4220bd33d064907160e28056872715442aa85571a51053e0a7906286df015c48184db17e1014e1148052858f1c2494641c98c3a0762029c05303920b1c1b7839328a6575c9358221228d0e4e09294530c160d9c90a91f904420bcca798faf285a4bea1b7c053058e16bca4742c78392014c077905922625ea42d784a128ae1914a2991eb0a221c043838335066e271416341c986de014c0e4931086df07240298115036a36c41758809129d0bae2f8822d8baa0f2a0e4c1c90596014c11691ef0d3a1a6c36184a51e4e16bc3468685084e2024896817b066a45c4163c143022637e2116c1c900a61a3434282cb0459096665d8c5b192a09246058ced19c632543ee8efd26d508b69fe93608393530c0298641045a0722127c2eb18b508b62d787091082) (ReplayFast.packedGroup 6 0x1474a824019807a0064548878f132a49da00cc03d003126563be82f7136a064429983891106220445b889b12ea18c453e86b3243a1d2438f8949151a298415994b110ce38bc54485d91516043c9b9939492eb0bdc4c28740803325d44da8533032218e44b9874b003226143c58a92930b1acc53e49758c7214cc01e89b503220bdc8d1874b03ed24ee38f8777007a1e2c4da82f703221cf495093cc926f065c0cc82a915063304547492b8c425f4a458c3c729550f6625490cf23520f64458491dacfa2442474c8e922151cfe3bc873e91d323a4add90c891d30fc41f78f3891c717241e397f090f300f404e481f81ce5fb23ecc541089625d42bb875f26091cde192854b128e453c9b7473583e207b408a4725948e023c5734195832a3ecc86b4707a28a10640bb816f02fa5ef478c46e18dc2256a356c29103a5054e0c4809102a519c68e893088c8f0e5c7fb45d7a0163a541dc903e8b9b112c08945c38eae606227ec03909f91516b878eee8a471d34a9b44fd8b560dd2230c6eb1a61028e2e680a288af12541bc442b951e4b1c5414411952214ec5e9439188c20ebca2c4321ab0e2ef217dc7350e6e4102109d0390e6640ea0cec6a51e0a1dba0cac5bd0b863eda0bfc025005639d2069c5a10b3640fa067cbd706550266838843118e613841c840978e921bda03ac4e325c100f603a93fd012e00f4a44934a812f025c03a817f032a049c4be93fc812f065403a817f024e4ff49fd819500ea05fc09393fd1baa060c3b4803d05964b4c88791e3012e02642a780e3044e1f4c8ff80cf01a62de4211839e81a71d8c214841f074a162c1ef918b238a58dc2918df8819f1f4c19a83cb0f423712050d04d1ff101d603a819524d6049401e940f2d4101d6050807523ed030e9ef842b292502b64b483a281430284056807523e502be2c1858d0d8e1c32050c0ad00ea065405040ad807a065440f8195000203bc03a803d0fb204a4a33858508ae165203ac03d0a9e065401e80ad019e503cae580c1170e503c9019289058a076cba5832123e207ac0198587132633dc923807524860cac17682fb11c502b601e8195015e10a405695470f2902b605784290846067405682cb058a00f40ca974b2a42034caa38725070252ec01b93291276160c2c280e31b0a56e422b949304262f3cb6e85d6815b067405784232b9600f40ca800125a6030c077822f2a4202b41c0914f006e06a4973893b01c610442a588c888235e2488689be833b0b1419595cb25a60e049739521015e0b14208819d0eaa2f5a208d521007a152c192872d17ad02be057803d0a9d02be323974b0c8e00f40ca8411083e548406983cb015a02bc1c09329297600dc2c1858512760e941ef84fd0a89191e01e854f0c8d15162a288c88c8f191c00080ef032a10449698381015a548420f81a7246a038c8244647807a15322ccc04300bd14865c286ac84b3494c9d7417b881a01fc12c817a8a1f3d747a18e7489fb11543234397a07e1ccc81e43298a5e0ca21bbc05100410ca629e8a8e860f16d41bb42e780fe0f7a12cc50f07c101f603e82e714aa489209cc0e50ce1042686592c8807b2c4c09c935f16260ca41838259021204340ca83391e46048409381390252026449c80010b324fe4113803d01de0e9c23180c1072e13f2183c10923120c1c589832902720424086819506723c8c12c8463018221e43d08227025224e42cc803d09fb3fac02f8e8286530424086833916260654183810126c50c1ea5781088273572c084cb13032a042404b80991f52264c4be81391626042404b8329032a026427e89931272096401e80011f5203bc1d38463018204a49fc8599060e0e5e041805f0a423a4a183c25906522c4c08484fd032a026404b8993127249bc01e8463018224aa09ccb130212025c19481950132264c49c8259007a3ea423180c103b60b2c16281a9043e0c1c1cb813902850e5e060846304b20ca427e80010212065458980971f5202644c98939007a076c10f830707960e541cb88e9058a0b2c07f84291276107c042870728ee1e4c3384707828652dc17787270e0d13f658981090132247494081091626087c48e8b130212025c19481950132264c07f893b04b23ea40948587224a3adc4c2927f126e1e8427e91e8930b451c960875924f124de060846304b20ca45898109032a025c04c8993127200f4495c19b060d24765898109012e06547d4891d058a1e845898109012e0ca40ca8099132624e47d4897d03b600f412c846301820c1a48ec1951626042404b8fa90132264c12c897d1d6d238e7418f8f00860c1e7f58e8328ca3fda09cd2010d81042612c8195021246b409292570272107c9d08be482730ca4084979502725b740ca81092bc246b41834139832a04240928b132bc246b419497951f5201dc12c81392742504c190871318e2412a289c2a90a251f360db8c3a82132c4c08491f2860f096409cc9d3280a3ada084cb13065209640ca82c500665d2c0d985830b0e33dc084841f0796521c9d483a504824cba084cb1328265d2c0198259032a0004084810f02724a22084cb13006606cc2c385830642504cba582a104b206540008109023604e609c87a1209a37f49b14139a736238a084cb1304b20654090920327fa264c25984af0212333c03a891d1a02274c1798307175a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e545438a8d13422a44936884d10fe38f4547974309325e924d0c7f1019a2a1408797812ea21b6492296f52de6181424d849f054229f49fe8937158103363f8810f007a26d402e8a6114fa033454982cb0db2546c8d79395151e2a0c15493b7252903363f8803d136a01745308a7d021e033454889491506063c15889a1033242343c682a9151a15dc359871f0a3633924d0ca8f1253139421540cd807a26d402e8a610bba24a454784e5019924a63bd8a7d007a26d4a8d82a1057e0b143598a7f15061b3ca3d88fc8fe300f44da8a8906522a3c3f88a9112b22a1402e8a6113422a4c27189291516546c15082c5082e2a0a494c7f115222a244ac8a85007a26d402e8a6113422a4c2ee86b1125222ec4e2c8a3137f18e433d49a192b22a145448329151e0b2c4af951b2d9a265654584d51522192cabd495995120ca454788db2a36495c545880f14fe2564549860b238125661948a8f0d62135c794803d136a2a0c155965e91b72a445448329151e00f44da82a111b60b14475ca83031e106c0af8a8691b70a84548877506522a3c01e89b514c2106c54386390caa5bec454881d11fa2a0c15d82c914fe2a4c53e88778d9e177ca924417882e23f2428c3cf11491fc65448329151e00f44da8427150a0174530803d136a2524541818f15120ca45478427150a1fc4a8d82cb057e2a4c53f8a7d09c62f223f8ca8906522a3c2138a8503322a2c26a87f11526108447686070596257c6ea91f92d9a1b5c6c290ac8fe32a241948a8f084e2a1454584d512922a0c01e89b52cc629f23f5ca610556203c53f4329807a26d40c885610856138426984df15262a2c54286d911be043cbc0837b150e02a419487772ca60e243a5865511022a4444d96f52de61abc16485130e7910ae3f88a7f007a26d40c8842b150645043f58a928857158419e842a8fe315843f8842b8a2610aa3f8c0cd306a2a42335c019152503363358a93007a26d40c8958b1116207453e80cd00322a0a3f5d29114f919ae01e89b50322562c445881d0f02450401e89b51506144caaf4667a25629ea2edc41b150d13064bb8a8c88132a3428993a6880f1dd431c96fa8807026c2b6824314f50d9600089b501361dbc09d8335270a29ec541837b06c90c0638c851b000226d42108a870876140454683cf09f221dc3d8923282bf19544d0409b81362a4c2038a8502be139426e8a8f0bb62a2a0afc3011522199453d8663150e00044da809b1526101c54286510eca100c54785db15161b341be89590812214442b8a7f10ca1fc43da84c11186057c0da9233239a017453045db8602564c548440386022a443328a7b0cc62a1c00089b501362a4c2038a850ca21d943be93c90806220c43f805d116e46dc4268a6111861f744a481b507662a0c8e688ea8603026c5498407150a19443b28bb9114e215401e89b50bb60c043f5926c8137101c46d803d0866026c547803d2e86027c46d84070eca10343338f1b0c9649442ca46678cce19bc53d803d136a236c54885d92dfe2652333c09b151e1034b2586670cd600f44da9743080e2a143b2805d14c20b2c4af93d52aba47e4a2586bb0b5226fc2a549af8a82248454648db81362a3c2038a850cc2197c3b286871e36321475b409b880e2a142b0803d136a064446d89af1522198c32f86650cc22a1c53d83290eee2a2404d9239151657344a849af8ca200f44cd89b491b700f44da8407150a194446d8a91299e17642f0941114c1236e46d8785132b450454148db807a26d43318a870152199453d8191080e2a143288765013654143f5d573151519a646f8a8a880f1d643b284071522109c547866915262bc4b798a8905420b244d788d5150519a63f5803d080e2a442138a8f0cd22a1a203c7eb150e1d643288673080e1dec46d8a8f0fca26545448541151a18e4046937a932b19cc203877b0fd62a1c01e89b50eca265431c933f06f646aa4cac673080e1d6432886b1135e26544508639266526be28d87e50651265633984071516135c3bd86cd116e1bd42ec90ed0542218c46d8a8f024a49c4078810b09260da486348db8ce6101c3f58a87007a19a64ca89b4880f2a4c54888db0bb219a45448a910eb21fac54384070fca1504b608a8c8fd71d949ae87ea91b726bc54946698c16176401e89b50cd2106c543925705420b24a688a828cd300f44da85d90ca22a3c19494ce880f00f44da80a9151e2a443c086510cd226bc2ec867f11b6229c42a83eb080d26beaeb87590eca4d143864669abae29845478781007a26d40c8865123a6533c98b85d90cd229ea3f5ca8b07fe198c337866b0cce106c54787eb0bb626ba3f5c7eb135f00f44da47eb95262a443c08a7b014e0644aeb8a61262e45042b78a8309a646ec5448a7f0d760b0c9c845db950e19bc53d80a70cc62a4432887650fd62a3c0c896890bb62a144d1935d0f622a2c44284db2b4d1fae3378a7b0cc62a4432887650836592c5428a8b17721fac45081b5116e242c150917514fe0a9c53e45db950e19bc53d80a70cc62a443bd86510eca0644b448a8526ba2a2c26d95a72f7e220c43f8885262e176c43291b70f62298446180cb036a010c0128063239a1e9453f8797070e4be24cac1910152265400c8a8309e626b61588a7c932b1df4328876509b613845458a8923fe4cfc225837b151a) (ReplayFast.packedGroup 6 0x26d40ad8a8709c61e34066837b2e360ef441b883f109a1ed43ee8a7b1c562a0c20196032e42160c2c6945b12a9056e00c8a8906522a3c04d84211521026e00c8a89007a26d404d8a8302b62a4c1428a8509c626b420b428580322a241948a8f0bb6056c549809b15061e0c01e89b5031e00645448329151e033446682850fd5056e31c801915120ca4547809b15061e0c339815b2df619ec54385d908362a14b5b8a6105961c4cbfe977f1329056e00c8a8906522a3cba1851b007a26d404d8a83031e033445088a7115220ec3d9884b103a48cc33388fd150e0a8420d8a8506d60fdc1e6914506f60ef41df84d50bb25ff4545409b80322a241948a8f01361954543841b150a1d343a380cd14fa056c54985dd09c6023435a883d11761bd20adc19905924ef492b409b80322a241948a8f01365cdc54940fda3b21d0204dc6730032026c2ee89591509026e3bd801915120ca454786730f220664066803d136a19fc45088a7113e20ec3d988551136031c0468a8508361f94543851b114a0fb446d897506a102361b584e30785006653e833b011a2a4c04d8019150603f45488783007a26d40c780cd05625a14466881b150e221c1ab85dd150a106c0928a8f121247e446a815b0dd6395c28d875f1d424d1c546435785623f9219dc08d1526006454180fd152200f44da818f0bb229f415889892d0a0b863a6881701d722dc433408d81d6023453080fd152200645418783007a26d40c780cd14fa0a8c2898a7f2abe5bc440d87b30ccd0aa61418245836a4db2075c01901360cac2898fd6813703ac04d8a9281d700f44da80191506063c07e8a9105425a1440d88870f0603341228a8f01d624a44668a8b150a2a1c087838d133e395c5464245848a00f44da80191506063c07e8a91033215dc2a086390811026e01e89b500322a0c0c780fd15220a84b4288151136026c54797430a261504260409b858629fc00c803d01fa0b2c12289b51506063c54882a12d0a206c3d98817250e1e0c066809b0d7e23544668667014a059c543833b04865cfc893876f15a21cb49db424585420064541824515261e247268a8e848b00f44da80191506063c07e8a912d0a20644518245150a17744df42458eae056c54780fd0ae214720adc019150603f45488783007a26d406680eb125223345458a8526ba2a1a07ec019150603f454789970032144a07ec03d136a0064541818f019a0664213878d08422a142bb8a870a3615040549233151a1eb438f83cf109a21cc27c840508760dec1be94931515023600c8a83055e29f200cc15b00320b149818a8f01d646bc54540198dd2298400c8a850bc624a4547922b2ace146c54687730e3e023426e8a8b01fa2a4431c96b7113e226c4c2873881fb29842108e2b150e29ec1e780fd048a29fa046ca8514c2033404684211c562a1c53d83cf078203f41be8a7f1516091615d97b2811b2a4430a864b27550066046842700322a3a046ca611522006431c8a8f1d32559c453841b151a023454340cd807a26d43f88245024a0aa454780cd05920b14ab38a9314c22a3402e8a85084e106c54897b5150d03360668a8b048a0e0490182a9151e06648558a7f0da60494150803d136a2a0c0c782e1152629f4289896727ea1acc26e8815150a226c2138a910a3a18e428d874085c300f44da8a83031e1fc41548a8f048a0494ba182cb0a8229842898a8d00ba4e9c5428639084e2a42154c245024a0a841c080cd1516026c0758a9305960b0c1648a6114fe2a0c53e918f102e4a1c1ab93c72e7a29ea122c0cd15161fc404d80ff020229f415482a1023a10ac54780eb15260b2c16182c914c229fc54188d5231e205c943936b06ae57fc9e3824714f62a040da88fb048a0b84bc493b688570aa453e80cd151600f44da842b150a017453082cb058a2a4cb6a8a8288571fc415482a114fa109c548851d08561acc54982cb29f91476548803d136a48ac475442b935e176a154c7f114fa00f492b926b23f20aa454781990cd642ac2138a7f013e2a44325851d0c7210ac54986b3054e41cc2528b1c88573604252974285531fc48fc925714fa0334545803d136a10ac0758a930c16360490a86af093e129428a8a8d276e24ec54182a9252910ae54284d9085519ae54287f10cd62a4cba184a527421c4a335d26b23f206648558a7f0fe229f40668a8b007a26d426e86b3054e598c8368a83094a48aa28ed2570fe229f40668a8b1e8a128c6c08a9301d62a3c915832b2a462a0a075c4db085503364d08a9314fa03348d791ad15060ac449b40cd8a3a2a0c1508a7d019a2a140758a91084e5634547451d819a2a140758a91084e2a3c4d0866a81d7268454980cd150a1fc4ae6803d136a28b43af87690dca29fc28e91ad25120a8489280eb150e29541bd926d10ae213440e889d11fa2a0c16284bb14c129563f880cd150a26845498a2d0ebe1da43728a7f0a3a4a24ae6912501d600f40878673133e524cbb393df086903ae087809b08360e3463f8a8f133e1064a498805293e03ac00c90968a3b1dec087803d136a065c0cc8a83151e0aac46a88fd103620643d98a55150e0e344cf851d15192956451803d136a4f2c1fa96fa945b1fc40668a85021e48ec5439395151a2684549934114f926860668a850fe2043c01e89b508b21b64ba8978106f6)) (q (ReplayFast.packedGroup 6 0x14644a4878f066a16b40d881290c2608148608505096216b40d881290c2600442e38fa50912503447445fda282016c28c94091292065c00084270bfa0f2403c854d11d231cc0949288835b5c7ca04405ba64625248a0878f306a065c19a80010d0e353c2d681b1035a04a45d191f700220c7c35c86c100b6288435f92428d835ad45338fd51ec203cc59f82491695016e35c98350d0e252499185ad0362004400791f70f1e2e8c09492ad22820cd46a78519032e016c360805d0dc25c4426246e18d0e353c6868427083a4a249019803245e4122360ce850d823a5473a826d07e63a5a360ce5b1cc209b4739405ba6460bdc4a491f70a3216b4956805b03591afe944922e8d731a1c4a494090b5a06c400891f70f1e04a48a083351a9e065c00080792512184c47b90c0849700048ca822300621afa01cc039093a092a22fc45f172916865878b2a8a334c8c4a494be838f44642cb81c704bd142e935841889975dec09244c7898e1df43bf8cda898f34743c28cde88bf28340478aaa81cf507c27f859118d6117ca8180e6897b16b4263447383c612f2237cde324ad109625b8d0487b300f41a14065a2f610944a38064864f14fc2998ae285f7027c76e429b8dc215720bece3f1b2d01260be829b00910b4e8b5829884273be417d8212856f0fbc81041d983b2027a12bcfcb1ff6099c7eb41d983ca089cbf1833903b2089c979801b00ee3db47a2825702861464a4542579fde3fd41f18fea83b300c4113821f03ca142c12b83d91ff63f5c7e582671f7a06a40ec808501e20adc08180e31fe20b4c239846f239e48dc7fa42d3988e284462a8c77155e0b4c3c1955f031e585a15bc2271ff608ac7fc85a103ca076c2318ffb0d2e3f5c1338ff30dde015c35c8713115e1d6c3d182b71f1d095e28584cb01c2089c0f281a900624de43ff82610b1a164412b807100e642ac19390631fe606640f693cf0e264e0c2a48ff48a17142c28cc143099707940d4821f044e05c401884cb02d605d49c3450b843e089c0a183d9a3f20bb2138c2710f3d0c9e4ad880b0a3107960b88327226e076410f8227006202149ec83d901c226c494991f70c36161c12f86c10dda0bcc3b082d91ac6079475b850a8ddb0f6401880e10c36161c12f810d02e205ac9c3450b8f42142a360c3d901c2089c10f89b10c36161c12f91750ebe47e417943d980624a0489b871307b11aa67e4826504e23f52285ce831fae3fdc7fd81e30dda2e0c5ad89df0f064bd49f58b2304a22db21ecc21f044e44dc8fb8eb711e24f6402b8fc916862d947d8925519320f2a0ecc1d906720f6411586a926e64b44b64821f23ee0454a1387db0de9076619c83d904561aa49b992d1044e087cb6482ef069e06a40f9880b284e1bd4a5691f924d6109c36881d90b1a0bac360923702862e3c829811300ae142c82846f5a6e205c4405942724d61b448af95fd0f1a106404d46bfa40a424a354c55f00624a021ecc171006203841ec811b023a3c8ca13802087b30f6408a91f70b9f157c0f943d9a3f249ac113834f01c2087c11580310eb65b24700880b05e653cc130825b0ffe25844d885872b9a42ac28c8257028606642a4811307b2173c84d90a5214e428c84c83c50012421a265c2f30d521c9c892433982e20c9e018944e83f300f404f4171807a05c4120832703f1060e071956e82e300f43ae8171030615dc01e84a30995060e19c876d03065dac9f443398eda1d7419c94130d210ce634580011e9207e66e3880b1b9a0f946f34003912a22643f087a903f2000c03142819b620cdc19c83351b8237141408b3716710c1e25383068d5b07843ea93928d530bb49a882550b2e1a960e390628cff00dc2528e008cd71a6c22e4669807a10ca333d1f70b6e08746a483ca8c3b3b44304c3f31f21178e2f18487090240ba2f1cf5908f23d6a145cfcd1ea209b480540e581ca098414590bf26250a2e352828a8803188420045db8ebe1d5c30e86ac851b1d5c146834a847708ec46045cf89524604256455f8c125d5439a44c99cba132228ec0530c99081e00d800f040e3e1214ecbbb22c60a7227cc48b1ee9131e0f6855e89831c4c6dc448d876e5692217c03d00a510ae0f68c78881300f4405440583e24a0207bc481076e03da201c11d023646521fbc3f706360c5459443f794ca0c3c53543cf8aba02b21e1d03d1d26173c80b43c188160f2a1dfd2c323b90ef601e843486fb1cd494943658d52451206ec0dd25b10d5e0be84c685170a2c4d443518b0e160c77d9494867745ec9eb938086530d7c6b44301800201e2142c68b2d61056e92892b32ed103362bb878d0865026e934842e803300f44da80cd00322a241948a8f01362a44213878d150a056c549974308422a1c142833b304a135454587430db25d445418365031e0c0219dc33b050b026c548801915120ca4547815b152610845438427150a0dec1be866882b7056c543801915120ca4547809b1522109c54284e3033203341b58285304a0df4545810f0f2a3aba142c28500322a241948a8f01362a442138a8506d6056c54384e31072218419d837d1516524c9ef843b0a361ac4246433b907e1ed441b884d007a26d40ad8a87015200645448329151e026c54880cd0fba29ec7158a83031e032a142c01915120ca4547809b1522109c542836b007a) (q (ReplayFast.packedGroup 6 0x85602186c10dd608520a6c3bb206503d67498f5f1ff23e7c81c90332056009c021814d0d82036407a46ed8c3608ba0f2c03d03c91b8601e89ce8d830eec4b54215a44e1b020f7c1ef03e247dc80441ef9d261b840f891f712fa08541639033076e07ba10ac6ed080a00440f886f70dc200349af91f70b4a40cc06f902b0b2a269c27f917b0d56238c10a46fb876e40ca37bc97d1ebd1b864be8f5f080a00340f8935f23ee40cc37086f70df639c47598d7f1d86238c58346fb84da035c46c9169104a51fc80446f7a0820b1e384897d03e24ff416386f58d1e1a1c6a746e18dc23f4c376cb3520811b860f8935f0dc2052477646e19fa640cc7498405001a00440f893bf22ba4d7c8fb913b0122120c8048f9f076e16942cc46c183c23dea35fc40b23311ae60f88c8a8d03136cb5d465d81360c0421a464f8dd63f3a168c1eb224d06960c5947881f71bac7ce402b829200ac06b869705a2069407d408381063faa147c28f2659182644e91b70ffa463211bc657046d025e3a280968bfb34642f445bb8b663d7c2dc8f510b7600cc2fe8227256e0f947aa45fd8b663d7c3998f4e8b7716cc7af85b90b433d441f98ecc8acb16f41d785e888af00f421c437981f2217c80a420b8cb212541bc800f002243c206ec0dd1ed903e680f83ed07ca0fa407c90cd1e76546407c901f07d20f948669755078a436c87c8ec50a9e082c2b28f8308ae43d424d87332209115e022854f08c65d541d380d9096e53bc3d284568acb0fa41f685191e7503e607c901f07ca401a07cd01f07da0f942b2941b01f23b2c39995191d5503e680f83e507da159401a80f9094605c406e810281f3407c7ae85b901f1163601e942681f30f941f6856522ca0f14a0d80f921c61ccca8c908888af34644b540f9a83600d422b9165074e0de423190290b1a03e488087332a32427207cc0d9004e12dc3db80f88b1b0364022951923ee076c2c684b712d653bc3d2458da20209d484e45659e2a5d542a796a5246e0e9c1e284631cde3cbc7678f371e3e009c06c84b729de1e9468c9446884b0ea421242e38aca00f4a3a8f6b28d21404171816f0ae610e404d8663278a1062171c10f1e460b8a2b2c5710a99037e1db87c481bb037c06e94748a3300f40ec44b18b22193a246c68b22a51226a399184880705c420143d5805212321b2c0bd06c90e461d88c80851b1d9414643578eca0d5a05bc0b707a904f609e8bc486df1d8c60741d783ae16342c186e703a10b8e01e8680849709cc6bd4217a54a10a4029417382e653b20e2c5412dbd06b60b290b8825f15043f240818cc6026a02dc94923ee016a03cc3912d1d016e28c805b2f4619840cb8079066a198c56081212766042cc1a89491f761e3c9429141264619cc5d7812f035a08440e282171b46020210bc2112f46198c0008673013e35c49108fc32ad6018ca0e85bb28d907169568cab24423f0c0f08451042e3e220d6c1ad255a071472f822387e63a120e2c1c503c2182422841ad961a0c7c2d0412fa07a3a4c7da8f9f1ebe50740f08f810157489c4b54079815660d44a4851900b65e8c7dd86630f1e4a148a093232812065c19a8001255a04a4a7e91f7006e44dc2c3831f2126097403c9631035a2ebcb458205025e40f474981e11f3d0816b888eee825f08147488e770dd604ba102c205038b0714775420583c21bac7c58c9f26fa015a0e2c3f3200d06b6055851900b65e8c33180011292065cc1a93232282502489b91f729fa1e3c9428335006e424c03c9631063e2ebc2d040ab8a32016cbd195930cc64dcca048197000202ac8ff92890072127c03c809a8157146402d97a3021e1e3c94281972b2660d44a48fbb0cc64dcc99183350002026c99f9289078a092c849800f21be165202dc1ad281260d48a0805b26460c7c2fe820501560cd40cb810f1e46000434040abb06a4c8c3c789492812450402d81ad063e17f4102822305c6021402b85d905ee0a8419a8001038a109c21097d92e6a122448380ab0aaa12c4328876f1e9251d43979567221e48bc9218565188d02ae7fe8b2f189230e45f880ab18d9071600081c50e9e1d441b78c4914262ac49748c7a86df015c1b78a1718762acc5f981070312029c3e7813118950dbea9a818d032226e20e2c0571ffa0dbc2aa81c485c71994171868286df31245588c7b065e1c8409888e6838b015c3b981c5164e30c46258be709b642c20e2c0570ee63ff4197872127e61d4c45987ed0df62cc40e2836f09b61f3446144b1b06a016c8a080571ffa06b4991831f0bb2502415089490002109c7158421091219745978c49187212c4636465d8ee6137437d88b327e62c9c61890b117cd17f602b85d9054225243c7833500021abc42088451a9e5f64ae686510cca198c21383931ffa1dcc37b88b3236e4fcc5f38b2718622824b828c44840b25242fe91f7040917f62fe81ad26460c7c8a0805b00ae0bdc4a49835000238ac2109223091215945f38b27154e30c450481b701223b422b2c0570ee60cbc39086b9165a273c5928a651632155c09a86cf0cba159235cc6b90962281c55280a9012204c429f871c8d73283c5568bed0a7e029c04881310e3912c625889f7152a0174054818901224aa409a44b19762015a244cb2b186a31846218bb117d5081628c85950bfa1a1c0d6914100b6) (ReplayFast.packedGroup 6 0x63c60d80a9130a0d1c40d87b30192024454e40c3984a304c20b84dd183e1394610803d13fe030c604818f0842308c2ee951b054223f42c982e117dd030e6128c13082e1394610842109ba307c08781990f2a030c06382c52a35031e6128c131846177401e89ff1642185402e80f92d6e229c3d980c7010a5a8a061c10f0332102c20780c3030d105e6098c25007a27fc20b8c210322174c61184f312d22c8429182b317dd25a66128c1318420b149ec896917120c7c5f78c010f862a724b4c5dd007a27fc3be93c9110a228c92544f39812261427945d3882e30846098c2500b630244b48c092c8a2fba20bc4170842308a20bcc13082e302498186730c2a174c6124417807a27fc6098c25082e26161588bee92eb008422a911c92e334ec0c34969861e2fba4b0c7752781256663b86b31a89255e1f6901a85c73d041dd8f3882e305c417140dd82e20372073c17101cd0a3e0b8828e8deb05c437a493b82e24392072c17101c90a6e0b8829a926f05c483243cf82e20f3a264c171099102b60b880ac903f05c440f470782e21c1a03ec17100f904e60b88138926305c4a33419d82e20672494c17128c5246e0b89398921f05c44ab490982e24e1a483c1711e2523de0b89092882b05c420a48f582e23c22475c17120c1239e0b88bf691b705c48e448d982e24c2a466c171121d23060b8891a916705c4861460f82e2183a457c171248d22a60b88eb4914b05c4833486782e2456a42bc171222d212e0b88e36908b05c4827484182e22e7241fc17126c915760b8855c907705c49ce483782e2353a413c17126c120260b89334900b05c48c947fd82e24cb2281c1710a0501360b8804c8fe305c46c2460182e218023f6c17112e11fae0b889688fab05c440447d382e240023e6c1711f491f160b88fa28f7f05c479846a382e21a8a3dbc1711e411ed60b88f0e8f4705c4402478f82e23c323b7c1711bc51db60b88ddc8ed305c46e5476782e2364a3b1c1710edd061e0b881868ebb05c49264753a72a112c69e4751807a4bca3a7c537031a4e2c8d997848e8f2f1c0478ae48e87003c3b3473f8e7e0b0c389919d2ded1cfe16191b48e6b3fe476e83f31fd51c0630b8c89163509ae134826b1ec10e6e1cd8d5b16a111be0b8846e8c9b1d7c6e8451d8c4600f428e4523ad1217742914603801e006c228450f801e143a2ddc99f2591144e2d9864c8a1f006c77a4453833224c2228d3ed12c50e5e084809a84a70c7cbf1423b8f1a04ba111c01104a604420f2c6071785077e205905e83bb0e9cb658bae8357050c11d85128337095c02b41558b763d820a4d7c11605037e02d82cc8057076c06f802b1dd6504c956803303364fe41cb402b81be00ac0ed81ab2b5647dc04281490336055481e85b325c603bc11081b10002003c02996a33056180c5d794b700b64fba0aac02b03b647dc1f9920a8293037c01581db23ee482ca5f921081bf00ac0ed91f72416078406f850f29863e7c39a81db01be079428740df8056076c0f080df0e0205247689413255a3e7c399819a8293037c380802b03b647dc90581dd118e20a43df81e107e60f9c1f88f9f1f2a3e6c2d994bf0c4206c40cd800f22da544c0aa40df8056076c8fb920b0b3e07842db93450c3611440ef8f970446066c0a480df2d15088e114920e83bf00ac0ed85b70c3611448fb920b03c21a7c1f88f9b092e5c2a0eec1dd0a1e1204b4541dd83b644dc380847f2d1506ae0f181dd1f3905562299028805705c474881db1cee077cad5802b1d2a4fe40198451268a003c8fb8e8502aa3a4c07783e707e23a24747868d0d0a5fbc90b936082ab3a440ed802b1d2a4fe4019822308a100ae0ed8e9123ee3a1439f850f02aa00cc228802b07e63a4a015c1711d221cfc287815500661144008800f03b639dc0ef95ab23ee3a1424592e3297e03bc110819b1cfa09d40158e7f051a0f9c1f88e891d1e1a343428e0482ab076c73b8e9123ee3a1424581a1036206ac2c285b31d261d0c72f821f1cfa18641f283ef1d123a3ca0f86bf1d163a1c34a81548e87076c0d885b31d26088e8fb82228e7f076c74891f71d0a530c74981e50e6b0fcc22841e583ca53f2380ce950e023e82100c021040206ca1a8c1eb06a206c2393c1710b521a2c8be965d0c3e3774a2946ad8dd63d82354c1ed249d128e0fd908482af14ac38f81330316206c40a87c71022226c0ab92db07da1cfa19bca77011e2c5211dc1fb05da05dc11d43238b7e1ab212bc6a904ad0a0605389a284c71994a9e4081810210e2120c00d002a264a0dec5b9222105f625b872682e305c42a781710b72090419191fd1bce35dc0be83f51bb105f60b884a327f905c63a187471b6205c46e181df0bb206d43e981f302fa37b439a9415050105f66e3802d02e2370c3a3859f1b6206f447a8dc11132098ca39882702fa0db219ac093012200620b8c03d0e8e176419b833502e21d3c1a187d327de0c8c6e2474f974e371a3a3cddf02e2371c5d38d7707ce37343a2c6212fb91d0e0b88d768e6b371ca748323174d1cbe01e8a2682e305c49fe4727a872501a34dc69b2101156e7639103077643ea07ac54f28161ee40f7849b094e118c81991f703b65d347af8e93207a3e7c81c80f52056010c17b951901b2156c0a5913a8ab7009c2ad40f581ea40f237bc4a70d85)))) (q (q (ReplayFast.packedGroup 6 0x389c72883a700de37bc23f858910421e5c272447b874e01bc6f783c50792389c72c8e51284216f42ce86eb0f2e22542fe43d18aae155423d883107a21c1c71243d18aaa1544375942109ce0f4470e447b8aaa154442e886d2ec2139c3758e4688d315542a884e8850b0a141d38def0aae155427684f31b920f247128e4f1ae601141c2883110ba21b41f68e350a3a16c4231846908f65dec72386591ca516c61e497611c8e082c1fa8e528a3b393c2aa85512efa13a2279c3c5078e3842276c28509da0f146e444ed9bde0a146eb86eb074e15542a884ed1bfe13cc273886910b20fb4bb08e191c3a082c1fa8e2089e737bc234847b1c3a388410583ed1c3113b66eb86eb074e15542a884ec850b37bc037828508c200b41d3806f1bde1624410879707e6389c272c3871ae9118603783c709ca11841f98e5889cb01bc6f7828588fe0a12230cdef005a01bc272828587e63942037d4131af213cc142806f0c4211742d9864888bb155c2a8800108ba10742138093149901be03785f507ce373a200c47f09c901be2d88285074e13cc6f785570aa20f141e4806f0ca61884200868d083a109c6f08dd726fe1182037c3c9078a16c41d385550aa2179470f8e250dd61c2c2738869105601bc28e8dbe8e17118c24192131b3d17962ab85550bca5084383c385008a35ca2f2c831105e1e5c4368843112a01bc6eb8de10b7a16742d885550aa21bac27385e508c6120c3399213294a3652329c5550aa238d470c8e2d0dd65084418886d09ce118c24192131b4117d614283a709e6155c2aa85b30bea0f1c6b08dff008a0e1441788430d1652948cb8dbd00de380a2face09282635f414284f31bde384437592a5050a13cc2a885f506861c4c5f0809314b917d62798ea4850b17d414246519c12181e1d88d608a03383c1c24285aeaa0a1427994131bde360c701802d1c5a11fc28084e58aaa154427245f5a8265d546bc83e71b911406bd68e34850b188427982851bde16cc3248de11bae1a34375937f0a020eec6ae45d38b4a162445688230afa225a2aec3f11c960ea47104485890a4eb2280c5570aa2340c2108d1c85370ed4725422d8aba0a6c282895b0a02175411644f3a82637bc01e80531af213cc6eb45938f765082279c5550aa25d546e4802d08fe0f9c6e787451bc213961da90f30b1112eeba980d90f3511762ab85510002109c20e805317950e7e42e9752870f155c2aa8045075a0e121b3c41f00a508b69da870683d347fc99f81990f12140cba141e591fa57ac93641d3831e2e620afd2bf2f4904b61168ce0822f1e3434840eb8c020e7a063c1891829030e20d83c715f102de41f937e80b31abcbb44055816e00f44ff805905420b24604818f00aa0cfc17b80c280ab0154609803d13fe02dc02c82cb1642017440d87b30b1e2a72061c0b700b22fbc1648c09153a0c3402a8c13007a27fc1658b2100ba3a0a02cc0b7228230243bc803d13fe063c02c805518262c8402e80c30bb2031c1a38817251607a2063c0591812139459040c380aa01645f78c091642304c05b82af018652b461185e11fc9030e38986d52e15016602c8b89007a27fc0618c21018e308c4a4842118124a7c60d40c7816e5d0c28d8b8900aa304c01e89ff153a027c047831d1e2e031c45385d92495031e3899251208d030e02c8b89007a27fc06180eb1845030e02a8c1300b22e2405b86071292302418992c709b252b436c8c1e80b302dc02c81e51845016654e80b72282031c60440558186308c05b91411812015416582c316422fe45f78059183e499c46f86d926ba0e540e988b10055016601e89ff031e1e0c1508347102e4a1c05b95ff278e30040da802b0bb21c0c38585f50b2619443b140558186308c05b914118121e0c09680551642257c0d3836702be2fbc0da942d17f20a8c46f805880ab030c61180b7228230243c181db00aa00ac0da9563022e139402ccc1f007a27fc05b91411812063c1a38fdb1fc2205c25b92871fbe4f1c22e84ba80ab00f44ff80b7228230240c780c3025a014c61183a70bb20f1c1e484e529a2164c7408fe71fb63f64329805500b20e1c2d1837e89cb0abc5f744bb9f5e2fe2170d5630055057e7008fae825b2e240618c23007a27fc0968c210836306c054865526ce2a72096c0c3184600f44ff8b8901d704b454e40c3816e00f44ff8605084e30840c88777083a306c2998389110a1ec40618b8901264f2a061c03d13fe06443bb85330712222c40e80b70f0e016c60480c30e2a3ae436d8b2111122fe2061c2a11c9902de05b80eb181102ee88883ca816f02dc06180bb084e3082075c05b016f02dc60480eb184202ee05d8e4c81d700f44ff80b71812063c6118c2501d6306c4c2815e81d7106c06140c7807a32244ff40bb930a309205bcc23184a030c05b841b18363ca432a82a105760b145fc8bef10ee2c8205bcc230186309401e89ff184206440638b210bbe0b8415082bb2a6a2fe45f78c1f0176306c9ae8765016d02ee36785df097603ac45040b78576499c0e9810f016e02ec93040b7871a524c36e810f032e04848fd80e3016e105e01b802085c3309461180c71642177c01e89ff0322065c5f782b32a6a46b460f40c7984a0b140cb91ad183e136c36195af2069030e06380c300b619a2063cc25018630243bf803d13fe) (ReplayFast.packedGroup 6 0x13240b6840b0aee026a211c2a51af215542a884231a220fc414d8e52884700046bc85570aaa1084211444988b201ba207c5af0d1a19121dcc06f0c4216bc41f864483bf01bc22483b90842112c22c806f089210341dc85710f6e5f6c25281df1322103a1dcc44900de5f6c25282a51af2154c2aa8551099e351c69b83b907e60f4c688841d22fa1442267c449081601bcbed94928893077c03784a52fb61124a4983928893112403782a51af2026c1e383f3081e188422e917c88931c5c04382a51af215cc2b88601100a085c47183f3081f35e4152802d1c9237c47288e590892119c953858887270a946bc85570aaa0e4c690836b09ce33f21dcc5550aa20dac69b41df854a35e403785550aa2448ca7981df0772133cbed84f51c02003c20784f90816106c9da8d3707e6144672484671ca113e61ef85852121103e03797db0aae15542078fb919f9103e03797db0aa615542a8840f08164ed46878d110a0e15cc85544cf80de448ca7981df0aa6155427c84cf27ae17942888d0e899f01bc89194f30772133a27cc1df00de448ca7983b91c02003c27c866b305615761528d7907e60fc472a44f98aa615542a893d70bca102c20d861e877301bc2ab85530aaa1544252849f27ae3ee46a38d270836343a0efc06f22460a941b48d79074e13e41dc849f1f72077c2ae43b9889601bc15286a10d8e01bc2d785a91cb20ee46ba461fa76a351a2f2c5570aa615547dc8d26899f133c0078e00899f1a8489192310dca04642f2840b099d179604d83df2f1e2292288c40b276913e61d386a122461294bed8991175e3ee40ef444b9af20fcc152441f8aa6154457e8091007a29621b8c30702490a966e482a5074e5d521b3c7550ea50a966bc85e506e20a9427c8d9d06ce106c21484270aae112c4e18aef0126107c00c444b8aae025404889ed149e107e029976e86cf155c2a9855106ce34b4576814b1c1a1534704844b2eba381a1b3c41f083a154428889c715fe024c1b380188a23107420f8551012a02443f98a5b06cf0d9cbb744f9854a35e42aa855109ce2bec1c9841f0122295a273c5570aaa10a420d842395d2024452442a59af2155c2aa8551054a344467e8423147e024456f42a58bca0dc46ce8d7900de155c2a882a51c1a052c56d8ae308420fac1fa8e031c2611662d79418854b17941b88d9d1af211642b985711c1211ec01e85570aa6139c0488adb15c20a9456e44e78aae154c5208a3d14760a9623582a50a06381a23dc5570aa615045708cff0846024452044599af215445718091007a290a152c06f08d6381c34f84ff08f6384c2d7945112820a9422c43718bca0dc21ccc4c90d7a4d221b8c06f1af20dc41e283c90a9e118c24d83991ab235946b597590b610e661cc839f1c3e1396bae8e1c873f13e42008831073e39021ccc06f0b6a154c2aa85511b4e367c6d68da509f252a4418869310da5e4c273437588fa10021b8c06f0b6a154c2aa925106e20dd485a846300220e642728d591b5236946d385111b361a84a71825f27ae3ee468745118aae154c06d97731b3e217c1f58da089cb052c725975d1c850e6603792510b6a155c2a985550aa22b6c5718adf15c213941cc885f0a2117f61e283068bcb37247a2806e8b63508427c8d728b2715e4bcb886888931a6406d84488b130ed42cf836c892b0ed42cf97652ea511862cf83b529ae0db21d5c3ab07c7164c71143d1810e15c43b142858c3e1db2037c2851af20f8c03784630a9d01be1f1854f1bae0f8c1e884950b120f8c2d88def08c201bc71087311c4d16261f18f4900de39647278e5307d238d442f8e25080235ca1e8c3e31e9201bc6f7858907a2396439995191bf50f461f18def0aa615541e88e410d2a52a42d88e1e87a30f8c7a48def07760f442d8c3c522e516266f783e300de35d439995191abd13e62ab85552e9d0f8e01e84f900de19642c485b10bca0fbc40583e31c71179627c86590b1200f42d8806f1caa0f944058e308b6313e432c85e51bde1c1c2d8806f0bfa392a383c06f1b520fbc6d74659850a35f40378e1309f238341f48e0300ee00f4019809c8bcb358427c85e51add17f61f78e508bcb01bc1f78d748b130a140378d8f07de363227cc4f91b9114766d783e51b4113e62c48def0a3a35b401485fd1b4e179432c976309f2390441084ff0f2e46f41c3840b1c3d19661d383ad0772387c2fa8e4e8bfb35b4014806f1ca219641d383ad0772387c72785c907ca38b4405840b01a217f232ccdef2ec6060c7204653805200bc6ac4649874e0edc1d48d731aca102c2e485fd8e2e1fc22fac40b11c61c5c04d85730c0114766f78d5d08fe1472280c5570aaa15441d484e910d221b43cb88250a0117960378e5107ca38b22c4c2850b1235f22d8c48b0a3b15542a8851c8b130a146c482851bde15542a8847f1aae1476a3f83b729ad0e760719510850b0e741f9828489e70edc6b344ed893a5b32142c2851b9113969d687570fb111ee1f683f31c0511862aa8551075e1bac87b94208803155c2aa855107625d7a1cec06f073a384c142c2852ea90e76142806f1bde00b4728847f08020f9c72c8e3908c2389c1ce8d751c920edcbb144619bde11fc2aa85510752535c2c4439d8aae154c2e4840b1aea0e741db8cff089633ea142c06f050a11ec709802d08c2)) (q (ReplayFast.packedGroup 6 0x4a22049cdc9005a03440374089800a00b40378093011236746cf80d18b6a030e1e291648127024c6cc802d00de127cb004093811236943298d59076e15542a8846709d2154c2aa886910da216441284410af60db2044c519005900160378555000a030c04980891c8235ac72380d106b636940ed9136811303740a580e7018602241bd83cb02d9039e0498653018602241bd8baf0b621e5c41080e70b3e0db4091822d1b4d039e06180e68297024c32980c301120dec5d785b10f2e20840378463092e0db42cf80e79c9e36b46b983751ca50376037869f093e48c41bd88df0d85034604985570aaa15441d4848109d2164c28040c380de034434f80dd01861a2ca2b893f0b525c0c14285968187030c6f440dd818637a421797ac81a300146e940c38112034423180c31c1210046b040c38b460fbc23180c3000a01bc06e865306da20843cb83871ad6125c6b740dd80de129424f8e4281a3024c00283e501a20fbc0b840d187ca168c3188005005a0e1c3cb882107de03447208e292a2e01dc3a88da481a303742e583870f2e208403785a9005a1a7c0a585972a2e034407381830a390346037869f005a38c46d480770c5200c491893ff25e625d428680d10099037601480c3070e1e5c410836d106a1eac016806f01ba052ca8b821701ce077a10bc3870f2e2084a8b88350f5601bc28e8db50d8a0f546f940dd870e1e5c4108005005a01bc7208e432a2e03746d241df9b5236dc36283d503bd05c60168d6b1ade039c6b3416d805a01bc0738170829700b472580e71c59030e04484590ca1024e6e4808980de16d4002802d2222118c24d83591c810016016806f08760224002941b0b6a392c7a291651b4e0e9c238839f1ad9001604480051c110226002802d00de024c231846508d602247a280dd1c19024e00285550aa2024c42d886b0186181c27440c38126216c416802d00de16d47a49165074e16c2049c00500de155c2a985552ea6110c22080070afa0e2c418886d08d20e9c1d883af01260c1c6b04093805a36747a48dac811300b40378deb1b3900162ab85530aaa022423383a90126110c22080050295024e2ab855510b62174416882507060e142bc8e0e811300b4037808908ea11b46d380dd1c95022604488210f2e024a044c5530aaa0a6c2218441000a15ec1b683ad1ad900b6152816d0186085c044802d1b4e11d4ba9829b90b620b4049c3871ad900b604480c3042e35e4152802d0aae154c2aa84670752024c22184410297001c2bd837f0709024e15280c3042e0ea404484671af200b42ab855510b62174416882526760e0a044c0c3042e01bc049814b011215cc14d816d054a3694720848106b310046b540c38126052c04485730ae205b4152836908161c5c04386010fd6030c402421780de024c0a580890ae60a6c0b68d79054a00b46cf8e1f042e387424084951c490a6e27f8c6b103d085e152816d1b3e120414d8093011235e403785a906b2109c214821707e6389a1acc089029635e42a9835908f6341a1acc0890296024c03785550a8213fc1cc8d048537024c0a580890ae60a941da8648829735e4152816d02960fc46d4414b8296024c044806f084e10a42ae821780a624aa0a5c14b01260224152806f0aae085c2ae8621081e0a6c7258e53076a0eac710840b20be4a8c3ec8cfa85370a941f88d78842f024c3a2855c82970a940a58217045b121c7254217829605b46d3414b82da0a94091c48108f236a2049c4231bae0a946bc83e7054a35e422480890296024c2a082a50aae085c09184f319f5048e044821700de16bc0b68573054a0da42108903120e0d5c091409381120a946bc806f0aa6155411683e707e638e42d780931a6a20fca2a86d9120d024e6bc82a505360f9c1f98e39011201bc10b8727012611ea14dcd79054a0f9c716422d9af20a941f3814b82da0a941c98da08113022420f8d78811302240a582a51af201bc2aa855107ce0fcc0488095053600042648a570fe61074116844b14850a6e6bc808901220a941f9814b02da0da403785550aa200f42648a5708720e9c255838d077236bc71384ff07a65e0c1f18a511cb216a42424093876a38d2044c551011200f44e340899af20a942a883f30aae2bb4489855515f6052c0b6802d06d20d64060809301121fcc14d8439077212ac1c684ff1b5e39247139783097601146ba429b9af20a941f983e70aa2155c576855515f6052c037841d15c6112c116c6630b5e1a3434586410459052e1528d790aa2117400084c9083a052c57183f10aba0a6c3458e528297052c6bc44c98aae154457680911499117622e821100de108c495855c88bb00f46bc855108721fcc029855c829711740a58dda88bb05b46cc44598752375a225ce390816389c1d48e5087271204716416d82da0e4c225854d0845112e0b6845d00dd0e4e6bc85570aa600f42258393149602445754393807a05b41c9842707710e4e037816d0992112c22c83928993129424f8543025d112e0b6806f08961176252842288b31b0c0f4c6d903d1112e210816d054a35e403783e707e6416471c444987e638e2211c2a51af20f9c1f88e3087730a946bc83e707e612ac71c41df9bea11e46fb416d83be05b42ae43678fb21d5c1b3416d83be35e403785af0c42103c1dc849f089211743458423099a) (q (ReplayFast.packedGroup 6 0x139c5c187210612063427244e794f211145a7813106121ddc00090b913bd11162228b2314f200f44ef80a7273d11162b08f6314f22adc2228b5a89cb14ccb1c44cf94f200f45c18b5b1912277a266c8191146204c8db87830cae0ea64619353233d0dc61d483710e251326205809b0e2e021c2b985710c02201225dc31f27b112ae31c8960894f129c64b8c5d054e33e2253c979126512560c5818f1371121624289a6890f189c315876e8717479c1c5448588d61652241c54d134d10ce2198d1288fb581447b42ef8be2529a142c40d0509080e10182ee88f7199433086631d46437a23cd1df08ad11d61ed86e307b911c633286632b450d1612897548027157c00943058ef20d143e842d780123b82124c72104920c1416b446f877612e2236c773116a1cf200fc7211156007a235d14f0c5a23d21eac3d528fd08561dd821488d30eec7bd4465923e50a2230c69f2e150f5641487ab07a91176086951e88b719ec8e3858e840f006c103826088b340f482086eb2065112e36195b11ec111264678976888700f40ec8124888302041e5443388663a721e8c41b07a110ce1d3940517f507b60f697f8885314fc514898d0fd1108e43e94c107ba3d1c7b3818686cf15041b342098b1616141044243837e54cc9ad935924aa1d940fd8242833b067439687be8487090c47592fc883f1e3c104441387925d52207c18f12390ea62d593d2808f011c1d887f512d50e5e24190c4872303e488142df8ec60b7c3df438b8f1e1fac1e542d987223fc2128c03d09550826309855f0c19072e0e580370249072e2af9280816f49ac36840498cca1e1c009855f0bde17ec0e582091b0e02dc36d8f110cb62b2431586d1240a25bc0244209802617bc2af86650ede094471582bd0d0618ac10442518026157c8ae80130cca1dbc381865b03961a2c018855f0f0e6024315895123ee4a4c41d4209802617bc2fd86650ede256c8ac86050f0e239c1cb41cb802617ec30285ef0abe1e1c33282090542456438187090ede196c4ad82510d0618ac4a888e70d46432c02d8325028647dc949924319e2072a128c2c30413004c2fd87870cca02dc36d8f1115921a7436340b7802617ec2f7855f0cca1a0c46082d9255e07fc10440138f0e199494280b704a219943c3928507161c4c3db801302de4f9a1c5c2510cca1e1c94285b310823dbc16583a884a31e1c942840f28b61e1c3f292850716026c1108250881f1e1c942858b091a0b2c02d858326fe1b5c7b8866522a251f4252838b1de6432c20788cd07024baa207c12f0a0a451404d40b7816e162c3118f770d060b2c3c39285016e5e6c38940b78f0e16cc05b4401a6ee3ee42818fc50c6a391498343ef862a22e21f3c5492d922e3a1f1ca230a510ee62879812875f160c2c586a487575eac8a1856487531e1c34886830c461aec9bf42098f0e17ec2f7846f0d0619343158208874b0dacae3439f8a7e159c89440a186565b74050800113d60bea050c64b014100b637f88a500590e6634b826d2d190776baa81dc85a73ec41d285d105a50e4ebaa8bae8717000402986050a8d0e1e9c49214870b0b2c01e843306c6257c3058d8124e23d1402783ca87071d2cb4f437f89b65bba1bac2472f110d6e04881d286b320cc8044343894e2e92160d68329ce33120bec5bd02f908560f082148177118c4579242806300c4a09855f20ae0b2c018d41326be1e1c348955d28261e1c9af86910cc657ec32f937312ca151c0188001284e0ce4209802b0e1a1aec05d92c5175e29b45ae8b2b01e6052a14dc54b245502ee1e585b5017502762f18f5108fa400a040c00128ea027c1e2808106860f1c018892f0066089c04e93732d9201c403986d105e602b414d81b10b0e0984152c05b20f50a6e000892f013e089cb648033013a01cc1798077010a0a6c4a4814285373fe4a1d91ce815b07acab14081824a00040ec40318002020401880ad083a509c04e980700e201cc3b496f2815b00040408787054a02b42af868706720a6a056c78700020204056833929590a961e28f490bfa1c34056d4270159020615294130f0e02041e3813795e21a42040d41312ca000404084212c9d0206a098965054a1e1c0008081026e4f942fd8f4905361c243b784b312b6152214dc787022a0a6c028875f10890a96152800128e90a963c382c1054a17bc2fd83c70d0e5014056876312b61f148ff42a58582504c3c3835928261e1c348841d0582601c27d97c3074a109c3c382a50ec247fc7b5920326010d66a7d869085830004a1342a5914a1afa106c20d076e0ed4764420da1a60eec75940ad8ebe1b6405642098412083214dc5fb0abe1e1c08a87110fda2d7a142c76312b622ca116c78d0a82215a10bc3eb07ea3afa0efd12f2ddd001600287d6830700144014171800a1f3a0b4c00502d105b6002888c82973d447aa83e51ebd04468a58110824716f47c940e7807a27c206ec98702ca116a049c09315c614f468440938a5e5172044c4671fe101be160834a805b16a43db8596800b375c016806f0aaa15440448005005e120404980dd01ce35cc1db80331c2e00ac2748dbb10e2010ca2140e781ba00b4037803303e24fe206ed0bb0111024e0448005090200bc2aa855108c100160448005005a01bc0498dff0b6a00d48b297cf074e126c27240d1832e) (ReplayFast.packedGroup 6 0x6ba12dc3b10b021562109c34d056e0d62062c2130fa5007e53b82a516e200f44ee8189018a025412d8b4d003e2dfc29888d7110246c42688b32803f031404a801f3022031404a801f16b20bfc5bb86cd054a2dc426b8f7c84b70bfc5bb80c5012a1b341528b7109ae00f44ee818916661ad412d801f16b20c34158948284b7031404a82a516e22ccc35a80f305fe2ddc26b803d13ba06245bf853111ae220c431848f087610f4bc58b7a818b2ccc12d82a516e20bfc5bb835116fe134c062833716f610ecbc5425b854a2dc417f8b7706a22dfc2698531169a2ccc079825b22822d621a8c351003e2d64126956886a35d0c599801f16b20c341528b7101e6146c01e837513b90bfe1528b7105fe066400f8b590a7a0c541a89751087646b4150957d1666205c40d80f30d6e218c3e3892709220fcc0ac435185fe007c5ac8095301e0d4401e89dd05fe007c5ac82a516e214f418a8375aafa4a5c40d4351854a2dc40798b3285ff2ccc5bf8777054a2dc4298810f007a27740c4831b05fe0254ba888df08760dec19b84df16c65e045b580a92a0a4e2c3a58881113615a219bc7c12f9a246217fc2a516e203cc18d8531007a27740c488d7110246c48bb42a5854a2dfc53b803d13ba14bc59942ef863e1e2a174c53709cd0a961c18a77003e0a945bd854105d10a9601e89dd16b20c5409982a485d32ccc01e89dd0122007c5ac83152e860254158957d1e2e206a00fc03d13ba007c0028337228202541748773013e192c3388383131e3cf42a08b7a85d32dc48a08095003e001459980f32b51007e8ef8791007a27740c482f7063e2ccc5a69141012a5f045a082bb021a1f94920851b01e2007a152cb590ef20e0cbbb426187ae10d212dd26523663de2109c25b08c224a20cec213084e0672109c2130412157c2d6819d2e2a477c92e42138abe5f64b8f8405033a4d7c35c80110f1a1e3c130868b21c106762af91f7033a1a2c30286f50602083e2a68212833b1014007855f26be0674b8f82a50d1608bc243820f0d0e0d42152c19d0d72171c1048405001e157c9af842b0b5a5c7c345868f045e107c10782e905490676b8f855f0cca0124345868f05de082420285ad0d724d7c0089715083e171c11797ff033a4972177c41d06ea0f24000865d0d1e1a2c332971f0abe07bc4be935f045e07fc0fd914f05de1a8c921805b05fe3bfa1bac66500921a3c41b43518e06196a19ac5c913a502267f980891fd50cc62e494608643171ca3042718d5e1bbc138427b86a200349e14005803200145e9803d13e609ec5ec833506422f7c29980c5035a1d3c5ee82f713162ed2190d529007a27cc0028411066a06245e9832108362f3405480c90f5e46c40ac80f3173d0c8601e89f3000a027c19a8bd304f62f645e384d51dcd001601e89f30a8e2f8c3b9800506422ef4aaf881b0032042629f898c800b151c5f1803d13e6150c00c818904f62f64ab3833517ba04cc1ba88ff17520cc4083873b000a2f345c6841b0211151e01e89f30a860064ba1854117ba0cd448697371779150e01e8019173e2f7c29789f285730ae42c7427b807a27cc2a38bdf003209ec5e9836717ba150c5de83351219150e2a38bdf04f62f4c1b38bdd00325bb45f193f106eb00f44f9818901e257945cf427b8a8e2f7c0cc92890a8e2f7c13d8f29058a53f213dc03d13e62ef413d8be32e861cfc5d48b9f0a3600640c4830f05460cfc40d83351e2d09ee5de803d13e600640c483210a7a44a43588817060a1fe45ee8543173e0cac07982b106ea09ea2a3c019007a27cc2978b9e8a8700645de877903162ed44708b9e8a67118c2b0854c8a5f0c6c0d6428383c6078414145298a662efa293c189012212aa28ec2b50bbe232c1a3874d28f50e0e01e851d2882146c29f8527070629ca28ec5390a7e29c21c1d22b136629ac0c797430476025453b863914d629941fb83830bd9144615d8f288a0b44a443a92dc835b1ddc0d6939e8a070a2401545018a7e55f418a8c5e89f3250c27c44fb886a595c21c44f99cda3ac476344f589b643b4929868089e727540db89fa89d309d47a5426b84d62eb214bc29722e913963458eb68963350469194d119cd127e9a686b32a86347224cc2cb1b0111162c38444851f1dec73c411f8216047a0bac175051d11c636e84b084071cac101439d89320e72111c01b044505de2d686a880fb05dc03e4461800211c21d7c49f08c105ee15f83ae82d722940bd407d82d601f2267c53f285d11162c886a127ed08964fa82a713c9025653c803d13be139458b8225170618f404a831d0a7e1dd42678f1716e6233cad68056844b139458b8a79012a08942228b81000238ac4ef8b2303124c843d787e7145113962228b81044a00f402d89df14f22e0c0c4877500ae0c6c2678b7311c25f245a744cf8eea11145c08a79007a277c0c482250f2204bc5be863912ba4362112c225099d0e7e31c853906233cccb4f422594f22d6c1888b1709ca199429f800112ba0c543bc844517021e341cf890d16ea03c45be8b4f03f64bac8c192050172089497e44e5800225745ad83150ef2277c97a8b2286232d6c00089df031e329c40d808f062214fc78b4445888a2c5c2b08f6314f213945c1800113be139e317938b02ca266444044e594f2111458b831d2431111653c8445169e))))) (q (q (q (ReplayFast.packedGroup 6 0x12404d8f2901410c0e34581cd07950136026842f2eaa1392026c04d0d1610bc1149755039a0c0c7418fed1fd63fdc014859f08e63fca181c42f00920d3c3d0404d885e5d5411586410c86012408a86850d1a026c7ec905d0ae62e5c8df9729010e013418181c8829f053c63842b7814e02a4608414f809205ec0a741cd870652ec34686850c8210bc32181cd0baa014496f894f079e1a9c77841cd839a1a2c15b41cd885e19043218049039a04549938383809204921bed51d0649088611094a486e311fc27742efa856049417783c906e1005e00d8017089d0dd6a158375284a04921bac713094216d42654243848631c21b1cc51191e5f0466f4359826205a21a8cacf15ce23bc562434d84525b421a5c58503610ce619281431e9d0c8e2fb929285cf0f6c1ee8585257905ae0b582e6863b0e9c2648bae851f182414741199f724c1c08c8970862f0fb475d430ba89a3c9c1ed82e722cd0c1e2e6852885fb03e4abf42ef9e8a1c4a172c03d2ed50b0601b914a856f01240f942778abe1102122c0a712fd079e85b827304ce3d2a0ddc687081a19a20dcc1fb26dd00360068015002e49ac29641ab858e04920bac30706f9047e31c8c3e8197063c0c589c8811700f419c401d807a51d2001c08f2282000c6648af518ea339c17e8813100e04c49e88249048e3ebc6514003823e29448a0808f0006015400e80a91a4606ac69b8ce7031e2bd463a830d259e205c94387f902ea328c1518245278d0076673818f011e2bd463a830d259e206c42a87b3102e4a1c3fc87830dd2261c97880cb17a2022c0ba8ca305464d542588d23003a49b42cd837b2212237c0f093c71a6d05d663a830d1f5e0b0cb788247024a2dbc07882af04ed000e57a83a7059e339c3c18a51031e1ba432b80a7130e31d418692ed259e247440d88130b361ecc8db80030ada0c8c4614003831e24742cd80a70cae1e0c15193a3259652cc30c81e1037606e400185e8823f023c8a08ce714a2342408f817500aa31d41658af5061a133496b41759a12047c0478a512282339c3c1818f02ea2f4463a830b259e206c3e38af5186e261c0b28151036f03c44af4175a6aa10da08fc08f2282339c3c18a51031e2dbc48285e120aa017402a8d2326da06d40f382af18e903be8549232813f478c08f408f811e450404f408f95ee00f4529808f000a05d4214408f9a8a027c63b8af712b21b0c0478ab719961f0cbe08d410a223292047cc77013e065c047801f056603bc15d8fe881df015457b8c77063603bc04f808f003e3294be081b719960c7c0a087fd1f5903be69f809f15ee00f452980ef1a820adc17492e917a60bbc66542b795ee31dc4ac931c81df0a6c04fc03d011e007c674809f14a62bdc0c48c77061a0abc06ad42f067d027e29f8af6811f027c07780d515ee14fc01e8a53013e0014469881b15ee0c740478f1681df2bdc002803d14a60ba46a040eb8a6a0aa206ad30319d1027e04f8ce915ee00f452993032fc6350418f92e91995027e57b803d14a6027c15080eb01aa34e418a877901de206caaf40efaea210ec36c8af7110e2044b3b8d3f062e2bdc9c58d4081ab027c07582a1007a294c0778d410f0a035440d8887056e342c24c8c7705463294222970a856f13649e440d595ee00f452980d52abd03be04f80eb212a32941518c76813f0cf401e8a53058234e41728d450d9a0adc40b881b250e221c077834b014e027c02a40ef9a82136c077434b85ca351415b8817250e206c1608d39065a00f45298af70312203c652810726d605a412381310266332c69f936f066f0874bc442e585ca35040cc82cb12be49ac49842c195ee0b0416597510db210ec17289811a8234fc18bc36303d10b9610c8af6858300f45298af7031235143bf82b71036221c16081991a8214d41c442c198ee2bdc18a928901e2351415b88170ff21acc13e42b78efe2bdcaf38c768553064447241ab821e5e020bac31718ed03be4808d4081d735141588c76813f00f452981670152027c6928ca508620aa206ac30d18ed027e05380a900aa1a24692405392361222024c053085e0122029c09f0093012406a8052813f5d341ec40538c9610bcbaa80ee80930124a0b864b00934b8c01e805301aa0adc02d82a1007a1a2c1a580eb0cc6108434681750056012416688270512027c03c82c10356558a024c2c3009249fa0bac3f70582422a075c2b724061a2c19b86430c82035402d809b0332057c0909289263e254c024817501d61f54172434b81aa52fa19bd2e301ab1a3416580d50d0a209a06ac6850abe035417fd7551d6d0b067418ff707763fca06ac55f05960afc0ed82b700b619cc150803d0f42027c8bd834b1586004406a801b002e5c8c921914904523fec7418ff71e9e3fac6868b110b3a492450d849e813f1e84160832b013e2eb422f8edc85831e84160805718a2283455592e5092a50bcb2142c184522eb215bc05b007a047408d893b0d1a1a1415b87a129860afc1658489104e19cc345932703b60bfc1a883371fe60d341604351ad463fdc1a6c90f305e1b2a19bc1db264e19cc19b94bd1fd50cde1f8833717b63fec81d890f08d61b2a19bcb11297a3a0a17fcedf1dd6397c7738b111ddd0ade99384e4839b558c89392df039a3ee204ec5e3013a4012152c5b70c3506be8bd87ff2b06) (ReplayFast.packedGroup 6 0x24456e4173831e1e343f2823b0a360c140848ae082a304245554103829e0b0c1508103007a290c5718d1d18ce069418684ce829f000419e81510dd22d943bf8103007a053c0b9415182a2040c0ba80c18f0e03020bac10d02e90546081803d0db604340b9815102eb49c468e4173821a49c452141518efe000419e86db16ca040c0a7c14f08422b8c04881d302ca0494078961918cd053e08692710135040e19e85610002090c1f78e4d055e2aaa060c715159205d40924093831e03040bd809319f9030656f83611555024e1b08c6080432b9c0bd8d028003024c3c6814f025e17fc28d815100021de401089c101822902010c04d0abe024c21093730bfe053c11696c92eaa04ec0818151067a008415b81d3010a16520a7c093009a157c9b996c90276054419e8001029e015451e921f13562b720a7c093009a157c08b95932eaa4dccb64813b0842040c0a8833d004200043bc814f138228fc0c58315148e058635886cd09ae520a0a7c2b703a60214048905b0255024e0a88103067a00842af8161231e206c44388d5009a4dcc3ef809325ee08640a7416195c60c9c0a88103067a131c01080011486063c1a3881b18ce0c344c640c9856e03220a8c001129228cc0508173129233540b0842119a631440008a330a722b3c3d0809102a205ea0b9c949009a05843c68393180e1084669823b19b2213c56741619292336c0b08103269a157c026937302e61b0c292903482e7008466d8001146606449a68cdf1c5e335c62881c70f42337c0b9871f25ee33620e3c51b2aea147a0b0c949000228cc65a816119b64ba45674173acd24c6a0b0c949020632d41b193ef0042066415f837d1fad05463d780f32b29040e476855f01c701349b9407d80fa450403e8ae5007a291466e827b0163133c894407d95ca01f468f8c690162023c57280f301c60544ad48bc681c7346c634803d148a02c40478d1f15ca058444091b10a62038c07984d119860c6c0ac84bb0e8d038e57282a10206346c0718cdd01625f9404740e3807a291407181031a360bdc15080b1011e0b244c18d1e8207040c0b982c919b905ce071810315ca0bdc150818b067e206c01e9743148a146c4c641038162023c68f8c690d6a1b0c0818ae501e600f42258a4508061d1c777410395ca054403ec07d19b9038e5728c69063602c40478c6901e63d3c01b810306e6038c04440b18162115a06ec52b018102c606e80b1038d03760588d1715ca5d0c28d80c119ba00f40b980dc8183062c4868505062a0fb498740b181621504ba1956704f23372058c0b1018210e213dc2f70f16445213cc07d15c9095601e971284872d845a8948116124bfa119c0330809088e1dd85f2840f122c3de41d983d609ea0e6c04d0c9501f603e8d1b039a22e203ec07d039b0c34634407dac5600f4522809125ea305c0e6801f0ac20cf403e803d148a0244b15818b03b2059428041d9807a0d6c52241cd807a2914b158d1f056a07340b2835a839b00f45228091031614020bdc091174105460e3817b02a1071e68b8ae51a3e00f45228c690ee60c6c3598091018d05ee01e8173812229120a8c15102625f246614151807a29140c49567011e054460b8ab71e52330c1508c6911c20c643b98c9d057a347a0a8c03d148a029cab3808f2df2062463480f30e36054206ecf2902661c7c29f803d148a06241648c691a3e0c6cb2640b1807a291204fc2a10efe0c3c1a08817116e1ac439187490df21fe423186e90d860cf40ed809f04220cac13e91f73019027e0ed877f061e0d0440b88b70d621c8c3a486f9102a226c3fc871f0dd20cf413e827901e6091c1a8801915c2416c0dc863480fb31c40df82a12a6649543b286df040e214c229809f2dba01f4058409f8542090a03ec2a118e224d40cc809f039a06fc92a95330eca00f40ed80210422037403e8173274a02940e382b102f6340a0e3ca3319ba2b3c669865526cd05ce1088c710542495401e802104fe0b6c7c78fed02e605ec7c682fa82f70ac45238d1f0e4a4faa03ec0bd1daa01f485540dd807a00845068c5118c62aacb15853b01b9008663882a1009a2d9401083830abe4d6c942414f95ce2b7c57184db120100860a7834f098e0084053800103b205ec4c38ae705622aaa0bdc4c719be335c66d84db032215bc44287b11f1a0322010c14f014e0d3c26381d90042337c66b8cdb09b606442b788850f620c0c0644021829e0d3c2638c7116ca0a8405887a10abe01349b99175036a4b44a7b96c9034e029c118817b25e2557c0428813236e08cc0fa822f03520c941118255038e008445f83d701350e4e2af92848707301c60c82b117d5053e000814f14650d3e150965518e10c0e5678001012228ca0ecc1d9054231c45b2911326ee3ee427b840b09da092e026859483b331c40008b6503b2444a0a9c6cd0322024429a858f0192078c052816502ce398c20c8153097e0f3406c847704960fe20e6d2df074617448ba414f948e0ac450640a18312063c567404d809a198c0e680a10832012493540a1809a188428986430092123418180a1083a1a343458663039a5d541148baf069e053a181c05b009a188428980490142107434581cd034e5c8c68982291da5028602492570c86523a026c04d039a02841d392e30abe0e4a050c0a1009a5d32050c04d0606)) (q (ReplayFast.packedGroup 6 0x8ea12cc13518ba10644688be884775334ac5874d04b106b609a863918b9056e6288057026a317420c8aa90312056c2918c5a82b710645548189026a31440cc815b0232024411d80bd26da06b40f68c410282061a11dc13518ba106448b8be882b72aa409a8c5d00ae17740ad41ad955204d462e85270831056e20c80bf22f104d609a842718a22aa420c842118a602fc048853f02f63ba43d688731dce113411d8c5506d6138c26a8edf00ae056c62b41359552316c3bb813518a24e2c44287b108320ba45c992e9188206b49cf826305ee029c98c8be884c71ddc20c80910a6a163c154805d014e2ca41438be8826b2aa420c841d18a6024429a80a90551046608c841918ba04d455486170a4e109209dd355188104d662c8c5d1726106492c8aa88233106462e8c5918a62144426889d080d02fe05f8c5d03f210640c480850232149c620892326aa314a08ccc5d0832185c5f440bf83f2163420c8189010a098c2108c5317421eb43d791b7109a21cc8d8844d026a310409d8be9185a02fc3ee932b079a07d492d894726de15cc8bd842718a234ac1b3811882771cb43c6866503f604ec1908287037208fc14a971c84c7106462d939f014e2fa4131801d0b1a224a225c68918651096620935517d1108e26d86cd262a059c0744415874e115a207ce9504ea39d21d9c3c700550a5e086829687471df427a439382de1182103c26d040d05ee0c4817a82d722940b540178022005a1c5c4630895014e02988ea84e30a8413841df8dd6077a1a6c3c70be90d1609b8ac6866301344aa40f5809203d2190c04d25090a660268690850f01341c94285809a0d120f7c04903dd097e02696c883c30784a224157862a055a12ec2c70ccd08a6310842284430a14454417d876605f2101c3091b210316062841483bf0784234402d8e0a00b20e6cbaf0181066e01880de830b11bc29040e983be268a030c04905b23ca40c280490442066c0268137097a09742d385d901d24f5436a86d712a647944969755039a08a4101806100fa31445f584110f42103a030c14300c1088609b819b0b4e0134a30834d05b2477c110819b009a05dc12e85a70bb203a40248631050e0cc4190892d05325d544e9807d18a231c45f58411031e19e212ec049030a03a412b8229234d066e0c280e900920734114871311e2066a128c38b05b106160269453009a0b642d7825120b21e24433941903321e2402680490aee19a42528357248103a616c80492caa013468a8185045201342d9825f04ba03a49a88644830b01340c2894a8717012479440b381665bba0b2c8dd02ca0aa216cc137009a115a09bc04d04a104b63c3804d0c0a04da04bc6b3117a233c04b921c82230bbc1e5401b806e24f400d81108113065c16291ac80df477c00e8f6d28360b1c2c68eb700de15c416c406fa8360b1c00e858d00de1504bc397c3011246443d0406f803a3db4a0d804900de1e84901919b286d01be00e941b058e07e42c68049218e04b467083cb0056162c79385710d7e50dc1fb806f0066522c43c42d98ac2050c19c8e830112125c2a082d90716338216cc8db1fda0b647f94089af8651a467083a31fda3fcc7f58ff10112109206fc6730042030406f44879eba1ab47ac4149957e2ad40a48aca87cf016caa940cb8092107421383cb090e01cc17283e7077900f601e80ca890f00f43fb4261807a0982025c03d0095000e01e800288fb00f42794477807a13ea235c03d0929118601e847c844b00f411240bf807a02fa22fc03d0fe5098e01e8262819b00f40664181807a0602127c03d049d113e01e89d0888b00f4484443d807a23da0e7c03d039d10ee01e89e8887300f44484437807a5e9a21ac03d2c0910ae01e89f8885300f4508441f807a282220cc03d1415104601e8a0c880700f45034401807a284a1f8c03d13990f7601e89b287b700f44ea43d9807a278a1e7c03d13e90e0e01e8a2e86fb00f450e4373807a28c21b1c03d13cd0d8601e8a2a86b700f44db4359807a27821a8c03d13ed0d1e01e89fa868300f4500432f807a28f2195c03d14650c9e01e89fc863300f44ec430d807a28d2182c03d146d0c0e01e8a0e85f700f450c42db807a276a164c03d14090af601e89ee856f00f44dc42b5807a287a158c03d137909ee01e89ba84f300f44e54243807a297a116c03d1449071e01e8a02834b00f451c418b807a28520bac32f06b105ce02681cb1575054670d80ce829f4ee428b4117809a045a081c04d27c9032601b8e008183000403e409f8d565212049c2af05620252010c03d0042027c04940a5a68a410204fc42100b628cc669805b01422b3c0488ba10f5e46c43d6887300b6314456787a10a7e223c0ac8cd901e608ec66a40938126000402d80a516c9024e02d802119b62b3c04987b1110a0294263809e814b1b6c16180c08127024c04d409f99be3da4bfd85252c464d5c66c409380422b3c01e8cdb1466198c04889a3014a05940538c070126131c85c96dd25d64fba049c03105863b6a010c14f0542000401e82c30206108401089d7138228ec5238a0d034a206c408853f111e027c520823b1479008608181990f1a4a74081833d029e1e84150818f067e206c21082c30f6600840a886b302e6205444d8817116e06643c68001009a487404b85d90bfe100494280930192) (q (ReplayFast.packedGroup 6 0x5fc051c59b0445012e125810300fe06cc0d480a3229e0134117809f0abe19cc0b9804b02ba038c12f8949057e0b2c3b481508207092c051809f02ba040c04d41b3813e092c051815d013606cc081d0df07be040ca2681b88367027c12580a302ba026c00781b30b6e06e618081d08147157c20e840b0371027e04f815d0abe038c0268673295a028c0b985b9039223c49c1948d2e4d0726339855f01464c440b940a38146027c02683c50b29028e2af82ff0001027e2e7855f013e0774000409f874e173c0ae855f01c6097c07681db0ce6027c3c381c925a20434b04812711e2028c2f59383267e05ac44a854923521e5c8178e8f20265eac81341c9883a173c2af825f0ce650b4232816b824a05cc8fc85b9007248dc28a409f8ce6157c0ae85cf04be107414c90df002a07240b5809f02e505ae20e855f01c605ac42b85b90a9e0cc4a46917083a30574026854f0905073e294829e82a30544067980322f60cec8ff8474835b166ca358009096e22546aa8e7a829f0874365413f827e053a0aec4272eaa157c21381ba81db03b42af804d02ba3bac81e81db07e603e41fa9007206e0de410590311d2207ac2dc90291f3a48dc0238f5c82bb06b4040815c835b07342af81ad0ce6030407c885f00f107362af81bb8ce63adc06040ed8ce603b4060855f009a06ec87f9755041906ee07697550abe03e407685cf2d9606e633981cc81db157c0d681b907ea40dc0dd80ed035252320ddc1ad03720fcc2af90068373157c0d680f901da069c775807780ee21e20d6c55f009a40f2076d74d083a157c02681f905fa109c8a781ad01da117c00c894907de10ea0d6c55f009a3f0a0b9c3cb039905762af83cb0abe013417280f9207903b60fc855f1dd5028eb65885f2ac6102c7bf8fb901da1b940df809f084e15d405188d90f99012e03d804a813f102c04f83c7026e0ef42208f7f1f720c1c14f409f88163dfc7dc83c724de0b4c04f812482033ca402d8456819b014c09b808b0b2a05cc029808b026e03341fa938d2e4d03367a2817302ba014c066808b271a04dc1e283c9020206b40dc870f220d06e60128d19286906b686a83eb21b905ce0b98053011604dc77641858dd651fca6a837082e7014c04581370b2a014c1e48053078a03e40298f45019a022c9c6817307d21cc479541739e8a3cfc78e800900723cb20aec053019a022c09b85211e8a05747398e71078a0f247338ebd001200e4735415d80a604dc0458521042e05749c68ec682bb04dc10b808b0a420fb49c68eba819b04dc04584b9019a3ce479283e9271a3cd2066c4b9087e03349c690fa819b0fb49c690e880a704d40248053019a022c0d6943d09fa04040ae83bb02e610fca4e855a82e70b8c79283e91e6905760ae8e6d1cd20fa4738415d842e0c5c2ad410181f23bac1c883eb21dd033609a811b0812014cbaa81cf009206640ad8101019a23a427c840b076e0ec40ae90af07ea3c2a0add743063a06ec3b74101863a08240b9405383725d540ad81350116046c0248199090a269c2b884c902e6162c2c28591114a1894a42805329260744635854b04521d9c373810107ae14b414885db059606120e8c17326de141c2a083d3064a061c21b8392839f06643aa862902e61f920dcd755026a022c0d6c0490b29056ebaa815b00b611e20adc13501161e840ad4173a41223d4bcc818682b7012439a4135826a056c3c68172826b056c02d878d2a3606643f281272caa1084a1e810b29fe04d41a78c9b0abe2eba0adc19924d624c40cc815b2e86049c0858669094a24e49ea87130daa0d5c1eb832282b75d540ad41859166486c1f0415b8332049c08580612caa546c0ad8f29035a5fcca028519030a0bf20d6c06108663b0c31c84a682b70184b2a8f2918e204ee93e84090ad504d608a843303da000419081d081730d9c20d80b882331e3414340b9828206649f887a3072602d405c82c1037102be213841b070a093409d81350232118c0ad80af2e85056e0cc91e3048104d6213841b070a5d0c1ba9293026904ee1ed8b53039e007c53580a90caa48fa09ac1ab2d25046646f926722aa0eca057c3750f12106c1e58ce1300e02ba05fc4191552062405f8135124a317205fcc53017e046420d813518ba316c127813b17d2054e32b897282772aa462d813518ba10641748b930a4e04ea08cc13518a2105420c8aa918a204d462e878905de0464293861703d204bc6208be918ae31549aa84d503f20e9205fc15b02a60a846288135017e315ca8d8414817f015c62884dd08322aa405f81ad0122018479c415382b6314c150805708322aa40a98c57026e0e3420d935d2926316c3b286dd0a160494a428039081223a41e080910a6a1bbc4bd8f3e82a7015c554815304b2106c62d415388322aa40c483a7026a31743bd866f0836316c1bf84db1106220444288652362211c3d8823b165202440a9837b084508ee55483a7026a317420c8689186638cc97c837b228a0f34048853507f60fe431e863717265a5c9aa95f3026231020adcc5302b6106c629815b00ae316c554825926da06d41318c55052a220c94382a918ae136c9e3844b04750aa61c6810f0b750a56554813518ba1dec20c837f2ff6315c62c838d1781098e1278c5b09c208ec0df9561186508ee1278c5b026a317420c8b290bbe) (ReplayFast.packedGroup 6 0xfe0008639011d00ee8379436804306f4b4940079d2600a40108f45000d0086010803b08b10086003803b207a00fc7f387b9004100fe2dc80290a323bb4012803b207a078c01f803900820d0c819904104e250d47fc901712da0f141f1404180523f4c7a2803b05424104133879e807f0a8401d802903e604a201dc413000d00b637d9009074e00a427e814d207900a601480071d2500a60928f5f1d2607bc07a87b9207a41047cf82152065001e8049033076e001c28c8595134e00b4014904128fe208441288230f2e21b43cc803b073a40aa01dc03b207a07bc1a68fe7202e1bbc275403b80021bac0ef97ab1f3e405c7bf840b096a461c1de4029800200b428c80292fb63b5c33f84a520563f4c06d8699007640f42c4817d1042405c42c840b2846111c1de822f09e20a6c39b403ba26e076cbed902b069a4ce480b825b1f3d00b623f846720825f6c81540078002001c33483ff08ae15847af900909020edc092819927e207bc090903d07865fcc0c285950426410412a806e800f00047af900909020edc016812503de40f41e5941d00be16640038f9f249217540f581d905a202b48ab8fd304fe5e9410382692d6611dc052825d1ff100b67af900909020edc014803b06da00b441490170f560f1c81e803f00c6076c01581e3224e3f9c13f82892d663f4c15280d71dda02443ce403fa01212041db8de5000e00fc020879d012206247768171006601dc12a8145286d00eea0e903d201216940d59040805b0004804848106f600b41e183cb07fe19a2016c001008a40241d6802909020db441487ab00c6076c412886d00be07bc7f395a51f3e172c0bb86e909de15841de935f20123bb42ca8091081a03dc0168273208100862ec91f72eaa40cc0f983c50206405a009c5d51c2a0dda000c00123ee013401080130b2900d6029815e803704d409240158e2648542a6813f0a91004e009801b0395004e00a841d006a006c01d804b0042013402d878700262ebc638927c80b7005433182988097006c00a841d020100ee2058014806b005420e975480370054331801b006a1e1c14c40358036005420e840b2eaa2ebc06f401b8036104c00a840b083a274c06f401b8d1e17bc38185fb0442003c20240158036016c010914f00024eec026822f002a07640a782e6802b00049dd83b9002a01ec21a834b07bd005600d8001002a0f7c8fb8035013600ec180884b289900ee2a6800123ee008402681ce806b000400d801507be161409482e70e5216448a786d100b647dc15083cd0f1a04bc0af842703324fc43f288a52f361b6c0ad87a100750056000914f00361b4402d82e723ee0a841e6800f002a01fc9fc928103621da42c1858720d600d404d83a10f1a057c0cc93f10fca2ebc3d0870d0db600ee05d851b065e2d746488add0142035201ac05b0042000402691911de613fc4d3401b806a00ec000811508f6072c08b809b01c6045400082eb24de04943ed801b03a900d600093ba806314d415c402184aa0084018819d0885008601885190886016c00082cd02be008412a803507ee050c2818f00806b095400091f708861104753819a804300d428c8021096600ee00091f6806b1464221805b0002057c01082550a5215347fa80670b8242cc7c3402180020a92009cbaf004100060008519024a000400980350abe097c07681db009a19cc01d858d05ca45cc0f5866d084e044c7ad8e8f207240bc7cd8027014500ee00980010abe45cc04080ca8027157c0dd82770003000401d841d0026453c90281eb016d004e02680130b2900ee0e6801380260004baa85b9083a44d42af811904be0134339816b291a044c48f9726802744d42dc855f01c607ac5a38001240a5d340ff859722c205bc33286030076128c00982872a66012c37b803926f2170a025c03b13250006076804d013e012c0608e930002405c819810383b607ac2a780f51f3e41042ce86eb042a0eac7af849d205500060268e9301da0f140a680008183040c025809f01da03042df812303d63b42091c0ed0b7a44d41f6900c8183048c08180c107da3a22060c123018203b408183bb12ad048e06080ed1cbe0eec77340c183b603b42cd86730bce22643d488950f2e012c06083c502463b9c72f8ee12f56011477286c100723b32091c1db01da166c33985e711321ea402580c1078a040c04f804d07ea0fb4b938e89203607ac2dc92372ad61b047aa41038096013409696a502063b9c81983f5205d040e04f81eb0096217c0ae956b025a5a942a7849b093a03b409186730abe01e40ed804d020616742f388990f521b047af8ecd07ea3d6a0aec04b025a5a940268e5f1d260fd4747412d81da012c42f809f03d6157c33980790182153c096803b0b7210740ed804d02ba05cc7498e871d1606b4be8830a82e70574076804b10be027c0f581230abe19cc03c80c10a9e04b420e914f03b60134ab5817301ea3e7c0c990412286077a0b9d00f0b72166c2f388990f521b040b98ee51eae48dc1fa902682e7166c2f388950f2e05ccbd58fbe824716fc09141738b36179c44a87970652352cbd5869323ea40620aec04b10be403c04f81eb0ce6157c03c80c1083a453c07681db009a3b9c746901120663f040ca9025004a166c03585e705e222520a8c61924e9040e07681db009a19cc77790411f42)))) (q (q (ReplayFast.packedGroup 6 0x23a00fc001003d001600080048243000465741198002129a08bc001070904560008176822700043384103800204e2080c001073503ee000818081f3000483b40f78002434207ac001068903b6000861481cb00043c940e380022ad206fc0010705036e0008c4c81b3000466840d78002303206ac00117e9034e0008c6e8197000465040c3800234ca060c001184d02ee0008ccc816f000465440ab80020c12052c00105f5028e0008ad6813f000463e409d800233e204dc00119e9022e0008cbc810b00046794083800230ba040c001048501fe000822c80f300040e3407780023232039c001180901c60008d4c80df0004615406d80022a82035c00117f901a60008d5080cf00046564047800232ca022c00119dd01060008668807300046414033800230a2005c08b1dae44dc1d780490236047415f82c50596448c8fa86f70d86513434e84a5001600cc9eb83e1119100ce0249137058a0b2c36184a50dee050c1928562801724dc09e98088013016c033803900ee00247778045008e5d54b5283c505ae3b92004c41300ce01cc01c96a5001216e4baa87b9246e0e9c1e28032801300e4b5280450826019c0398077008e166c00580090b725d543dc9237078a3e4c80c82151ea5002e039902d0dd616e43dc923700563e5c0208f5680130114033803900ee011c004800b271a3d82022c41300ce01cc01c8077008e166c318806907da406c81a820b10be403c81290110b7a3a3401280450b721ee4ba692371f323d6487e81a1043a3f04035815080d301dc7734067a81600e2023c413007203e410590291dd60de481885b9246e3d740058e908073104c03b803900e601a47a28066807318c43dc80471e8a00e403740699dd20fa4771885f1dc23bac2cd8e5f1dce153c039806d0936078c37983ab1dc9011e033841300ee011c7758ee71cbe3b3410a8ed0808f019c2a7802b00d2126c03b8e5f1d9a3b9c7748ed11dca0fa40238ee310be3b82034c07700d1019e2a79755010a0fd47478f5b205e104c1e290372026166c038800b1fc6409c3dc849b00d20fd40338215205d01de00e974c80e7110c2a7828500e601bc24e812480e716e4a464071804a11ca037c00700d25d540378ee71dca3bac00483c51dc101be00383f52e4e409c817903710be0024809406d9db60fd47f140699dde0fd481d40679da20fd47cd405f8002018400380270c720012026c0012a59009e030863f000d003e092804d004e101400881f1009216b4b8f86ed06de003c00081f10b8a1dbc30a400f880a00440f880490b5a5c7c376800f04661654000836f051a183c1ef841b081a1dbc9c782de804f009c02f82752e3e08cc0248065843a1cd202fc1ef04661682026c02700760a2c0f3939703de0fcc262404b9d6e049400085ad074e07c419a8610804f009c805804d04de0124003804b04090136026805b80c2001a026c02704aa1512013c4131ec23a548fb81db207e018481a8027000e034c0208fa10f720492020c3bb0b7e010c05585e8804f23c43dc8e95008240fc81a83bb1ec200ac021896b0f4a44cc9c9827f004e0684ba6804d003a45ec777902d06be03640239431034640640368fc72846408a026c0410056121c030800701a63f4401d804d05ee40d47ea86f100b65464ba684c51d2a08740128043077617cc7e3896b0cea1e943f0913329324e4c16a818280b700ec12a806104090136136864e80833e6407d8fa080070004b498055228201045d7805b036a176c38687710f12000c026805f065e0b0c850405f80020a840478657118606448db93171026474c48a84c280b72ebcb49802b009b0f2c5ae404180025a4c8a0804905420154047837b2ac600ac18c8b55014e1e0c0e981e5010a2d9c205859480673a347438e751cee3a541cb8e8a805f000422b4021959a015a00ec22b003a00cc113802100ee50da010c22b003a00bc10f8033044e01dc10980210a9252dcbf18142804300cc43c807300e2163400e802f0042087c113851923be15cc2b88143088a522c3d382f3052623cc0728761035e0e1c40484ae8047000431c8c86803b00bc0d481db0042087c01982270a325f8c88981252406257cba482e50f72030c03c801d10f201a401196090d360d2403287cb0959008e176814306723ef4741835d00463f2c0139432807f00041de402f854a00cc113822b0a3200fc020826f23ee4d7c0ec802f00b609d4026405b9e9e3fdc7c78e83042a3fca017c5191ec247dc805802f044e09bc0ec8fa126be40fc7fd802108c6103c2eb81e1118d01068fb8040809b01dc0a54041854a08ac00380412016012e01983e500ee408a020c22b000e0a9401f8733044e01049af8ff6808347dc2ec82271fe64f3c7fd85191e9e00842318ea71fd600bc2e9802b03b213047eb403f8456001c152802108c6087c1138519042247dc30d935f0106161432384af0966055487e941f005e0ed42c488210fc200fc7fd93cf07323f2a01fc7331f8e3f54a7a902280772eb413584e91fa9008601d80210a9900ee01d8519009500ee115803f000d00861158227043e0104010803b2e850086361802080831464020804b8a9e0272020c021044e066428c8125251201ba010c5190042089c020821f006608ac01d854f00ee084a01dd1df006606f403b803b0a9501061158227041d) (q (ReplayFast.packedGroup 6 0x1a40028085011a322454d408d826e001c31c8085800a01a403dc0b100d901a6013807906b201a4193842f026901a6004807900ae016631c800701ea0b845d7405794c60164002825100ad01661f88c89003d015e0038639003d012601181250c1604dc0049141027e0014157813a801f003c0114045801249f2020c113000d00d63ba86390a7e01a2018d17f068d00160188639000a0572018c0050156026c051802d8a5e008a00dc1910061001605e8005008a016401680350bc20174186801b01da0694271857e8037011402c80bd006a0174016830d000a1e24177801b00b202f401a805d049a0ad4177847d1d6e488c7cc83b71f2100d60168045000a0cac5678cd5006a1e24177801b0c2e301a00dc19900a6006c020863927e20e04024866f029d00d6002802d19aa2b3c29e832b008a015c66f402d80b2011401a80610c7200b201ac005008a01ec01a801a80f72b3c1958199038a1e8466c8109089101660428045000a02f4013807b0bb2178419580a1176e1dd431c80ef19a62b3c048858f0c2e149c29f87af0f66301c65a88471136229c0fd83fb0cfa0f343a5836500b21ce203dc005008a01ec195808b159d01ee03d83691d6e011431c80f5000d022e31c845a810b02140028052810b057c092407b80123a12022c08d000a01f4045808f06d601ec04280ab017a01740f482ef008a1354757408d8116023c29c800500fa0dac05580bd00ba027408087730d62138c0468839107a218445d84930dfa4f7407882a120f20112045c07b010a001403e854106ce0114045809d01da040426e80a30a7e43e2045c07b010a1504ba1407b800a02ac05e807d00ba028c0558091026614ac0c492ab009b0c6c0114005800a04dc00e804c800b106c002813705ce056a002c005033246b4002819901164fc477984ff0a1a11549ef87a3072a01ec20b408b800a043cbd280cd24e1001609c8199017a02ac0518189012214fc00285410fca07143b88143083602bc04580c3040502be92d914f26de05048b8845d0676049c0c382892fce4a040154005814602ac0488045011e02bc0a184d7004e001400e8ee6809b009c026800680af015c01140c38d66008a05fc2f701aa1daa05eca6b00460f6c2978b57017a106c05f40bd87b629ac0c4801f004e2c2c02080910e0212ac05e866f25d62d1205fc12d16a502a61df96ee814b0e4c498409f810601ccbe0806a812f448485e40698212229c46792cc80cf1f0c01140578636263431c88cf085900e6915851b007248ac28d8091131a200402b80cb012e1b3c141816702c61c7202bd22b0a36263440080910f225cdc054817b0e3a1ebc0b181332362056407880f301a2023c07c812f00ce0a0c04b4039adf25cdc01c80c3012202a40bd871d0f5e04cc8d8806902b2559c079808e80731dd40c49737012218e430b8527131a248c86c8c1d0fd2233c6638d2f156e086cad6956717a9008e01180a501ba02fc02d803901a6106c03e805700ba006c162801e80af008c02d803901a6106c029807d01ba02fcb9b8057033e006c94482c507ce027c07b84dd1d8100e602d8157011e008c06e80bf014a48ac071851b0a8200e4447813310f61f24b7c93e082af058409b813502ad058601180dd017e4c0c01180dd017e5cdc02b816109c6055c2ee80ed2061058601180dd017e3ca4b9b84630d86343498183e701ee40fa0abc0e30046037405f97372b62118c36180a523be09540488eee81630c5405840dd80c204d4052816b0162038a052c0dd0852008c0ab9737087202fc235839f0149045e20d811681bb055c0119737056e066405f81c501b9055e0ab853f056d055e0b08157057605f20b0c17f0dc2015c052840302c20a3c1a8416182ae008c8ef815700463ca402b817f0dc2100c15686cf014a177c0bb802302ae1e440b08173063e10441f3841f00561c848938181085256c4271846c83031e4409792c9086d05fe0ab82c502fb055c794802282ef055cb7c802282e70294011877508360c0c31c96c10caa062c33b812f113e56242144161804e0f620abc0a5017e055c1ec863b062611ac1884157817e015c01182b7087211ac0ab84292b6205cc0bb82bf0542100c0b08ce525c2100438f872109c6062c20f80b9082105de02b80bf08d6008cad881730872203c397951b02c210020b9c0bf014a1dd428e86e082af02fc0118439056e015c0ab82a12caa1cba0abc02300c202943ba957d102e205440c8157116e226c451818b06ce1504200890b0822106c18186390caa1d0487d86eb0ced05c632b87ef114e0ea2011c02302df0b6409a40db82e2054206ac1fb02a1008e0138005004605bc05f8173004605dc02b877d02de02fc0138005014a038c06d80d5014e03ae04880ea81b7038c0528ab725d2036a0bbc16f0f1602fa0b9c0a5063e036c97480e282e306a40d3820082df008c1f780e282d70c54071415d85b2001a011c2d90046001a06ec0dd0315056e004859482ab31ac38b876882a30074117414f8eba3dca0a1c09d00b718e402d40218dd2050c3c58020829b009c002414b9dbe3bbc7738edb1cbe0f5476841498012269a0a2c50f03fa075a09fc01f027304dc09ac639000d04b600f86550eea0f6c53580a90312024491640018002052203ec00100f900f6000803c82470004130408f8002) (ReplayFast.packedGroup 6 0xc00982ef01e21ba421783a705420b2c011811d0016001401a95390056007c00e801107ee005c231804c802f00ac003812b004a205c40c87f9114609f4488861d1ef6226443784ef0e622352008c01d0056005c03280568007049400982c312be008c8fb838107960b44010800327f2004489085b70056007c32b80050f060dec901801d05420cb421783f7004a1cd440d8813043a0c94067885524be1c643ee9267071e05b459e86d316d1000e8fb801d085e00a400184af22f6011a010c01d085e016410e804300421cd2009c013004600f4150801d03e600fc21783a7001200cc407802e807f013c01b80130542008c01e81f3007e49ac0d4805b00a603243a18431126211c40cc8cb101323f3c1338265206a4b1c64997e91571014e0d4926b00b607cc029803701fe57340388009218d013e95d8012807704a48fb85832aad004e009803a8063106c0cc8031010e0b72009c42f0082047408d801d0012004c2428150809b24c40bc80768027004c0d48041085e002c004801d034e0874037802f023a106c036814902b615040aa4041803a10bc00483cb008200be017815a808f13141f9828a808310bc0cc841b2f4a4fc4120804f2c7a05241e8815a8027004c01dc01d085e0112009c07923ee0f2c166810d003a10bc0398291007600dc08e801300ce013402a8bb3064a054201dc02323ee0f2c03981d9085e057c1c0920301ca01040a8803b008e2022020c21d019e1d840204079805604fa018c231006100ce1188032802f02fc00b40018462000203bc231014901d60a28016800708c400140138026005a039c231015901c6228801680df3a6c00b406d846210f2035d331002d01a647d801680cf3ffc00b406392c6005a02ed36d002d016e0e1801680b308f400b4057847e005a02ac0b5002d014e0e08016809b07f400b40478472005a021c1fb002d01068a38016807f06fc00b403d8126001201cd207064900d617782c3256100cea1683cb18e100c620d8571020500be1e0803e805b04d403e402780a600ba012c33f299600f2007c2c7001225f4007401b956e005a00cc1a703b6065c1fe80190d92253200cc01b05b20004020914100020534000801b004a009c00c80e70c2e005a012c001005a0b3c04483a7002e009c01880190a6e00941e784db0579009632b80a703ee091494d91d50c66009443f91b7046e08d402191db2aaa018a018c2cf002e00041d38031014e0644b7780e9015202cc1aa887f0c32476c01291b70fc608dc3d4947080630b148c48fe1044a008a016c0170036000401686570062009c4cd83628063009c00c8781058a14dc1848131024a03c447c402da312009c28480228003006c00b802d00024504129918905b2001c0118639024100068c480230112094c8a08001006200cc053818d006a03640388047026209240838175101900d629b818d0d6600d405d8077054e0e8a01ac6b32f8241d426d80b68067020403f97c101bd00c68a08253032e00048c483fd0ee2008c04482c500620634033837306c20df415392b48063063419980a702e2221c3d991d50502051c093810502d100068c480230002267413c827b2f820ac2016c01b002e007c32b802d0062266c1ee4031803600b400b818d02a6007a016c01705b6007c30b8a7480371e44b9b80170fca106c981851b003e025458f802300360f7453780a7134a18e4359889d113e24848db889b14e608d43a081f505ee52dc534401ba606007cb9b80950ef6008c00d80fb0d660c6c07e401ba606185c00f40178036015c0169303002e0d1c54c803501ad00b6019802d0036015c0db8033002e00e454c80230062567a01cd141005a00ce01c80171816016400d825300ad005e03081350036015c00b806b057e00cc016965500dd00ce00b806b049a01bc1f7806c802f006c02b827f002e016c04182ab005a01bc036957d102a226c40b9287002e09fc0a680230d66027c46280330e5a050405c80c126d6091c19b82f4802f01e40c7807d002e00b4041806f05561b3c02e805500da55f440a889b00461acc4b388c509ba00cc1b380c0802f01f400d8057059601a43c48199002e013413f833d00460c9406282f8802f06643c4801b00ae0b2c13f814d070e008c1518fe100e6114c00b8097027901ce00d805705960154a8d84d5018101a6036806f04320a8c011405d80ea01b202dc60b05960444a1681f280b34504016801b00ae0134981834100de149c54f404d952e10ac039804d19122ffa026c04d005a300c00d930300ad013602c804d00450166b9b8a9717fe01cc644842a809b300c8a0804d17fd00b601682c9004601e431c959d06b501361878996805b00b402c806c8037076c034801b01060b245518035809a00d202cc56102dd006e00d81db00b218e412880068073009c5c5401b83b6006c02c807900ba01f4036805b00de106c8c480232df20acc01c405b83b601e402c806d0122065c00d877d032214d4075838902ca059c44180f1250e23fc03586cf055a0a0ca9a92890181006e02d807b00f201bc3be801b00d901ee02d85df00f60d040458a9e80f7047c1ad818d0a6a474c4e2888480b7008c359877303b60164374805b00f201b418d8091018e00ccab380550d8603cc1c587430ea23bba034d14100b301a4002807b00ae02140048058810b))) (q (ReplayFast.packedGroup 3 0xa7409182c0801f1cbc08c8cb10cae0fd4a67400ba3f249acb2a927103320c944a287b524be00c48bd84a8800b0494001c00f0003000c8a08003000a0064002800b0082000c0cb926b2312049c0858037005649cc00080748017010400191890075001600182c500820a8401180f100060aec002800b0056007c00096b5012a006c02e844f0ef629a4533827d03121fec42a91f707960dec9368b6711c22d22005c03b008100160018041032e00dc07f800500560004034806300b21d6410e8352800b010400182bb0075000e009842f000600dc17780050e26007489b83af022207ccba8811700a23dfc00a88c8800b) (q (ReplayFast.packedGroup 2 0x2412b814910921b0a004c0010006012408a812501c2002414b937880130004001800700920454217812501c249ac9ba80db02162cea003c0010006012400385ad043a47e401c4007803a001400080030eb600240a580370b5a08740358023252617e42178007009217641e3800d008a002c007906324aa) (ReplayFast.packedGroup 1 0xbe000c002800100c2012c016400580025d52001c0270003001c00080030031000600292930001001e0018001000e008c00e8049085e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35318 : (runProg 6 (evenMask 217) (s35318,get4 s35318 0) p35318).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6621 := (m.poolC false [36, 53] [30] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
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
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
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
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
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
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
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
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h62 h68 h76 h78 h82 h88 h90 h102 h104 h108 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s35318 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3578,(R (R Z7525 u24 24) u88 88),(R u1 Z3 1)⟩,⟨Z1057,Z4809,Z1057,Z1057⟩,⟨Z1989,Z5447,Z1989,Z1989⟩,⟨Z2687,Z6536,Z2687,Z2687⟩⟩,⟨⟨(R u65 Z239 65),Z3759,Z7695,(R u65 Z239 65)⟩,⟨Z1343,(R Z5076 u78 78),Z1343,Z1343⟩,⟨Z2151,(R Z5577 u90 90),Z2151,Z2151⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R (R Z6794 u24 24) u68 68) u88 88),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4136 u78 78) u90 90),(R Z7847 u108 108),(R u76 Z500 76)⟩,⟨Z1505,(R Z5188 u78 78),Z1505,Z1505⟩,⟨Z2327,Z5764,Z2327,Z2327⟩,⟨Z3101,Z6986,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z753 79),Z4568,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1784,Z5308,Z1784,Z1784⟩,⟨(R u49 Z2524 49),Z6068,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3272 63),(R Z7165 u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3632,(R (R Z7544 u24 24) u88 88),(R (R u65 Z34 65) u81 81)⟩,⟨(R u82 Z1109 82),Z4831,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u104 Z2064 104),Z5490,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u113 Z2732 113),Z6587,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3828,(R Z7726 u108 108),(R (R Z298 u78 78) u102 102)⟩,⟨Z1394,(R Z5099 u78 78),Z1394,Z1394⟩,⟨Z2179,Z5629,Z2179,Z2179⟩,⟨(R u113 Z2947 113),(R Z6828 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),Z4244,(R (R u76 (R Z613 u68 68) 76) u108 108),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨(R (R Z1547 u78 78) u90 90),Z5215,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2352,Z5817,Z2352,Z2352⟩,⟨(R u63 (R u62 Z3128 62) 63),Z7007,(R u63 (R u62 Z3128 62) 63),(R u63 (R u62 Z3128 62) 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4680,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1814,(R Z5338 u90 90),Z1814,Z1814⟩,⟨(R u49 Z2546 49),Z6139,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3327,(R (R Z7319 u24 24) u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3661,(R (R Z7566 u24 24) u88 88),(R u1 Z90 1)⟩,⟨(R Z1179 u88 88),Z4863,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2104,(R Z5521 u90 90),Z2104,Z2104⟩,⟨Z2783,(R Z6655 u108 108),Z2783,Z2783⟩⟩,⟨⟨Z353,Z3866,Z7757,Z353⟩,⟨Z1429,(R Z5125 u78 78),Z1429,Z1429⟩,⟨Z2214,Z5665,Z2214,Z2214⟩,⟨(R (R Z3013 u90 90) u126 126),(R (R Z6875 u68 68) u108 108),(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4404 u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1628 u24 24),Z5244,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2375,Z5847,Z2375,Z2375⟩,⟨(R u62 Z3202 62),Z7034,(R u62 Z3202 62),(R u62 Z3202 62)⟩⟩,⟨⟨Z949,(R Z4758 u78 78),Z949,Z949⟩,⟨(R Z1843 u40 40),Z5374,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u49 Z2606 49),(R (R Z6350 u24 24) u88 88),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3451,(R (R (R Z7406 u24 24) u88 88) u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z164,Z3708,Z7649,Z164⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5057 u78 78),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2135,(R Z5543 u90 90),Z2135,Z2135⟩,⟨(R u127 Z2837 127),(R Z6718 u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3934,Z7794,(R u65 Z440 65)⟩,⟨Z1481,(R Z5152 u78 78),Z1481,Z1481⟩,⟨Z2254,Z5725,Z2254,Z2254⟩,⟨(R u127 Z3061 127),(R (R Z6950 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4488,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5273,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2454,(R Z5991 u68 68),Z2454,Z2454⟩,⟨(R u127 Z3254 127),(R (R Z7094 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z980,Z4784,Z980,Z980⟩,⟨(R Z1922 u102 102),Z5413,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2666,(R (R Z6391 u24 24) u88 88),Z2666,Z2666⟩,⟨Z3517,(R (R (R Z7507 u24 24) u88 88) u108 108),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3591,(R (R Z7529 u24 24) u88 88),(R u1 Z15 1)⟩,⟨(R Z1071 u81 81),(R Z4814 u90 90),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R Z2002 u40 40),Z5457,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2692,(R Z6551 u108 108),Z2692,Z2692⟩⟩,⟨⟨(R u38 Z251 38),Z3763,Z7702,(R u38 Z251 38)⟩,⟨Z1369,(R Z5081 u78 78),Z1369,Z1369⟩,⟨Z2155,(R Z5582 u90 90),Z2155,Z2155⟩,⟨Z2896,(R (R (R Z6798 u24 24) u68 68) u88 88),Z2896,Z2896⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4152 u78 78),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u62 Z1510 62),Z5195,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2331,Z5770,Z2331,Z2331⟩,⟨Z3112,Z6991,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z760 15),Z4584,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1789,Z5320,Z1789,Z1789⟩,⟨(R u113 Z2528 113),(R Z6083 u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3296 127),(R (R Z7293 u24 24) u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,(R (R Z7554 u24 24) u88 88),(R u1 Z39 1)⟩,⟨(R u82 Z1120 82),Z4842,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u104 Z2074 104),Z5500,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u113 Z2743 113),Z6607,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3832,Z7731,(R u15 Z309 15)⟩,⟨Z1399,(R (R Z5104 u78 78) u90 90),Z1399,Z1399⟩,⟨(R Z2183 u108 108),Z5640,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u113 Z2956 113),(R Z6835 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),Z4328,(R (R u76 (R Z617 u68 68) 76) u108 108),(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨(R (R (R Z1551 u78 78) u90 90) u126 126),(R Z5224 u90 90),(R (R (R Z1551 u78 78) u90 90) u126 126),(R (R (R Z1551 u78 78) u90 90) u126 126)⟩,⟨(R u38 Z2357 38),Z5824,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3164 127),Z7014,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u82 Z903 82),Z4700,(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z1820,Z5349,Z1820,Z1820⟩,⟨(R u113 Z2569 113),Z6155,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3357,Z7344,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3675,Z7634,(R u65 Z126 65)⟩,⟨Z1236,Z4877,Z1236,Z1236⟩,⟨Z2109,(R Z5526 u90 90),Z2109,Z2109⟩,⟨(R Z2802 u102 102),Z6667,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3875,(R Z7761 u108 108),(R (R Z377 u24 24) u40 40)⟩,⟨(R u76 Z1439 76),(R Z5134 u78 78),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2236 u108 108),Z5689,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z3017 u90 90) u126 126),(R Z6881 u68 68),(R (R Z3017 u90 90) u126 126),(R (R Z3017 u90 90) u126 126)⟩⟩,⟨⟨Z688,(R Z4415 u90 90),Z688,Z688⟩,⟨Z1644,Z5250,Z1644,Z1644⟩,⟨(R (R (R Z2398 u78 78) u102 102) u126 126),Z5855,(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R (R Z2398 u78 78) u102 102) u126 126)⟩,⟨(R u63 Z3237 63),Z7067,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z953,(R Z4765 u78 78),Z953,Z953⟩,⟨(R u104 Z1856 104),Z5380,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2623 113),(R (R Z6363 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3458,(R (R Z7489 u24 24) u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z194,Z3725,Z7665,Z194⟩,⟨Z1294,(R Z5061 u78 78),Z1294,Z1294⟩,⟨Z2139,(R Z5548 u90 90),Z2139,Z2139⟩,⟨(R u127 Z2847 127),(R Z6723 u68 68),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4000,(R Z7808 u108 108),(R u65 Z449 65)⟩,⟨Z1491,(R Z5166 u78 78),Z1491,Z1491⟩,⟨(R Z2264 u12 12),Z5735,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3071,(R (R Z6955 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z741 15),Z4504,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1712,Z5286,Z1712,Z1712⟩,⟨(R Z2476 u40 40),(R Z6000 u68 68),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3259 127),Z7124,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z996 u18 18) u24 24),Z4788,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R u38 Z1932 38),(R Z5420 u90 90),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2671,(R (R Z6395 u24 24) u88 88),Z2671,Z2671⟩,⟨Z3533,(R (R Z7511 u24 24) u88 88),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R (R (R Z7534 u24 24) u88 88) u108 108),(R u65 Z21 65)⟩,⟨Z1076,(R Z4819 u90 90),Z1076,Z1076⟩,⟨(R u104 Z2009 104),Z5465,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2696,Z6559,Z2696,Z2696⟩⟩,⟨⟨(R u38 Z262 38),Z3773,Z7708,(R u38 Z262 38)⟩,⟨Z1376,(R Z5085 u78 78),Z1376,Z1376⟩,⟨Z2161,Z5601,Z2161,Z2161⟩,⟨(R Z2907 u88 88),(R (R (R Z6803 u24 24) u68 68) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4172 u78 78),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1514,Z5202,Z1514,Z1514⟩,⟨Z2342,Z5775,Z2342,Z2342⟩,⟨(R Z3120 u108 108),(R Z6996 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z767 15),Z4640,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1798,(R Z5328 u90 90),Z1798,Z1798⟩,⟨(R u113 Z2534 113),Z6096,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3300 127),(R (R Z7310 u24 24) u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3647,(R (R (R Z7558 u24 24) u88 88) u108 108),(R u65 Z66 65)⟩,⟨Z1129,Z4847,Z1129,Z1129⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z5509 u90 90),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z2753,Z6615,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z334 79),Z3854,Z7739,(R u79 Z334 79)⟩,⟨Z1407,(R (R Z5109 u78 78) u90 90),Z1407,Z1407⟩,⟨Z2187,Z5648,Z2187,Z2187⟩,⟨(R u62 Z2977 62),(R Z6844 u68 68),(R u62 Z2977 62),(R u62 Z2977 62)⟩⟩,⟨⟨(R u15 Z621 15),Z4364,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5231 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2361,Z5833,Z2361,Z2361⟩,⟨(R u62 Z3194 62),Z7025,(R u62 Z3194 62),(R u62 Z3194 62)⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),Z4724,(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z1827,Z5356,Z1827,Z1827⟩,⟨(R u113 Z2573 113),(R (R Z6238 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3395,Z7361,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3683,Z7639,(R u65 Z130 65)⟩,⟨Z1260,Z4885,Z1260,Z1260⟩,⟨Z2115,(R Z5532 u90 90),Z2115,Z2115⟩,⟨Z2806,(R Z6683 u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u104 Z394 104),Z3879,Z7765,(R u104 Z394 104)⟩,⟨Z1452,(R Z5141 u78 78),Z1452,Z1452⟩,⟨Z2241,Z5705,Z2241,Z2241⟩,⟨(R u63 Z3031 63),(R (R Z6918 u24 24) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z692,Z4432,Z692,Z692⟩,⟨Z1655,Z5258,Z1655,Z1655⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5866,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3245 63),(R (R Z7085 u24 24) u88 88),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R Z964 u81 81),Z4771,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z1897,Z5399,Z1897,Z1897⟩,⟨(R u113 Z2634 113),(R (R Z6372 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3465,(R (R Z7498 u24 24) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3732,Z7685,(R u65 Z221 65)⟩,⟨Z1301,(R Z5066 u78 78),Z1301,Z1301⟩,⟨Z2143,(R Z5564 u90 90),Z2143,Z2143⟩,⟨Z2855,(R Z6729 u68 68),Z2855,Z2855⟩⟩,⟨⟨Z459,Z4024,Z7817,Z459⟩,⟨Z1496,(R Z5170 u78 78),Z1496,Z1496⟩,⟨Z2295,Z5741,Z2295,Z2295⟩,⟨Z3088,Z6972,Z3088,Z3088⟩⟩,⟨⟨(R u79 Z745 79),Z4528,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1759 u102 102),Z5295,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u104 Z2494 104),(R Z6016 u68 68),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3264,Z7133,Z3264,Z3264⟩⟩,⟨⟨(R u82 Z1011 82),Z4795,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u38 Z1942 38),(R Z5425 u90 90),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2679,Z6443,Z2679,Z2679⟩,⟨Z3543,(R (R Z7516 u24 24) u88 88),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3617,(R (R Z7538 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z1096,(R Z4823 u90 90),Z1096,Z1096⟩,⟨Z2029,Z5471,Z2029,Z2029⟩,⟨(R u49 Z2707 49),Z6571,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z285,Z3799,Z7719,Z285⟩,⟨Z1389,(R Z5091 u78 78),Z1389,Z1389⟩,⟨Z2169,Z5606,Z2169,Z2169⟩,⟨(R u49 Z2932 49),(R Z6819 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4184 u78 78),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u62 Z1518 62),(R Z5208 u90 90),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2347,Z5781,Z2347,Z2347⟩,⟨Z3124,Z7000,Z3124,Z3124⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4660,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1808,(R Z5333 u90 90),Z1808,Z1808⟩,⟨Z2541,(R (R Z6115 u24 24) u88 88),Z2541,Z2541⟩,⟨Z3320,(R (R (R Z7315 u24 24) u88 88) u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3653,(R (R Z7562 u24 24) u88 88),(R u65 Z70 65)⟩,⟨Z1168,Z4857,Z1168,Z1168⟩,⟨(R u104 (R Z2082 u102 102) 104),(R Z5515 u90 90),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u62 (R u38 Z2767 38) 62),Z6623,(R u62 (R u38 Z2767 38) 62),(R u62 (R u38 Z2767 38) 62)⟩⟩,⟨⟨(R u79 Z343 79),Z3861,Z7744,(R u79 Z343 79)⟩,⟨Z1425,(R Z5116 u78 78),Z1425,Z1425⟩,⟨Z2192,Z5656,Z2192,Z2192⟩,⟨Z2989,(R Z6854 u68 68),Z2989,Z2989⟩⟩,⟨⟨(R u79 Z656 79),(R Z4384 u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5236,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u62 (R u38 Z2365 38) 62),Z5840,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨(R u62 Z3198 62),(R Z7029 u108 108),(R u62 Z3198 62),(R u62 Z3198 62)⟩⟩,⟨⟨Z934,(R (R Z4754 u78 78) u90 90),Z934,Z934⟩,⟨Z1834,Z5366,Z1834,Z1834⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6280,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3413,(R Z7391 u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z153,Z3697,Z7643,Z153⟩,⟨Z1280,Z4894,Z1280,Z1280⟩,⟨Z2128,(R Z5537 u90 90),Z2128,Z2128⟩,⟨(R u63 Z2820 63),Z6703,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z415 1),Z3884,(R Z7789 u108 108),(R u1 Z415 1)⟩,⟨Z1471,(R Z5146 u78 78),Z1471,Z1471⟩,⟨Z2247,Z5712,Z2247,Z2247⟩,⟨(R u127 Z3050 127),(R (R Z6946 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z696,Z4464,Z696,Z696⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5265,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5959 u68 68),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3250 127),(R (R (R Z7090 u24 24) u88 88) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z969 u81 81),Z4777,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1917,Z5405,Z1917,Z1917⟩,⟨Z2647,(R (R Z6386 u24 24) u88 88),Z2647,Z2647⟩,⟨Z3508,(R (R Z7502 u24 24) u88 88),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3739,Z7691,(R u65 Z232 65)⟩,⟨(R Z1310 u18 18),(R Z5071 u78 78),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2147,(R Z5570 u90 90),Z2147,Z2147⟩,⟨(R Z2881 u24 24),(R Z6777 u68 68),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z483 u12 12),Z4040,(R Z7843 u108 108),(R Z483 u12 12)⟩,⟨Z1501,(R Z5176 u78 78),Z1501,Z1501⟩,⟨Z2316,Z5750,Z2316,Z2316⟩,⟨Z3094,Z6980,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z749 79),Z4544,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1763 u102 102),Z5301,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2509 49),(R (R Z6047 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 (R u62 Z3268 62) 63),(R Z7158 u108 108),(R u63 (R u62 Z3268 62) 63),(R u63 (R u62 Z3268 62) 63)⟩⟩,⟨⟨Z1048,Z4801,Z1048,Z1048⟩,⟨(R (R u38 Z1946 38) u40 40),Z5436,(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨Z2683,Z6518,Z2683,Z2683⟩,⟨Z3566,(R (R Z7520 u24 24) u88 88),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3579,(R (R (R Z7526 u24 24) u88 88) u108 108),(R u1 Z4 1)⟩,⟨Z1058,Z4810,Z1058,Z1058⟩,⟨Z1990,Z5450,Z1990,Z1990⟩,⟨Z2688,Z6539,Z2688,Z2688⟩⟩,⟨⟨Z244,Z3760,Z7696,Z244⟩,⟨Z1362,(R Z5077 u78 78),Z1362,Z1362⟩,⟨Z2152,(R Z5578 u90 90),Z2152,Z2152⟩,⟨Z2886,(R (R (R Z6795 u24 24) u68 68) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4140 u78 78),Z7849,(R (R Z510 u78 78) u90 90)⟩,⟨Z1506,(R Z5190 u78 78),Z1506,Z1506⟩,⟨Z2328,Z5766,Z2328,Z2328⟩,⟨Z3106,(R Z6987 u108 108),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z754 79),Z4572,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1786,Z5310,Z1786,Z1786⟩,⟨(R u113 Z2525 113),Z6071,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3273 63),Z7167,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z35,Z3633,(R (R Z7545 u24 24) u88 88),Z35⟩,⟨Z1110,Z4834,Z1110,Z1110⟩,⟨(R u104 Z2065 104),Z5491,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u113 Z2733 113),Z6588,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z3829,Z7727,(R (R Z299 u78 78) u102 102)⟩,⟨Z1395,(R Z5100 u78 78),Z1395,Z1395⟩,⟨Z2180,Z5634,Z2180,Z2180⟩,⟨(R u113 Z2952 113),(R Z6829 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4284,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R (R Z1548 u90 90) u126 126),Z5220,(R (R Z1548 u90 90) u126 126),(R (R Z1548 u90 90) u126 126)⟩,⟨(R u38 Z2353 38),Z5819,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3140 63),Z7010,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4684,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1815,Z5341,Z1815,Z1815⟩,⟨(R u49 Z2547 49),Z6140,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3328,Z7333,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3665,Z7567,(R u1 Z91 1)⟩,⟨(R Z1180 u88 88),Z4864,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2105,(R Z5522 u90 90),Z2105,Z2105⟩,⟨Z2792,Z6659,Z2792,Z2792⟩⟩,⟨⟨Z354,Z3868,Z7758,Z354⟩,⟨(R u76 Z1430 76),(R Z5127 u78 78),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2229,Z5669,Z2229,Z2229⟩,⟨(R (R Z3014 u90 90) u126 126),(R (R Z6876 u68 68) u108 108),(R (R Z3014 u90 90) u126 126),(R (R Z3014 u90 90) u126 126)⟩⟩,⟨⟨(R Z669 u78 78),(R Z4408 u90 90),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1629,Z5245,Z1629,Z1629⟩,⟨(R (R Z2395 u102 102) u126 126),Z5848,(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨(R u62 Z3203 62),(R (R Z7054 u24 24) u88 88),(R u62 Z3203 62),(R u62 Z3203 62)⟩⟩,⟨⟨Z950,(R Z4760 u78 78),Z950,Z950⟩,⟨(R Z1844 u40 40),Z5376,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u49 Z2610 49),(R (R Z6354 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3452,(R (R Z7408 u24 24) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3710,Z7650,(R Z165 u12 12)⟩,⟨(R Z1287 u81 81),(R Z5058 u78 78),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2136,(R Z5544 u90 90),Z2136,Z2136⟩,⟨(R u127 Z2840 127),(R Z6719 u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z3980 u78 78),Z7795,(R u65 Z441 65)⟩,⟨Z1482,(R Z5153 u78 78),Z1482,Z1482⟩,⟨Z2256,Z5728,Z2256,Z2256⟩,⟨(R u127 Z3062 127),(R (R Z6951 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4492,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5274,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2466,(R Z5992 u68 68),Z2466,Z2466⟩,⟨(R u127 Z3256 127),Z7103,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z990,(R Z4785 u90 90),Z990,Z990⟩,⟨(R u38 Z1929 38),Z5415,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2667,(R (R Z6392 u24 24) u88 88),Z2667,Z2667⟩,⟨Z3524,(R (R Z7508 u24 24) u88 88),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3593,(R (R Z7530 u24 24) u88 88),(R u1 Z18 1)⟩,⟨(R Z1072 u81 81),(R Z4815 u90 90),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u104 Z2004 104),Z5460,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2693,(R Z6552 u108 108),Z2693,Z2693⟩⟩,⟨⟨Z258,Z3764,Z7703,Z258⟩,⟨Z1370,(R Z5082 u78 78),Z1370,Z1370⟩,⟨Z2156,(R Z5584 u90 90),Z2156,Z2156⟩,⟨(R u104 Z2897 104),(R (R (R Z6800 u24 24) u68 68) u88 88),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4160 u78 78),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1511,Z5197,Z1511,Z1511⟩,⟨Z2338,Z5771,Z2338,Z2338⟩,⟨Z3115,Z6992,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z761 15),Z4624,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1791,Z5323,Z1791,Z1791⟩,⟨(R u113 Z2530 113),(R Z6084 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3297 127),(R (R Z7307 u24 24) u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3642,(R (R Z7555 u24 24) u88 88),(R u1 Z40 1)⟩,⟨(R u82 Z1121 82),Z4843,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u104 Z2075 104),Z5503,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u113 Z2744 113),Z6608,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3842,Z7733,(R u15 Z320 15)⟩,⟨Z1401,(R (R Z5105 u78 78) u90 90),Z1401,Z1401⟩,⟨(R Z2184 u108 108),Z5641,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u113 Z2958 113),(R Z6836 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z618,Z4340,Z618,Z618⟩,⟨(R (R (R Z1552 u78 78) u90 90) u126 126),(R Z5225 u90 90),(R (R (R Z1552 u78 78) u90 90) u126 126),(R (R (R Z1552 u78 78) u90 90) u126 126)⟩,⟨(R u62 Z2358 62),Z5826,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u127 Z3165 127),Z7015,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R u82 (R Z911 u81 81) 82) u90 90),Z4704,(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,⟨Z1821,Z5350,Z1821,Z1821⟩,⟨(R u113 Z2570 113),Z6156,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3359,Z7349,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3677,Z7635,(R u65 Z127 65)⟩,⟨Z1247,Z4878,Z1247,Z1247⟩,⟨Z2110,(R Z5528 u90 90),Z2110,Z2110⟩,⟨(R (R Z2803 u102 102) u126 126),(R Z6675 u108 108),(R (R Z2803 u102 102) u126 126),(R (R Z2803 u102 102) u126 126)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3876,(R Z7762 u108 108),(R (R Z378 u24 24) u40 40)⟩,⟨(R u76 Z1440 76),(R Z5135 u78 78),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R Z2237 u108 108),Z5690,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3018,(R Z6882 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z689,(R Z4416 u90 90),Z689,Z689⟩,⟨Z1645,Z5251,Z1645,Z1645⟩,⟨(R (R (R Z2399 u78 78) u102 102) u126 126),Z5858,(R (R (R Z2399 u78 78) u102 102) u126 126),(R (R (R Z2399 u78 78) u102 102) u126 126)⟩,⟨(R u63 Z3238 63),(R (R Z7082 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z960,(R Z4766 u78 78),Z960,Z960⟩,⟨(R (R Z1868 u68 68) u108 108),Z5393,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u113 Z2624 113),(R (R Z6364 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3460,(R (R Z7490 u24 24) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3726,(R Z7680 u108 108),(R u1 Z200 1)⟩,⟨Z1295,(R Z5062 u78 78),Z1295,Z1295⟩,⟨Z2140,(R Z5549 u90 90),Z2140,Z2140⟩,⟨(R u127 Z2849 127),(R Z6725 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4004,(R Z7810 u108 108),(R u65 Z450 65)⟩,⟨Z1492,(R Z5167 u78 78),Z1492,Z1492⟩,⟨(R Z2266 u12 12),Z5736,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3085,(R (R Z6956 u24 24) u88 88),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z742 79),Z4508,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1723 38),Z5289,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2477,(R Z6007 u68 68),Z2477,Z2477⟩,⟨(R u127 Z3260 127),Z7127,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u82 Z998 82),Z4789,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u38 Z1933 38),(R Z5421 u90 90),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2672,(R (R Z6396 u24 24) u88 88),Z2672,Z2672⟩,⟨Z3536,(R (R Z7512 u24 24) u88 88),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3614,(R (R Z7535 u24 24) u88 88),(R u65 Z23 65)⟩,⟨Z1084,(R Z4820 u90 90),Z1084,Z1084⟩,⟨(R u104 Z2010 104),Z5466,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2697,Z6563,Z2697,Z2697⟩⟩,⟨⟨(R u38 Z263 38),Z3774,Z7709,(R u38 Z263 38)⟩,⟨Z1381,(R Z5086 u78 78),Z1381,Z1381⟩,⟨Z2162,Z5602,Z2162,Z2162⟩,⟨Z2912,(R (R (R Z6804 u24 24) u68 68) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z551 79),(R Z4173 u78 78),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u62 Z1515 62),Z5204,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2343,Z5777,Z2343,Z2343⟩,⟨(R Z3121 u108 108),Z6997,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z768 15),Z4644,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1799,(R Z5329 u90 90),Z1799,Z1799⟩,⟨(R u113 Z2535 113),Z6100,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R Z3316 u126 126),(R (R Z7311 u24 24) u88 88),(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3649,(R (R (R Z7559 u24 24) u88 88) u108 108),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z1150 u24 24),Z4849,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z5510 u90 90),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u62 Z2755 62),Z6616,(R u62 Z2755 62),(R u62 Z2755 62)⟩⟩,⟨⟨(R u79 Z335 79),Z3858,Z7740,(R u79 Z335 79)⟩,⟨Z1409,(R (R Z5111 u78 78) u90 90),Z1409,Z1409⟩,⟨(R Z2188 u108 108),Z5650,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u62 Z2978 62),(R Z6846 u68 68),(R u62 Z2978 62),(R u62 Z2978 62)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4372 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5232 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u62 (R u38 Z2362 38) 62),Z5835,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨(R u62 Z3195 62),Z7026,(R u62 Z3195 62),(R u62 Z3195 62)⟩⟩,⟨⟨(R (R u82 (R Z915 u81 81) 82) u90 90),(R Z4751 u78 78),(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨Z1828,Z5359,Z1828,Z1828⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6256,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3397,(R Z7365 u108 108),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3684,Z7640,(R Z139 u68 68)⟩,⟨Z1273,Z4886,Z1273,Z1273⟩,⟨Z2116,(R Z5534 u90 90),Z2116,Z2116⟩,⟨(R u63 Z2811 63),Z6691,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3880,Z7766,(R (R Z400 u68 68) u88 88)⟩,⟨Z1464,(R Z5142 u78 78),Z1464,Z1464⟩,⟨Z2243,Z5709,Z2243,Z2243⟩,⟨(R u63 Z3037 63),Z6920,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z693,Z4444,Z693,Z693⟩,⟨(R Z1656 u88 88),Z5260,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5869,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3247 63),(R (R Z7086 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z965 u81 81),Z4772,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z1911,Z5400,Z1911,Z1911⟩,⟨(R u113 Z2635 113),(R (R Z6379 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3467,(R (R Z7499 u24 24) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3733,Z7687,(R u65 Z225 65)⟩,⟨Z1304,(R Z5068 u78 78),Z1304,Z1304⟩,⟨Z2144,(R Z5566 u90 90),Z2144,Z2144⟩,⟨Z2859,(R Z6730 u68 68),Z2859,Z2859⟩⟩,⟨⟨Z478,Z4028,(R Z7835 u108 108),Z478⟩,⟨Z1497,(R Z5173 u78 78),Z1497,Z1497⟩,⟨Z2300,Z5744,Z2300,Z2300⟩,⟨Z3091,Z6974,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z746 79),Z4532,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1760 u102 102),Z5296,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u104 Z2495 104),(R Z6019 u68 68),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 (R u62 Z3265 62) 63),Z7135,(R u63 (R u62 Z3265 62) 63),(R u63 (R u62 Z3265 62) 63)⟩⟩,⟨⟨(R (R Z1021 u68 68) u88 88),Z4796,(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨(R u38 Z1943 38),(R Z5427 u90 90),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2680,Z6463,Z2680,Z2680⟩,⟨Z3553,(R (R (R Z7517 u24 24) u88 88) u108 108),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3618,(R (R (R Z7541 u24 24) u88 88) u108 108),(R u65 Z28 65)⟩,⟨(R (R Z1102 u18 18) u24 24),(R Z4824 u90 90),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R u104 Z2061 104),Z5481,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u49 Z2719 49),Z6572,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3823,(R Z7723 u108 108),(R Z294 u78 78)⟩,⟨Z1390,(R Z5092 u78 78),Z1390,Z1390⟩,⟨Z2170,Z5610,Z2170,Z2170⟩,⟨(R u113 Z2940 113),(R Z6820 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u76 Z594 76),Z4212,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u62 Z1519 62),Z5211,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2348,Z5783,Z2348,Z2348⟩,⟨(R u63 (R u62 Z3125 62) 63),Z7001,(R u63 (R u62 Z3125 62) 63),(R u63 (R u62 Z3125 62) 63)⟩⟩,⟨⟨(R u79 Z792 79),Z4664,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1811,(R Z5335 u90 90),Z1811,Z1811⟩,⟨(R u49 Z2542 49),Z6119,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3323,(R (R Z7316 u24 24) u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3654,(R (R Z7563 u24 24) u88 88),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1174,Z4860,Z1174,Z1174⟩,⟨Z2083,(R Z5517 u90 90),Z2083,Z2083⟩,⟨(R u62 Z2768 62),Z6624,(R u62 Z2768 62),(R u62 Z2768 62)⟩⟩,⟨⟨(R u79 Z344 79),Z3862,Z7746,(R u79 Z344 79)⟩,⟨(R u76 Z1426 76),(R Z5117 u78 78),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2197,Z5659,Z2197,Z2197⟩,⟨Z2994,(R Z6859 u68 68),Z2994,Z2994⟩⟩,⟨⟨(R u79 Z657 79),(R Z4392 u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5237,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u38 Z2366 38),Z5841,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u62 Z3199 62),Z7031,(R u62 Z3199 62),(R u62 Z3199 62)⟩⟩,⟨⟨Z935,(R Z4755 u78 78),Z935,Z935⟩,⟨Z1838,Z5369,Z1838,Z1838⟩,⟨Z2594,Z6283,Z2594,Z2594⟩,⟨Z3417,Z7395,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z157,Z3699,Z7644,Z157⟩,⟨(R (R Z1282 u81 81) u90 90),Z4898,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2131,(R Z5538 u90 90),Z2131,Z2131⟩,⟨(R u63 Z2823 63),(R Z6713 u68 68),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u1 Z426 1),Z3885,Z7791,(R u1 Z426 1)⟩,⟨Z1478,(R Z5149 u78 78),Z1478,Z1478⟩,⟨Z2248,Z5713,Z2248,Z2248⟩,⟨(R u127 Z3051 127),(R (R Z6947 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z697,Z4472,Z697,Z697⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5266,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z5974 u24 24) u68 68) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3251 127),(R (R Z7091 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z970,Z4780,Z970,Z970⟩,⟨(R Z1918 u102 102),Z5406,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2652,(R (R Z6387 u24 24) u88 88),Z2652,Z2652⟩,⟨Z3510,(R (R Z7503 u24 24) u88 88),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3741,(R Z7692 u108 108),(R u65 Z233 65)⟩,⟨Z1311,(R Z5073 u78 78),Z1311,Z1311⟩,⟨Z2148,(R Z5573 u90 90),Z2148,Z2148⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6778 u68 68),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z484,Z4044,(R Z7844 u108 108),Z484⟩,⟨Z1502,(R Z5179 u78 78),Z1502,Z1502⟩,⟨Z2318,Z5761,Z2318,Z2318⟩,⟨Z3096,Z6982,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z750 79),Z4548,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1765,Z5304,Z1765,Z1765⟩,⟨(R u49 Z2511 49),(R (R Z6048 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3269 63),Z7159,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z1051,Z4802,Z1051,Z1051⟩,⟨(R (R u38 Z1948 38) u40 40),Z5439,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨Z2684,Z6523,Z2684,Z2684⟩,⟨Z3569,(R (R Z7521 u24 24) u88 88),Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3587,(R (R Z7527 u24 24) u88 88),(R u1 Z5 1)⟩,⟨Z1059,Z4811,Z1059,Z1059⟩,⟨(R Z1999 u40 40),Z5451,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2690,Z6540,Z2690,Z2690⟩⟩,⟨⟨Z247,Z3761,Z7697,Z247⟩,⟨Z1364,(R Z5078 u78 78),Z1364,Z1364⟩,⟨Z2153,(R Z5579 u90 90),Z2153,Z2153⟩,⟨(R u104 Z2888 104),(R (R (R Z6796 u24 24) u68 68) u88 88),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z512,(R Z4144 u78 78),Z7850,Z512⟩,⟨(R u62 Z1507 62),Z5193,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2329,Z5768,Z2329,Z2329⟩,⟨Z3108,Z6988,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z755 79),Z4576,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1787,(R Z5313 u90 90),Z1787,Z1787⟩,⟨(R u113 Z2526 113),Z6072,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3274 63),Z7169,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3637,(R (R (R Z7552 u24 24) u88 88) u108 108),(R u1 Z36 1)⟩,⟨Z1111,Z4835,Z1111,Z1111⟩,⟨(R u104 Z2066 104),Z5492,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u113 Z2738 113),Z6591,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z300,Z3830,Z7728,Z300⟩,⟨Z1396,(R (R Z5102 u78 78) u90 90),Z1396,Z1396⟩,⟨Z2181,Z5635,Z2181,Z2181⟩,⟨(R u113 Z2953 113),(R Z6830 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),Z4300,(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u126 126),(R Z5222 u90 90),(R (R (R Z1549 u78 78) u90 90) u126 126),(R (R (R Z1549 u78 78) u90 90) u126 126)⟩,⟨Z2355,Z5820,Z2355,Z2355⟩,⟨(R u127 Z3162 127),(R Z7011 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4688,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1817,Z5342,Z1817,Z1817⟩,⟨(R u49 Z2549 49),Z6147,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3351,Z7335,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3671,Z7584,(R u1 Z92 1)⟩,⟨Z1181,Z4865,Z1181,Z1181⟩,⟨Z2107,(R Z5524 u90 90),Z2107,Z2107⟩,⟨(R (R Z2800 u102 102) u126 126),Z6660,(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩⟩,⟨⟨(R Z375 u40 40),Z3873,(R Z7759 u108 108),(R Z375 u40 40)⟩,⟨(R u76 Z1437 76),(R Z5128 u78 78),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2230,Z5670,Z2230,Z2230⟩,⟨(R Z3015 u90 90),(R Z6878 u68 68),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z677,(R Z4412 u90 90),Z677,Z677⟩,⟨(R Z1630 u24 24),Z5247,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2396 u78 78) u102 102),Z5850,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨(R u63 Z3232 63),Z7058,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z951,(R Z4762 u78 78),Z951,Z951⟩,⟨(R u104 Z1845 104),Z5378,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2621 113),(R (R Z6358 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3455,(R (R Z7409 u24 24) u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3719,(R Z7655 u108 108),(R Z166 u12 12)⟩,⟨Z1289,(R (R Z5059 u78 78) u90 90),Z1289,Z1289⟩,⟨Z2137,(R Z5545 u90 90),Z2137,Z2137⟩,⟨(R u127 Z2841 127),(R Z6721 u68 68),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3988,Z7806,(R u65 Z446 65)⟩,⟨Z1483,(R Z5154 u78 78),Z1483,Z1483⟩,⟨Z2259,Z5730,Z2259,Z2259⟩,⟨(R u127 Z3063 127),(R (R Z6953 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4496,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5275,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2467,(R Z5995 u68 68),Z2467,Z2467⟩,⟨(R u127 Z3257 127),Z7118,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z991 u18 18) u24 24),Z4786,(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R u38 Z1930 38),(R Z5418 u90 90),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2668,(R (R Z6393 u24 24) u88 88),Z2668,Z2668⟩,⟨Z3525,(R (R Z7509 u24 24) u88 88),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3595,(R (R Z7531 u24 24) u88 88),(R u65 Z19 65)⟩,⟨(R Z1074 u81 81),(R Z4816 u90 90),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u104 Z2006 104),Z5461,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2694,Z6555,Z2694,Z2694⟩⟩,⟨⟨(R u38 Z260 38),Z3765,Z7706,(R u38 Z260 38)⟩,⟨Z1371,(R Z5083 u78 78),Z1371,Z1371⟩,⟨Z2157,Z5595,Z2157,Z2157⟩,⟨(R u104 Z2899 104),(R (R (R (R Z6801 u24 24) u68 68) u88 88) u108 108),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4164 u78 78),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1512,Z5198,Z1512,Z1512⟩,⟨Z2339,Z5772,Z2339,Z2339⟩,⟨(R Z3118 u108 108),Z6993,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z762 15),Z4628,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1796,Z5324,Z1796,Z1796⟩,⟨(R u113 Z2531 113),Z6087,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3298 127),(R (R Z7308 u24 24) u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3644,(R (R Z7556 u24 24) u88 88),(R u1 Z42 1)⟩,⟨Z1122,Z4845,Z1122,Z1122⟩,⟨(R u104 Z2076 104),Z5504,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u113 Z2745 113),(R Z6611 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3848,(R Z7736 u108 108),(R u79 Z328 79)⟩,⟨Z1403,(R (R Z5107 u78 78) u90 90),Z1403,Z1403⟩,⟨(R Z2185 u108 108),Z5644,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2961,(R Z6840 u68 68),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z619 15),Z4348,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5227 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u38 Z2359 38),Z5828,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3166 127),Z7023,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R u82 (R Z912 u81 81) 82) u90 90),Z4712,(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90)⟩,⟨Z1822,Z5352,Z1822,Z1822⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6159,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3392,Z7352,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3680,Z7637,(R u65 Z128 65)⟩,⟨Z1248,Z4879,Z1248,Z1248⟩,⟨Z2112,(R Z5529 u90 90),Z2112,Z2112⟩,⟨(R (R Z2804 u102 102) u126 126),(R Z6676 u108 108),(R (R Z2804 u102 102) u126 126),(R (R Z2804 u102 102) u126 126)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3877,Z7763,(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1442 u90 90),(R Z5136 u78 78),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R Z2238 u108 108),Z5695,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3024 63),(R (R Z6887 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z690,Z4424,Z690,Z690⟩,⟨(R Z1653 u88 88),Z5255,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R (R (R Z2400 u78 78) u102 102) u126 126),Z5860,(R (R (R Z2400 u78 78) u102 102) u126 126),(R (R (R Z2400 u78 78) u102 102) u126 126)⟩,⟨(R u63 Z3241 63),(R (R Z7083 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z961,Z4769,Z961,Z961⟩,⟨Z1871,Z5394,Z1871,Z1871⟩,⟨(R u113 Z2632 113),(R (R Z6370 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3462,(R (R Z7491 u24 24) u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3729,(R Z7681 u108 108),(R u1 Z201 1)⟩,⟨Z1298,(R Z5063 u78 78),Z1298,Z1298⟩,⟨Z2141,(R Z5560 u90 90),Z2141,Z2141⟩,⟨(R u127 Z2850 127),(R Z6727 u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4008,Z7813,(R u65 Z452 65)⟩,⟨Z1494,(R Z5168 u78 78),Z1494,Z1494⟩,⟨(R Z2267 u12 12),Z5739,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3086,(R (R Z6957 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z743 79),Z4516,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1736,Z5290,Z1736,Z1736⟩,⟨(R Z2478 u40 40),(R (R Z6011 u68 68) u108 108),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3261 127),Z7131,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u82 Z1000 82),Z4791,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u38 Z1934 38),(R Z5423 u90 90),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2673,(R (R Z6398 u24 24) u88 88),Z2673,Z2673⟩,⟨Z3540,(R (R Z7513 u24 24) u88 88),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3615,(R (R Z7536 u24 24) u88 88),(R u65 Z24 65)⟩,⟨Z1085,(R Z4821 u90 90),Z1085,Z1085⟩,⟨(R u104 Z2013 104),Z5469,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2698,Z6564,Z2698,Z2698⟩⟩,⟨⟨(R u38 Z267 38),Z3793,Z7710,(R u38 Z267 38)⟩,⟨Z1382,(R (R Z5088 u78 78) u90 90),Z1382,Z1382⟩,⟨Z2167,Z5604,Z2167,Z2167⟩,⟨(R u49 Z2920 49),(R (R (R Z6805 u24 24) u68 68) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4176 u78 78),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u62 Z1516 62),Z5205,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2344,Z5779,Z2344,Z2344⟩,⟨(R Z3122 u108 108),Z6998,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4652,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1800,(R Z5330 u90 90),Z1800,Z1800⟩,⟨(R u113 Z2537 113),Z6111,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3317,(R (R Z7312 u24 24) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3651,(R (R (R Z7560 u24 24) u88 88) u108 108),(R u65 Z68 65)⟩,⟨(R Z1153 u24 24),Z4852,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5511 u90 90),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u38 Z2763 38),Z6619,(R u38 Z2763 38),(R u38 Z2763 38)⟩⟩,⟨⟨(R u79 Z340 79),Z3859,Z7742,(R u79 Z340 79)⟩,⟨Z1412,(R (R Z5112 u78 78) u90 90),Z1412,Z1412⟩,⟨Z2189,Z5653,Z2189,Z2189⟩,⟨Z2981,(R Z6848 u68 68),Z2981,Z2981⟩⟩,⟨⟨(R u15 Z631 15),(R Z4376 u90 90),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5233 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u38 Z2363 38),Z5838,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u62 Z3196 62),(R Z7027 u108 108),(R u62 Z3196 62),(R u62 Z3196 62)⟩⟩,⟨⟨Z917,(R Z4752 u78 78),Z917,Z917⟩,⟨Z1832,Z5360,Z1832,Z1832⟩,⟨(R u113 Z2575 113),Z6263,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3399,Z7368,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z147,Z3686,Z7641,Z147⟩,⟨Z1274,Z4887,Z1274,Z1274⟩,⟨Z2122,(R Z5535 u90 90),Z2122,Z2122⟩,⟨(R u63 Z2814 63),Z6695,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z406,Z3881,Z7774,Z406⟩,⟨Z1465,(R Z5144 u78 78),Z1465,Z1465⟩,⟨Z2244,Z5710,Z2244,Z2244⟩,⟨(R u127 Z3045 127),Z6929,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z694,Z4448,Z694,Z694⟩,⟨(R Z1657 u88 88),Z5261,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5914,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3248 127),(R (R Z7087 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z966 u81 81),Z4773,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z1912,Z5401,Z1912,Z1912⟩,⟨(R u113 Z2636 113),(R (R (R Z6382 u24 24) u88 88) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3498,(R (R Z7500 u24 24) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3735,Z7688,(R u65 Z226 65)⟩,⟨Z1307,(R Z5069 u78 78),Z1307,Z1307⟩,⟨Z2145,(R Z5568 u90 90),Z2145,Z2145⟩,⟨Z2860,(R (R (R Z6734 u24 24) u68 68) u88 88),Z2860,Z2860⟩⟩,⟨⟨(R Z481 u12 12),Z4032,Z7837,(R Z481 u12 12)⟩,⟨Z1499,(R Z5174 u78 78),Z1499,Z1499⟩,⟨Z2303,Z5747,Z2303,Z2303⟩,⟨Z3092,Z6978,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z747 79),Z4536,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1761 u102 102),Z5299,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u104 Z2500 104),(R Z6023 u68 68),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨(R u63 (R u62 Z3266 62) 63),Z7136,(R u63 (R u62 Z3266 62) 63),(R u63 (R u62 Z3266 62) 63)⟩⟩,⟨⟨Z1023,Z4797,Z1023,Z1023⟩,⟨(R u38 Z1944 38),(R Z5428 u90 90),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2681,(R Z6475 u108 108),Z2681,Z2681⟩,⟨Z3560,(R (R Z7518 u24 24) u88 88),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3619,(R (R Z7542 u24 24) u88 88),(R u65 Z30 65)⟩,⟨(R u82 Z1107 82),Z4826,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u104 Z2062 104),Z5486,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u113 Z2727 113),Z6579,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3826,(R Z7724 u108 108),(R (R Z295 u78 78) u102 102)⟩,⟨Z1392,(R Z5095 u78 78),Z1392,Z1392⟩,⟨Z2171,Z5614,Z2171,Z2171⟩,⟨(R u113 Z2943 113),(R (R Z6824 u68 68) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u76 Z603 76),Z4216,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u62 Z1520 62),Z5212,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u38 Z2350 38),Z5784,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 (R u62 Z3126 62) 63),Z7005,(R u63 (R u62 Z3126 62) 63),(R u63 (R u62 Z3126 62) 63)⟩⟩,⟨⟨(R u79 Z793 79),Z4668,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1812,(R Z5336 u90 90),Z1812,Z1812⟩,⟨(R u49 Z2543 49),Z6131,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3324,(R (R Z7317 u24 24) u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z88,Z3656,(R (R Z7564 u24 24) u88 88),Z88⟩,⟨(R Z1176 u88 88),Z4861,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2084,(R Z5518 u90 90),Z2084,Z2084⟩,⟨(R u38 Z2769 38),Z6628,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u79 Z346 79),Z3863,(R Z7754 u108 108),(R u79 Z346 79)⟩,⟨Z1427,(R Z5123 u78 78),Z1427,Z1427⟩,⟨Z2198,Z5660,Z2198,Z2198⟩,⟨Z3005,(R Z6860 u68 68),Z3005,Z3005⟩⟩,⟨⟨(R u79 Z658 79),(R Z4396 u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1606,Z5239,Z1606,Z1606⟩,⟨(R u62 Z2367 62),Z5843,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u62 Z3200 62),Z7032,(R u62 Z3200 62),(R u62 Z3200 62)⟩⟩,⟨⟨Z941,(R Z4756 u78 78),Z941,Z941⟩,⟨(R Z1840 u40 40),Z5370,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2597 49),Z6311,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3418,(R (R Z7400 u24 24) u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z160,Z3703,(R Z7647 u108 108),Z160⟩,⟨(R (R Z1283 u81 81) u90 90),Z4899,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2133,(R Z5539 u90 90),Z2133,Z2133⟩,⟨(R u63 Z2826 63),(R Z6715 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z434 65),Z3886,Z7792,(R u65 Z434 65)⟩,⟨Z1479,(R Z5150 u78 78),Z1479,Z1479⟩,⟨Z2250,Z5714,Z2250,Z2250⟩,⟨(R u127 Z3056 127),(R (R Z6948 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4476,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5270,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z5975 u24 24) u68 68) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3252 127),(R (R Z7092 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z978,Z4781,Z978,Z978⟩,⟨(R Z1919 u102 102),Z5409,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2664,(R (R Z6388 u24 24) u88 88),Z2664,Z2664⟩,⟨Z3514,(R (R Z7504 u24 24) u88 88),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3756,Z7693,(R u65 Z237 65)⟩,⟨(R Z1314 u18 18),(R (R Z5074 u78 78) u90 90),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2149,(R Z5574 u90 90),Z2149,Z2149⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R (R Z6779 u24 24) u68 68) u88 88),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4124 u78 78),(R Z7845 u108 108),(R Z485 u12 12)⟩,⟨Z1503,(R Z5183 u78 78),Z1503,Z1503⟩,⟨Z2319,Z5762,Z2319,Z2319⟩,⟨Z3097,Z6983,Z3097,Z3097⟩⟩,⟨⟨(R u79 Z751 79),Z4560,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1770,Z5305,Z1770,Z1770⟩,⟨(R u49 Z2515 49),Z6063,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3270 63),Z7161,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z1052,Z4803,Z1052,Z1052⟩,⟨(R (R u38 Z1950 38) u40 40),Z5440,(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨Z2685,Z6526,Z2685,Z2685⟩,⟨Z3572,(R (R Z7522 u24 24) u88 88),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3589,(R (R Z7528 u24 24) u88 88),(R u1 Z9 1)⟩,⟨Z1063,(R Z4813 u90 90),Z1063,Z1063⟩,⟨(R Z2001 u40 40),Z5454,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2691,Z6547,Z2691,Z2691⟩⟩,⟨⟨Z249,Z3762,Z7701,Z249⟩,⟨Z1366,(R Z5080 u78 78),Z1366,Z1366⟩,⟨Z2154,(R Z5581 u90 90),Z2154,Z2154⟩,⟨(R u104 Z2891 104),(R (R (R Z6797 u24 24) u68 68) u88 88),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4148 u78 78),Z7851,(R u15 Z531 15)⟩,⟨Z1508,(R Z5194 u90 90),Z1508,Z1508⟩,⟨Z2330,Z5769,Z2330,Z2330⟩,⟨Z3110,Z6990,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z757 79),Z4580,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1788,Z5317,Z1788,Z1788⟩,⟨(R u113 Z2527 113),Z6080,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3295 127),Z7172,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3639,(R (R Z7553 u24 24) u88 88),(R u1 Z37 1)⟩,⟨(R u82 Z1119 82),Z4836,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R u104 Z2073 104),Z5496,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u113 Z2739 113),Z6595,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3831,Z7729,(R u15 Z308 15)⟩,⟨Z1398,(R (R Z5103 u78 78) u90 90),Z1398,Z1398⟩,⟨Z2182,Z5636,Z2182,Z2182⟩,⟨(R u113 Z2955 113),(R (R Z6834 u68 68) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),Z4304,(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨(R (R Z1550 u78 78) u126 126),(R Z5223 u90 90),(R (R Z1550 u78 78) u126 126),(R (R Z1550 u78 78) u126 126)⟩,⟨(R u62 (R u38 Z2356 38) 62),Z5823,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨(R u127 Z3163 127),Z7012,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u82 Z902 82),Z4696,(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z1818,Z5348,Z1818,Z1818⟩,⟨(R u113 Z2568 113),(R Z6151 u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3352,Z7339,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3672,Z7633,(R u1 Z104 1)⟩,⟨Z1235,Z4866,Z1235,Z1235⟩,⟨Z2108,(R Z5525 u90 90),Z2108,Z2108⟩,⟨(R Z2801 u126 126),Z6663,(R Z2801 u126 126),(R Z2801 u126 126)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3874,(R Z7760 u108 108),(R (R Z376 u24 24) u40 40)⟩,⟨Z1438,(R Z5131 u78 78),Z1438,Z1438⟩,⟨Z2235,Z5685,Z2235,Z2235⟩,⟨(R (R Z3016 u90 90) u126 126),(R Z6879 u68 68),(R (R Z3016 u90 90) u126 126),(R (R Z3016 u90 90) u126 126)⟩⟩,⟨⟨Z680,(R Z4413 u90 90),Z680,Z680⟩,⟨(R Z1631 u24 24),Z5248,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2397 u78 78) u126 126),Z5853,(R (R Z2397 u78 78) u126 126),(R (R Z2397 u78 78) u126 126)⟩,⟨(R u63 Z3234 63),(R Z7063 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z952,(R Z4764 u78 78),Z952,Z952⟩,⟨(R u104 Z1850 104),Z5379,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2622 113),(R (R Z6362 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3456,(R (R Z7410 u24 24) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3722,Z7663,(R Z167 u12 12)⟩,⟨Z1292,(R Z5060 u78 78),Z1292,Z1292⟩,⟨Z2138,(R Z5547 u90 90),Z2138,Z2138⟩,⟨(R u127 Z2846 127),(R Z6722 u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z3996 u90 90),Z7807,(R u65 Z447 65)⟩,⟨Z1490,(R Z5155 u78 78),Z1490,Z1490⟩,⟨Z2263,Z5734,Z2263,Z2263⟩,⟨Z3068,(R (R (R Z6954 u24 24) u88 88) u108 108),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z735 15),Z4500,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5285,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2475 u40 40),(R Z5999 u68 68),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3258 127),(R Z7123 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z995 u24 24),Z4787,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u38 Z1931 38),(R Z5419 u90 90),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2670,(R (R Z6394 u24 24) u88 88),Z2670,Z2670⟩,⟨Z3528,(R (R Z7510 u24 24) u88 88),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3596,(R (R Z7533 u24 24) u88 88),(R u65 Z20 65)⟩,⟨(R Z1075 u81 81),(R Z4818 u90 90),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u104 Z2007 104),Z5462,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2695,Z6556,Z2695,Z2695⟩⟩,⟨⟨Z261,Z3767,(R Z7707 u108 108),Z261⟩,⟨Z1375,(R Z5084 u78 78),Z1375,Z1375⟩,⟨Z2159,Z5598,Z2159,Z2159⟩,⟨(R u104 Z2902 104),(R (R (R Z6802 u24 24) u68 68) u88 88),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4168 u78 78),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u62 Z1513 62),Z5200,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2341,Z5774,Z2341,Z2341⟩,⟨Z3119,Z6995,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z766 15),Z4636,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1797,(R Z5327 u90 90),Z1797,Z1797⟩,⟨(R u113 Z2532 113),Z6095,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3299 127),(R (R Z7309 u24 24) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3645,(R (R (R Z7557 u24 24) u88 88) u108 108),(R u1 Z44 1)⟩,⟨(R Z1126 u88 88),Z4846,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u104 (R Z2077 u102 102) 104),Z5506,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨Z2750,(R Z6612 u108 108),Z2750,Z2750⟩⟩,⟨⟨(R u79 Z331 79),Z3849,Z7737,(R u79 Z331 79)⟩,⟨Z1405,(R (R Z5108 u78 78) u90 90),Z1405,Z1405⟩,⟨(R Z2186 u108 108),Z5647,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2965,(R (R Z6843 u68 68) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z620 15),Z4356,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5229 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u62 Z2360 62),Z5830,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R Z3175 u126 126),Z7024,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u82 (R Z913 u81 81) 82),Z4716,(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨Z1826,Z5353,Z1826,Z1826⟩,⟨(R u113 Z2572 113),Z6163,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3393,(R Z7357 u108 108),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3682,(R Z7638 u108 108),(R u65 Z129 65)⟩,⟨Z1259,Z4880,Z1259,Z1259⟩,⟨Z2113,(R Z5530 u90 90),Z2113,Z2113⟩,⟨(R (R Z2805 u102 102) u126 126),(R Z6679 u108 108),(R (R Z2805 u102 102) u126 126),(R (R Z2805 u102 102) u126 126)⟩⟩,⟨⟨(R u104 Z383 104),Z3878,Z7764,(R u104 Z383 104)⟩,⟨Z1447,(R Z5138 u78 78),Z1447,Z1447⟩,⟨(R Z2240 u108 108),Z5702,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3025 63),Z6898,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z691,Z4428,Z691,Z691⟩,⟨(R Z1654 u88 88),Z5256,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2401,Z5864,Z2401,Z2401⟩,⟨(R u63 Z3244 63),(R (R Z7084 u24 24) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z963,(R Z4770 u90 90),Z963,Z963⟩,⟨(R u38 Z1873 38),Z5397,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2633 113),(R (R Z6371 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3464,(R (R (R Z7496 u24 24) u88 88) u108 108),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3730,Z7683,(R u1 Z213 1)⟩,⟨Z1300,(R Z5065 u78 78),Z1300,Z1300⟩,⟨Z2142,(R Z5563 u90 90),Z2142,Z2142⟩,⟨(R u127 Z2852 127),(R Z6728 u68 68),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z455,Z4020,Z7815,Z455⟩,⟨Z1495,(R Z5169 u78 78),Z1495,Z1495⟩,⟨(R Z2268 u12 12),Z5740,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3087,(R (R Z6958 u24 24) u88 88),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z744 79),Z4524,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1753,Z5294,Z1753,Z1753⟩,⟨(R Z2479 u40 40),(R Z6015 u68 68),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3263 127),(R Z7132 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z1005,Z4793,Z1005,Z1005⟩,⟨(R u38 Z1941 38),(R Z5424 u90 90),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2678,(R (R Z6399 u24 24) u88 88),Z2678,Z2678⟩,⟨Z3542,(R (R Z7514 u24 24) u88 88),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3616,(R (R Z7537 u24 24) u88 88),(R u65 Z25 65)⟩,⟨Z1086,(R Z4822 u90 90),Z1086,Z1086⟩,⟨Z2015,Z5470,Z2015,Z2015⟩,⟨Z2699,Z6568,Z2699,Z2699⟩⟩,⟨⟨Z276,Z3794,Z7711,Z276⟩,⟨Z1388,(R Z5090 u78 78),Z1388,Z1388⟩,⟨Z2168,Z5605,Z2168,Z2168⟩,⟨(R u49 Z2921 49),(R Z6816 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4180 u78 78),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1517,Z5206,Z1517,Z1517⟩,⟨Z2345,Z5780,Z2345,Z2345⟩,⟨(R Z3123 u108 108),Z6999,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4656,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1801,(R Z5332 u90 90),Z1801,Z1801⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z6114 u24 24) u88 88),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3318,(R (R Z7314 u24 24) u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3652,(R (R Z7561 u24 24) u88 88),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1154 u24 24),Z4856,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 Z2081 104),(R Z5514 u90 90),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u38 Z2765 38),Z6621,(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨(R u79 Z341 79),Z3860,(R Z7743 u108 108),(R u79 Z341 79)⟩,⟨(R Z1418 u12 12),(R (R Z5113 u78 78) u90 90),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2191,Z5655,Z2191,Z2191⟩,⟨(R u62 Z2984 62),(R (R Z6851 u68 68) u108 108),(R u62 Z2984 62),(R u62 Z2984 62)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4380 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5235,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u62 Z2364 62),Z5839,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u62 Z3197 62),(R Z7028 u108 108),(R u62 Z3197 62),(R u62 Z3197 62)⟩⟩,⟨⟨Z922,(R Z4753 u78 78),Z922,Z922⟩,⟨Z1833,Z5363,Z1833,Z1833⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6279,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3412,(R Z7389 u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z151,Z3688,Z7642,Z151⟩,⟨Z1277,Z4890,Z1277,Z1277⟩,⟨Z2125,(R Z5536 u90 90),Z2125,Z2125⟩,⟨(R u63 Z2815 63),Z6700,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z414 1),Z3882,(R Z7788 u108 108),(R u1 Z414 1)⟩,⟨Z1470,(R Z5145 u78 78),Z1470,Z1470⟩,⟨Z2245,Z5711,Z2245,Z2245⟩,⟨(R u127 Z3049 127),(R (R Z6932 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z695,Z4456,Z695,Z695⟩,⟨Z1659,Z5264,Z1659,Z1659⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5955 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3249 127),(R (R Z7089 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z967 u81 81),Z4774,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z1913,Z5404,Z1913,Z1913⟩,⟨Z2645,(R (R (R Z6383 u24 24) u88 88) u108 108),Z2645,Z2645⟩,⟨Z3505,(R (R Z7501 u24 24) u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3738,Z7689,(R u65 Z227 65)⟩,⟨(R Z1309 u18 18),(R Z5070 u78 78),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2146,(R Z5569 u90 90),Z2146,Z2146⟩,⟨(R Z2880 u40 40),(R (R (R Z6765 u24 24) u68 68) u88 88),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R Z482 u12 12),Z4036,Z7839,(R Z482 u12 12)⟩,⟨Z1500,(R Z5175 u78 78),Z1500,Z1500⟩,⟨Z2304,Z5748,Z2304,Z2304⟩,⟨Z3093,Z6979,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z748 79),Z4540,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1762,Z5300,Z1762,Z1762⟩,⟨(R Z2503 u108 108),(R (R Z6046 u24 24) u88 88),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 (R u62 Z3267 62) 63),Z7146,(R u63 (R u62 Z3267 62) 63),(R u63 (R u62 Z3267 62) 63)⟩⟩,⟨⟨Z1046,(R Z4799 u90 90),Z1046,Z1046⟩,⟨(R (R u38 Z1945 38) u40 40),(R Z5429 u90 90),(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨Z2682,Z6479,Z2682,Z2682⟩,⟨Z3563,(R (R Z7519 u24 24) u88 88),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3620,(R (R Z7543 u24 24) u88 88),(R u65 Z32 65)⟩,⟨(R u82 Z1108 82),Z4827,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u104 Z2063 104),Z5488,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u113 Z2731 113),(R Z6583 u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3827,(R Z7725 u108 108),(R (R Z297 u78 78) u102 102)⟩,⟨Z1393,(R Z5098 u78 78),Z1393,Z1393⟩,⟨Z2172,Z5615,Z2172,Z2172⟩,⟨(R u113 Z2946 113),(R Z6826 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z4240,(R u76 (R Z612 u68 68) 76),(R u76 (R Z612 u68 68) 76)⟩,⟨Z1528,Z5214,Z1528,Z1528⟩,⟨(R u62 Z2351 62),Z5786,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u63 (R u62 Z3127 62) 63),Z7006,(R u63 (R u62 Z3127 62) 63),(R u63 (R u62 Z3127 62) 63)⟩⟩,⟨⟨(R u79 Z794 79),Z4676,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1813,(R Z5337 u90 90),Z1813,Z1813⟩,⟨(R u49 Z2544 49),Z6135,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3325,(R (R Z7318 u24 24) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3660,(R (R Z7565 u24 24) u88 88),(R u1 Z89 1)⟩,⟨(R Z1177 u88 88),Z4862,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2099,(R Z5519 u90 90),Z2099,Z2099⟩,⟨(R u62 (R u38 Z2773 38) 62),(R Z6654 u108 108),(R u62 (R u38 Z2773 38) 62),(R u62 (R u38 Z2773 38) 62)⟩⟩,⟨⟨Z349,Z3864,Z7755,Z349⟩,⟨(R u76 Z1428 76),(R Z5124 u78 78),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2212,Z5661,Z2212,Z2212⟩,⟨(R Z3012 u126 126),(R Z6861 u68 68),(R Z3012 u126 126),(R Z3012 u126 126)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4400 u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1627 u24 24),Z5240,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u62 (R u38 Z2368 38) 62),Z5844,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨(R u62 Z3201 62),Z7033,(R u62 Z3201 62),(R u62 Z3201 62)⟩⟩,⟨⟨Z948,(R Z4757 u78 78),Z948,Z948⟩,⟨(R Z1841 u40 40),Z5371,(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R u49 Z2598 49),Z6315,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3420,(R (R Z7402 u24 24) u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3706,Z7648,(R Z163 u12 12)⟩,⟨(R (R Z1285 u81 81) u90 90),Z4901,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2134,(R Z5540 u90 90),Z2134,Z2134⟩,⟨(R u127 Z2834 127),(R (R (R Z6717 u24 24) u68 68) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3930,Z7793,(R u65 Z437 65)⟩,⟨Z1480,(R Z5151 u78 78),Z1480,Z1480⟩,⟨Z2253,Z5715,Z2253,Z2253⟩,⟨(R u127 Z3057 127),(R (R Z6949 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4484,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5271,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5987 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3253 127),(R (R Z7093 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z979,Z4782,Z979,Z979⟩,⟨(R Z1920 u102 102),Z5412,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2665,(R (R Z6390 u24 24) u88 88),Z2665,Z2665⟩,⟨Z3515,(R (R Z7506 u24 24) u88 88),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3758,Z7694,(R u65 Z238 65)⟩,⟨Z1341,(R Z5075 u78 78),Z1341,Z1341⟩,⟨Z2150,(R Z5575 u90 90),Z2150,Z2150⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R (R Z6793 u24 24) u68 68) u88 88),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4132 u78 78),(R Z7846 u108 108),(R u76 Z489 76)⟩,⟨(R u62 Z1504 62),(R Z5187 u78 78),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2326,Z5763,Z2326,Z2326⟩,⟨Z3099,Z6984,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z752 79),Z4564,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1772,Z5307,Z1772,Z1772⟩,⟨(R u49 Z2522 49),Z6064,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3271 63),Z7162,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z1053,Z4806,Z1053,Z1053⟩,⟨Z1977,Z5443,Z1977,Z1977⟩,⟨Z2686,Z6535,Z2686,Z2686⟩,⟨Z3575,(R (R Z7523 u24 24) u88 88),Z3575,Z3575⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35318 ok35318)
