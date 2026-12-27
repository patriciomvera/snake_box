import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s33203 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178841) (lf 9002839868166017318962) (lf 57349)) (node (lf 8633913990596238000266) (lf 7379517370382741323804) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 51132727140427) (lf 9298113889528636407886) (lf 51132727140427) (lf 51132727140427)) (node (lf 138554573144292) (lf 8560136003903971360780) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 1155085) (lf 819744752848519196) (lf 8560226102284798001212) (lf 1155085)) (node (lf 65424633258023) (lf 9298023796645367906344) (lf 65424633258023) (lf 65424633258023)) (node (lf 8929206032956583854226) (lf 134155384815636) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1135043461982863572) (lf 936852081955274772) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 6107144219) (lf 1135014320695902262) (lf 6107144219) (lf 6107144219)) (node (lf 1548349) (lf 837765192095268910) (lf 1548349) (lf 1548349)) (node (lf 9224371956933029609626) (lf 16376389748) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249050869) (lf 909830483788398628) (lf 17249050869) (lf 17249050869))) (node (node (lf 352291) (lf 92364077334544) (lf 352291) (lf 352291)) (node (lf 1663171) (lf 116560447045686) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 122609640079442) (lf 7047274567) (lf 7047274567)) (node (lf 3375389) (lf 101167015591986) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335435) (lf 3285391) (lf 846777890921480248) (lf 1335435)) (node (lf 11142328850567594819598) (lf 7822320292945868685340) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 131405666967751) (lf 119861129461846) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040911023) (lf 9002956940865608237068) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301739535) (lf 900812295390167080) (lf 8117513256112264724548) (lf 5301739535)) (node (lf 9076653869361651826838) (lf 8855392010868080934952) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48933972254741) (lf 122609640030244) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577650871) (lf 1098992666072973332) (lf 16577650871) (lf 16577650871))) (node (node (lf 51131384569877) (lf 981890282822516800) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723839311901) (lf 864793387331960884) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103053717661) (lf 860290895269298232) (lf 139103053717661) (lf 139103053717661)) (node (lf 2105591) (lf 111056580591652) (lf 2105591) (lf 2105591))) (node (node (lf 30239321546759) (lf 12482723856) (lf 30239321546759) (lf 30239321546759)) (node (lf 118211393167559) (lf 7822320312737077985344) (lf 118211393167559) (lf 118211393167559)) (node (lf 57731273269289) (lf 936825693675880460) (lf 57731273269289) (lf 57731273269289)) (node (lf 3375401) (lf 127555697705016) (lf 3375401) (lf 3375401)))) (node (node (node (lf 4765048839) (lf 3187075) (lf 909828285704781880) (lf 4765048839)) (node (lf 102816619585683) (lf 138548935098396) (lf 102816619585683) (lf 102816619585683)) (node (lf 62127843434569) (lf 1004410478438940684) (lf 62127843434569) (lf 62127843434569)) (node (lf 8255332403) (lf 11408850964) (lf 8255332403) (lf 8255332403))) (node (node (lf 5570207763) (lf 94568939356204) (lf 8560235120479169036368) (lf 5570207763)) (node (lf 12953526455) (lf 1135001672419278892) (lf 12953526455) (lf 12953526455)) (node (lf 1761367) (lf 860285396771553322) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284712) (lf 945849385739436068) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 990895282651873420) (lf 981897979403911246) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1135012671898730668) (lf 1135017065582231604) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 942187) (lf 1044940129527726140) (lf 942187) (lf 942187)) (node (lf 8658067569) (lf 107763280150566) (lf 8658067569) (lf 8658067569))) (node (node (lf 8486322021408760414342) (lf 14362001424) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 48933703852103) (lf 1135017065582264392) (lf 48933703852103) (lf 48933703852103)) (node (lf 136905372803301) (lf 93467883945996) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391803) (lf 127556503011396) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1646761) (lf 100066497314832) (lf 882808886963765308) (lf 1646761)) (node (lf 29140480991253) (lf 11274715176) (lf 29140480991253) (lf 29140480991253)) (node (lf 50033618231379) (lf 1826836) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727329169461) (lf 891810587452260372) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1237015) (lf 119857706909748) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 109962706092076) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12691900403601495457864) (lf 14966882372) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 16846250203) (lf 846774590507466788) (lf 16846250203) (lf 16846250203))) (node (node (lf 1826971) (lf 1135026965952036954) (lf 1826971) (lf 1826971)) (node (lf 96718788228421268288241696) (lf 14630469684) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1597603) (lf 122608834773062) (lf 1597603) (lf 1597603)) (node (lf 3285391) (lf 9003001991155533185062) (lf 3285391) (lf 3285391))) (node (node (lf 32438613270539) (lf 774704902915325980) (lf 32438613270539) (lf 32438613270539)) (node (lf 1044949476249747652) (lf 981901273039798348) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1958123) (lf 6936804511016068513804) (lf 1958123) (lf 1958123)) (node (lf 3162439) (lf 127557308317776) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 155659) (lf 3391835) (lf 9002857882564526833714) (lf 155659)) (node (lf 24741897609229) (lf 7379535384781250838556) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132458688525) (lf 131955220676686) (lf 51132458688525) (lf 51132458688525)) (node (lf 138554170441900) (lf 7674728317161321299980) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 42334217805837) (lf 927831143905607708) (lf 1098981670956761148) (lf 42334217805837)) (node (lf 93696104730988573316399126) (lf 7896107275837910876200) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 64327403610195) (lf 105015306240036) (lf 64327403610195) (lf 64327403610195)) (node (lf 2023543) (lf 1098981670956531732) (lf 2023543) (lf 2023543))) (node (node (lf 12550643867) (lf 927848738104918074) (lf 12550643867) (lf 12550643867)) (node (lf 68723839311931) (lf 1135002771930906670) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718605909) (lf 1004410480989077554) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249050813) (lf 1098981670956531748) (lf 17249050813) (lf 17249050813))) (node (node (lf 1466531) (lf 94561490010128) (lf 1466531) (lf 1466531)) (node (lf 97926681115943860034904130) (lf 7822284280641524072506) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16577798375) (lf 120959097602136) (lf 16577798375) (lf 16577798375)) (node (lf 3522845) (lf 11946098738) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 7305793459875714990136) (lf 7158066364012550996100)) (node (lf 131403384938639) (lf 954848888547278876) (lf 131403384938639) (lf 131403384938639)) (node (lf 113813078204559) (lf 138552827412566) (lf 113813078204559) (lf 113813078204559)) (node (lf 1657395039200723048) (lf 294932) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 11745222791) (lf 963877533915988008) (lf 9003002007648207601732) (lf 11745222791)) (node (lf 31339772813353) (lf 136350717116456) (lf 31339772813353) (lf 31339772813353)) (node (lf 64327672045589) (lf 127556167467044) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528306077753) (lf 120952453791764) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 85837127663781805736280076) (lf 1116998271643877440) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723570745373) (lf 12482723892) (lf 68723570745373) (lf 68723570745373)) (node (lf 138553297895580) (lf 936853738202202168) (lf 138553297895580) (lf 138553297895580)) (node (lf 2056439) (lf 115454627168292) (lf 2056439) (lf 2056439))) (node (node (lf 88859811120682653817520134) (lf 13422362640) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 118210990497927) (lf 12885524544) (lf 118210990497927) (lf 118210990497927)) (node (lf 62129453998121) (lf 9395535884) (lf 62129453998121) (lf 62129453998121)) (node (lf 3408175) (lf 111063291478076) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1630343) (lf 3416479) (lf 8560226100085774745656) (lf 1630343)) (node (lf 837769598262853778) (lf 774711499985092648) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 44535388905489) (lf 945860934504169484) (lf 44535388905489) (lf 44535388905489)) (node (lf 16443662547) (lf 11945787412) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013756563) (lf 1116987276527599660) (lf 8560280156475442823248) (lf 12013756563)) (node (lf 16711622839) (lf 7084387488397454164012) (lf 16711622839) (lf 16711622839)) (node (lf 135804116066455) (lf 1004413778987139114) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058410315186360) (lf 12348489764) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 221207) (lf 1135020366734786638) (lf 221207) (lf 221207)) (node (lf 1135012671898615964) (lf 622644) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 1990885) (lf 909834889686761540) (lf 1990885) (lf 1990885)) (node (lf 8657969217) (lf 11140792358) (lf 8657969217) (lf 8657969217))) (node (node (lf 57727112241189) (lf 16912449552) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874309) (lf 8855392028460266979400) (lf 57729796874309) (lf 57729796874309)) (node (lf 136905372803273) (lf 765688908372852748) (lf 136905372803273) (lf 136905372803273)) (node (lf 3375425) (lf 120959567364166) (lf 3375425) (lf 3375425)))) (node (node (node (lf 5033271307) (lf 113260637044752) (lf 7453376421863937851452) (lf 5033271307)) (node (lf 64325524332597) (lf 7379517376979811090472) (lf 64325524332597) (lf 64325524332597)) (node (lf 120410953392339) (lf 122608163454996) (lf 120410953392339) (lf 120410953392339)) (node (lf 112434528969722038816768052) (lf 1044932977064558612) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1499287) (lf 138551552344116) (lf 1499287) (lf 1499287)) (node (lf 103916399583387) (lf 11543347244) (lf 103916399583387) (lf 103916399583387)) (node (lf 67626072694859) (lf 14966931530) (lf 67626072694859) (lf 67626072694859)) (node (lf 2072701) (lf 945853783786012708) (lf 2072701) (lf 2072701))) (node (node (lf 1564815) (lf 16644595832) (lf 1564815) (lf 1564815)) (node (lf 141300197728441) (lf 7822257256844736544822) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047258181) (lf 1004418179181199434) (lf 7047258181) (lf 7047258181)) (node (lf 3326221) (lf 107763548586026) (lf 3326221) (lf 3326221))) (node (node (lf 90068884532266470469812234) (lf 783712102170083356) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 58829979623499) (lf 1135023662652096588) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040943819) (lf 7674674273965792755724) (lf 16040943819) (lf 16040943819)) (node (lf 3162443) (lf 127557442535506) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 891810588660383794) (lf 1204357)) (node (lf 12684992683) (lf 9297996768450533867548) (lf 12684992683) (lf 12684992683)) (node (lf 51132458639373) (lf 117661971955796) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449731119) (lf 9002893890470824935436) (lf 7449731119) (lf 7449731119))) (node (node (lf 774704907278172292) (lf 13087506460) (lf 9002902928456405270596) (lf 774704907278172292)) (node (lf 135802102669479) (lf 9298059825442386935848) (lf 135802102669479) (lf 135802102669479)) (node (lf 51132995624981) (lf 105015977410596) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130803) (lf 990899676335603732) (lf 16712130803) (lf 16712130803))) (node (node (lf 12550627467) (lf 12483584058) (lf 12550627467) (lf 12550627467)) (node (lf 33539064438813) (lf 109962840309806) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725718605853) (lf 945860937054306354) (lf 68725718605853) (lf 68725718605853)) (node (lf 139104664395965) (lf 107758045659172) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 88255274414894044227608610) (lf 954857684640038928) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 97926681115943859833552900) (lf 109963645616186) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911015) (lf 134155384815704) (lf 16040911015) (lf 16040911015)) (node (lf 3522847) (lf 103366441533496) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483200005) (lf 3195253) (lf 8117450199120411656248) (lf 2483200005)) (node (lf 1071961176664227982) (lf 7822347314543632957468) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8191291231262545068174) (lf 122604942032908) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194321) (lf 114354578292756) (lf 16175194321) (lf 16175194321))) (node (node (lf 1224996691971784716) (lf 1080956280485314600) (lf 1044943972181147718) (lf 1224996691971784716)) (node (lf 66524279136297) (lf 837764092583641132) (lf 66524279136297) (lf 66524279136297)) (node (lf 134704470319301) (lf 1004400584578973734) (lf 134704470319301) (lf 134704470319301)) (node (lf 113643749955258445950812216) (lf 1098999263142838292) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 103914654638221) (lf 113260637044812) (lf 103914654638221) (lf 103914654638221)) (node (lf 103916399599773) (lf 954868679756480564) (lf 103916399599773) (lf 103916399599773)) (node (lf 778319) (lf 990896933730746424) (lf 778319) (lf 778319)) (node (lf 2023663) (lf 134148203937828) (lf 2023663) (lf 2023663))) (node (node (lf 127005338443943) (lf 136347495530512) (lf 127005338443943) (lf 127005338443943)) (node (lf 7896134315035445444742) (lf 9150539929242110165056) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108807751456828358694338600) (lf 909804095509135372) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3424565) (lf 120958896275516) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355901063) (lf 3359103) (lf 990893079266000952) (lf 13355901063)) (node (lf 8929061901273685835922) (lf 7379481348182792060968) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 132505178595529) (lf 990896930777956364) (lf 132505178595529) (lf 132505178595529)) (node (lf 16846315731) (lf 13288128532) (lf 16846315731) (lf 16846315731))) (node (node (lf 29139004465157) (lf 107214597963828) (lf 1044950569250914386) (lf 29139004465157)) (node (lf 16711622825) (lf 9297996777246626889772) (lf 16711622825) (lf 16711622825)) (node (lf 1108007568553853078) (lf 1098983323848310826) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389615675) (lf 13556596772) (lf 8389615675) (lf 8389615675))) (node (node (lf 1319067) (lf 1117009268907638868) (lf 1319067) (lf 1319067)) (node (lf 516143) (lf 13825065012) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 1004418178778546244) (lf 1990887) (lf 1990887)) (node (lf 17249018097) (lf 6936777503711955402790) (lf 17249018097) (lf 17249018097))) (node (node (lf 1333122668064743460) (lf 7379454319987958022172) (lf 1333122668064743460) (lf 1333122668064743460)) (node (lf 128106595147973) (lf 9150548940839411433544) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150666052579048063176) (lf 103363488743436) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3506497) (lf 115462277578826) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11476770955) (lf 131952334995472) (lf 7674755365147364638780) (lf 11476770955)) (node (lf 33538661720085) (lf 9150404808059149271080) (lf 33538661720085) (lf 33538661720085)) (node (lf 120410819158163) (lf 122609103093780) (lf 120410819158163) (lf 120410819158163)) (node (lf 136905641320661) (lf 936849882931986452) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12282159239) (lf 107214598144054) (lf 12282159239) (lf 12282159239)) (node (lf 138001260109995) (lf 8043735273822407524396) (lf 138001260109995) (lf 138001260109995)) (node (lf 138003542139091) (lf 14966997074) (lf 138003542139091) (lf 138003542139091)) (node (lf 14020088513050675216444) (lf 846777889042399268) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 4362346525) (lf 756690501989793808) (lf 4362346525) (lf 4362346525)) (node (lf 1153027620231151776) (lf 105565330604086) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 6778560549) (lf 1099000918181838922) (lf 6778560549) (lf 6778560549)) (node (lf 3457297) (lf 127554758180906) (lf 3457297) (lf 3457297))) (node (node (lf 102815948431499) (lf 864776894657495068) (lf 102815948431499) (lf 102815948431499)) (node (lf 120410416439435) (lf 14630469708) (lf 120410416439435) (lf 120410416439435)) (node (lf 15772246187) (lf 8560117989505461846028) (lf 15772246187) (lf 15772246187)) (node (lf 3359055) (lf 16375513176) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204359) (lf 3178857) (lf 1098976173398622258) (lf 1204359)) (node (lf 1433647) (lf 105563585773596) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929465358) (lf 138552693194836) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194287) (lf 909804096448970764) (lf 16175194287) (lf 16175194287))) (node (node (lf 774704907278172292) (lf 774711505823563816) (lf 8117477227315245695044) (lf 774704907278172292)) (node (lf 135801968320663) (lf 1116985074618302504) (lf 135801968320663) (lf 135801968320663)) (node (lf 51133264076869) (lf 122608834625572) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577880279) (lf 1098987168514752532) (lf 16577880279) (lf 16577880279))) (node (node (lf 1286173) (lf 105564055633984) (lf 1286173) (lf 1286173)) (node (lf 35738221977629) (lf 864791188308672564) (lf 35738221977629) (lf 35738221977629)) (node (lf 68725718491165) (lf 990896933328093234) (lf 68725718491165) (lf 68725718491165)) (node (lf 1056879) (lf 108857557303332) (lf 1056879) (lf 1056879))) (node (node (lf 1368103) (lf 109955995041808) (lf 1368103) (lf 1368103)) (node (lf 1026937276495052932) (lf 9150539925943575281722) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9076870068535266164902) (lf 828739301008375820) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309861) (lf 114361557975096) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1613957) (lf 3252619) (lf 7674737348549831868472) (lf 1613957)) (node (lf 32439150206995) (lf 9298113862040845713436) (lf 32439150206995) (lf 32439150206995)) (node (lf 1712209) (lf 860285394758287372) (lf 1712209) (lf 1712209)) (node (lf 1153054011731804368) (lf 134148203511828) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1225023081257508878) (lf 94568939159596) (lf 945866978328461386) (lf 1225023081257508878)) (node (lf 66524816023593) (lf 927836086473228332) (lf 66524816023593) (lf 66524816023593)) (node (lf 134155184283858) (lf 1004418176765280294) (lf 134155184283858) (lf 134155184283858)) (node (lf 141303956283625) (lf 846767993437601828) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 846764701413228684) (lf 1597516) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 139101174472877) (lf 927851479636181044) (lf 139101174472877) (lf 139101174472877)) (node (lf 843877) (lf 1004413780195098684) (lf 843877) (lf 843877)) (node (lf 1958079) (lf 93469628776486) (lf 1958079) (lf 1958079))) (node (node (lf 127005875364007) (lf 14227767312) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646665) (lf 954873077803089992) (lf 1646665) (lf 1646665)) (node (lf 132506789404873) (lf 990868890009763852) (lf 132506789404873) (lf 132506789404873)) (node (lf 3506487) (lf 111063828348996) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13490266247) (lf 89620666875920) (lf 7305793462074738245692) (lf 13490266247)) (node (lf 64325255864371) (lf 864783491727261736) (lf 64325255864371) (lf 64325255864371)) (node (lf 16107839694) (lf 14965571604) (lf 16107839694) (lf 16107839694)) (node (lf 2007157) (lf 14764703764) (lf 2007157) (lf 2007157))) (node (node (lf 10182981059645553156114) (lf 10939367476) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 32439015923739) (lf 105564659515436) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426882121) (lf 12819333180) (lf 66526426882121) (lf 66526426882121)) (node (lf 16980599003) (lf 14764703780) (lf 16980599003) (lf 16980599003))) (node (node (lf 1826977) (lf 1135024766928781398) (lf 1826977) (lf 1826977)) (node (lf 1564847) (lf 1080980466318344244) (lf 1564847) (lf 1564847)) (node (lf 1925315) (lf 1099000917779185732) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 8560136018197622521894) (lf 3162371) (lf 3162371))) (node (node (lf 15637881001) (lf 9297915703657241051164) (lf 15637881001) (lf 15637881001)) (node (lf 128107132035269) (lf 9150666034429723279432) (lf 128107132035269) (lf 128107132035269)) (node (lf 9150666052579047833768) (lf 9395961868) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3195205) (lf 134153975529546) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11476885643) (lf 756694358065217564) (lf 8560199080687033729084) (lf 11476885643)) (node (lf 93091568025198314593337380) (lf 864783492532666408) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 133605361344659) (lf 12818513940) (lf 133605361344659) (lf 133605361344659)) (node (lf 136905641205973) (lf 1098979471933243412) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1515681) (lf 1080963977066709046) (lf 1515681) (lf 1515681)) (node (lf 9224227824150620029098) (lf 119858310889516) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138003407790235) (lf 14967079004) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067245757) (lf 990893079265738788) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1581217) (lf 1116978477548142608) (lf 1581217) (lf 1581217)) (node (lf 614467) (lf 109963377180726) (lf 614467) (lf 614467)) (node (lf 2007269) (lf 1004423677142073424) (lf 2007269) (lf 2007269)) (node (lf 3195157) (lf 846770194340085802) (lf 3195157) (lf 3195157))) (node (node (lf 129205167022219) (lf 963856087936040988) (lf 129205167022219) (lf 129205167022219)) (node (lf 1053955576127045770) (lf 1117024657037197388) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16980517093) (lf 7674692288364302270476) (lf 16980517093) (lf 16980517093)) (node (lf 3162451) (lf 6936804531906789441586) (lf 3162451) (lf 3162451)))))) (node (node (node (node (node (lf 155653) (lf 3211609) (lf 7674692309255023198258) (lf 155653)) (node (lf 8633913991695749628042) (lf 7822239228152575868956) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535388921869) (lf 117661569302606) (lf 44535388921869) (lf 44535388921869)) (node (lf 1135039063198040236) (lf 9002857861673805905932) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 24740957921293) (lf 878301993364799516) (lf 9002947960054632546364) (lf 24740957921293)) (node (lf 65424633159703) (lf 900812289551695912) (lf 65424633159703) (lf 65424633159703)) (node (lf 8929206034056095482002) (lf 122606686879780) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1117027414004498644) (lf 945859281344233492) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 6107389979) (lf 864793393975787578) (lf 6107389979) (lf 6107389979)) (node (lf 35738222026805) (lf 864786790262145070) (lf 35738222026805) (lf 35738222026805)) (node (lf 9224371956382669815962) (lf 860290894866645042) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719069) (lf 936852081955274788) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 417827) (lf 954855485616750608) (lf 417827) (lf 417827)) (node (lf 1728707) (lf 138550679928886) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 1004423677276291154) (lf 7047274535) (lf 7047274535)) (node (lf 3391773) (lf 103366038880306) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597579) (lf 3375473) (lf 8117414170323392626744) (lf 1597579)) (node (lf 96218744414351) (lf 109961632350236) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912858267791) (lf 9150566962934502342742) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040714415) (lf 990868890010189836) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301985295) (lf 92369916100648) (lf 9002956971651933814852) (lf 5301985295)) (node (lf 9076653868811560468630) (lf 117659019165736) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327403610133) (lf 12818513956) (lf 64327403610133) (lf 64327403610133)) (node (lf 9150697582724241866934) (lf 115454627168276) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 51131384569869) (lf 12886237248) (lf 51131384569869) (lf 51131384569869)) (node (lf 33538661785629) (lf 900822184887795764) (lf 33538661785629) (lf 33538661785629)) (node (lf 138553297944788) (lf 882810542673657912) (lf 138553297944788) (lf 138553297944788)) (node (lf 2105583) (lf 990902974870536228) (lf 2105583) (lf 2105583))) (node (node (lf 56628540153895) (lf 954868679756480528) (lf 56628540153895) (lf 56628540153895)) (node (lf 127007486189767) (lf 109964048269376) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500738601) (lf 945832893064839180) (lf 66527500738601) (lf 66527500738601)) (node (lf 3457321) (lf 134152767569976) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1171591) (lf 3219847) (lf 8117477220718175928376) (lf 1171591)) (node (lf 133603213631667) (lf 774711498374479912) (lf 133603213631667) (lf 133603213631667)) (node (lf 44535523123217) (lf 1004413776973873164) (lf 44535523123217) (lf 44535523123217)) (node (lf 7718199347) (lf 882798990016725012) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570453523) (lf 11544059948) (lf 990906273405534288) (lf 5570453523)) (node (lf 136902151184567) (lf 7084369473998944649260) (lf 136902151184567) (lf 136902151184567)) (node (lf 48934106587207) (lf 1004400584847409194) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445854497302812360888) (lf 93464394285092) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 990895282853224588) (lf 13825761358) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1135012671898730652) (lf 116553870311476) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 106994141370981130044981282) (lf 1098983325056270396) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067521) (lf 108862791794726) (lf 8658067521) (lf 8658067521))) (node (node (lf 8486322024707295297670) (lf 14630469648) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874311) (lf 113263120072776) (lf 57729796874311) (lf 57729796874311)) (node (lf 132506789388489) (lf 7231889365801174908940) (lf 132506789388489) (lf 132506789388489)) (node (lf 3440955) (lf 134153572876356) (lf 3440955) (lf 3440955)))) (node (node (node (lf 109962438164612) (lf 102265520603152) (lf 8117450201319434911804) (lf 109962438164612)) (node (lf 64324987412517) (lf 1080956277062271016) (lf 64324987412517) (lf 64324987412517)) (node (lf 102157552558725185994768402) (lf 105015306240020) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 112434676557187077582389332) (lf 936846584397053972) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5838921751) (lf 1335348) (lf 5838921751) (lf 5838921751)) (node (lf 103916399648939) (lf 9150485875051465343020) (lf 103916399648939) (lf 103916399648939)) (node (lf 1549304248486494280) (lf 13289119814) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 16846250171) (lf 882803388063301668) (lf 16846250171) (lf 16846250171))) (node (node (lf 1237135) (lf 16107462768) (lf 1237135) (lf 1237135)) (node (lf 11806492703664705601568) (lf 16107044916) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 8929278100447367282850) (lf 1098987173548294214) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293443) (lf 97867943788586) (lf 3293443) (lf 3293443))) (node (node (lf 58827831877675) (lf 7822194192156302082076) (lf 58827831877675) (lf 58827831877675)) (node (lf 1663051) (lf 14227767372) (lf 1663051) (lf 1663051)) (node (lf 2056427) (lf 7231952416195958210572) (lf 2056427) (lf 2056427)) (node (lf 3211591) (lf 134154378182736) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 7305793456577180106802) (lf 77978150488493595035746308)) (node (lf 33538124898317) (lf 837755297698627612) (lf 33538124898317) (lf 33538124898317)) (node (lf 51132727140421) (lf 136353267253326) (lf 51132727140421) (lf 51132727140421)) (node (lf 138554573095084) (lf 7748515293456293724172) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 81000834017453136196747268) (lf 954870333855924252) (lf 9003002003250161090620) (lf 81000834017453136196747268)) (node (lf 101717107957927) (lf 109962437656616) (lf 101717107957927) (lf 101717107957927)) (node (lf 48933972369429) (lf 122607492284452) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147479) (lf 891820483057057812) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698127515) (lf 954870335869190202) (lf 14698127515) (lf 14698127515)) (node (lf 33539064504365) (lf 7822239238048180518958) (lf 33539064504365) (lf 33539064504365)) (node (lf 51133398294557) (lf 891817741525762098) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304224522429) (lf 891820483057057828) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 29140078370853) (lf 837764092583575568) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926090784102505085681668) (lf 105565599039546) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638257863) (lf 122610311200856) (lf 15638257863) (lf 15638257863)) (node (lf 3359007) (lf 120958225186866) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409392645) (lf 3506545) (lf 7453367412465659838520) (lf 1409392645)) (node (lf 855780147877691534) (lf 981870486714155036) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 131405532717199) (lf 138553095848026) (lf 131405532717199) (lf 131405532717199)) (node (lf 1657395039200723024) (lf 97859890610196) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 13892706439) (lf 981877088682983464) (lf 9003056050843736145988) (lf 13892706439)) (node (lf 66524279136309) (lf 138549740404776) (lf 66524279136309) (lf 66524279136309)) (node (lf 64327135043605) (lf 134155384815652) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528305946681) (lf 127550328864788) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 103914386186381) (lf 1135012670153392192) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557187757) (lf 1135009369000722484) (lf 106115557187757) (lf 106115557187757)) (node (lf 1826911) (lf 1004417078461595704) (lf 1826911) (lf 1826911)) (node (lf 2056431) (lf 1098993765584617508) (lf 2056431) (lf 2056431))) (node (node (lf 88859811120685952352403462) (lf 1117002666804314128) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127008023109831) (lf 1116998268757835840) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500509225) (lf 846753699786424332) (lf 66527500509225) (lf 66527500509225)) (node (lf 3506479) (lf 114361826410556) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11208351879) (lf 3441021) (lf 9002947957855609290808) (lf 11208351879)) (node (lf 1089973376620322978) (lf 94569274638376) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 62127843418129) (lf 1004418175020449804) (lf 62127843418129) (lf 62127843418129)) (node (lf 16443662515) (lf 12348489748) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161240211) (lf 1135001675037114412) (lf 9003002014245277368400) (lf 14161240211)) (node (lf 12953526441) (lf 837764093791649836) (lf 12953526441) (lf 12953526441)) (node (lf 1108007568553951430) (lf 945860936517435434) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153058410180968632) (lf 12616957988) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 221199) (lf 1135020368882270286) (lf 221199) (lf 221199)) (node (lf 532543) (lf 138546787221556) (lf 532543) (lf 532543)) (node (lf 1876163) (lf 1004413780731969604) (lf 1876163) (lf 1876163)) (node (lf 17249050873) (lf 120957419880486) (lf 17249050873) (lf 17249050873))) (node (node (lf 57728185999399) (lf 1117024657037197328) (lf 57728185999399) (lf 57728185999399)) (node (lf 57730333745221) (lf 9150539933640156676168) (lf 57730333745221) (lf 57730333745221)) (node (lf 136905372803241) (lf 8117333081340843999244) (lf 136905372803241) (lf 136905372803241)) (node (lf 3408193) (lf 127556637229126) (lf 3408193) (lf 3408193)))) (node (node (node (lf 5033517067) (lf 119857706909712) (lf 7674737350748855124028) (lf 5033517067)) (node (lf 31339638464533) (lf 819747496258879528) (lf 31339638464533) (lf 31339638464533)) (node (lf 133605092925651) (lf 107764957872148) (lf 133605092925651) (lf 133605092925651)) (node (lf 112434676543674628493180980) (lf 1098976173398310932) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1761431) (lf 878304194132918326) (lf 1761431) (lf 1761431)) (node (lf 138001394393259) (lf 1116987273641558060) (lf 138001394393259) (lf 138001394393259)) (node (lf 104576584825608357357961242) (lf 13960208464) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14020102025499227619388) (lf 97862440861732) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1826959) (lf 16912769148) (lf 1826959) (lf 1826959)) (node (lf 869299194305118368) (lf 7379562420672666271798) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7047258149) (lf 122609103208522) (lf 7047258149) (lf 7047258149)) (node (lf 3375377) (lf 114360618450986) (lf 3375377) (lf 3375377))) (node (node (lf 102816082665643) (lf 7822203199355556839452) (lf 102816082665643) (lf 102816082665643)) (node (lf 50033081278475) (lf 981902372551442508) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943787) (lf 7748461250260765179916) (lf 16040943787) (lf 16040943787)) (node (lf 3195211) (lf 134154512400466) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1335429) (lf 3162467) (lf 9002902918560800620594) (lf 1335429)) (node (lf 11611234445) (lf 7379562406379015110684) (lf 11611234445) (lf 11611234445)) (node (lf 12249052440094493409292) (lf 119860995244116) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16175194347) (lf 891789697939456012) (lf 16175194347) (lf 16175194347))) (node (node (lf 85771370446980) (lf 1116982328255512604) (lf 7674755369545411149892) (lf 85771370446980)) (node (lf 135802102669463) (lf 954855485617045544) (lf 135802102669463) (lf 135802102669463)) (node (lf 64327135158341) (lf 122608163455012) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130791) (lf 1098986069003108372) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698111115) (lf 13087752250) (lf 14698111115) (lf 14698111115)) (node (lf 68723570860077) (lf 11677564974) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725718556749) (lf 1004418177570586674) (lf 68725718556749) (lf 68725718556749)) (node (lf 16980353213) (lf 990899676335603748) (lf 16980353213) (lf 16980353213))) (node (node (lf 88255274378863047984037892) (lf 981879282806915088) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111478853765) (lf 9298059835337991585850) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577781959) (lf 1098999268176199772) (lf 16577781959) (lf 16577781959)) (node (lf 3178789) (lf 107764488110136) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630683653) (lf 3277173) (lf 8560172056890246201400) (lf 4630683653)) (node (lf 8781505959233624260750) (lf 116558702215196) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8781650092566125297806) (lf 860280996711710732) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17248952553) (lf 115454224138260) (lf 17248952553) (lf 17248952553))) (node (node (lf 10035389081661512728588) (lf 1080971124227833896) (lf 936859779073704010) (lf 10035389081661512728588)) (node (lf 35737953542185) (lf 864785690750517292) (lf 35737953542185) (lf 35737953542185)) (node (lf 134705007206597) (lf 1004403883113906214) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775554793) (lf 1099005860212703252) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 121506840682637) (lf 116561319460940) (lf 121506840682637) (lf 121506840682637)) (node (lf 139100906021037) (lf 12885426228) (lf 139100906021037) (lf 139100906021037)) (node (lf 1827035) (lf 1044940129259290680) (lf 1827035) (lf 1827035)) (node (lf 2023647) (lf 1044956066809085988) (lf 2023647) (lf 2023647))) (node (node (lf 100616656707719) (lf 954876376337989648) (lf 100616656707719) (lf 100616656707719)) (node (lf 8486430125394151096454) (lf 9298113881832055013440) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751488355205487591464) (lf 936825693676011532) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3359031) (lf 127555966140476) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13356032135) (lf 3383707) (lf 1044936275599753272) (lf 13356032135)) (node (lf 33538930286643) (lf 7822203205952626606120) (lf 33538930286643) (lf 33538930286643)) (node (lf 131955422773448) (lf 1098983321835044876) (lf 131955422773448) (lf 131955422773448)) (node (lf 16846315699) (lf 13556596756) (lf 16846315699) (lf 16846315699))) (node (node (lf 46732801187861) (lf 102265520603188) (lf 1098993765584666706) (lf 46732801187861)) (node (lf 1116998273120780456) (lf 7379562415175108132908) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 9076798001593970114710) (lf 12819251250) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255135803) (lf 13959299108) (lf 8255135803) (lf 8255135803))) (node (node (lf 1319063) (lf 1135023667417153620) (lf 1319063) (lf 1319063)) (node (lf 1581247) (lf 963886874261880884) (lf 1581247) (lf 1581247)) (node (lf 1892547) (lf 122608700555332) (lf 1892547) (lf 1892547)) (node (lf 17249018049) (lf 9002812839971183280166) (lf 17249018049) (lf 17249018049))) (node (node (lf 12416524455) (lf 756690504405811228) (lf 12416524455) (lf 12416524455)) (node (lf 13490512069) (lf 131954818023496) (lf 13490512069) (lf 13490512069)) (node (lf 9150666052579048063144) (lf 107761535320076) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3522881) (lf 13556711498) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13624254603) (lf 131954482479120) (lf 7748542341442337062972) (lf 13624254603)) (node (lf 64325524299813) (lf 7379535391378320605224) (lf 64325524299813) (lf 64325524299813)) (node (lf 133604958691475) (lf 122609505796116) (lf 133604958691475) (lf 133604958691475)) (node (lf 139104664576213) (lf 945857082320945172) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14429642887) (lf 981884785264377910) (lf 14429642887) (lf 14429642887)) (node (lf 138001260109979) (lf 116559775957036) (lf 138001260109979) (lf 138001260109979)) (node (lf 121510733439131) (lf 1564760) (lf 121510733439131) (lf 121510733439131)) (node (lf 14020102025498824769596) (lf 936849882931986468) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 4362346513) (lf 85765396856848) (lf 4362346513) (lf 4362346513)) (node (lf 1153027620231119008) (lf 9150449851752004452406) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1908965) (lf 1004418179583852624) (lf 1908965) (lf 1908965)) (node (lf 3490065) (lf 134151828045866) (lf 3490065) (lf 3490065))) (node (node (lf 129205167038635) (lf 900805692213329948) (lf 129205167038635) (lf 129205167038635)) (node (lf 129206509461643) (lf 16107044940) (lf 129206509461643) (lf 129206509461643)) (node (lf 16980517099) (lf 9002839847275296391180) (lf 16980517099) (lf 16980517099)) (node (lf 3408207) (lf 127558113624156) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1335431) (lf 3211625) (lf 8560280139982768406578) (lf 1335431)) (node (lf 25841409253391) (lf 9150449837458353291292) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912858300615) (lf 9150666041026793046100) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040943823) (lf 8117477196528920117260) (lf 16040943823) (lf 16040943823))) (node (node (lf 94568470126724) (lf 819747502097350696) (lf 936856480538820676) (lf 94568470126724)) (node (lf 7010591510958326464662) (lf 1134999473396219944) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327672078421) (lf 122609103093796) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577880247) (lf 945866977925742612) (lf 16577880247) (lf 16577880247))) (node (node (lf 33537319477269) (lf 107215269232704) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723839311925) (lf 900819985864507444) (lf 68723839311925) (lf 68723839311925)) (node (lf 139103053766869) (lf 1044940128856637490) (lf 139103053766869) (lf 139103053766869)) (node (lf 1007735) (lf 1044943972181000228) (lf 1007735) (lf 1007735))) (node (node (lf 30239724216359) (lf 5100699664) (lf 30239724216359) (lf 30239724216359)) (node (lf 47834058006599) (lf 9298113878533520130106) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908841) (lf 846753699786293260) (lf 1908841) (lf 1908841)) (node (lf 3326245) (lf 115461069619256) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221601413) (lf 3424633) (lf 891813887195267128) (lf 13221601413)) (node (lf 63225878470707) (lf 117658213859356) (lf 63225878470707) (lf 63225878470707)) (node (lf 44535523156041) (lf 1004400582834143244) (lf 44535523156041) (lf 44535523156041)) (node (lf 1990771) (lf 11140382740) (lf 1990771) (lf 1990771))) (node (node (lf 1225023081257508876) (lf 819749701120606252) (lf 9002956974950468698186) (lf 1225023081257508876)) (node (lf 11511308769138242404404) (lf 954857684640104492) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 134154714497220) (lf 122606687289382) (lf 134154714497220) (lf 134154714497220)) (node (lf 141303956283577) (lf 91265370996772) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 990879889489084556) (lf 138549404860492) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 139101174472861) (lf 954873077803057204) (lf 139101174472861) (lf 139101174472861)) (node (lf 942181) (lf 1004418178241675324) (lf 942181) (lf 942181)) (node (lf 1827007) (lf 97867675353126) (lf 1827007) (lf 1827007))) (node (node (lf 6715398561535624495238) (lf 1080980466318344208) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535120453701) (lf 13422395464) (lf 44535120453701) (lf 44535120453701)) (node (lf 132506789404841) (lf 1098955282677268492) (lf 132506789404841) (lf 132506789404841)) (node (lf 3211577) (lf 114362363281476) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1384581) (lf 92369915805712) (lf 7453367414664683094076) (lf 1384581)) (node (lf 33538661834789) (lf 900812289283096616) (lf 33538661834789) (lf 33538661834789)) (node (lf 131955422773448) (lf 122606686879764) (lf 131955422773448) (lf 131955422773448)) (node (lf 68727597867093) (lf 15570108436) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10182981059645083369476) (lf 113262784528436) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 67623924949035) (lf 9150449846254446313516) (lf 67623924949035) (lf 67623924949035)) (node (lf 66526426865737) (lf 12617244732) (lf 66526426865737) (lf 66526426865737)) (node (lf 16980598971) (lf 15570108452) (lf 16980598971) (lf 16980598971))) (node (node (lf 1269911) (lf 14631067738) (lf 1269911) (lf 1269911)) (node (lf 1581121) (lf 1135023662652096564) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 936857586962661446) (lf 1925283) (lf 1925283)) (node (lf 3187075) (lf 9002857875967457067046) (lf 3187075) (lf 3187075))) (node (node (lf 127555698237606) (lf 774704901304713244) (lf 127555698237606) (lf 127555698237606)) (node (lf 14027399365) (lf 9298276015816687157320) (lf 14027399365) (lf 14027399365)) (node (lf 9150666052578913616040) (lf 120955675049996) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3260741) (lf 115462680232016) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13624369291) (lf 878294296783290396) (lf 9002920938456868274236) (lf 13624369291)) (node (lf 1499191) (lf 7822284270745919422504) (lf 1499191) (lf 1499191)) (node (lf 8929206034056162730178) (lf 14965997588) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104664461525) (lf 882808885621522452) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12349341846) (lf 1116992774085738550) (lf 12349341846) (lf 12349341846)) (node (lf 9224227824150620029082) (lf 131952938975276) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675210) (lf 15570821224) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599005) (lf 1098979471933243428) (lf 16980599005) (lf 16980599005))) (node (node (lf 1335331) (lf 774711497837576208) (lf 1335331) (lf 1335331)) (node (lf 680003) (lf 9150485880549023481910) (lf 680003) (lf 680003)) (node (lf 1876165) (lf 1098992671106433104) (lf 1876165) (lf 1876165)) (node (lf 3277077) (lf 8117414162626811232298) (lf 3277077) (lf 3277077))) (node (node (lf 6862972516324592599178) (lf 10469408796) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1053962173196812426) (lf 1135043453861691468) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175112365) (lf 7748479264659274694668) (lf 16175112365) (lf 16175112365)) (node (lf 3227987) (lf 7305739413381651562546) (lf 3227987) (lf 3227987)))))) (node (node (node (node (node (lf 90119) (lf 3277145) (lf 846774592386596914) (lf 90119)) (node (lf 1417261) (lf 9297978754052024352796) (lf 1417261) (lf 1417261)) (node (lf 51132458688581) (lf 9150548944137946316878) (lf 51132458688581) (lf 51132458688581)) (node (lf 131957100675244) (lf 7305793435686459179020) (lf 131957100675244) (lf 131957100675244))) (node (node (lf 42333143965709) (lf 837759151358033948) (lf 990895278289256508) (lf 42333143965709)) (node (lf 93696104730989123407855638) (lf 7600959370658021179432) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1744981) (lf 1564708) (lf 1744981) (lf 1744981)) (node (lf 1135041812513980628) (lf 103359999082516) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10537361555) (lf 102265520750650) (lf 10537361555) (lf 10537361555)) (node (lf 35738222026797) (lf 900815587817979950) (lf 35738222026797) (lf 35738222026797)) (node (lf 1810525) (lf 1004406082942500914) (lf 1810525) (lf 1810525)) (node (lf 141304224719037) (lf 103359999082532) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1368227) (lf 11274616848) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 7379562422871689527354) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 1098993770618060882) (lf 6912794663) (lf 6912794663)) (node (lf 3473693) (lf 107764085456946) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1335443) (lf 3408241) (lf 8560136028093227171896) (lf 1335443)) (node (lf 131403384971431) (lf 9150485866255372320796) (lf 131403384971431) (lf 131403384971431)) (node (lf 131405666967695) (lf 131955757547606) (lf 131405666967695) (lf 131405666967695)) (node (lf 8855513644349823500462) (lf 1044912086343942156) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745222795) (lf 107213658619944) (lf 990899676335767620) (lf 11745222795)) (node (lf 1515577) (lf 119858042454056) (lf 1515577) (lf 1515577)) (node (lf 64327672045637) (lf 14965997604) (lf 64327672045637) (lf 64327672045637)) (node (lf 2039929) (lf 990907372917112852) (lf 2039929) (lf 2039929))) (node (node (lf 85835946946058649289785356) (lf 13087801408) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723570810925) (lf 102259682132020) (lf 68723570810925) (lf 68723570810925)) (node (lf 121510666338460) (lf 891817741928415288) (lf 121510666338460) (lf 121510666338460)) (node (lf 2105567) (lf 990906273405468708) (lf 2105567) (lf 2105567))) (node (node (lf 30239724199943) (lf 12885426192) (lf 30239724199943) (lf 30239724199943)) (node (lf 113812943986823) (lf 9150485886046581620800) (lf 113812943986823) (lf 113812943986823)) (node (lf 66528037642313) (lf 76971719688204) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162411) (lf 107764756545596) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1237127) (lf 3375485) (lf 936849883469054008) (lf 1237127)) (node (lf 133602945163411) (lf 7084324435803647606824) (lf 133602945163411) (lf 133602945163411)) (node (lf 62127843434513) (lf 936853735249412108) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577896691) (lf 891806189405683732) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013723795) (lf 13087637548) (lf 1044949469739286608) (lf 12013723795)) (node (lf 12416639145) (lf 7822239236948668891180) (lf 12416639145) (lf 12416639145)) (node (lf 135804116164807) (lf 882810541734133802) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153058410315284664) (lf 990885382684229668) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 270359) (lf 13826023502) (lf 270359) (lf 270359)) (node (lf 9298023808194401632412) (lf 117653516156980) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1892581) (lf 1099000917242314812) (lf 1892581) (lf 1892581)) (node (lf 8658034801) (lf 114360350015526) (lf 8658034801) (lf 8658034801))) (node (node (lf 1384489) (lf 16107044880) (lf 1384489) (lf 1384489)) (node (lf 57730333745223) (lf 9150512912042392404040) (lf 57730333745223) (lf 57730333745223)) (node (lf 136904835899593) (lf 7305676342096147333132) (lf 136904835899593) (lf 136904835899593)) (node (lf 3506491) (lf 114362497499206) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1138699) (lf 105564055535632) (lf 8560172059089269456956) (lf 1138699)) (node (lf 64324987412501) (lf 1134999473396023336) (lf 64324987412501) (lf 64324987412501)) (node (lf 102158438002440724053245970) (lf 122607492284436) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 112434676557187077582389300) (lf 945853783786012692) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1237139) (lf 1597492) (lf 1237139) (lf 1237139)) (node (lf 103916399648923) (lf 9298059827641410191404) (lf 103916399648923) (lf 103916399648923)) (node (lf 1794139) (lf 14966898758) (lf 1794139) (lf 1794139)) (node (lf 16846119099) (lf 891810587452260388) (lf 16846119099) (lf 16846119099))) (node (node (lf 1564823) (lf 16107724912) (lf 1564823) (lf 1564823)) (node (lf 11806492703664705568800) (lf 16643981364) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1876069) (lf 1099000917913403462) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 101166478721066) (lf 3350935) (lf 3350935))) (node (node (lf 32438747488267) (lf 94568469331996) (lf 32438747488267) (lf 32438747488267)) (node (lf 50033081294923) (lf 1080980466318344268) (lf 50033081294923) (lf 50033081294923)) (node (lf 1925323) (lf 7305739392490930634764) (lf 1925323) (lf 1925323)) (node (lf 3260743) (lf 14093582418) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1106053) (lf 3539291) (lf 7748515314347014651954) (lf 1106053)) (node (lf 33538124849165) (lf 7822257242551085383708) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535388872717) (lf 138552290541646) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211023) (lf 882782498684698636) (lf 7584211023) (lf 7584211023))) (node (node (lf 95118293049483) (lf 981874339434151964) (lf 9003056046445689634876) (lf 95118293049483)) (node (lf 101717107957911) (lf 8855337967672552390696) (lf 101717107957911) (lf 101717107957911)) (node (lf 51132995625029) (lf 105015708942372) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147447) (lf 945863679390810132) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550627475) (lf 963877535123947578) (lf 12550627475) (lf 12550627475)) (node (lf 33539064504349) (lf 7822257252446690033710) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725718605901) (lf 1004411580500721714) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980549853) (lf 909834881834975268) (lf 16980549853) (lf 16980549853))) (node (node (lf 29140078338053) (lf 864785690750451728) (lf 29140078338053) (lf 29140078338053)) (node (lf 97926681079912863791333380) (lf 9298023806540972556346) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257831) (lf 127556167467096) (lf 15638257831) (lf 15638257831)) (node (lf 3473695) (lf 127555295051826) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483134469) (lf 3539313) (lf 7674728341350577111096) (lf 2483134469)) (node (lf 1071961176664260774) (lf 10469605404) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 131405532684431) (lf 136355548954736) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577380161132323209296) (lf 107756703219732) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 13892968591) (lf 11275624488) (lf 9002920943954426413126) (lf 13892968591)) (node (lf 35737953558569) (lf 783720896652492844) (lf 35737953558569) (lf 35737953558569)) (node (lf 121510330785989) (lf 12819152934) (lf 121510330785989) (lf 121510330785989)) (node (lf 66527500640313) (lf 134148203937812) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 121506572230797) (lf 13423108168) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115557187741) (lf 900825483422728244) (lf 106115557187741) (lf 106115557187741)) (node (lf 778331) (lf 105015709204536) (lf 778331) (lf 778331)) (node (lf 2056415) (lf 120952453791780) (lf 2056415) (lf 2056415))) (node (node (lf 100617059377319) (lf 116553870311440) (lf 100617059377319) (lf 100617059377319)) (node (lf 127007486173319) (lf 1135012667535753280) (lf 127007486173319) (lf 127007486173319)) (node (lf 108807751488355205487820872) (lf 882782497342259212) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3162419) (lf 115461338054716) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13355835527) (lf 3506557) (lf 945857082723811384) (lf 13355835527)) (node (lf 1089971177395601554) (lf 9150359772062875484200) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 62127843385361) (lf 105012756414476) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577880275) (lf 12616957972) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161436819) (lf 11678277678) (lf 9003056057440805912656) (lf 14161436819)) (node (lf 136902151184553) (lf 7822257251347178405932) (lf 136902151184553) (lf 136902151184553)) (node (lf 999917328870719638) (lf 122606955724842) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056315) (lf 13153894436) (lf 2056315) (lf 2056315))) (node (node (lf 188431) (lf 981901280086278228) (lf 188431) (lf 188431)) (node (lf 516155) (lf 954876376337989684) (lf 516155) (lf 516155)) (node (lf 1876131) (lf 1004417079266902084) (lf 1876131) (lf 1876131)) (node (lf 17249050865) (lf 127554489745446) (lf 17249050865) (lf 17249050865))) (node (node (lf 57728185999397) (lf 756690502795198492) (lf 57728185999397) (lf 57728185999397)) (node (lf 57730333810761) (lf 9298113886230101524552) (lf 57730333810761) (lf 57730333810761)) (node (lf 132506789159081) (lf 97865930522636) (lf 132506789159081) (lf 132506789159081)) (node (lf 3440961) (lf 134153707094086) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9597722763) (lf 1335312) (lf 891816086218522684) (lf 9597722763)) (node (lf 64325255864357) (lf 7822239234749645635624) (lf 64325255864357) (lf 64325255864357)) (node (lf 118211795902611) (lf 122608700391444) (lf 118211795902611) (lf 118211795902611)) (node (lf 112434676557187076642734132) (lf 846777889042399252) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 12282159251) (lf 864791194952532022) (lf 12282159251) (lf 12282159251)) (node (lf 138001394393243) (lf 1135001672419475500) (lf 138001394393243) (lf 138001394393243)) (node (lf 104576584825608357357895706) (lf 14966980688) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658288700) (lf 1044932977064558628) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8191210140627507527822) (lf 16913031292) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1153027620231151800) (lf 864791189114060854) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564549) (lf 1004423676739420234) (lf 7852564549) (lf 7852564549)) (node (lf 3408145) (lf 11409227818) (lf 3408145) (lf 3408145))) (node (node (lf 96218878664843) (lf 819740897712701468) (lf 96218878664843) (lf 96218878664843)) (node (lf 99740291179273090748661770) (lf 14362001484) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846250187) (lf 828739303156154380) (lf 16846250187) (lf 16846250187)) (node (lf 3244363) (lf 14764703832) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1597573) (lf 3309923) (lf 8117504239017405317170) (lf 1597573)) (node (lf 12684992653) (lf 864776895462899740) (lf 12684992653) (lf 12684992653)) (node (lf 1695823) (lf 131955623329876) (lf 1695823) (lf 1695823)) (node (lf 16175194343) (lf 9002902897670079692812) (lf 16175194343) (lf 16175194343))) (node (node (lf 94567463469188) (lf 1134996726765027356) (lf 7748542345840383574084) (lf 94567463469188)) (node (lf 135801968418983) (lf 11274911784) (lf 135801968418983) (lf 135801968418983)) (node (lf 46734814781461) (lf 107764957872164) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130775) (lf 909835981346619412) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698373275) (lf 1135014320964337722) (lf 14698373275) (lf 14698373275)) (node (lf 68723570860061) (lf 116559910174766) (lf 68723570860061) (lf 68723570860061)) (node (lf 51132995575837) (lf 105015306551346) (lf 51132995575837) (lf 51132995575837)) (node (lf 9445872513900345000124) (lf 1044942872669356068) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88255274414891845003001860) (lf 11543085072) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026937276696404162) (lf 12482871354) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16577781927) (lf 1099005865245966440) (lf 16577781927) (lf 16577781927)) (node (lf 3195173) (lf 108863999754296) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630814725) (lf 3309941) (lf 9002893914660080746552) (lf 4630814725)) (node (lf 1466419) (lf 8855392004271011168284) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125265038) (lf 12818939916) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175145169) (lf 5905874964) (lf 16175145169) (lf 16175145169))) (node (node (lf 1225023080250851340) (lf 1116985077504344104) (lf 8117504252211544850506) (lf 1225023080250851340)) (node (lf 66524816023605) (lf 900814488306352172) (lf 66524816023605) (lf 66524816023605)) (node (lf 1098999269653364932) (lf 1004410480183771174) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905775554745) (lf 11140382756) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 121508719763613) (lf 119857706909772) (lf 121508719763613) (lf 121508719763613)) (node (lf 139100906021021) (lf 1135012667535654964) (lf 139100906021021) (lf 139100906021021)) (node (lf 1827031) (lf 1098983324787834936) (lf 1827031) (lf 1827031)) (node (lf 2023615) (lf 1098999263142838308) (lf 2023615) (lf 2023615))) (node (node (lf 127005875314855) (lf 13825064976) (lf 127005875314855) (lf 127005875314855)) (node (lf 8486466154191170060422) (lf 117660629778496) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807751488355205353373736) (lf 945832893064970252) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3408183) (lf 134153036005436) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1384583) (lf 3506559) (lf 8560280143281303289912) (lf 1384583)) (node (lf 31339638579237) (lf 819747494782468136) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027440328) (lf 1099000914021089292) (lf 14027440328) (lf 14027440328)) (node (lf 16309182643) (lf 13959299092) (lf 16309182643) (lf 16309182643))) (node (node (lf 10182836931262867980292) (lf 107214866432052) (lf 9003002015344788996178) (lf 10182836931262867980292)) (node (lf 1531963) (lf 864785691555921964) (lf 1531963) (lf 1531963)) (node (lf 48934106603593) (lf 14966734898) (lf 48934106603593) (lf 48934106603593)) (node (lf 16980599027) (lf 14093533220) (lf 16980599027) (lf 16980599027))) (node (node (lf 1319055) (lf 14362894422) (lf 1319055) (lf 1319055)) (node (lf 1564859) (lf 981901273039798324) (lf 1564859) (lf 1564859)) (node (lf 1892515) (lf 1044942878508122180) (lf 1892515) (lf 1892515)) (node (lf 17248952513) (lf 7674692302657953431590) (lf 17248952513) (lf 17248952513))) (node (node (lf 128105521160359) (lf 7822176177757792567324) (lf 128105521160359) (lf 128105521160359)) (node (lf 14027399367) (lf 136352864600136) (lf 14027399367) (lf 14027399367)) (node (lf 8855486620552901755048) (lf 111060070252556) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3547567) (lf 120959835799626) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11476787339) (lf 136350381572112) (lf 909830484728037436) (lf 11476787339)) (node (lf 64325524299797) (lf 102265856147496) (lf 64325524299797) (lf 64325524299797)) (node (lf 133605361377491) (lf 115461539381268) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028069) (lf 101160975794196) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14429905047) (lf 12215148598) (lf 14429905047) (lf 14429905047)) (node (lf 138001260044443) (lf 9150539918246993887276) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003542139083) (lf 1826904) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599029) (lf 945857082320945188) (lf 16980599029) (lf 16980599029))) (node (node (lf 1319069) (lf 900805692213133328) (lf 1319069) (lf 1319069)) (node (lf 565315) (lf 9298023804341949300790) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 122609505861712) (lf 16443580645) (lf 16443580645)) (node (lf 3522833) (lf 7305739408983605051434) (lf 3522833) (lf 3522833))) (node (node (lf 102816082649227) (lf 85767007666204) (lf 102816082649227) (lf 102816082649227)) (node (lf 1053962173398212802) (lf 16643981388) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175161517) (lf 7231970430594467725324) (lf 16175161517) (lf 16175161517)) (node (lf 3490127) (lf 134155183489116) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1597575) (lf 3260777) (lf 9003056040948131495986) (lf 1597575)) (node (lf 61026049810471) (lf 9298023790048298139676) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405666967755) (lf 9298239993616737894484) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943791) (lf 936825694213242892) (lf 16040943791) (lf 16040943791))) (node (node (lf 1171471) (lf 878301994170105896) (lf 8117504248913009967172) (lf 1171471)) (node (lf 9076653869361651925158) (lf 113260972589096) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133264076821) (lf 114362027737124) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577781975) (lf 111056580591636) (lf 16577781975) (lf 16577781975))) (node (node (lf 33537050976269) (lf 927847087293972544) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738221912093) (lf 954863182198259764) (lf 35738221912093) (lf 35738221912093)) (node (lf 121510733455517) (lf 1098983324385181746) (lf 121510733455517) (lf 121510733455517)) (node (lf 115457138689183988937637950) (lf 1098987168514752548) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 25841275035655) (lf 116553870114832) (lf 25841275035655) (lf 25841275035655)) (node (lf 98531217785703672605851654) (lf 138550948364346) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755017) (lf 882782497342128140) (lf 66527500755017) (lf 66527500755017)) (node (lf 3162407) (lf 12348751928) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1105927) (lf 3449251) (lf 8560181064089500958776) (lf 1105927)) (node (lf 92487031301390908245950482) (lf 119857237147676) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62127843434573) (lf 860290892316508172) (lf 62127843434573) (lf 62127843434573)) (node (lf 7852679251) (lf 846767993437601812) (lf 7852679251) (lf 7852679251))) (node (node (lf 1204243) (lf 837764099630121004) (lf 990902974870650954) (lf 1204243)) (node (lf 11511308765289750364200) (lf 981879282806980652) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1098999269653364932) (lf 1099000915765919782) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905641238713) (lf 1098969576328445988) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 990895282853224602) (lf 138551552344140) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 139100905906333) (lf 13422362676) (lf 139100905906333) (lf 139100905906333)) (node (lf 876647) (lf 122608163684412) (lf 876647) (lf 876647)) (node (lf 9445859000902036996286) (lf 101166210285606) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8486322024707362447522) (lf 1117009263874179088) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 48933166964805) (lf 1080973869248512072) (lf 48933166964805) (lf 48933166964805)) (node (lf 136904835915977) (lf 91268860657676) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326265) (lf 13154058308) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1646725) (lf 107213658325008) (lf 7674728343549600366652) (lf 1646725)) (node (lf 33538661834773) (lf 92364077432872) (lf 33538661834773) (lf 33538661834773)) (node (lf 16107839688) (lf 105014769303572) (lf 16107839688) (lf 16107839688)) (node (lf 68727597867061) (lf 16375513108) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 83418980840616371454885892) (lf 116561319460916) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 94905178124558541550665770) (lf 9298023798844391161900) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1549287205854937160) (lf 14966816828) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 16846315739) (lf 16375513124) (lf 16846315739) (lf 16846315739))) (node (node (lf 1269903) (lf 14631329882) (lf 1269903) (lf 1269903)) (node (lf 11806208975238779568160) (lf 981902372551442484) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990851) (lf 1004417079401119814) (lf 1990851) (lf 1990851)) (node (lf 3219847) (lf 8117504232420335550502) (lf 3219847) (lf 3219847))) (node (node (lf 1400875) (lf 6862963500321660567580) (lf 1400875) (lf 1400875)) (node (lf 15638012101) (lf 981897974504865868) (lf 15638012101) (lf 15638012101)) (node (lf 1925227) (lf 127552744914956) (lf 1925227) (lf 1925227)) (node (lf 3293509) (lf 13959364688) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13624500363) (lf 774708756574732316) (lf 936852082492309564) (lf 13624500363)) (node (lf 31339772796967) (lf 105564391079976) (lf 31339772796967) (lf 31339772796967)) (node (lf 8043744303020015894674) (lf 120959097602068) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9298276040563618513108) (lf 891816085010481172) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1269787) (lf 1116999922186387510) (lf 1269787) (lf 1269787)) (node (lf 9224227824150619963546) (lf 136350985551916) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8191345281055680184474) (lf 15571083368) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980598973) (lf 882808885621522468) (lf 16980598973) (lf 16980598973))) (node (node (lf 303139) (lf 92362466721808) (lf 303139) (lf 303139)) (node (lf 1614019) (lf 12214435894) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 1099000918584492112) (lf 16443547845) (lf 16443547845)) (node (lf 3293461) (lf 9002902914162754109482) (lf 3293461) (lf 3293461))) (node (node (lf 8633913991695816810658) (lf 1134992876326256668) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8634058124478159274122) (lf 116562057658446) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980517037) (lf 846753701665669132) (lf 16980517037) (lf 16980517037)) (node (lf 3277139) (lf 7748461271151486107698) (lf 3277139) (lf 3277139)))))) (node (node (node (node (node (lf 155655) (lf 3293529) (lf 8117414167024857743410) (lf 155655)) (node (lf 33538124898341) (lf 7084387479601361141788) (lf 33538124898341) (lf 33538124898341)) (node (lf 42336231399437) (lf 9150566958536455831630) (lf 42336231399437) (lf 42336231399437)) (node (lf 138554573144236) (lf 7453367388276404027404) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 42334217707533) (lf 864780749122306076) (lf 1044938474623008828) (lf 42334217707533)) (node (lf 93696104730989123407757334) (lf 7822320299542938452008) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48933972369477) (lf 1826852) (lf 48933972369477) (lf 48933972369477)) (node (lf 1135043461982748884) (lf 990895278289027092) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 10537361547) (lf 927843788759089210) (lf 10537361547) (lf 10537361547)) (node (lf 35738222026781) (lf 954858784151732270) (lf 35738222026781) (lf 35738222026781)) (node (lf 51133398294605) (lf 882810542271004722) (lf 51133398294605) (lf 51133398294605)) (node (lf 17249050845) (lf 990895278289027108) (lf 17249050845) (lf 17249050845))) (node (node (lf 1400995) (lf 1116985074618007568) (lf 1400995) (lf 1400995)) (node (lf 46734412161093) (lf 864793388137316410) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040927463) (lf 1099000918718709842) (lf 16040927463) (lf 16040927463)) (node (lf 3490077) (lf 114361155321906) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597587) (lf 3457393) (lf 9002857885863061717048) (lf 1597587)) (node (lf 131403384971407) (lf 9298059818845317169180) (lf 131403384971407) (lf 131403384971407)) (node (lf 131405532717255) (lf 136353804124246) (lf 131405532717255) (lf 131405532717255)) (node (lf 1974385) (lf 9003056020057410568204) (lf 1974385) (lf 1974385))) (node (node (lf 13892706443) (lf 927848736896958504) (lf 1098986069003272260) (lf 13892706443)) (node (lf 35737953558581) (lf 131952670539816) (lf 35737953558581) (lf 35737953558581)) (node (lf 51132995510293) (lf 122610311200804) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528306077785) (lf 1098993765584617492) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 85837127663781805736280084) (lf 1080969474624847936) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570810909) (lf 954865381221548084) (lf 68723570810909) (lf 68723570810909)) (node (lf 138553297944732) (lf 1004411580903374904) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105535) (lf 1098992666072973348) (lf 2105535) (lf 2105535))) (node (node (lf 56628540203047) (lf 109956263641104) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023060679) (lf 9298059838636526469184) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642281) (lf 1098955282677137420) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359023) (lf 108864268189756) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1368199) (lf 3391869) (lf 8117504242315940200504) (lf 1368199)) (node (lf 133603213598867) (lf 7379472340983537303592) (lf 133603213598867) (lf 133603213598867)) (node (lf 62127843418185) (lf 1004417075508805644) (lf 62127843418185) (lf 62127843418185)) (node (lf 16846332147) (lf 945849385739436052) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161207443) (lf 1080958479508570156) (lf 1098992666073038928) (lf 14161207443)) (node (lf 136901614297257) (lf 9150404810258172526636) (lf 136901614297257) (lf 136901614297257)) (node (lf 118211661586583) (lf 1004410480452206634) (lf 118211661586583) (lf 118211661586583)) (node (lf 1121531563521933496) (lf 11945787428) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 270351) (lf 1117005970372755534) (lf 270351) (lf 270351)) (node (lf 1135011022429847708) (lf 119852807847988) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1925349) (lf 1004411581708681284) (lf 1925349) (lf 1925349)) (node (lf 8658034753) (lf 115459861659686) (lf 8658034753) (lf 8658034753))) (node (node (lf 31338833174565) (lf 16643981328) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933703852101) (lf 116561655005256) (lf 48933703852101) (lf 48933703852101)) (node (lf 136904835899561) (lf 7748398199865981878284) (lf 136904835899561) (lf 136904835899561)) (node (lf 3350935) (lf 13288276038) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2885787659) (lf 109962102112272) (lf 9002893916859104002108) (lf 2885787659)) (node (lf 33538930286629) (lf 7084369471799921393704) (lf 33538930286629) (lf 33538930286629)) (node (lf 102158438020455122562727954) (lf 105015977410580) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 112434676557187077582258228) (lf 97862440861716) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1237127) (lf 138549404860468) (lf 1237127) (lf 1237127)) (node (lf 138001394393267) (lf 954857684640301100) (lf 138001394393267) (lf 138001394393267)) (node (lf 51133398278219) (lf 13557555274) (lf 51133398278219) (lf 51133398278219)) (node (lf 9298289549712696230074) (lf 936846584397053988) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1826967) (lf 16644333688) (lf 1826967) (lf 1826967)) (node (lf 106115557171361) (lf 16912449588) (lf 106115557171361) (lf 106115557171361)) (node (lf 7852597349) (lf 1004417079669555274) (lf 7852597349) (lf 7852597349)) (node (lf 3293453) (lf 103365502009386) (lf 3293453) (lf 3293453))) (node (node (lf 90068884478223274941366282) (lf 783712100559470620) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 58829174317131) (lf 1117009263874179148) (lf 58829174317131) (lf 58829174317131)) (node (lf 1925291) (lf 7453313345080875483148) (lf 1925291) (lf 1925291)) (node (lf 3293511) (lf 120960372670546) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 9002893911361545863218) (lf 1138821)) (node (lf 103915460059277) (lf 102265050841116) (lf 103915460059277) (lf 103915460059277)) (node (lf 51132727140365) (lf 9150666037728258162766) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584210991) (lf 8117450174931155845132) (lf 7584210991) (lf 7584210991))) (node (node (lf 95118293049477) (lf 10940022812) (lf 7453376426261984362564) (lf 95118293049477)) (node (lf 135802102669491) (lf 9150485872852442087464) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327672045651) (lf 122607894986788) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986667575) (lf 107758045659156) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698111123) (lf 981891933633462330) (lf 14698111123) (lf 14698111123)) (node (lf 68723570860085) (lf 9298023799943902789678) (lf 68723570860085) (lf 68723570860085)) (node (lf 51133398229021) (lf 1004417078058942514) (lf 51133398229021) (lf 51133398229021)) (node (lf 16980549821) (lf 945863679390810148) (lf 16980549821) (lf 16980549821))) (node (node (lf 55528894341157) (lf 900814488306286608) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681115941660810297348) (lf 900822185156345914) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911047) (lf 134153237332056) (lf 16040911047) (lf 16040911047)) (node (lf 3490079) (lf 134152364916786) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630618117) (lf 3178869) (lf 7748515317645549535288) (lf 4630618117)) (node (lf 1071961176664260750) (lf 1116978477548535836) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8781650092566125297862) (lf 105012755857420) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194345) (lf 108856349065236) (lf 16175194345) (lf 16175194345))) (node (node (lf 927837190347636870) (lf 13087604776) (lf 945864779305205830) (lf 927837190347636870)) (node (lf 66524816023607) (lf 819749693805723692) (lf 66524816023607) (lf 66524816023607)) (node (lf 134705007206611) (lf 14966636582) (lf 134705007206611) (lf 134705007206611)) (node (lf 113643749955258445950943288) (lf 1044956066809085972) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 121508719730843) (lf 13423370312) (lf 121508719730843) (lf 121508719730843)) (node (lf 139101174472891) (lf 105558217064500) (lf 139101174472891) (lf 139101174472891)) (node (lf 778327) (lf 122607895248952) (lf 778327) (lf 778327)) (node (lf 2056383) (lf 127550328864804) (lf 2056383) (lf 2056383))) (node (node (lf 96218610196615) (lf 622608) (lf 96218610196615) (lf 96218610196615)) (node (lf 8486466157489772093634) (lf 113262583201856) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 108807456308923179341512744) (lf 891789696731217932) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3309875) (lf 12617187388) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11208417415) (lf 3539325) (lf 9002956965054864048184) (lf 11208417415)) (node (lf 1089973376418857106) (lf 9297933724652820332584) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 12396716465226540220488) (lf 122604942458892) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16577880243) (lf 13153894420) (lf 16577880243) (lf 16577880243))) (node (node (lf 945853788618670227) (lf 13087653934) (lf 990907372917162066) (lf 945853788618670227)) (node (lf 16711688377) (lf 102266124582956) (lf 16711688377) (lf 16711688377)) (node (lf 1108007568553951382) (lf 990896932791222314) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389615707) (lf 13288128548) (lf 8389615707) (lf 8389615707))) (node (node (lf 86441664369572614215221262) (lf 14228676692) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 516151) (lf 963883575726948404) (lf 516151) (lf 516151)) (node (lf 1925351) (lf 945863686705791044) (lf 1925351) (lf 1925351)) (node (lf 17249050817) (lf 134151559610406) (lf 17249050817) (lf 17249050817))) (node (node (lf 1333122668064743462) (lf 7084306414808068325404) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 114912455614661) (lf 117661166649416) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835670185) (lf 101164465455116) (lf 136904835670185) (lf 136904835670185)) (node (lf 3473729) (lf 114362765934666) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10403029131) (lf 1597456) (lf 8560181066288524214332) (lf 10403029131)) (node (lf 64325255864341) (lf 100066832859176) (lf 64325255864341) (lf 64325255864341)) (node (lf 133605361361107) (lf 122608834625556) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104933028083) (lf 882806686598234132) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14429642899) (lf 900819991971561526) (lf 14429642899) (lf 14429642899)) (node (lf 102816351084699) (lf 113261241024556) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733439179) (lf 14094426194) (lf 121510733439179) (lf 121510733439179)) (node (lf 14020102025499227422780) (lf 1098976173398310948) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 2214830097) (lf 1135043458626453624) (lf 2214830097) (lf 2214830097)) (node (lf 9445602264933595545760) (lf 7822284278442500816950) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7852564517) (lf 1098989372571549770) (lf 7852564517) (lf 7852564517)) (node (lf 3440913) (lf 120957688315946) (lf 3440913) (lf 3440913))) (node (node (lf 129204361732267) (lf 837755296490618908) (lf 129204361732267) (lf 129204361732267)) (node (lf 99740291233316286277107722) (lf 1117010363385823308) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846250155) (lf 8117396131735627300876) (lf 16846250155) (lf 16846250155)) (node (lf 3490125) (lf 15570108504) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1138823) (lf 3342691) (lf 9002947954557074407474) (lf 1138823)) (node (lf 103365704237196) (lf 7822284264148849655836) (lf 103365704237196) (lf 103365704237196)) (node (lf 44535523139655) (lf 136353669906516) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194319) (lf 7674755338759085572108) (lf 16175194319) (lf 16175194319))) (node (node (lf 94568470126730) (lf 1135014318951071772) (lf 909834882774548548) (lf 94568470126730)) (node (lf 135801968418967) (lf 1080956277062467624) (lf 135801968418967) (lf 135801968418967)) (node (lf 64327135158293) (lf 122608700391460) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130743) (lf 108857557303316) (lf 16712130743) (lf 16712130743))) (node (node (lf 8043618171440365453450) (lf 900825489529700416) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738221977645) (lf 837769590141796404) (lf 35738221977645) (lf 35738221977645)) (node (lf 68725718556701) (lf 122607492595762) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056891) (lf 1098986069003108388) (lf 1056891) (lf 1056891))) (node (node (lf 88255274414894044026257412) (lf 1116987273641295888) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1026930679425286276) (lf 1135009369000869946) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15503777959) (lf 9395404812) (lf 15503777959) (lf 15503777959)) (node (lf 3260709) (lf 111063023042616) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1155205) (lf 3342709) (lf 7453376419664914595896) (lf 1155205)) (node (lf 32439284441139) (lf 9150539909450900865052) (lf 32439284441139) (lf 32439284441139)) (node (lf 8781650092016033906830) (lf 14966423564) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248952529) (lf 127550328438804) (lf 17248952529) (lf 17248952529))) (node (node (lf 10035389081661512728588) (lf 1134999476013858856) (lf 8560226109981379395658) (lf 10035389081661512728588)) (node (lf 66524279119913) (lf 94563100688428) (lf 66524279119913) (lf 66524279119913)) (node (lf 120960574963908) (lf 1004411579695415334) (lf 120960574963908) (lf 120960574963908)) (node (lf 136905775456441) (lf 801731996492808228) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 121508719730829) (lf 1335372) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115557073053) (lf 109956263641140) (lf 106115557073053) (lf 106115557073053)) (node (lf 1827023) (lf 1004411581171810364) (lf 1827023) (lf 1827023)) (node (lf 1958111) (lf 1099005860212703268) (lf 1958111) (lf 1958111))) (node (node (lf 100617059360903) (lf 1117005965339246608) (lf 100617059360903) (lf 100617059360903)) (node (lf 8486466157489704943750) (lf 138551351017536) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803303) (lf 76971719819276) (lf 136905372803303) (lf 136905372803303)) (node (lf 3424567) (lf 108864805060676) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1646727) (lf 1335363) (lf 9003002001051137835064) (lf 1646727)) (node (lf 31339638579221) (lf 837761893560385576) (lf 31339638579221) (lf 31339638579221)) (node (lf 131955422773448) (lf 12818087956) (lf 131955422773448) (lf 131955422773448)) (node (lf 9224480056519836713138) (lf 720916) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10182981046450943836164) (lf 105564055535668) (lf 9003056064037875679324) (lf 10182981046450943836164)) (node (lf 33539064487979) (lf 7822284272944942678060) (lf 33539064487979) (lf 33539064487979)) (node (lf 66526426882133) (lf 12819300408) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980599019) (lf 720932) (lf 16980599019) (lf 16980599019))) (node (node (lf 1564833) (lf 1117010368419266646) (lf 1564833) (lf 1564833)) (node (lf 1564855) (lf 14227767348) (lf 1564855) (lf 1564855)) (node (lf 1990891) (lf 1098986074036666436) (lf 1990891) (lf 1990891)) (node (lf 1157563659344281792) (lf 8117414160427787976742) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 15637749927) (lf 9150341751067296202780) (lf 15637749927) (lf 15637749927)) (node (lf 15638012103) (lf 138551887888456) (lf 15638012103) (lf 15638012103)) (node (lf 9150634525732254580904) (lf 114358605185036) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3178821) (lf 127556905664586) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13624270987) (lf 138549404860432) (lf 8117477222917199183932) (lf 13624270987)) (node (lf 64324987297813) (lf 7379562412976084877352) (lf 64324987297813) (lf 64324987297813)) (node (lf 133605092909203) (lf 122609640030228) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104933028053) (lf 990893079265738772) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1515671) (lf 13087719478) (lf 1515671) (lf 1515671)) (node (lf 7010609527555859234970) (lf 117659287601196) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 121510733373595) (lf 14765514844) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067245789) (lf 101160975794212) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12953329821) (lf 954848888546885648) (lf 12953329821) (lf 12953329821)) (node (lf 581699) (lf 900819986133090358) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 990906280049344592) (lf 15638241477) (lf 15638241477)) (node (lf 3178773) (lf 7748461266753439596586) (lf 3178773) (lf 3178773))) (node (node (lf 129205167055019) (lf 954848888547082268) (lf 129205167055019) (lf 129205167055019)) (node (lf 981897982089117834) (lf 16912449612) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16980467885) (lf 7305757406889440149516) (lf 16980467885) (lf 16980467885)) (node (lf 3211601) (lf 134155988795496) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1204363) (lf 3342697) (lf 7674692312553558081592) (lf 1204363)) (node (lf 11142328850567594852366) (lf 900805692481929244) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 114912858300559) (lf 9298276022413756923988) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040911055) (lf 8117504218126684389388) (lf 16040911055) (lf 16040911055))) (node (node (lf 3154255887) (lf 864783498371137576) (lf 945863679793578052) (lf 3154255887)) (node (lf 9076653869361651925142) (lf 116559507521576) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327403610181) (lf 122609505796132) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577781943) (lf 990906273405468692) (lf 16577781943) (lf 16577781943))) (node (node (lf 51129237020685) (lf 927848738507571264) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723839311917) (lf 1135007169977434164) (lf 68723839311917) (lf 68723839311917)) (node (lf 139103053766813) (lf 1099000916571226162) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105595) (lf 945866977925742628) (lf 2105595) (lf 2105595))) (node (node (lf 56628003282983) (lf 426000) (lf 56628003282983) (lf 56628003282983)) (node (lf 98531217821732469624815622) (lf 900825483691229248) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500754985) (lf 891789696731086860) (lf 66527500754985) (lf 66527500754985)) (node (lf 3309863) (lf 120958627840056) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617434119) (lf 3539321) (lf 7748542339243313807416) (lf 2617434119)) (node (lf 92487031319405306755432466) (lf 136349911810076) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 44535523155985) (lf 882810539720867852) (lf 44535523155985) (lf 44535523155985)) (node (lf 7852679219) (lf 91265370996756) (lf 7852679219) (lf 7852679219))) (node (node (lf 3422724115) (lf 864785697394393132) (lf 1044946171204403274) (lf 3422724115)) (node (lf 106115288719529) (lf 11543150636) (lf 106115288719529) (lf 106115288719529)) (node (lf 134155184283844) (lf 12819185706) (lf 134155184283844) (lf 134155184283844)) (node (lf 141303956185273) (lf 11408850980) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 8117414157133615939724) (lf 963883583041880142) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 864795044787617948) (lf 1080973869248479284) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 942183) (lf 990896933999181884) (lf 942183) (lf 942183)) (node (lf 8658067577) (lf 103365233573926) (lf 8658067577) (lf 8658067577))) (node (node (lf 8486285992611741450374) (lf 1135023662652096528) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729259987013) (lf 1117002666804346952) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835915945) (lf 9002758782482003574796) (lf 136904835915945) (lf 136904835915945)) (node (lf 3359035) (lf 120959433146436) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13490266245) (lf 94568939094032) (lf 7748515319844572790844) (lf 13490266245)) (node (lf 64325524299827) (lf 954855485616848936) (lf 64325524299827) (lf 64325524299827)) (node (lf 1728595) (lf 1564692) (lf 1728595) (lf 1728595)) (node (lf 66528305913909) (lf 882803388063301652) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10182981059645553156100) (lf 117660831105076) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 94905178124558541550665754) (lf 900814488574951468) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1549304248486510676) (lf 13154902084) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 16846315707) (lf 828760191729549348) (lf 16846315707) (lf 16846315707))) (node (node (lf 1564827) (lf 1135026963804553306) (lf 1564827) (lf 1564827)) (node (lf 11806492703664705601592) (lf 14362001460) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990819) (lf 1004418178912763974) (lf 1990819) (lf 1990819)) (node (lf 3227907) (lf 1044926379995103270) (lf 3227907) (lf 3227907))) (node (node (lf 32438747504683) (lf 7379472334386467536924) (lf 32438747504683) (lf 32438747504683)) (node (lf 15638077641) (lf 13825065036) (lf 15638077641) (lf 15638077641)) (node (lf 7181262891) (lf 134149814779916) (lf 7181262891) (lf 7181262891)) (node (lf 3342661) (lf 120960238452816) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7453250302387237781643) (lf 89620667072540) (lf 8117504244514963456060) (lf 7453250302387237781643)) (node (lf 30239992635415) (lf 9150449844055423057960) (lf 30239992635415) (lf 30239992635415)) (node (lf 8929188018558074372242) (lf 134153237331988) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135043461982863588) (lf 909830483788398612) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3959660571) (lf 1135007172595253302) (lf 3959660571) (lf 3959660571)) (node (lf 9224227823600260169882) (lf 138550008840236) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029675162) (lf 16376127604) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067049149) (lf 891816085010481188) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 319523) (lf 900812289282998288) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 1116992771199696950) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 115461539430482) (lf 1892455) (lf 1892455)) (node (lf 3326229) (lf 9002956957358282653738) (lf 3326229) (lf 3326229))) (node (node (lf 8633859947400709554314) (lf 7084369465202851627036) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388921925) (lf 9150539936938691559502) (lf 44535388921925) (lf 44535388921925)) (node (lf 16980418733) (lf 8117414146134136815628) (lf 16980418733) (lf 16980418733)) (node (lf 3342675) (lf 828760193877082162) (lf 3342675) (lf 3342675)))))))
set_option maxRecDepth 524288 in
private def p33203 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6140dd43b586fe0ed2269c53509a5134629a84d0899f14d4267429b86ae0a6a14fc357053d1a1e1aa868684a30624128424b8312092a127c189049d080e0c38202876f0dfc1db43b386fe0eca1d7c37f075d0ec61bf83b087f30e041fc43fb87020fea240c3830901132e29a84ca899b14d4266436d86a60db21b5c35306d5140e299850289ff14cc27f44fd8a6613f2280c5330a013bc61c08ef0a3930dfc8e751a3859247228cdc383233546260c391888ac315848d1516582ee4592885c535221544be0c4912ea23b0d5c88e51f78aea19fa8fac6190c7108be0dd81c10b2208ba8f9c16b0e7947c6019838ea3df45b41c7477d901e1df406d51ed8aea174c8f5c5510cfd1ede41e87b6a1e743cc11e51e983d60bda8f3c1090271479633491e3871e47863ee8834a3bf02fc8d751dd82ee0dc28edc17906e147668b88834a3af15ec1cc51d58be617e42b151d3822643e28e8c73d045205b28e7c0530b2e0eda8e6c0a9014a00a21c7c375071d472e2a9801d037d47261ab869701d20a7a8e3ce591f6204746ed4edf82223b7a8e2d1c50912128c24f8e8ca38b471424b84931d1d471675184ab213d470e36c851f0e2911fe1c1847ea35303ac8d451c1892e42828dfc5730bad1e263ea8788a37b1b6c17c51bb89ae2a8a8dcc58d0bad46de30a86130ac546d61ab80e9053520ee41e883aa36716342e951b19d26429c24590a2a1ab3ac4854849521a946be1ba803301b645b41c7447f8caa11fa8d6c38306fa12ea8d5c107011a04e28d4c5350d3a0e9c26851a79f86397424a8fea88ff033423f51a5870217c42b151a38aa600740e042fb86aa0bea8d0c17502b604f28cfd199233b011c0e0519b8a6614d423d51998b2a164439e519783d60be211ec1830479465636d82fa86df1d3c1b75193870611fa8c8c0e90541206e0c2858d03791e9e40d87a6a31f027c11042fd86aa0bf28c6c3550db60bf28c5c109027d46262f8807d040108c61ac8230a30f0d4c0bb836aa30b15a42d85183845a4606310861d0ac545fe26184e087170dd41c54a1f8302019c0f449a7934e287c0418adea133103c2068403213145f6394871f0d9145ee07584cea2f30d54323864b05fd45de1aa86470c960be28bac18100d607a23eec80f0fb945ce060803104ee125c881910ca2e3203c3be516f8af21c3c33f516d8fbe1dfe3e3877e94e3165c538412781a6049a8b5c5730b1a026a8b4c72f0e561ca40dc82a302c608ca8b3c60f06a2027c10f4825908e2124412516586761d3c1b851638c1e18aa8b0c74306c1457e3f58792a2bb18fc25180bf01b608f48adc7ad0eed456604d874b0e79455e1bf85370a6a0eda35fc6b70d7e1cf20f3c06b03cd1eb642087aca2ab158c3378600a2a703342414285869e0a128a8c37f009a02b41db514f851629c28a6c07307ed452e085810707ed45263e4914790a61e9a3c1c8490f05026e36b86d50ac5025e04b800f013506fe0c281bea28b01cc1fc4a71830a29c21b9c35306e5450e2ba86bd0ba54506307862ca27f183c0cd8220886714dc0568432a27b01cc1fd513b8dba11bc27f51398ae61794302414d869e066c3078221029a0a1a89bc6d302060b7a89ac3550dc6184c39e51338a660d54372873ca26319dc38a512f8caa03341264beb89ce10045f541438c8a158c3498682828305040a88142a25b099425580bf01b944ae2b58194873f1614020839ea25300dc04946cb8db61cf2363c6cb0e421b1a893c75b0fad44963898606a247152c2a283d507651dee0ba80fa8ec31f6c3b0877b01ad4486174816ca23f04ac048511b826202423d2d11b0f49447635080f5053d414e1e49052a23721043eb5119838a018a88bc0c101b51fa63f488410f2544562b6803309560e42889c6330c5e1cf2888c6530dca093a887c49701820372886c56f04ee065a885c6a101ea133a884c0dd220f1e5c882c8210ef5440e3cb87610ef6036a880c6b30d721cf287fc03b072d43f60aa815304621cc415050fb8c3208c287cc6d909fd43de1c085f100fa0fe287ac6e305f143ce3d68841105d10ce3118432a1e30d6411750ef8a6e188c21b50ed8a6e10ca3f3c80f0fcd43ae38e862d10a2206e42988228fc321043f4475b8eb61f823f5c8410f491f8e3f187ea8f7b03ac0b647658eca1ef23fec7610ff91d763ae881aa1d318d42ea47e38eba1f8a115c35904551e76420879c8ee320a43b8460b81de03cc01446078c16151c30350e781e203b401450e581ce0394014437186a60dc2821c6d9021613fa5b9c09f017129fe2b9863894e3014c0e04687865a05dc1b8436386960d8a340c6870a921a02533ca67056a0a9c1598a7094cf299c5b982a914fd299e15582b714cd40ae1858b88a003054c0ad813e9ff33fe4818840720853fe6204841120553bc6083810b07f5064e0be819284b306142a882430385094e1298ef104b23c2412a90089dbf1c9c38f81f105f9094e76f826904a6099c7774ee19ff209a41338edc84b309641368ee09df73b2c1318f829de33bc476fcefb04be09cc76f4efb9df6096c8004ff99d9209cc7d14ef19de23fe41319026a1c743948718bbb08822f7a872cbf317a610ee224843b1369438e223843d17854386025804f02d9437e392871f022a13fa86ec03b0731436e24384991d4943661ba84a10715) (ReplayFast.packedGroup 6 0x4b36219918923f54b2e02d90e501f54b2633080d31d614b1e3a0816f0106463a962c10f02d9499615f83730e421c8c93247898f1204a2961c7c10f5148c607f86d1246204a2960c1ed21e145860759160a4cb06b411881630541437e08a926521bd4afe0cd82a91e79499e1959266a3f702b48fd52bd8ed21f7a95dc75d0fb14ae601d91d6a50b0d5494252b7a1123a142559060a56b164c1da43a5874a10c2959c5470aae1a0a94ec1f125394ac61d28434a55f1b5c10052ad86c64aae09487878f0e1f42954c071254f00dc04a52a5a49e0e3a951c1750271499e93481eb06e205440aa9266a5431cac91d529f82aa0dc294ec24100514a6e082810700514a6607584d0a52f0c1492c478d8ee21e323f9c8090fe5208e411862aa52b04248c65293820a04f26edcddb1ba610146ea529187ca4a3e3f88418a51b077c7b3528b8d321cf2944c3e5250f184420c52858dbe0bec941c64f0e794a060bb927f8eaa0dc210fc611043d49f60ba813ca4f716c43ae8794a4f33bc421b5277805e022a93ad275082210247dc52759f7e101c7ea52738dc60bf2938c09f0c1e463a937c75523b549b604f80b6a4d71d3c8ed526983d61c7c39182fd02ba48ea933d23b0e560bf2932d12f05f5498e2f381fc8f7b14d43de52618e86497292fc7550c7149761b186ef24b7205c3e5525982e6021c91f5257835a0a840b190faa4ab11a48bd5253845608c430e8200a4a30654927c79b0fbd49368a3876a89db1b4c1f284eca497439c15052498eaa48ca923c6e50a0548ce0bc9232a48b17ec2b1524381d20a7a920c09f247f0d8c90680b6a47b1b7c086824705fd48463079210a47707ac8785239a25e0bfa908d211246f481431552358e82146408086cf07ca1bbc3e384eca4670b2c1b952318dde1e263c4884ea45f076431c522d82061b4c170478582521e1405b522b808e06fa914d1270739489e2c681bea44b15ec1ca5223a41a0d8a910c10b0a01487e2cb83b48f8f1f1c426521d8e1e12fa90dc1750275480636888490c1e077c41191470f7e480410f5219822a1b942805217874210d490ac73109a1484e17081dd21e148460b8920f8e920d8a906c7730fa1482e08f8e5aa41303a407d52079f7e10346ed52058fa620b2901cf9d093e3e4a900c14b05c147fe0228062a3fb186487851fb8c4643c2110c611044147e61dc83cb078a3b3476791e9807247460248062a34f47148d351b18aee0e528cfc0b90eea18b23c2c7710f09465e3fe87da89d71b3c2754825904a1bba3c7c7dd0f1d0116021804502d9002e005878ea32315cc2e9471d829e1c728c7c0b70c561dd63ba882ca307185c21a51738ada47928b5c573236545861d084d0a2bb028405c51559d9a15b476e5131814a08aa896c619045944ae0668655049d446e40b86f2a21b0d648e850fd8af24552117c185045d43661ab919096e70d648c14855830a467a429c18322b921468e291b090931d048b1484786aa47a21ccc3810731210e1a8918e90830d648cb483d830a45aa41cc34b22c120ce0be917283cf177c0f3482982ae43f2413c031221920460be912a901f00dc88d480b806644b23eac74b22610d961a58364843f0d4410f41e9830207a21f6c17316e50a1e1a78286835305fc0d441ab82fe06aa110c35104410d361bc83ec85130d3c14442dd869a0b720cac17d032906460be8190832f05f40cb423f830608fa1b0c34b06c10d7e1a5835e86bb0d2c1ae438d86ea0e32296c03321b10e261ba838887230dd41c8446586f611921cec3770739118e1bd846289db14b427644198a6210623c5c7d50f151f4e3ea87d28eeb1f543ba414f9022053a3c3c8110f0d1fbe40887ee8feb20443fa47c79022202a3b9c8110ee51e6e3e3879a8ed31f1c3b4400b901e002a403c80f100d1d9e4078766904320a441347a390521e8a3d8c83d0f61205e42488469013212440447c190921f02409c85310251d8e42987628fe3214c3f847bf90a61efa3d9c8530f6520564108832900b208440247ed90721fb2401c84310051fde42187f68f77210c3dd45439082150a3acc8410eb11fe642087f88e3b215438e481390a21c722a1c8130a851e4640b85428f1f20542a1414f8f1e053a3c6c78d029d1e2e3c8814e8ec71e2c0a7400b8ec6002a3afc75f00151d663ac800a85bf0d3416f42e1869a0b82275c52d09d50fbe1bc83ee88cf0dec23350db8942436a8ebc37d23ad474e29991d2a37b0d548de50f98a6643e21b7c35306dd46760c2919ca1bb0df486e517b8a6a45ea8d2c187234946561aa9194a29f165c8a751758bbe45d28a5c381229545361c0914ca2a719548a9513d870244f288ac3752229448e0249122a22306248885137869a44da8a2c38122890e7e1bb839ea1ff0df487f513b8a6644ea87dc35921f543d61aa90f4a087147c821422d86b208b2119c359046510de29b843683f7061c0fd41ff830e07fa0fec18703f90e5e1be839689f714cc27d51cf86fa0e621cac37d07290ff61c083fc87ef0e041fb43f587020fd2218c537086110be29b842e886b14dc21a429d86ae0a72150c35705410a8e1ab82a288f70e0c23d42ff86aa0bfa17cc35505f10bde1aa82f6838306140e041bd830a06f20e1c185038508060c3820084930624124424d83120932241c383090511f61c1847c8377)) (q (ReplayFast.packedGroup 6 0x33149cf835506ae0d6403882030aae092a9cfd37f06aa0d5c6658cd10182125432580dd04a204646b7c011003e024a662c0350e4e0724408937f06aa0d5c662936f1b093316393858306aa0d5c0608495049618ec3258cc49a9f0d541ab82771a93092c3258cfe998b0dd4393817f0f261fe42a184670bbe13949c88d6e98d708d46628d5704ee31aa662d37f1a9e0dec61f87270b06072411a817f06aa0d5c1ac82490496355c05e801f18d618ec2ab8031092e080c4088cc50f261fe42a184670bbe13949c88d48a73b0d541ac85e727490fbe27383ee8fc71f8c1a64d3386aa0d646aa4cad832a493c1c64727995a34cc39351df8c92158a8b1c6352271363e2ab82029ac703041aa835726fe09443258d849aab085c2f382029a670d5c1ac81d7103532a63f581e8992b153c3044727a73a1c9c654856b0ad23252654cd550ae232a2393d39d0e4e32b2691c54f0c01341e2ab86009947458c3d38842991b17948a24c578af21c3433e47278e4e1cd46838c57275e1b2262bcc5716ca32a49d78c8d0d5a328a683cc571a0e348a696c4ab23bd348e9d78d229a4b00d49d581949a471c9c39a86c31a5a2d92685c6a916c9341e62b8d8f19f6338c66f93a3077e00d42bc835706b206543cc87950fba1d741c79185090a1a943418551273d33063008c898aae19fa62bcd6318ae32546838255275e348a62bcd631982322462b93af1919315e12b8c569983363c1aa835706b20d4c01a93ad1982096c12a93a31a164ecc9d88341040a064c3ca875d008e4ebc0e18d331a4a15448c286a522dd4ece38793b19a424ebe0e9933a9a1734d40e993ae9983358c6c78d1d1a16346c9d18cc1006a4ec40c94cc186aa0d4c10293751982081c9a08d02a7630efc2bc87990f2a1f743ae838f230a121435286830d0219243868d11091a34629d7c35706a64d329d6cd6304c6334a9d5c7950eba46129d4c13701254e9e95281949ac70d541ab8359049609242a880190385342e1aa83571a15355e1aa83571aae4dbc6834d0b9a164dbc6b153a580e2080a9d1c1c526754e862f8807d04054e76656835706b24e742a2939f808e070a9ced377195a0d5c1ac939d00c206ea9cec04719594e6e2ef834ca7331d643c98194a72f153c1fc539589ce28aa9c9c35506ae4dba6c9c56704ca364a9c1c7fd0fc949ee2b5927b10214d7e29880a3029d365605f826126bd364e31f9382978710ec5e1843f1351363e1ab83591b1b165c02981c29a5b34b46c98d8f0d5236326c9c6ad0d563652696cd2d1a661a9c69a4d898b921b02698cd891b261aac69853918bca44f29c7c3d307294e3600b80928ecf01a43cc876701154e2e277913ca71301241da538780d6177c1f753858e2604dc1a253838d4e128c33450dd8afa4372332c797102a19929c0c3dd2361437625990dca6ff0d541ab937d819a1954128537b8bca18029bcc57707b24dde01c8396a69315cc9a4536186aa0d649b0537586aa0d64931537381b64dc68ec8668a6df192c125536d860e2caa9b5c06701154d469a88194a6d31c3434053678c921c3434253658af64d124fec9f113de0c244fe53638d4e2d929b0c07103f54d7e06d910710214d762be8394a6b700c49aa5185877e16048c253598c86030c23253578e4e1cd43625355a20606529a9c19726a319a440a8796a69f1ba408c8342a69b4cf4169534b80724d261ee8396a68f15f49a2c039239d4d0e31f8668a6831c3c1a0533f94be0ab4598533d8e4e1cd4360533b86ae0d6499cc04703754cde18d8838970b2e14596830916452e16187831b17094cd618480e30d1e08dc153828510721ecc3e453338e9248fe0b9923ea66327cc5a0831516454cbe92781929c8700d40188e42a65b061c0c2822ca65711dc26952838ca64a0a377c6d10ddd4ca6738904b04ee3bca960c029239a4b02993c6730cf64602992c60f089a18b2991c15521d94a1e051928686d705e41b553218796461298fc1150dca13fa98ec74b0cee1b12906d20d06c94c6e07f86d105bd4c6634f82a2a62f0cdc1b842878d1e038c1435315859a4c2a989c5a71fdd4c463db87c2a61f1464918530d8ae20e3a985c75306e548c618a9230a61304840918da4a60f03d426953058d161ac28c5c1050271031e06580c702d904fe09f918b020e0802958c3df0bb1303e00680170131302e4e3843f18152f161aa810902d9272e0558617256126de08482fc888311044db8bd9088a2f124dbc443089a303a220c9cb136e11044d553038e3e1b7c3718a7f0ac530b661689c7088a302a980c623015a10d297fd1e10cc54bf61048c84a5f73b2c6e882091ecd4b3e07192cea5f30c14916c1df24594bde03892f58bce07fa94ac33525294bc697889c6a5e704248ca52f1985a112c5fa52ef8c961a0a8b3c17322ce1d248a387c906c94b0e0418da8a4e31b4c961482382de1d0404292708bb7204c41145d98bb215142ed41b7815206dc11850df8e3e437a3c6c78d016d4bb601b8090a5d711a426752dba5b6043c12452e980e64a9a973c5790cfd4b961088606a5a3188c96852e384564b860b182a2a5b744bc96d824aa5bf17bc10052dd8d9e1bba96dc65309fd44463949111053d4b6611b9136a5af03d426852d5a39a08c2969c383070213f2968c0ad04614b0e0ef916725860b82967c68f0509) (q (ReplayFast.packedGroup 6 0x30fe2738c3ea78b1d742d641e18ae207829e1c5330a6e45329e0c5330e1a149a956d0dd02b2058429992aca77f1c4429153bd808216141ce510f8c7a476488753bb8092455a9dcc4b123354ed629a8537276932562a28c94a76f100420b8bdea60f14cc98353b580920f4c1d853b3880e0e429d8c57b275b0f6c9bb53ab8722493c0f053a58a6a14cc29b83f707ea007c2ab84829a9f353c3ef53a38a6614dc03e85f107f94e7640b86eaa73314d4299925ca70b00d49978390a6e310441c851d9a3b219aa10fc0a3043d4d9e2bd9376a6c314d44e085350a6e300c21f8beca683189c30153078e1a148a8cdc64923354ab609c8524a4bb0e0c8a9521f84ee06528adc5330a6e445e2f283f4a20701241d84ddb8dca045417e4d85842a025a6b1c7430d9e49726a1d2751bb534d66cb8e53080e393a320c6410da208fa68ec179059e0dca68dc18503b53466029921e9a2b114421a4d118ea21b22365c74d0d95340e16282a099a302fc31f826501b6456c11f4cc5a57616ba63fc3cb0ad21ab40e585b098f308143044c6b8b1a2c021f7c06908120fba233c54108cd319e2c583b298c71c4c6264c5d8db213ea629c4e717c131362f382110c1131262f38604987b17941fc4c398d4e16b2619c54f037d30be2f883fa96d3148c2948b0d8216140a585c335049d2c0614581c0958b4e0c2314a57851609323ffcd4f0ffd1e4607584cc86eb1a84983423b8a8e151420d83b3002e0fe20f8c049076d078601a8196834f07c408882f680cb030c12d823f00ca065a0bfc01f0131002e6428c6b0016121466f80350ae207840bf81a7187230bc61e8d6304c202fc0cb87930f321e6c3d6917101ba04843c88c51047e12bc3218c48834f069c11d825b04c2319a11dccd9034e15c401a848518ba1e648b88c5f017e036a0d3c571006a318c681827118ba1e648b884850476048468c84af222e34420bfc571006a12141aa815702be0d5c1a981a716160dd4681817f18ba346c3cc917114ae34d458b8b19027a14841848b1e94af295c6818353158a0c1c5994ac58476318a52bc72706aa0d64580819b14ae05940ab85dd83b203ea1bac571006a0dd42428355158a31fc6a180bf18ba1e4c3cc879b22e2037459481191a6a0b5c2ee8cd0958b317c66c80bf0c7e15c401a8ac518b92c2e0d38571006a30e46178c3d1ac6314c05f81970c7e2b163c987990f2e1eb48b88815047e202c18a866a8477121406f41e1986a002c10a81a5097e08541aa83532709069e5858c6304ee34720d2c35506a64d02005c00b19bd068e00f809480cb1eb43c9400b80ca3214635800b185e31346358c39034630cc05f82610ae200d41ba872706aa0d5c1ac8b1d164e2c1c11d819b032a1e4c3cd81a6834702fc1308c4d0e4e0d541ab8359163a2c9c0d28b068017002c0f084a70345078600581e103c7128467941e198fa361463f849f18f1068e24c8c78834305c4956400b801632fc10793608017002c669417f98c6347413b8571006a1c9c0e481950f321f741c783cb1a29002e6628c5f1616002c6628cfe801702fc2b8803506ea1c9c0bf835506b218fc5b48827032a081456281a10346066c58681e103c6002a5b4c0bf220506960f281a49617098c1308c7e834b15c401a837502fe066c0d29398958b0d541ab835916d22c2c0ef8ac4998b0d541a98cc4987f030c61f4d8586aa0d4c09b8d338e220d0a61fc64308cd01960328cd8961f1c3408dc5790d0901966428c6b02ae057c08d8c3f187230bc09c80350ae2096c6b181970f261e6c032479185ae30cc05f837506ae0d641a98121062a0c1c628870d16ea2c3c11d81a78e4e05fc1aa8359034d019605f83751a6a36149b3806505ae1774619406586ea1c9c0bf835506b22c040d2875900ca34ca2eec72702fe0d541ac835304760c1c58181a7834e06943c887590bba0194101536793ee31362508c4c9b0b0d541a98ab115660c1c4ed4d63840a081c9ba8c3282373214635811b19bd332e2f2860898bb065c102820726c232fa08dc3550236332c631825b164e0b5c62e4ccb8ae200d41aa835304e22c9c5988305060e065c3cc917101bd046e08d8c630942345208dc11b18ba125425584a71995333e1848ab299974e746688ccb199e15e49b34c5da73a317208dc25b0ae200d410381970f3245c462f82d706aa0d5c58b8727050209f405f8cd7094212ac1aa8357162e1c9c1ac8b010336295c1a98b2105a203545b2811b0e8e1ac41b2883f8fa620fa6abc32115a1353e3bf80da9a93155c33e4d3586aa0d5c1a98b1716320c1c4f64cc58e1e08541a04c6b990a08d463585710ade355a635ccdf18d630d462f8cfb198a1a946a4937f04ee12ac01a872702fe34d41028d4f104d34d604b8cef023218f49b8910e998b4dfc662849509564e4c6c24cc5806a4e8c6628d3504ee06543cc91711ac6046406f5355802e02526b1c35506ae35bc1244d35998a00d46b1935506aa0d5c1358d34998b331439353a386ae0d4c0ec82d2a32f0e3c8cb84649ac702f46b14d35a6de34d29cfc01f049135261aa83571a91353e6a78cee9aff02f48d74d4f892e03048814cc5838e335a635cc5f18d600d439381c926fe353c408879922e21f7466284ab071e0f2c88b8d7e998b0d541ab8cc526de314a662c0350e4e0724408879922e2) (ReplayFast.packedGroup 6 0x3492411c44b104548463a49210a4030c4c900524182e64902964c5172591215699d885490a7099442951098b0e4422909c0c9242535ae2b88d6aa4a300c492853b3805e4eca515c5691455349e1328d268d970d543654c7f8b0631fa9b8c02f26e14d7e1a8935ea513028c94444ed820613b289fc351227d4fd62b893f483671d541b940f181e206ca601c48518054f1e28a93c69a0703a46814d158c2e3452995c69926554d2601d9348a6370c5498d482782fa209a0a6c2b10d1a053297bc21325ed272e22889caa08714cc82153f5806a0e329f9c189030e4f2e1a0834902120bfa5eec49717b94f2627783fa8c17157c2ae860b00520ea426852d78d424b5a9dbc5870b121cf29a5c57726954c5e0bb9316850b1a3414253ab80e201b48785351821613fa990c5530a9617421d8c05107614b160ad8153027545262f483fca21317842b98562a03b163c1d94443809a05b221dc43b135e110c5ef5017a02e271422389aea02f11342248bf2836706cc1505013a026399c12d8e34a02709c412e8eea90870d748a488429d6702fc8844e639cc6098413b90169cc73a841318e629d333acc13182611d313ace7308277202539a6759901d04ee39a2759c26304c23aca95dd19921c20702909c16102be4796941824ea33706141bf85970135362e181830713f5360e2f8807d0a3e0fea6bcce9f1e4a09dc8654d6d8c36158a27bc07b09ee0fea6b5c035275534f603882009a3b1d2c3604ccd8a664b12627c7531a39308607e815d2425300e24584a3094235648cd8d5097bb00c413b910e947709dc1328c8a94570efc8f841e782b2058429981e727722f7451d8c4f1b023184956813b1b16047c515915b1ad528ae2738409145528ee0f393b91476300c9568d82980728ec65881e7098615f495693ad26c235e251dccb117ba14d40ac81610a66141460184c3027628ec5f6850f184128ee29a8a3a980714145ee81e7277215f40ac81611896318409d811f275a35fc6b94bdd83ce4ee42be8cb10a6e166c9e190dd17ba33346018d69275a4edc6b94c038afa4ee486e8ccd278614d429984c3275a300c6b384e71841300e39b87250a6a14dc5f68c03087a18e46124ccda786360c6b684c3275a14d429b8d79082e300a5eec1e70afa32c486e8d8b277236049e18d6b09ce33342998537082e2f72697c213012933369d68d7483cf079c6304cb389864d6226ed2bb2641079e26e8cbb19c215a465893e503ce345c05f91af04c232920f3ccaf008e338465d8cb127ca15a4019838f0fb21d743eb87eb0a6614dc9cc864b1b023294060817d235e09ac1388d2f1a7a074c659828b16021a940dd824d0496153c8c28219003e0b8c1fe818b199a079c6b55153818202fc6894c31817e09848d744dd99c232ec65893e50ad200cc1c787db100a137461893df1962130c6784c3199c232ec65893e50ad200cc1c787df0efe32bc0b3853502b214cc07d935127960e0c8a993c9017a46bc06b91e51ade30c29e5ccbb19c200cc65893e50ad20e3c3ed880519e2130c26e53518232035c05e80c1017e4f249a88d12a79314d4299864909054d463258a56a67f192c33f5109806244240ca4ca7a2da0372618cc31023e329a928c26b032947961308cd4a1e743cc64582711a0943ce130825d1925119e99f8b1c87df139c23383ee97bb10045ee4d7f881e28b2693c0bf0c7e43cc6c94d0b82fa209c8af81e699671c940ac804703a60a2c58082d30aa2092c1b8828b0e7605ac6594cb785162c042a88cb699cb10f454e4cbb997232ec6728d590946354a672c4ab0942364265dccbb197212148cd8d510942360265dccb9092a122c6a94cb9890a4d92658ccb119c932de1258cb385c608ba658c5370a6a47246574c8384de342a3d7c0c10916036a2d0c4970cd1167e2bf93bb18c2160c2c0859f0afe32dc641826104d6168465c8cb28b4314d429b8cb08b3f16042c187af1975167629c853f0b3a47941c7859f24a1167629c853f0b3a16849a84cb983a630160238b008f5f160c2c087af1a4e30123d7d3f30b02160c29c85350a661ebc65c919b096219249e593c909060f2c6bf47afa7ea4fcc9f885810b0614fc2bf93b5196e4fbc0e98047160209ec6868c83018608f43d7917118c24fde01880daa7eb4f241e593f318c214e406091aea7e716042c193f527e630129fac4a318c14fce24285810b06466c65c848b18c14fc60b3815901f532c668691c9196132e629a8537197247246af4d278cb216042c187250e66166c9f84cb38a6a14dc69391c919654fc6360936319754fbe0e9919ca7db155c2a48608a74f00d49d34c838a6a14dc64153eb80e207fa9f4c5350a6e440a629c48d080a314a611c4c318454f9e2bd90fea7cb0f141df8d52a7c7093417f53e1a73233c29efc4af23354f761e5932125760e329edc41727794f6695d838ea78b4f143ec4bd189862f429ebc53708b14f562b58192a7a315a49e853d38bce08029e8c38d07960f246ba4c838b06160464191c919314af695e838ca77f0f6c9e752ad8a6612cc9df92aca79f14dc22a53cd8e221a129e5c5350a6e160c2c08c5b239231ba20cc7f508314f2629a85370b06160465a91c91a8d32f60e48c96997714d429b8cbb23923582602c5350a6e32f48e48d6497df308c60283e517dd4f1e299850b17e1)))) (q (q (ReplayFast.packedGroup 6 0x53262c881bca40b4814a6454c594ee2a3c1578a68a97b5314a644a6b953229e41578a6aa40b4814a5e54e7a98a483aa72ca7d14de0abc55453fd8d4e4ff2a71c1cd1dad531690294c4a73701ac9cd4f7995ae278c1838acc9e0337f478282091ef13bf677e84071e01474e8e98c3ca54b1ce439b80c723253cde2bd94549cf307842b88035254939ce2b68f369cdf39bc73c84931ce553860608495235d537e0f0924f27e953762c881bea9b7160c8aac1c924f5413e8aa856f0ae23f0a81ad035095612548275035a06a125c81754d99fe212ac72b54d79f863ef42518e4e82ff00440bf54d58c7a19aa2c3c58729a715cc2ea54d189ae2f3aa66cf711f66081c76d4bf9860e5332223c937088e258a551caa909b22a8a2d4c5ab0b522fe28b9c033095645caa56c6552959533ea6794d11f960ef47e054d1878a0f2c7db54cf9f8e3ef41df8feea983533ca608fc107763f2aa67cfbb1f8a0efc7f04dc383be370aa66c0ff0341532e063847ca90f004c010809881e71cc42c780f3290d3a9675284931d2153263a48364a84715c4a1154c79bba1aa46ef54c58e9218aaa61cfed1f7a3f4c6298fe4a9830f0c1e48fb6a97f3e747f786a91fe152f63a48628a8c746f4a319194a0ef41dc205840120b541de83b83ff20c552ee06684ba8f8f14343e352eba5d6149aa4ac10f2929362e6c594b6a8db11bc294511b8636446ca3654a38af24cfaa29d44528a50b7e0ad816300fe4392142c7390e6e17ac10194a300ea05b20a4c28502920b7aa5cc80909d91f1e3a1830909da1f1c377441988321f4288dc519223550de0c38216a66f01040d44a1d861a0c3c50e53058e7e48c2604c43f181120fe32e873f02e60ad499b883f2609431e82486a7209541168229437218d52de2f08600a96b51dc04954b38bfe158aa58c1db00aa070aa57c3a125ad52b60668480a957197432f89bea95300540118092a71b004c0108092a03f0c3c504501b801a4e32738d04b1ce209d480f4f338af21802757ceaf1e66098480d54a78e920d82a52c29f03a60a8aa51c0792925528611b8b7ca93f169471b549d8e8e0d82a4dca1917160c545db50759bfa41d42039060a933163c1db5495a92a140aa4bc64b0499525628084710a51524e2f58202a923007c12754878b1e0eba6c5c545290d2846181831906362842507cd8b173a283c1938b28a8f3192ca3c548fa91625a2a46c2b516f5522e4aa84d9125d522632d90a8a8af15cca2b54878a8e1892955c5190a222fc23c3c171063251b43c38124961305c418c92ab28d9279e4f38321161152162f483f8a8ef1ce439b925380de01b40b642258e721cdc112822724a5448639c873728ee50ec890548381920b941245481809a0ecaa05d3fb281551fe03c816ca8fb163c9fd547b896e12fc324867ea8f320a425d54778bd607f29a8c51d26a14b8e0c3818503124b8aa3ac1f107c151ce3878684a8e31c8c3988d88a8df161c2ea546d82e20c641b0546b8e1a1822a34c4750cad2af62a885570c492ae655c83e51579519e28d913a93bb27744ed83071561277618c830313b9519633f8252a8c704440ff54618a4211f2235c46b099d517e0a88370a8bb1784301545b830a062414e53eb8bd64faaa2cc5870ba5515e2c385d0a8ab17843024d6d8c3e35b29a8c46f26a1369e32f80d3010a369aa29d4530ac503ce26784cb01e60ecaa29c38306fe132a932c0f50546442c414c189070619542b142bf857e49940d68828918b230c4628562a8a31c8c39880eb0d821924267544f856a290aa26c2751e613bae1328eeaa8970894151544995fa136457b54478c921a0aa22c46b22f5510e3888680a8830b140e1543f85a23442a1ec0af02d950ee03a81fe97b72f6c5e6865f16812fee5fd865f16951fce27687f3251119863308b64a873197432d8b0685bb1b4416e46b19076205c32e86b0a86f1aa4862522186422792776c51f24413b9e04289de9cd3007c00c80ae9cc703d41514e379cd238dc7768f368e37398c7938e3104ca3b9a358c6eb0e361ac2776c26504ee3bb2a1ac4051c1150ce1c385151c1d50c67478e97077e3aaaa17c15b05453a6628084fb021e464a71bce691c6d38be74c8e2ea4a7494c0b6542d806a0e4288dd11b0f9550ae08a810d090150a607a82a0a84f00d40ca5423806a508aa08c0c9282150960b883211071202640487caa8474cbc9fa52dd82021e2496e4a49810a2922a10c277095635aaa0fd1c922a208aaa0ec3b3015208aaa0dc04f0381506607b816c9c5f3c7471782651dc9505e89582a2a82b045417f541380a606fa929c15d24a608aaa08c2e5049d503e11b82849d6f1c8c39886c8958f1cfc32e86b095872b0c56382a715b51f9e1328eb68f3f1e7c3f3839ea81b188c22b540b81ee134288fc06f223d50263db8286a4a70ba403c9252a80f0ba41004ac385560ad45615131883a43dc8985405826e025aa01c0c70905500639187310d814ffe1eb804918cd2b469ff831b06062b429ffcac9061e2b7256acaed15960c2456a51318c4a44c41fc53fd8c7e45ca696c2651a594fee02483b2847f1eb411f4cc5998a0e329fcc22503f9443e24b910ea7bb15a49ee40658c860192960d32d25814c0e39593028c171a64305484382e6210a2cec0350b3936560188d949947183c6514d258ad2) (ReplayFast.packedGroup 6 0x22aaeec5830b5d576e1089374a42703a41ab873d05460bcc909550daa1a365c0908dd090730f7c22a46b18e860ad441c87cd0d621f2aaecc57b26f5211608780ce82930aac11b86d10e7e19740a488450dd505263d987bf0291575e33c86710ac557561ac86210e79574e8db8638aba3162c1d755b7822656da039c03700e5573e19b927eab9b155c34255cb8216486a3c4c7890dd9572680b8bd2a93b496ca4e4d078a92341aae2c115248e11fcae255c7822a571637282faab870b3c1b655c18c92046aadfd34507c12f4e5dd89a908962f4a553c98508962a9aadec64922f5566e1c085792b351916ab486490c8a059426755bb8b9218e2adcc3a122c21cc421755b7821e00a2adad4450ac556ce2c59388ab6305742148502ab5f10d403b95ad8bca0feaad5c15d0a0556a62258936ab4f1b642815247822a491a370c449126d1b7636e86e10ac5569630b90ecab4701ec1fd4447888e24b2ad0c5890d32158aacfc0bd26b556762f185e509f5566e2f28562ab33200c41855978a9e1812aacc7512ab15656402881ca90310a4a4047ff80621ffa039c0730051564e038802890031fe4400559180da01cc876558f80720f74ac6c1d900c549460e69250ab171a548bd423d8c8608f2ac4c74f06d9561e2228b50ab0b2f0c5dd558386ae1a5c39e52458bea4912ac0c5e70c1130be03e8c2e95cb014c57252df8b8216dc2b141a38022068a870c0130042025272fd0e1038538b6716827704c6397a712ce0d1c260efc71249db93b62624044897293b7021404389da9dcf021c7734ae58b2e0eca571cae5156a19745714ee38d3a1342175c2eb25bd38b671682651dc555b630c90fb2ada08b2abfc54f0a8e175aabed283049555ee0e082910e792f6e5ed865b167619745e553538ade4d4aabcd57912a625bc32f88e8aaf3196c4a8865d11b9198605481c08cb7196c33055778ca2193439e55758d321cf432884d297d32fa45a1865d17cd55ce10a9404aae315ec1cb556f814a43c2ab6c0a5040155ae30c93ab254d55a632386450e79559e35e9442aacb05bc19480830251558e36d82feaac305cc182836284430bec06786e50dbe11ea051c0a30441557e2b985d0a64b1a4c34885628eeb11343a483ed0eea4c92a59c5f7296555763a891d50d2219bc361462b8c1a1114315520d82e648328cfc17301421d243068445233d505e3509416aab70b2486c55598d2a1b02aabc5c91a21483690680b8aaab0b440ed513f8b7a44faaa9c4390c71554633b8d1ca2830fc421b513f8b8a026a3d3c5a70e8a027c8a087a7227d553e1ea91d0aa9b19bc68e554b82765526040800aaa8f1a54268447988f2140a8ecc56d101618fc8ec55458cbe196c5a04a8995125316a6281cd03963ad291bc60d246d550e2c9873caa834edc2e85505970a5412a9fc2071f2154f69968029239a011c1184a638b4a298aa9dc185046554e6009801b00c554de0b994e6907f20fc5485535861e0c6c5c4553382e60d8aa82cba706062e4a0cac031032a441c06a4d498af2352430154d98c9211ea815d02b29b22aec1818acca9b30c5c1828b26a0572b5c8158b30a9af5414a6c94d6aa6354c455a8ad306362b92a98d531165a0c7c5a05531862e0c945d35223a44602eaa97c551290153bea778fbf1fea12ac72c552d8a8a153c301483f907e296aa95c0630086012421a4f5f888a4cca544cfa11ebe3b2241fca89151e25fc41f8a76999f0ed402690ec95632ac46678ac09fcf3efc7f384951cb154a62f683f4aa4f178c3015525867249aaa91c5b90b86026aa0bc0f525ae442ca099416aa431c7c39486c0aa3f1ca437b8d1c8feb03a415147ab843e4a1c3fa87aa83cf079c67e52378e9248dc1af551d8b96546e3a8863881bf15c424a80c126b5036601c80628007037c00180d8aa33162c1eb85d4aa2f15cc2a785e30d7e174aa8ac15521f5543608f81231c99482e9058ddca9370dfca864a0f941e526aa89c4ab1cf154466ee82091ee153467e08ddd080e3f5a824d02d079641225eec56f17b911ae34c846aa8af18bca2b53f98bd64fe29a8c6dd26a13bb636c8eeca88b1a64a2254298d4250a2a09c59728254cae077932aa5e70cd4979477d81821df25bfcfa11f260efc7ca4b6da9a22f52535ca6b16fe2db45d54b7f855a0ae45bf4b6d85622db2a62cf4d038e3b6a5bdd4c516f60ac415c8b6a95472a8c5454b7b96f60ab45d2550f884240722c3c62f0b0d3d7e0e48f3c9d773d7c0e681cb1d753d7e79781c71ebd54362c78562a17b429471184072179542e208840b1bd15426a5f86ab0d5a3fdaa83c40b08023ee2a68d4d1178d5416a6b849f09423972a81c5e907e9426e84d950188223872a7fce1d2166101c84d54fd9da639e47dd485190a2471425084871d4d53ee76b8fef03923d22a7cc5730c0953b676b8f6d1fe2395c6ec94ed1fa53e2e7f98ff51fda3e2c6938e58a0df0eec1e4906ea1af163c21393fa9eb7011ca6e4efd880a385a609c50f182532b62b880351959389e77e8daa9b7f42347ad81c91e1136ee6df8dbb0392389a7b0d0d71e6a07247b054f78ada00cc25591e30cd953d66ee81c91b7953cea748fb2a9e3103c2088fba99cb2a9c6728a94a9df53bc72e84a51c9d53be25484a71f8553b61048d0aa9d73b4c7f081c91e8953a676581c91e7d)) (q (ReplayFast.packedGroup 6 0x25a43a289649fd744340bb931525a63faa886d10d2d020d642ae801d004615642a995ed0c321d54ae7868704021b9cab690f103820a448f9530b8a96156430152d38aba152c1be838325a544367f5855d0a960df41c1910d25a719fc25e510d82ee4c2a1b7c17706760dba7f5c54b22ca4434b40855d0d0a3faa886d165189e55e27f5c37d07020e0ca778fd91fea3fac273894c9843249401180150126308270bc0230ab21cac36d820121e13086b4c968d06fa0e0449c8c2118ba443422c96911122021470b94351c3d44363a7801d0aa617f49698373065e517c1b6927f160254521b9c027003a008c2ac85532ada080408b81c123fa05540b5816306e60a4488652d38bfa008c2ac86db0dfa0804b4d927e98bb0e041c18c5c9843152c2ac86092bda499c30c92d30602308444852d38eaa186493383590aba00742ac855324fe0db40a8815502b24b4c87d86e72af530866108912ad2310fc4a24c21ad1a2514042816f070225b428c96910da2386c3c083e50f7e257461092d2ad335a6415f855d004e152c01185590c0a1824126945f040255b48fe815503a606cab4dc15523f95a66b4c969b249257b2b4dc5fd12c95a66b4b86272a4a57b2b4bc6270a965a562ac8604a8bf1d3c197945f23295a4e4488517129d5a460428128ad1f07ac10b46ef862a1bbab46c62306fe0e040568436ad170dfc1c08617086d5a261bf83830f215a1e1be838308c242841c38938ad0b0e0c26d84d512d2562c4aa50cf86fa0e0c86790a5092a3aa2b41c617085d5a0608592d292c3144c2838960a1df02b4877567f85924822a27ca7125a12936522944f14992f160ba8bc4acfb00dc8e8536d864227f2508c9fd14224db2b3dc1790eaa59e61608372acef145c516567595162aa426d8a9e9ddf412c7938267210539ae68c92d1220538e6ac5912b234538ae71582731cd538ae7778e3904be38aa777c25d04ea3bba83cc40720f159ce38386fb0e794bae9758528ace315e4b2e566faaee1202b36c33123cd59ae09c81091aa959a62c986a1271158a616091b494e729cc5fd8a90a59309c406f4a9b95262a6c52e92c913a5403e30b947c9c5b38b480751df86fe0e9c8ef9628aa0317842f1873ca137540484d840f1c1901be0378092a87b494ca1e4d238a8a348ab33c571256d59961d392658d424992b31c6192c6d598632486849ccf3ab471a82631ccd597e3908372acbb46042b185e721e1596e2f293730af2566c3398608acb31bd437d84beacaf1c0438384beacab1a5c98e56538e961b2279acf351c693b9e2198ee6ac974b44a42964a9913151c6445651aa4a0b4ab27ce632c9b0334885564ba1ee08b2b24cf111e52125471a564784d612849d356458c9212021f9c0a707e54cbe33786750ac5461e19b9186a56f00d4997838e85871d4c1614e8982aa03ea73dd2b72c8a39ec24f8e88ac8b1284251906689373a4c24d8e90ac87081404a5593881a00bc1c651e3830e01241bf80372b2519ae8f1866aac831d44ae9563f8ea251c431c5495a92a149a0fec5e703f958f610892f4975f10fc5d755eb8aae57aaadac37f074e56d254ec43f153903be1bf83a701de133c23b8562ac7700bc662c5690b063312b1bc74d0c7102669d580989c3b3874b1b550188165402b1cc6492b3538761ff84071c3958de859840d1c3158d639087310c711df6245877c83fb4f4c0fe807504610fce1f990eca74f15c49d356338e1a3ccab18c75523e958be7ee8fe10d4e3f8ab16d12f1f0d58ae30b9498ac531a542674d3d8bce084c69e562785622c62b12c0e9283547be8f780029cc71a84731562387b6018ab10cf8f04c23972807d00f1e2d587e37182feabd707bc5b95311861e08dc96c9311259d3b9eaf591c8931f3b9c4c74c3387f60fdc619561d8bda13d41fd561b8b824c921fbcc2f23f60fdab0cc5510a921742b0bc4f52a51206e0e0881b009643c2b0ac547275940262be86849cd739ac1308271201139ae744825b1cd5584e0d68230a0c7422c2559062aab71a5caad522382e60c740419222ac230b2c1b5560f864e1974379412981fe0c5409452dd8a224b72b06c7532b8557362a395ccac1712cca215609827a437409c4a1d823a27f64fe8a11143a281ab03c0331a9d58162a885490bad4a2e29a928aac070ce493f5601a5060942a73c44529cd57fe2bc8604ab9f05dcae75373897e4f2425d491f8c7a03049b948a7896615f48e74147a5e60bec36f86848177247c45382b9128d02d605a8147017557f624e849b1cb93cd679a84a9093a3cc279acf3509463cb2afdc743020214440d04f5f81423d7a1b6c75506d951fe19c9588a06b099476e4e6f8a8a15443424bfb861e05220fdc1fb00ea51fa5f4c72b0e6e1c8c9db914285870b0c34b86c8923740d4737465b97d2196c5fd491992362464014423d818608f22e3c7311eb60a821e1d06520ba0f0c82c45bf8b7e171c2b14b978ab6153430444d38e52134a576cb9715da0c245654b97863e0c145cb500f9c5a403c1308e929ce715a473955f9890e127c71055f78ae61804afac54f0a8e174aaf9c5530a96174aaf8c5550a9a174aaf7c55b0a9a1802af6c5590a961802a9dc1872a7557ae8858a70abd34b5ca099428abcf186439e55e58b961d4416386c8abc71a5c86c55e1a53604e2aefc02b023a) (q (ReplayFast.packedGroup 6 0x95c79882651c69095e47e837f1e320df478880df040a15742a585590e2238d433f86bd1e5e25bc2b4858114561f643ae93410b5908f647e83831e520e047908ca506fa3c4406f82050aba152c011855919e63cb44758405187e1ac43fd84b50fda4e1c8b7870f1d861ad435d86032c7a0bacaf340bb8176095c12a8e34817708f405d890f9dae071c7a440bb847a071411a801d0a96154c1bf83810382472cb46812706b63b5c7e98fc7039a3fbc05d84171fba0f7c87440bba34602ea2b0c571284d08f64a5837f07063b5c7f28fc70ae23494a138fef0f261eb411e827b04fa3d240eb85608b0b1a5c14e426782120bda0d4c37d06fe533a06fc023002a0e0c133890f129606a42c28c21038a25341df80df209a3bdc6f693a920424b2463140df838a008c1be801506fe0e0c0ec896f1c4a434475593a901be09c4843494d86fe0e0c8578f19129a41b49648e968b0b06a44a582670772152c1be855306fe0e041c185851e423bdc4b7840703b2175c35e9649235a24ca2c2c267129616141df81a90772007400a83811c1a42fcac690409c1b099c1dc801d002a44644a58571005e099c1dc855d003a152c00a87c50f321f749d9848500c638341688e138d061e02706c1a91f39318e73a81d91d5516164a581a904ce0ee42ae8027003a00541bf8383215e3c6481d8063038a0b140ec8e97049a42c424a8d95202106a6133837d06fe533c133894b0aba009c1bf8ed71f8e15c401a8c21038a075c0c98f490f2601042c2879d035209ec13e824d1f1130861dc8a11803a0054031496f9e320efc797494d804600541bf93a91c25243e487894b86fa3ef2487cfed0706243c24684a71d45243e00a82670772007403181c51fda0e041c1890f21723ca4202894a921f0e047e9890f1fd9252e2b89384921f139c358890187060df425b46b1929a3174b40969312a5099e0118ed71272243c358826711ca252c9538215120242124a5d68106fa0e0c4ae8507096e253a133c8e51dae15741be894b04e224547478571161e1c342428267256d252e358890f026e3b5c2ae80270a963a1413b826b04c2422481090050e1a242433f493f8aba152c24286850f011ac648789391dae1574013854b0ab20df41c088db129624fc38981350c1259b419b824f124a2394437896f0a9615641be838111b624fc389860118c610e41bf838302e628448fe8163099a25b4358895512d2244c99a91a311ed28461be838112da1d0c467809f1a6a09ac906494b9dae23941388e56921f0df41c1890f0976252a4b7c37d07023874a7f9097080638324a5c90f12723b5c01180150f02237448a809306fa0e0446d893f0e2614a248ac27304e23ab2487c9390aba0df41c0890f29522c3c46d490f9272008c1be8015070612dc48780930aba1c34973893f122a251eb068924922b0e041c1835b122a491c293493f86fa0e0483a4915a6da2842487c38306fa12dc2ae854b0e2219fc486c3810706243429348dba17a236c84b84091c1924369238c4f0685242e18c926b1249099e0e2827104ce00742a58553202646b473a933f16021af471f81c91d552426164824c920309c475448fd86fa0e0cb2448f1824e07fa475c38107063c842738f2891b710142088e1891a31a5caf24883880e376243dc2c504991f162b881928f17449c1c747898e521c7c36247858b0a4cda3c0c37d070647148538ead092a434a3a7c08701690dce1c083832b4d05de1bf83812d0505262ae8027049a4bca093c925024e05240bb889122ca57b215fc3df08b505de13d8177057e492443d42bf8a9615648b295cf0c1105de3aa801d0ab2154c0e281c1221a22420a4c127124a052415f837302ed1bbe14881c086e70b0447b417782ee152c2ac81b3230e180a15fc55d004e220c0bc82c103664c2c933824f0ddd05263a79165110605e4b3c4127924a308415f837324ce21bcb4681270142252c4848c4f0292236c5fd8946824f0dcc933886f0a0a049c0a4c16f0a0a15740138c4f049e052437788fd12022344475873f0cba1b4418a8789010a23c2377c179058203a4b2f829e8293009c1c0838301fa040407f890f11d6140c16080e92221049eb46814924ce00742a98381070609ec09380fd020203fc48785030e3e1cac91991db03820844116414986fe0e0c29785310f2224fa093d26702de1e14627812701c2038c3778e17189e0c544b4814911c91bbe1bf8383099a2432093c55d0a9619fc1a78763029e1e043dc87c50dde245446a8327024e46b448546ef8dde23a44b782ab281d1bbe427931b046e2d9439f86ee8f0b0d3c933816f0f16038407187851c2d237e398822c8f0b313c3c288df121a2fec4ab4e17ad1225623c2c37f070613321b9c3730aba152c2ac855311890dce08c8023002a02444378373115e4b0c0c588e486e7492498542bf924a30848f9886f02320afcb46874f23b61414180832f02de15742a585590aa623144a2891312ca020c050844501fe1e1215fc0230ab20afc0d9836d02aa0cbc10091fc857f1d3c2ae8027004615641b982bf049a517c10091fd0e264a7a1b9c74f004615641c083831c2e0dc419786ff04020dccad591fc9c2f18641ac815502b2385c87d873d052215828f9d52512494436ae786872ad93086610886e9fd70184af94c21924a30848b28fea8e8b) (ReplayFast.packedGroup 6 0x7a41bf892f2d0a253c4728c4f124a200409b86430a4214748d688f712da251c4ae86590dda23f44a583bd04c23bfa1b9c1e906e65a244aa89650d6225a426b894f004600543d280928ee30df41bf88ea8d63008c00a8061115e21bc04988d511d214bc1c08383026e04b4321960d11ee2494347874902e60ab41b287cd0f921edc40992cf0d9a08d458682fb12ba1b4c4894373927207a4011837d002a0dfc0498373026e04cc93f8521124a0184428877102ee0f842e486b12d2221ba3b8c02303d2005404983730a4204dc099927f124a214403080810872114435886a510de25144a380a1247d1ac60f4808110de05cc05a87710f9e0d9445782b912d10dce4a781e9004600540498137026649fc492812d2d1225541be837f09ae21bc4b485c900c2190c1f088af11ee10e422882ad128a1ac4050895d241a0dcc428c74312d91ac61c0838308c20f9448486b0900352a40f447a58aba152c290896e8c8704ccb3f425f82ea04e412bc15b01f5030e8bf84c30186190c400846483d307a44ac89390f4a253c26b896911e21c34389894d10a2095c4ab825f11c923c611a91a311ee0e041c18523248e244c11b88e48f4b0df41c184bb0f4a07a411a870d2bda25b42ae837d06fe239497385c923460f8447b843908a201844a2886f189e22bc050892505521d0c90647a592b213040f482350a9615641c08383291e468c47b87a50c12239411b8913248e149c0ba966c8f4b24bcb42894f12b21304a4789390e261c1c29082572b8622443d2892491d30d2c1a88127119d2376923891291ab183430787fb928a5a3446746b186fa0dfc1c08383127d14b6203907a83d35a244aa893903d20e041c182570d6214b424284d70a4625a44b692472c1a23c4489452d8d6207a412b890b0a5a254c46e89508a5b1ac42ae854b12de1ac40f4852d04ae22443fd88e902ea583409c892502120c2446a47fb8aba009c3fd824d02ea59fa4a3c96912da239418d8946921715742a586a512de253a478c30912491ac629688910a421ac426b894e8d630e040f4852d11223bb4290894f2d0a24bc4b4895d08c2583449288f112ca242c437844b02e60e04776895d07ca2514b4688cf013e183c3a4855d004e463c65194bd080e066415286b12bc60932485c37d07020e0c84a890989423a6a478c37d06fe0e041c185c907c211444a283e51fa12376b06892506362372475cfeb07c114b6475895909b2135c08c81e9129e242427289390a4e095c296890b11e114b6042886e84af095c296840711f925be33f91ac92b35a244aa495786fa0e041c190bb080e428a4a6c37d06fe121c24484c3212121461be83832bf2382c2448e108ff71fec13888508ddb0a9c376494b86fe0e0c73e84c31d0523c6011855906fa0e0c47884c31b6a382c73c8205063a081c09381ff1b8d23c6011855906fa0dfc7028daf1cf2081c102831d11e2371249fd0950986423a486c20d1cf123f61be837f070623f2484c37d06fe0e041c1895d248e146c489893912da0c5412b852d080e23f682f84c320b123aeb4481e912d22554b0689250f4a14b43dac86f010a24e23d2c31911c914b61bf83831bee130c6fd425786fe0e041c19069098641ca0f4d68904ae253c2ae854b03d21a948d687110cfd07a60f4855d0a9646b4388867f0a5a0b3c3d2895c8a5b07a48d686590e2215742a5867f0a5a468c1528301059e249447b86ed12b21ed496746ed8a0a1bb442587b7259e25523dac5050f6a205c4b686ed8d9e1d0c37647a587020e0c923851d068514b68d6855d0a961c4433f8027121107a647282570aba009c1c0838311fa23ac126824f248e07a44ab96550a4d07a62ae8027049e0b8c16a837f121a1c440f4893f0a5a1e944a6894b1bca09ac6cf494d86fe0e0474a826b206d1e967ba826b1c8914b61be837f205209ac74541e98a9615641be83810706130c0f4894d1e1e38cc78f8db51d820ef4203852d0f4a1f5a4a6c37d07020e0c1358da31d1a3a6c4a58e46921b1574013824f05c60b541be8381070624344a684c3217638847958f7f1296428a4a6c37d06fe0e048568e1521223c747be894b80d2101c01685710412177c4a58390921b0df41bf8381121a24fc2b7826d206e37947ba902900d24ecc10485df129732a43eb493f86fe3b3a486c54b0ab20df41c08383098607a41368f0f1e3e36d4760856d27661f5c38987a58fd631e48ba41e986fa0e041c1903f1dea37ac7bb902f00d2101c10485df03d20ef43d293f491d7239447588fd12ae46b4388890c91fb23942ae854b026a14848d6867f11fa23ac4aa48fd8aba009cb3f824c91d70dfc1c187fb10a209ac7fd84c31ff921461bf83831dd2130c77247fb86fe0e0c73284c31cc11ac61be837f07064034261900a8343020c0d0425786fa0e0c42884850aba152c9e6418f831e3b5a11ec891244621ba0c7cf6d041237620c6c1610e7902ee05d818d031e0df41c184b711b9063e1be838304ae433c24884a7213d06360c68781017646b446e418d81be08142a5855928d502ee05d80df0aba152c1be837f047a063412d818b031e09841318e850d623ab43888e8f1cea3a5c49f867f0d7a3aac1df93d923091ac611e826104af0df41c083831d1e12dc74e8ea31d52139c24686b0847b08d411e90131e0908f605d8ef7047a))))) (q (q (q (ReplayFast.packedGroup 6 0xbe417b8729285d22be45c88c917f622f2400d611100122960c481852c5120064b588a511c606240c3830f064e2444400888e914b22b40c288a5118622bc4b188b32c1a259caf885a71eb122ce4568281031206140cd962911e922be3aa9317035122964528963040a0084009928101222242452c2050a9a156c9a0488d855a46d447a4885911a229445e832311092296185830d10f9223645c88d3062221fa434c723253d1c76075954685030a0446688a5115e11621a7cf8705ae3daa140c8cd114a250c44688ad115e258c3068531031206140c3932d045621b443487310e461cac04e815d25c60bfc47a8911050248cc4914281869e06240c281870e9205cc7c38f6b1e8a0b6413fc2db04fe0a0438e48af830a061c896488d919a06140c3912d111922a634482a2911b23340e288a5030a250c4b1886d10d23b4c7a294eb039257c4627919f12452226050920c90d321b446688a5088a250a42cc8d711ce0c24469464382e6190a20cc301111a0ccc42c8419010a05bc4448949128257ec48e485990d221dc435923510b12236446886910d6216443288630a1e07a4a5c920e911b1064042816f1112250448e89070a1e1d245fc48898c1a02847af80b712424a443b5441991122234443860d01420f940b98419241d229605686232a7522761ea84d0912f09840924891830e4bea445c187042e020496e48738da24982437c189030e0ccc8de485d8312061c198826690a34e3410b4833abe22a221bec11506f9203616786808e2f1d1c90646f38e860d7a378c6f30e2e1bc23f9c24105fd1eee2c681d723391ee631886372ad11ed68dd8a9e8f4b18642e3478f866a04f23b0ced709163b523a7c5830ad607242d847458ae215a476d454b8066152a376ce572bfa3962358c1c91b2915767ed8fe31caa20cc76945598d2616622a9c0330182152e3b0838e8a2f145ca838fd507fe3efa28bcfcf1fbe10147dd44fd9df63ed2276c0150dbe1b8c96f446184c64d4a1f5d50d238d0e0630b951a86ff37e483f811f1d010df60c481870dca0bfa0f4c17102de21920d4d38d286d052628184fd0db214a206fc16301f502ee05d831b063228e205dcb5b064227da013c5730c0100560f4801501bd008e2b6838e802b08142a580150c4e5a5200ec2cd0b96076a00ac0230aba009c12681490d4a07a405d801d002a0b447ff401d803a008c2a981c1035228444b281e902921724a7d41a99422008c459889d10ba00540a486a503d20df41bf96890b9222a406f80bb07c24b3c3dc88a50ee610e43a741278ea23622011c149059200540f48f9c802b07a41f58127002a5a5c43981490b9606a41c0401583d2008c00a80df012a24e40438dd88703049c030892e824f007400a8063024e05242e482a503d200742a580230ab20df42a980150702037caab86c7040a1a5c0e080951d762294a3588da824f22bc0f484612d1a049c437894512ca538c8cf446183d2472c48743838ea2172c361423d8f761e520bbc72b0e29052649c8149070613b40a4854b0aba08f4341817687070df41c08fb882ef0e041c18fd10702124c7ec414989da08f40a485050dda317428b414988c20e041c188dd12ba1d14358817708a25a342768461047a008c2ac8913125e0e1c3c781490a4a4a542fe81fe829305dc228892f06fe008c1be801507065a1c4aa83750292224404987b528651e3e2768969047a15742a5837d0cfa148ca44896c8d6325741f289448a2f145c28986b1112d1e067fc8dee8ee31ca438a46ed8a0e2572230c4ed0aba152c11e84610cfa07a43c046b18a0a5a044b045178a2e146428a89528a2f24f428b893288c311841c190430d6208f444581e90aba152c70946b1927213b40118461002a0e0c821809312d208f42ae854b0d0621bc6d388e489db08f44a7446192ba1d1411e86ed127213b421c89690e8e15742a585590aa621bc3588461252e2312276c9690e8e08f44a785070aba152c2ac855302ee2514276880d0fa617f4462956110dd1bb649c894f0a0e049c467877102ee25143f986ed10dd1dc609388cf00460b542ac8203124a24e4283855d0a960df42a9801508721fcc4a2968b08a221bc0aa892f2c060e1c4628095010e370a11ec23d12d11d160f4854b0ab2037c102860489d315a451585810f1d08f64ac87a510a207a41c0895d10de23dc274823d02ee24e44a283e5216508f63d284e910de23dc428895d0e8a07a400e837d002a0e0c06f8063249224943a388f104791d1643781e9004600541c0845101be251449c820507ca021c04a8e1889d307a44b284e90e8a24bc03083df262622ba3a2c4e90a5f0ee422e44e98f4a259446a874510de23dc474885112ba1a2c297838107061dc449793210b4a42dc86084e921d523de21c88f712ca11343b8892e91ef1bb449c48f18a4212da475c5210979214628d8c5c90030cb413347fb9eca3b241048dce8f4b152c2ae896e8ddb10e40bb96908d63028404f87fa88c307a41f5c20501bd0dce1f5875883d35a240f4837d070612dc1b9894f08c21ac44b6446183d2253c1b9889118ba257428584608d635a4c230c1e906fa0e0c230437386e62552230d0db1d22122c850437383d25a041be838306e6436c4ae84611d1a1274850437386e6253a321c60d29cd0dce48081e9ad120dcca45948f12aa) (ReplayFast.packedGroup 6 0x4e1a61fc0851bad225e6d488971b9930860c295552a71304e3a183edaa661f443b983ec97f348044884be982be055caa54b978af251ca5b9c5750d092c362b98602888701442214a118b8a16f42b1446f8ce611bc25a496f810648fa4b6c93f027517c603e85f103fd1e3e084878e8e3302840b9808724b20f9405b8719251e1daa4b4c199233216340f3488d815600a2404c51d111913aea15919487a304042758809284901c60388d2e876717942bd858b07a20e5c006800f07660ed41fd8427129a1b74889873d0ba21d2caec479f80760252000c001000e036a176c2ed06851e1639887230d8516d619e81408b671e7c3c245398b6a14e42d949658b1e550a00ac0152c81258600a965c92bb0054b384959802a4cba4abc01525a9255600a961a92a70054af545bf802a16fa4a8c0152bad01ce00a8072929f0054a5946dd802a1b724a6c0152b41252e00a95b6928f0054af04945802a574a4a0c0152a7924fe00a929a927b005489f4939802a557249ac015264924ce00a924a925f0054a914925802a491216fc01505bd244e00a929c921700546b64909802a4422483c015264d241600a92c0920300548c048fd802a4c0a47bc015259523ce00a91d491e300548db48e9802a2dca41ec0151079239e00a915891cb005487e4143802a050a04dc0150135238600a90e691bb00548724029802a00a22b1c0150ac52366190942524b61bc21fbd0f707ee540cab748d58ca213c424148d3802a44042f795d6919f08fc46381851dba53ec2518e28847f08fc462c8c5030a38ea11fc18529f61f9c4638281031208fc0cd88cf03123b6c7638d271db9233e01881c91f1a214c7fb423f850206240c281871d6a3d3479d8f391e9e00c431f80bf1b261a9c230882f03be08fa3f3c8c703121f9c71b81c9119b40d476348c7830a2a24058870f0c81231671481c91cb519062a6855f0cfe1a1424282a50cb20a041648c4f0c821eb60cd88f48c8302c41808189030a3cec75a8e3b017e00c413080db11ae239c3bb87430f5a0d7c320939d0f9522f601884618c7e11823f3c189030a1f9c75e82611ea51f9e0c4818504ee1f9a421c611108522e61e49592916743e41a148ab8d2a3442448c72b0c7106360af818c84ff06240c282d304fe2242454cbdb1db921762a4885c8de70c7c3794895860238aa449c0392c451d8e39c8be88c8b14d4322443b88765612112c2250ec522469f980b08fe704343f947c5806a1f12445c6192c2522162b88e7288f315ac928410f821e11e2440c6912a990fce30d83f290c7005410c82812399217e3a1911a90bb1544a3c4859854a54223b1c5eb22410b6e28a8c1285b347eca0f427f8e520a8a10dc6bd0cfd06a60d480b1067a230a0d4c0b1067a0a040c492f30352086c0ef818b10c643846d480871209086e14088d303be22e20d4c119038a062400d8185030e004c7b18ebf1e7207247b8806307ba0ee47b68f691c82390c2b88261094247ba058c281030e216442e928d118602c42fe81a90162459410d421d820649c210dc18704fe085c436821b02e6248a10dc18510b23cfc0c38f670102086c4b187491245086e140821b043a258cad4918e84ff2164459888110ba0a041a88189030a061c42f88c7117e027c30781730e92483c7b38f3f19b61f2416c82db0ec609fc40980e1115222ea440c85d10b20a040c3928c90ff37041038da890b306a4058916510b121760c48187016246f448848598312061c05891bd1222248c18188e2835306a44618189030e02c48de8885290e22421b2c7cf06c9213e24f9352816302c41028b96900322f444740b191862204058854d0ab6213c68d887f112a50dc400888b271a217442c488b8abe06242a6946490ff02c4440884f1a3650dc0c29349010207141408189003615544598f911d96095479f8fa504fa07843c9879d0f0a3e9c1eb83b51f5e398c47f88ef0e860f1c9208860909f25ac400887f10ba213c18d8858909f21fc3a182a511c6222c44986d10dd6213c3e9835e91272174488488b83123bea43fc743054a50dc04088cd10fe05c4445889311c20df4469930f11b1224e0c48efb284a1f2c40b8743223622ac375487f919a0b4443f855f0a9a19fc4628892919b0c6c190887e915706240c386cd0da20be448248818162220445582d1119922ae45588cd9002235c495855f0a9a24a433f88c58cba3ed2459c1891f0522ae2a6855b1a3622562e586009103200445f8801125622544408902912b50dc42e938c91030c3c46b48518216147490d40b191862144058888112d60c2448848819002248a058c801124625ac140874311021f443b99437010221b404f817301612236085927c910306240c2835f054a2234456485190a222dc45988ff0312061c17b8109112a0a040cd88011256061479f831911cd21460c4818705ee0424400888110a2221c18d887e913300bc9b54851900206240c382f7021222041908851117d22064008281110223140cd88ab113122060c4818705ee042417c86cd11660df447688f3110205c42889260918b061475c81891ea223141308e3c915706240c382f702120df444f88ab10f21d0c0b8888a918b06240c382f7021221fc0c2818703120bdc084837d118a149c7ab48c9a2ea457c0f048c586fa22f628c8511126922ce0c48185030e)) (q (ReplayFast.packedGroup 6 0xdf62f2827f1ace103c621840b1a964f9c39b872506a30f7431c427f8bca09fc67442dd801a4d5213fd61504fd0a7631e863f1aa24e64684427f880a338213cc53304f228cc5168507147909e629993c705b62f8a12bc2c90d2e556c364858d245508fe24086490daa1c5211cc5fb128a16ec492421f8e4e35040e48c90835324044ab419f887a48da01fc7430de6062c3e687cb0f62205c13c86eb046a00fa0cec07901f250620bdc445182904a61a987552aed0386a0992d681a3030424a8464814715c401a84930cd5027e2ba86bd267d02468979246807f1b3417f401391c6027ca9c809f01c20a0406880130539006e0c58edc8027027c45680e9114a06140c491b501c200fc051845107a203440bd83b9082a0a0400d819f033a004c1a8958f07ae413c7168e2f2452564a009c129013e02c40108013042a02440d4827e82f704a404f803f0146185c0708189030a18e492f87210fea095a094c03f0146185c3a8812908a256ea094d539013f028c01f817b00c2259c43680a3249204a4140809f125a248c37087168253028c0c48185054a346c2e59249236a087c09482b511d9087e13d82ab025323ec153892881731a5436240a381c2028c43880b910ea087c42d95f10251087e0518871017221d40708189043e0184a4f8866843f076405180b90a9a155410f8d1b00c2174210fc1851066216a05cc0a301c20a040c491a310c203441be819b04720b4442d40a38312061416e80a3017223ec8da82c5116a57c43f388c481730b740708189030a02e48da82c52be222b40c4823f119e197cb1041298312169c71b40b98252038416e825700c202e2094c1290147087c070828101a2066c051837d04720b2c451437d81a206241be40a3843e09ec16e80e101620f8c1a88087010a028c43e83392bdd028e058833b066e0cb405143e38162008400990e1066e024a1e8c1890e35087e07082dd04f6095c14080d10336018410f4351831236a46e682631bbd095e1698a670471087e07080d10172228412b844d116102e616e85550a9a1744140809f01c202c41808219031252c41528e37043e05cc1ae87d10ee6111c05c42dd81c206240c28c4f2346034416e806105a2555411c859b06a20df613e8f8f04da3b1a1a8c28111da23e43ba88ee85bb0384068818923460a0414ec7ad1159095e140829d033623b412b88f8853b0a0444f88b104af05cc12b82838c1e52f2068c189030a034212bc2b3054e226a11cc189024b3e8c76482631f010386058855f024a03848b7803f02f7185c2e5951d08a23082070c1250036004c45688c700c61724070412581621c3c11c812501620c04140855f031215340c2867f04ae231c320859b0b0a05ec47c886111fe183c3a0862d105a1f4ca998c4f11d9095e2a6855b0c06216c14088b10c1e22dc05883011146208ca9b8879066e227a11cc1250312018422e8f871da6098472a421f9252245c2d2892683d305d412b921a83cb14441e84125887200fc09281e50c2e547407041e592c656a443641258312061409288ad118e57c435e86b3053a23d40bdc281030a4afa092c439007e004c30b80e10ea218e42e4952a81c302c42af916e81a33cec75a82631e9d00fe436803f126e10fc4a140b788d2133201fc281007e183c058830110da02dca9b8922816f034405b803f01620a044b5888f066e0cb45fc88c281a302dc05880d10676223a068c28110da00fc05b860f01620c040689537110d03463748281007e183c05883012a6e034205bc86d007e02dc313854d0ab6181205bc0b1016e0ce401f89230502183c05883012a6d02de140803f016e03844a48823126103864b5853102de0a043078351031206143a0891101fe1b44651862b0bb620ac344935f01c20a0c15188f481fb397472482631c5102de08c803f01620df405b80fd065621bc20c893a81fb0a0401f80b7024a183c058830101fa232c1979537117d03f601f80b7024a05bc140809f06fa02c4180808324da4ccc3b5876d0fe21e0c07e894912be4a2449d40fd80420464009809101620c040c48187065e558c07e889711ad04960588301050221dc197921110c902de01f837d0502183c05b8125013e208c96388c0824b1d040588301050221ac3678511104a212205bc03f06fa04640588301065607a420c80b710d621942888d62816f009400d802100262464140874101620c041f6403f816200fc436812512220cac43780b712d50496436803f024a02c4180894311862444491837d12b61c6449b412590da00fc09280b10502230c488888f01060df4197816f24da256c4b5876d020220043c19564807f21b44b1817b1286049444788570bfa25ac471803f010a24da0bdc86d024a0a044a188c3111e077c0b78083043e493493641258162049419d896b01620494196833705020c044a188c31222238c0ef821f0f521f0416e82370253229447a412590da02c414080b701a225ac4a18335067a244446181df0f56087c1f187a91dda1f0497c895a81a302c41808281123a24ac19a833d120622fc0ef87ab043e0f8c3d48eed0f8248b449040b781620c041408c131245028e46588af117500fe07f816f0a620a0404f80b106020d440bd80b70f1a1dac3b691470f7e1fc43c1821f01464c6c9438129024a079401f82390a221464068875f0fda) (q (ReplayFast.packedGroup 6 0x1c3413cd33f0d4a09e2298c50908a6322c325801d161e33e20eac509003a33e49f881d521e61c3404f452b80661e2a0eac509003a33e429584b3090a14dc9ff93f1046e114c62c8c7b18de31dc6328c6d077a00d42b8838f0fae1d6c13181d518b514ae284857527e21af422992ef21e63192288c01d19f212cc6a945098a1232ac6a28271190114262848c9304ee31a2284c27304ea31620eac1d50b1a3012266c02f071d11a60ea8c6a846f007467c845f27be08da229cc6104c2321a1bcc3c506f1111e00e92ad19f104de00e8cf90e2214cc09b8526883314d41f7c7b515510fb600681be87d31f843fc83ee86fb14d429b858b076d0de6261826327064d621b0cd0904c231b21a5c58d0ba90b862cf8c38857f31bc1308d0c85134f9429a85372206351a13cc1030b61099601991ee84c7130c1cf42598bce1c3c1088602846f14cc29a826324ba0f4463b42339a964e8c663421b8c7a18fc65093991915060e13291d882ff007c241417b9a8a4d0c6824161ac0e44520a7d3e91ac1051667e81038392321a080c5610ae2493ca1640f182f62ff2071c03122a9028626c8c10807f344c2618d0c803b060c00e853317e214dc88b803f19e100760c180a117520074392815906e24c5c19c82328143060c9cc80e3172a2d2429a8bed0696028418180f117ea1a2c3a381010f92053c1b041018a662fc408186d30a6e2f7c0b5852b0f7e204c170860d0c2207745f991fd162503c69cc80a10306038c5ca8b490a0a1cb439285350a6603c45fb81010e2a1f54a6c4101830600745a4939901c62e5405080f117ee0c0c29b8bdf0e660cf413c8a2d02e217f45f9860d0e92529c3e795511042166c31440f18a662fc429a8bed2622468c5be40e3803a1cb40b082fb06660cc411940a18306059c39982a5053e2df41538b48803b060c00e8b48807f139c674401d830605fc282815902c202842bc803f01e2040400e85570c121c3c09e401d926e038c00e8b7c82031cb40b092f305f6313417f40e38af21cec39681670e4a1ccc14f82a3033225a40f388f3043500765748b95061614cc5f8853517da1a3c07192d9046e1f0c6458d050f6e062c387916f05122a541a08199003903c601f80a1030624dc574817f0e761cb40b3872502c21ccc13c8233145a19cc38788f30646341417d8969172a0a8ca50403f8a6614d492e803f014214cc29b911703062ba41198a2d0e1e0c8c63483791a7100fe050864b0af2060c574850502b2058409e83010e1e45bc5fb8c4d0c961964392815902c21ccc1f686c92cfe0a9416782d104962ea401f8a94814314cc282853501420afc131925d097102860c1817f02b2028415280f103662ea2078c2a50e660acc15a8a9507062fd2050c1830a662fc439687250a0a1c54080830115d205fc0b580a1028a03c419d833517522e541ae86d30f921efc97c82e1162607748fe40f1830614d45f680a101c62df42998bf10e5a1c942828715020205fc2fc85f30a6e445c49b8ae9145a03c454a818b1936323c27382c1059232845d48bf527321d1c13f837d0f0d03c60b581670e66492444582c51a0603c40da833f053e09642b140a1830614cc5f8872d0e4a141438a8101014205fc57483e9152a062c62c41018202040c5168335172902860c1817f0a6614dc88b8bf115d214d40508ba924922a540c5827f1936497427383d08143060c39687250a0a1c5418080a1029f05cc4d740a1869614dc5ef852b06ba1f440a780a1135d0fb60b381590d7a03ea1f4c0610e6e1c9429b843b08aa48bc69543e7806e4d5403143e3802e018a1bec083135d0afe0c1853317e22fdc2848be282ff3184282816102b205fc09d8183145a047c61b4233830614cc5fb8bf10a2228b20bfc5330a6e45340c1853502fe2d24131925d04664ae415f83d106fa35c413b8c9a87a3361c13b8ca086fb139c2488be0857f14cc6388c7718a631b2131c27f190231641318c6484ff28ec68f8261195508ce282817f0971077e2ab85490c0905fe30385330a6e45340c185050e6e1cb40b5853502b205842bc870f0c0a04f42a785570bce05fc60782fd0906455c13f8c6103ce066411983791a7233240908a0b13c2077c4f4427f8a0a05640b0813d0a6614dc8a6818304fe0afc6378d371abe04849ca42bf86fa105c15f437d830614dc5ef42bf8a6e0df415f8c7286fb14140ac8161027a0de60c1853317e228b427381211a7509fe0b0850502b204f40c18c711a72048451641838a6e09fc8ad818306f20df46a5840b057e359a1bed34b03050de613f853708021024202837908a60df21bcc4050802060c9a583df1a99060e8ad827f19d21004202818327ae35320c1d15b19d2100413f818306f24ed46ae43798a6e0de20c1d15b19d209fc29b818306f30f6c2294183881210041bc8cfd0b3e1c9439985330a6e311c9f392b9077212146ba83e31afa1b042b386a707a235cc9cc8c611a1e060c31f8d93105e150c1f383e9180d0f4629a853307a10f8e0f38c61277235cc27380c109862b141cf43d189ce308a1a8c57b0c0909fe1a8827f0a6e14cc1fa8ce886fb0df46a6435186a2101420484010a6e0df422a8d4c86fb14dc9f38455188d0d461a8840507b633821a8c40508021cdc39283511a9909fe39b872504fe0df42008409080a3534623835127cd) (ReplayFast.packedGroup 6 0x10421c803d006633f40be93d10fbe1dfc3eb875b0b3e04dc0a7803f039232c465d841700020e720bec03d00820ffc8ad8ce882f7010401e83ff0a6614dc88b8c9a82b32a744c24137826e321a0a7c03d008214d429b814e826f010401e85350a6e04dc0a7c3b907760f1c8818d60826f14dc299801d19f2445c01f803d00824e9c656848509560ffc9838d70808301040a783b9026d053e020803d007e053c6ba83df19fa15a40ac8d8129c231ea0acc04118f600f400e8cf927be4e646c882371a2d053e0208137a79e35d2020c14f02fa04dc02084c31ae604dc01e83bd003a33e49ef93991afa343c11b8c72829f04dc01e83bd19fa053c0bd8c6104f2056411985fd27ad09e6630803d19fa15a409b83bd06c108ce00e8cf90a6a14cc0ac8097034651820bdc14f007a33f42b481370082130c1de8385007e328401a817b0232318460191ee82f700f401f801d19f214cc2928097090a081473c414f98c200f409b83bd0082130c0a7827919fa00fc51587db102a08cc14e939902f632ac35383d082f700f409b83bd007e39e448682091a0200f409b8a2b0fb21d743ed88150ad20ef401f86a729ee364c170817b0dd2330c31392e4853b00f467e813714561f6c40283bd0082130c13c8d870d4e138a13cccfd003a33e49ef81e704f23282119c01d19f2312c9ef939918aa364c61d4159807a0e1460180330ad200fc00e8cf90a66149c08c91ee826f00f41198cfd079632c409b815904f2326209bc23319fa32c401e83cb27d20f5409b8c9f04f300f401f81c9274d08ce29b93ff1aba05f629b883882b300f41c2801d19f209e4243839a808300f429a83bd02b201045e7823307be05f2119c03d077a14d41c28233029e4e9460884bb19fa00f40f3839f18c21d6c3eb8a2a846733f401e83bd003a33e411993df03ce35a41cf875b0fae121c5158c60846733f439285350e661b046b886a7184d05f60ac804122b6359a0b3c04703ae489a0acc03f0a6a14dc5a7414f807a0e146018c60826f00f41c2801d19f209e424393df1ae50106020803f0a6a2d12020c03f0a6a14cc1f28b5c807b007467c87250a6a1ccc2998537007a01049da8039277e445c8eb934b095a33f436081371afa35746b38d751ae61a9c2618bee826f33d4392803d0e6601049a586c119fa14dc9b081370d4e05166058bf4826f007467c80410072475c25693b5007a35942618d868083354c29a853700820ee488181451a8d01a62a885490ba9019e5bc819b16210106020803f1679010601e82791ab20a7401f80570082351c1be8cfd0ace1a9c334959909c50106033803d04f2356414e803f0082138c40188310cd215bc64b4041807a35643538cfd07be01046a64067807e14dc5a84041882e456c6a5403d82ce056407d801d19f24f7c2238d51007e325c6a98c6d0182300c01893f7220a1e5c02084471aa631b46018c97007e007467c93df1aa203049fb87770ff200c40be806718824f0c6a5837b0a6a14dc9ff85750d7a351c2618cb308c634249778b4f007a0dca033c01d19f24f7c2238d5100d231b4060802b090a019c1bd803f02ce056407d80db0eee441464b87f90f2e05f43ac803d008333f40f381c9102100f601e8511090a007467c93df088e354429b93ff1a8e32cc020813680d3318401f84471aa6300c29a801d19f24f7c6a8853700d24ffc6a384c316a501a62238d530a6a33f40f3814f00d22db40308cbd083101a62238d5319fa053c2cf81e7007e1a940718c9680cf01a40338232814718f405143d1843645ca1cdd3df1abd0d8601f801d19f253846b993df273235f411b8d0e857f00fca70428989ae2d7a13fc5490ba509e66018c811806127c63642378ada34b20eac5510d05051601f85350a6e2d441cd8b5e826f34242348cb4807f318411b803f0a6e0f440a2813727fe4d2c25d81d50986359413b8c9883ab00fc11b83d1091614d46084137807e051411b813702d61c9439986c119fa14d425d814f00c22db20b5c03900c255c209bc03f0e4a1ccc3608737026e051411b85350a6e106455184bb07b618e46728cec828b00fc6c88277194904de01f827f03aa4fc439d816b038a05146578047196d00fe0ea93f1003a33e49ef871118c200fc09b84470512027c67e81e70b3e32846528c97092a00cc2b4838f0fae1f643ad875d04c632649dd854504f10a26229803f191504de01f81d5003a33e43888453026e12cc2be86850c96322a09bc03f03aa007467c871127e2114c09b814f19fa027c645414f87720f2c1444137994a00fe09b8ce103aa007467c803f19fa04dc0a781e7039215ac2cf871127be114cb0584b30afa4ed435286850b62192c40c8d131a2e0afc3ad8262829f007467c83b9051212cc9ae4137807e33f41c2813707724f941e5814e826f33d41c2803f03ce33f40e4856b0b3e318401881d5003a33e43888c03071e599c3ec875d0e9e16bc3528627294604dc0ea84531876082466182598af2096201fcc610062075400e8cf90e224fc49ef84530a6e1af42ba9567013e582c33f84851a26345c1b091530c7615c40ec93ff2c0a00fc1dc9196826f04dc0eac1d519ba09c463041d58a12075467e859f03ce08dc229801d19f2322c6508c61194a122c29884b3192e00cc1e58569071e1f5c3ec875b0eba098c64c93bb0a8a)))) (q (q (ReplayFast.packedGroup 6 0x1b4c1368ea0926f16ec2e6862f0c6a15cc009856308761794876493185d20a7a0d9c179036524b61749242925715cc30440df82aa037a494c03700c5249e03c940692474b8487d416189560582490c60b01de4caa48ed46d0a4d246614e9142922f222c476828f05fd244644582fe921b15d41bd867e92071a7c75848ff86f60df425d48fb8a22181247cc7310e461b1247ad64d223923be2c58ee291db0d5406888878206221a473c73502ca134236fc6df05fd212642481fa91c724d436048bf8e9a22fc068477783b6011c0ed8d110e6a1dda46bc3ff1c35234e0638482919f146c87c48cd8dca5052465c5110dcd049e49a8126918f15e429a8684918b15e4644860291870dec97348c18c262544a3848bf8a6e0ed434c88f291770df48c9487197222de44388b3c91231c7c44848b788860ed245ac04f03751c2e14780d086e7079c1b946ff8dfe1c2a458c5f30e9a17e437e88af85d20342456c72905ce0a7a452c359045a43c4025889e9147012c0e04801802e2002450d2d108b1227e0f381c09137129c2464897891a12ac86a488f8ef60d22445c5e3110f1b7c2b14801801a200243ed28b0d3a158a43cce371c5a0f2c314ce670c523bac79848778aae080243ac8751e160f1478a487587960ef478d487197f62f52371d23d05fe1b8c2b1486f8dba51a2385c70b01a1202e6f686a71be11a7e25084a3093a42a2174c69f0d36158a140c21905020d640fa82e910151be637c80d090db1b74280c94b0a0121ae3a5821905021ad422389588bdb17b406848678d6a1aec0684791a25e1e42432cf2f1e220efc78c4071806e01c2430c1fd0459216e2f3856290af034417f82330d452156174807927a52126174804090731bf438480d085572dac1558ba489930144264483380ea02ba415c82b10664234355908690671aa4356908887870f0c8379081077e41aa418c6090daa158a417c9350d8520b6044808712e920ae81390250d4e4082412c51108a61822411c07b187920860ba89468ddf1654377481783321c9c1198295102714442b14149829214923e5d0770f964172405c8dd0081200600c89408ff305743fbc15502791fc6099812d00811fb613c91330a451f9e3698e308fc312842a547d584d64d6a3e9c57928d51f460ba87bc8f9741dc3e547738bf21d3429a86f50ee51f3e2bd86088f9b091c2b1468b8d16420a3e5d07f080a41c23e1c93502d91f06380837a8f7310dc22c47b58f3e51549d5478781621e1a3d8c1d324551eb607c80f707151eae07c80f700811ea613b8e028f1b4bd40cec07503391e2e1458d8c8eb318bc3ac478791fa0bf23c1c7511d6e18e23bbc5cb0ea245f446881e703851dd61c580948ee7079c2b1476d9a221b1c2bc89348ebf15e43044759816216ec2b986330436158a3a9c93f00811b4636888cc8e8315f425896608e7b05740b180ce8e7709ac1378edc803b00744a8473784d63b4a399c8dd0ef51cb612081f900511c965618aaf15660abc5b24719929613fa379d2990c391bae7698dd7041a3eaa370c6dd09f51b4e135826f1e4d1b4613b96208d9f15bc018921e8d9b0bf412546cb89b22d9235fc95100791a3e6eb8ed304123daa345c2771d011a2613b90888cd708cc126464185ea080a08bc6d9022d13b61aa84ed01a10fa6060811f00560fa43bb80dc8c7f44ac90c925c89b32cf426c8b5e8c5b0b3c3a986c48c570444014427384e209cc72e46299cce09dc13090188c3b5124570461b8222184608680288993132495a460d8ae64dea2edcdd31f76100c7dc45afa8fa5302076c0ed019d167e1ab80e90081095e16486970e96594c36285bd0b8a173c4ac816d0c3a095a2c2c2e32255013e027804b008115c60ae914b1de2186c21a455b819a195452b45438ae230c2252c56d23e1123e255880b22da008a033c35906ae019c393448d8a86123475384a51d191236246848f1d25150e7528eb08a8301e4020453f84ee544a094c111008100060008128888700042214537800225920cec00103390ece00083b28a6b00043dc4533800255f2298c0012879144600095008a130004b37446980022f12229c0012ce507ee00081fa889f0004b0044478002575220cc00124250f9600094ca87a30004aba439d800247921cdc0012a810e2e000925286fb0004abb437b800255a21b9c0011cbd0d8600091fe869b0004a8b42e18002560a15fc00125750a7600093b684f30004365423380024a0a063c001018d086e0009284808b000402241e7800246620bec00110a905ee00086be82db0004473414f8002440209bc0012225040e000913481a3000439e4041800205b201fc0012aee500a01ec9350d89007600085eb11a500162a8864d05465294915400198c2456c01e81030a6e00049ff8041003a35c46b283ff000a364200ec137018200f424a814f006600fc00e8cf901a24f040bd8119194e4c32068c03f007a00cc09b80c1092a053c6a7838a800b00f409b84950066053c1c587d70ff21f843ad80410986105c00280d0826f040c680801d19f24f7c67840058a8214fc002410382064f8409b8cd4800b0d34002839c826f00f40a78236820700f42b6814f057d00068ad8ce9000233f409b8103008210e401e803319fa05f49e887d90fee04dc0a7803f1962079c20b8cab043645cc2d3844e8003) (ReplayFast.packedGroup 6 0x2f924f0c3eb10fe278267ec5452b2d0eee7cc8f931e7a3e547b283bb1f2d33e60dc856299eb3ccc678c5e7042d33b679a94df093533a6a09859705b13386624887e982712146094c9b9992326a66ece5b1db609847c64cdb851608cc6554cd59f863f642038dde999315a49e2838e98db31b46648f13081236b2664c405080e36e2636cdb11e1a104479149ef91960bb24eec6b50a222542441cfd311063ef24b7c153027113b63a884ec8e5b061c396425786ae095a2a9c31d12dd125624a855292c3004c4b0495d802625724a3c0b1128d100621c8400882f27bc4ee43bb8776105a5a7c72118d927be18b89ee91831854460448f8066123a002c655000911be28d846e92af4cb44ab49538a8e254a0c1c4ab030521762ab885c91d3004c47441c7838e335a329c653169d331e01a930c99870f4c8f448558422215265ec3d72b6532ee2fc85f30026158a0f3c19903cd32de8ef9546923f17949b94497892e247a0a3c109028d0886086822083430c740d04cb5acca4b5a39fc73f2c1d0d362f0834c922706244894cb18866504a657ce291c8208246cb40e38b06038a655c5fb00262494478859899533f1c7b68fdd1fa601ac7a44a6f9bb23f742018fd2927729bc51945db9276176c7e784071bad329e88e81b91051328eb12888e920700a40f9c10d03e51a7e24c89028937328c34f849a994b05d48d587329947429485384a91d1d32867678ed11d6a3b4c0358ebe9937393c76682611f09240e24f890299333ef472b8ed70a7e3fc25d5c4bb097e147424147a39f863b3413b8e4e8da71b4c99443658f460d921f1c00f07c529e636e81369263326464d831b064227ea14dc931030a0a6a46bc401216a387c203909c8803100446b4a1b943629e415a8c59153129e653c82b71755286e52e8c59165d226e62c89f1056e286a248c4911136428a64fcef32cce40b264dcb33064e286264cca41176e0c645b34c9797660c9c50b4c938a52149c27984ba9267516c49942ab85560a9ca464b77974a2ddc2078de2991f0df42674c8b94de29042898a32990f1f0c4ac935683e702c40f982fc990330140204c7d819201020e3c727038e3212050c0a1182d310e621902d077a40e263dc01f02224f8a361c7510d852e3e0758b8f25312fee7cc8bc19f2610346e74b8f8e6a0f425bbcba5206129d659b8bbf171e2f045fd8b76940328044f94a6f8a2a146460c4a2594de2aac5308aa917f629d2500ca011449287684d8e232186103485246af8e7e1974357487190e22f5a033c0671515195e36e86568f9b0f2c7c641f383e61f3417d4a09801634fc63e8355143928065048a2717f62802077c02501dd225e86a88972382123263cc2f1042d31de1a982d291ab235425f4c7393e62cb41908b40987714a427884ba91af30ec84c88d6949f0c6c52748f38bf21d34479809b251524e62e589391a3631cc0ed49398e9a24e431c4c7383321c9c3a685f90be61dcc41749398c2a1e1449c870f016100569f6801492d71d340cc8727030a25aa43ec87d01a12ac65688ab098e324d4aa84aff95fe2b62637c619299131b60c2872905d205f2635c9351a3931a649a88e30dea034256dc2b718b22b6a5a7c2e704952c465a78b111f8e0eec7de4c65809e06fa631ce29039238ea630c2e70739243e4878f9c9197042c4654c5d88ea148a557c19b155d2b262e4963e862b0c545644c5b95e62b8426d8afc98b30acc15c8b6498ab0c1c6ab4c4b9102554434988f295ff488457f48cb82be063408488ca86bf1d1c1af4af795e62bf426b8af6988f0ba42cc4b0f927e2c3a621c3c7078240a2620d31f08fe23325c4c199037a079e39381e6916f14dc45b40e181c2398a188cb890622285a61dd09d2132383a61cc7c3237d30de7b38fa51f563cfc7d384171f5130c66dc820b1d89308e10682071b950fa624883e898430c444f84c1388fe469a33ec5790cf927be182831d13dd30467bd8dff04123c1a607c35711c200a402080c90545302e7808c0b1b92081c6db4c0b84160834761410f805230f40874c07914e0f82602c94b2b45300e00f8c3c97fb3d2c7ef8f6f1faa3efc20b8fc897e315e40d28bf0802b1d44b1a80150af21b0a5fcc24d27952fc64ad88668803103c200840b1c0d142e5f88be30a1628b25f7c4bf16d92f86208840d1aed0f461e88ee30ac50e262b493c507112f3e1e39052978b1a742cc4bad8976148a5d2d50b208e10346f7434580fe24fc0888344972b18647ad4b919bbe2de676e82091ee52daea7a8da896bf24d42764b539da63eec7ee8e551f322d14b234b4f9f8a3eec1de8fdc968b3b4c7a281c71f312b0e1aa804094cf299c5614b3d9ba63b341048f6896230f1c1e08fb680a3014407583b6961f186c1a247e384da4e9a20bc3ff00d7177c03584170fc64f6a576c0a31f352b1600b81ba958753945b282b92c4d2a765df865d178127f64f489fc91ab235425d494180f208040ff810d0c32250251dc20515da2e1c1898bac93d30c741948311171925d629084be92d706d44af49699c9a09dc7da49679da6081c7b5487fa5f621fc106820b1d7d25967f783c91f79250e10293751285258e7c88dcf041a3b224afc5f30bf2026c457495b8dfa178c30449498e9a17e44a24943997e4bf461a493b8bb610341ff8dd48fcf0f347e046d38fce)) (q (ReplayFast.packedGroup 6 0x263e4c789b0865338bc5db8329143138be18f831d1481291eb3b8bf693a327445234161817e058258dc2e921b10abe5338cd685570aac157454180ea1502157cb6516360abc59649a7a8762122416c82d134d22ee00888ba945f0214982498f810628ba416c82d131d32c6ae883b5002e02acad690ec98e71d1c9204ad58d2632c253ec41f0081293e1058ab0948b29f418d8aaa93a72b545218a4f14892606876861101560ed24b8c97113a6020c4c04b8b971631ca4c2c449130938b603b80409c571f0437a853719752b567158a81062e299251dca3b15a938ae192831f14b105660ac8a949c4b1c4c90e4e23a03606fa33dc6730cf6158a40dc4bb098e206a647c38b012523be4778563129a323a710c37d08f527064dc89c109ae271a0dbc619036d387e2048ba8919b23342934ccf999e5742144cb6505122d5a70ecf911dc2350210dd1a5043646224d6c9ad0112021c4bb49ad9452020c4d649d192fe020c4e84c6583ce31921d7cae5075d386e062824c94db03ac43e83d10e6256f4a4d42a794da29ec1538a5e8993132421b4e0d81d64b5c77181c0954f2a9c54a4adb98b22b6c5594ba59dc22e947068fb49c330a742b14e178aee46ca1d8c2e905410ebea1483af0762164c15049718112021c4b84e158e1e18226f9c2e911d932c634a83b4903712ec25f84c525d519b62c6881a8ccf19b429d866696e732c48e4480b901637ca359c0bd0a9505b635c86b302da0dec5b94e1381920bf2706c26d1d9537e6062824e974b3b847c84b7796ee2e948164c97885e10c439892e091a7112c4cf4611921610ba0fac2f905f607d430844bd8a4e234c25e4ba796520c245b340bb8176325c5984b8b97162e9c1938a128d3f1aec1bd8e0c89371a7c24d4d1f8aae347a5c5c31b0632289a187cb8b061e2eda5c2cb852a0a2d02604c1b90b312ebe26185b28d171a2c78148d788963022204cbaf1349100620088d71bf21022708cf0301c63d5216dc2db1465383e35380e29c1b1b9c4334e0b9aba163c6344d598bee356244ac89509f9382646581389beb416c82e84031be9381e48084529c0b1c0437a88ae9bff188ca4c4dfb8eae14426fcc4111df925be0ad896e825f04d409780409bef3f841e28fc489e712fc27984ba9be3252c28148bd917a3f72371c10d0dc537b636e84fe891f317c67f848f19a5078613881e09bcf04c409580409b873b9ca094beb89862faa6bac73b18fb21645b24105820a12e2539c54523d509d672a82751fc529a66e18e28818b031463e48979c9a3e947da848f1f0521d630a8598892329a45398a8e891b225c24684a90921219643a8864999b1a5c3604ac39aaa0bbc10b47819b222542202cff90f0235d42028de691c315e428886f50c0504161ab88e1199a01040828526952f525c3258a8381920314561824a94c7395c7f882771dad1cee39d8ec91c9609dc7d145a996ca16a452d85a7167d16a62d58a628b4b2a0c2d48a970b4a2a62279c4f3090537ae66a86a729a117a62f483fa9bcb09c46f241ab8b0606aa6f2c2611f051d263a488889bc71e3443f49659d96599c7d247e78b2231a2331c56d005e198c8f080228bdb1f9c4b245e98bd217b26e4cdc929dd375612282a29b9700e44534dc989de469a687ccad1a1d371e6448f328813382420490928e771cec714826d1cb9371676882771ca5370e13a8edc9b832d8cac3899e8e6f1cdc72a4d879b0e3b6a6dcd5cd1e6536d67dd8ed31fc614fc72a4db183923d3a654c2e1113d29be5378ca89b5f22044808c6888c311847c34dad82da20e405847e79b5a1f9c7dd4dad878e369e1e58fe09b47244ca488d5492d325a4765447d88fa469a142c431085e4c040aa81630509367e25f891d0975367672a82771fc536462f785eb10cd363eafa94f89b1309dc9b14d879cb609dc7fb4d8186ae1a5c28849dd8d76277207ec6d101f935f625f8be291f7181c3a588fb0d810f4690a83d09a9f353c2f84d779bae3f3c2048fde86f30de47f04d759ff2378a6b9cd7320660ef481e48e591ca1b1a417c5ff105d35ce1e283cb2051353601a8d4c9ae335440134d6d8e9620ba6b4c41b272e4fea6b3c74b0e2935961ea87b89ac7239c43e48af86ae22ba6b0d07f1c3e047474f4d419f263b246a08e789abf1d2c01e4d5d9102253a6acc5ff18d1355ea27930099f3388c08e8ea884a30bbc6c7825083df07bc67c4d53a3f646248774cad806a32b26a8c54f0a8e17526a7d30121ed353601680311b3911164d78bdf088a2fca6a2c3cd1a8922f672a8ed31fc63e1c25188bc9a9739542548fe2844302c403e82212311351e3dd8a7107c109fe2a8827e9a8b0f047e54d41a4063e8a110c221005131a63a58c689a7738ec2458f469a7357f437684a31fe90de67a28fc51f0e0de47ed4d37997e338c0358ce69a5f055c09c4d2d928620e443f4d2b9e963fcc0e48ed89a4f160c9ee4d25869a53e268fc5490c0534066808fc09a374294a6f8f2c90b32164a5f8fa10d4e3e8a68bc90b0869344e48082309a1f374c0158e4e9a1b377476d820d1f6532b60178da8977b3b2c6568fa495072a0c5df85a7177906de0db890491f715e438088fa9a134f4c43f4d059f763e1c7f1848f1ca9328665094df1f6e3ee47a08fbb00d63da2680cf4103923b325f3c48f1d8d2f965f38a930b4e) (q (ReplayFast.packedGroup 6 0x126448180630b4a00dc59f4903838a39d2305c3d50c1608543878713167e53bc6be460b8bfe17dc0098aa12936163c39c873107aa012407b80f900ba182ca3b8093124224fc75d94748c1717fc2fb8aa100ba085c009949b0b1e1ce43958049033a182c48194928c171cc46ff81ed01de182a550c01307aa17dc2ff8bf715420d4c39a93af19f633ac67992f1087a1a9c1d18cff0cf64bbc03087f497ef17dc2ff83390dfa1c24457806105a52a8600983d5009217dc2ff82051c8a03dc07c805d1542084c1c5822d012624fc09e85310e1a14841d08db51932535c5c08be2954301742ff85f71c8a0f5402480130bee17fc1028aa1087a2fdca758b3f19a9391600983d503a6351c5a7914f2336381422980d129de595c44a8b5699db4e4460290f898571c047224bf78df61c1c43e853728e92a8610b83a325a2026c75e90ed014e22340f98d5495270f5422e4a7b8df61c1c43e8a538a6e4e224c1c4451b190bb602082ed01a111168fd844515ca1514a0e494d94a62a8454989d5130629ec307844b02de52f2051cfe31f76028c7ed48db929a4a62434c22b10d208b2287cbf70a1e30aa151c62905450246048824a82b7222c0ad824305fd013603a804d015d0a8e46d8ced0545109e21386249d8304840918da092331bd448c4ebd81624e8403e89029a3712fcb2b9659123130666a18be28fef306468d4571886a15c43fb4ebb885a010275cc15d086d3ac659f8be28a2b14545ab4ead90c608aa755c4452825380687b821693af3ad473c8f40930f275c04289868a5b14b483a428394a6260c53d8283154114b629686a71c0241e48324e95a2a208c229fcdeb1d2a1a9c72d8edb0a7e3f02296c52d20cd3aa64dd8b049c47348c7114ea79f4a3ed44b2849f1f5d3a96af78a269d473c1473c90609d432d0459b851913e53a6e5e68ba116760c6c4b24a8da3f630bc8774a7792260b4a528ca77151a25fc8b38a509d2f10cc21e4e959dba537c7e14e5f811e00a212ec25d1bca3b1a5a1cb430c85289e6838d23144e36e216ccce905b25102283c1990e4e17dc2ff85068fcf145472f45078fce357216dc50705b536f671d811d1b793a4e17487f49d2310c421780ab29b93a3676e94231f8511168fd8ae511d254bc115443d887a111217cc0bb141e0be42464e8b82820faca7780bb112d3a0e6d496671ba5335676994231f7516d629085b4967f2cfc9038fde967f53c46e9840b1bad13f66878fb509fa3ecc7d78fa527fa3e0a441cd0f1a6a220ca688cd501ba159c88291710fb620d41c78d931f09237e0ae815502710b9646f8b3e854714a449d8c1917c5056e0ad82e505453a06a51912f097539fe25d9521247139f643190f09ceb599c7694dd5a2f61cd47304b9380ee30f259fc8e90456058c6ea8862834f376c0d383fa85e70a3414782f3031a0102513c9dd25cd0c36998830d203e289a186c327061a2e4a59cc35306aa283a321cb3913322cb43218b3e9ce7504c0dd94c9009610da5c3d12f096d271613a85a90d96431246bc88d086d10f646b89b5087a2712446c0a7111928565978a15061a2e1a723c90b178905de391817698333064852444f818a113a3b8c7210ee138f671e8b6c8feb1fd41694c27a3a6445a26dc4db09aa309a5e2c3ab1789300e23d919318063a62713c1e7129d29f627b8a7c960b2c1459f899905062cb2701c52d1c8e14fc713452d8a5a380a60dc0230ada4bfa5a1d0e304e926ee59f899908962cda4d9c99d16b2306c2258b42833f268c4dd819f1365324666f9667192136be1ac85ff0bee1bec3a58daf126a111c2ea4e67853a464260dc99d16622c1c5ac828382e60a0a600c0b10bfe026c38a42f380820bcc6fc4bff980219745d88c1b137a190c5ff4c1d910a15bc2b590aa98032ecc60e8c010c8626fa729cf092846419a5d3c2490a66092c062842515792e7600c8b00946b54d45d983031735142e51a8b48861f2e9c187831b06062e7216dc2db0a15359e164874b1ca6359a732d58b22160b4a730c0eb099e2d863908b60974f2e9c59942f99bb652b417c451593f614545a442f985f20bdc328942a9cbf418c74345078a16141c28a8a3c927724ec5f14e538e561cbc36d853296c31ca4398887c946b141c5b04a3181422db2517c16f145d1d2650b8a3512ee1d245184e479b36101c73f44cd910a1332483c5790bee241c7024e458ce61bd429b894e9c870d340134e3f897644bc44a4e3da2f638de39487310e6a21f2719c5e52b452a0e541824c9b7f169c5ac4db79b6e3c442038f2099030d6422c8bdf21dd306673c8db708223cb25efc5e5083e3202501cc1311291e9e5838a5f16b22c743d3899c93d7225460989eb17be0fbc60c83271b7e197460b49eb946e28d450189eb12ee1e9c4ea4e2f8a6e158a612c8d316912f7e5ef8e851e0a422429f906097bf24546db81231e592e0697889c10896305426b8c248d172e0460b8b15029a305213ac2750d15234e4698b6295b72d245f18895225e469a526c3e10a221b042bc8cb71c1639bca3a4a3f938e021451f48b595b62932421cba9162626bc4218bde837b04cc0968530822f06f40f386db03321c9c0de81bb116a079c00b8019022d2ede36e8502973f2e7c5df82b5166d2bfe00b93d2943326c45744985930a2a52194c32915fd26c64d780831459) (ReplayFast.packedGroup 6 0x1102120c1d32aaa074c96881c50596283c1e1874921ee09023a4ce5317b612144b2462583a64b440378456883f30744428f170ace3c521f2c1d31eb5067e0098029033a3ab2037c19f0bc21ce439587310026109c20e8d231a0e3ccc312841f1b161ec407b80f900ae017494c84bf07c244c42128e99008224fc03783e48c4b10740cf85e11e66348c009842701ee03e402b805d07c21d2420f86248e931ce42128041127e324a20fc42707c2017402b80f901ee004c640415b8422056c1a142ed82d22ce41768cd8843f4cec0dd8223018e24120cfc19f0d4a10746838d230772109c10283e1043e0854108841f02320cc4450892100ae0b240e0824b209e535c64c8d0f01fa26cc4eb860b29b61b361328e28883f341c6918013054a248407b80f900ae017416782c9068607041aa822d144e5484a6b8c7b005204340208e7f015e107c4a68b6b0a5249d45f1421f884e0f840cf841d1a0e348c00983b9040a087c45095210e9203e402b805d0592251c49f81c104261b343ab48a19a0e348c009959b023627740b487b88f4f08b4118821311bd087e0cf841d1a0e348c00983b9084e08143a480570e3a0b3c16481c10f4e046c4ee84851672087c64847a78eae44bc60984bb017653cc7534757912a535c64c89d70c1639e47148ec7046e3b723a4c921033d1a2e14782e701a117b621e8503911a10d2120ce031be9067e20e8d070772081428192e7033e0d4c1608369065614cc2ae419f883a341c1dc8d2301ee03e402b806100ba140c10892e7084e0f840098205054a0b4c2f6822d29ae326455094110b3e067ca5d888d08b1067e1028d0725ce535c64c8aa1209e0d5c10a83010872004c33287a31b0e2f943458241066222343a4894d033e2ffc0428dba8d17004c1a1824f023202f400f854b015e2f7c69a45ed96021572281c05d00c2015c07c80f7084e0f8421c841d1a0e348c00983b9040a4b9c2f683530582476c22c8c8103821c8438f916117be10dc0ae850316ca535c64c87a71d022a82281cd0725ce081471f889508fe092c28182fd0a46084c0a089ea8bdb107468392e700ba018402b80f901ee109c1f08d230772081415282d325ae15745808c13114217b425d912b24ba244c6ed45eda09e0d5c00986650d161e8c1c580930052046405e82410a9628d4726455da9ae15722c7cd7916ad11365b1844d133d12f61aa8248884f109c3ab89030bc210741028f330bd9109e3ab8903083a08141dc842707421784799843d1b69109e02e8757120603e407b80130b1e178439c8049083a08146ff9499084e10b4020893f129612f22aecaa1193112f62f087391a0e3ccc29384bd254a5004a6b94c317021572549c94b176d240e02483d52a1d1d5e20e8205152603e43ab82c91206358a672cce519a9240e2838013144e240c6bec72719f607246424d638a0e081499e95211b6a535c6838c25087a03f48978e1b097610a4ad88be30a46145a3abc049083a1d5c6b192e714e61a04a2283b49ac72a4c3ab82050bd935760e282c51d1a3a045ed45ed99c6141e2f6850699c72f4c6da4757883a371c1dc8a93083a0814a6b8db519322a843ab82c11d022e0621e8be307422e023abc061040a0ee4a6b8a9319322a848a780f9083a0b4c147820507720184a6b8c99154236d402e80130eae4bc46128aa7087a10646c385a70742167c5f98b8129762232550c0fd13662d943538fc31cf23b724d9cfc11cb63fdc11b8f8c920715e40098a271b724dec0b48cdf090a43b4b33843d19391dae7418db5081a1e8a345c2171b462252332d4d71365182e7e08fc31d9a383c72742ed86860d54176452b99be33cc1e58cfa883b10741dc845d202e141a0c8c6650321141e7ee8da71f751076295841d0c16081400982d10a0e35741f185590c3e11745e98c3d29d61dac66a452b8026107430585ff1102141c1f08d5d0ab2242c22c441d8d16107429587310c1611745e98aa112063d6c94c94eb15463f72550cbd308ba188c646876b17751a2e20e85f70bfe240c009845d17a60f8c3458bba9207081422e8bd31fba3eec4818a7b89423952345c68b1fb928ae44680730861149610b8ebd08620a140f9888c883b004c29587390e62182c2ff83e108b21094311841d0c3e242c07b806101f2549402e8057253201044a5893f296a1ec429587390e620f9442e87f487cb14941f282db1fce30623dbc6fb115e0b4a3b5c20514f514ae295860b0bee17fc102801308ba2f4c7ee8fbb1fc23f1472a84a1120628ac1f185a50fbe1e6c34582151da607847d5468b967e176c38687072792247c71e452b8026182c1f08459082a03dc07c805d00ae1a2c5ef872719be338c67d8cf318be15a49de84a10a551a2e009860b07c21164030805701f2017407b8c81087210dc0ae80a7111a015c02e952501f2004c5fb85f70bfe081453b80811ade04f438686fb0e0e1484a6b8c991ac622bc4e083ef016a1dbc3b587b7228e1a2a53bc2171aaa1b6c53b82fa9243074caaa460b8c1617dc2ff801312421ce470549218c1624845e9845d002633ac6ac49218bee17fc1ea88810026526c4a78d59074610f4675460b8c160124102845d17a63f8449090d71542018c2d280370bb52a860e28cd514f7145c3868db4924311745e98ceb1f76004c02485f70bfe081453d8fdd1fbe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a1c783827721150e8e1d1861f085d199626b8bec8cc33a143448f0489c7261c54c4461889a26ea199c06f06664d9a1d4cbdd1fb50cce037833327620ea42bd83d303d90ea6037857b066618042f18d23296e05ac1d48211276257641dc820519d63dac72a8fe31f9e3b4c0bd8d0b1fba08643d8864286670ea4389833302d6004c037857b08c2309407e912b0972473c008825704911186037816b0bee1d2c33283a90e260ccc37482150d4a081427184611caa3f8c6eb8fdf1da644ac2b7811f1b3a443c7ed43a98dda01bc2bd86010bce1ee4037857b0dda18042f385e3296e5764330816b0d4a004c1028217257200ec25c88a90fc244bc31f912b019a0b8496b83a90e9122a601d841d079e05740aa813d1add1bb6330806f02d617dc3a58715180215ec9bb855100262844a904665802615ec22e83d911c51986037857b0cca18042f385e31a0e348caec87a702d61a9410286ed257200ec2568661136e1f84164824a8fc3225461288bc8ddb01bc2bd866519e21802332c06f002605ac2fb874b0af64d2c47146618026406c54985268a5b10f413a44619da63f8c3f08460895318046918d0712a619844b043e9a0fa4204353908287cb37447268fa91f620fa47d642e59a721bb47f884a91fd905ae0b5801300de15ec172821504224d9c1ee93b11986015c1dc82d307ca57646918d070a5a18440df8a6f0cca190a1f2c06f0af600e48e7936702d6330c9d883dd05ca004c10285f717ee0ccc38984b9225616941f29301110b10f42d3441d883a1172332c5251859188600f80cf08e20fea292c6210d4e1992172c06f0af600e48e7936700ae03e407b816b19864ec41ee888500260b4c1208525042e0b94647838b101224fc01493910a62325c12286108a4b05ac037936707ba15ec01c80f9239e09041698057110a004c10985e7033a18042d282e9181e00a40ae80cd048a149453b48a1991e085a442c16b00de081470b82d3051622549d88c250b4d21c686586a7219121a653890ef1ce51f866a58fde8f734f9c10b416b82d601ba3d3d3b100dd1dae21994131d211d8ea08813a8a5b15ec30085e7296e0d5c11682910a591d5e3218fdc8e933b7c01446cd9c7609dc75a46659ee63d3c7e68fd90c16377a321ce551fc63b4c7f08f4504ee383a312c217012635bc76f824e8c433f5c7a68f711bba3f2c305c40300d5169eb1788bc8a5b37ec30045259c0e12e2271c4e3005600c46d944e39c6200b46d0437f9d820dfa215d36500dd0f3e00983cf11ae1162213c223037506be0d78904883b0f3c3dc43ff920a070a1e1cfb30d4e3ed20eec5db194101be03781d903ba0d4ca928e4283bb004c037857303b2077435e876305a657d470291ec83bb01bc0ec85732a3207741dc845d162107760ee820508ba338a0eec06f03b215cca8c81dd040a0f7ca6b8db503da085438984bf1d61077603781d9040a07746b885732a320f7c6da81ed8026341c9bd86110879077603781d903ba0b2435b80f929ae07b40348587078622541258d6706aa114a1e1c01300de07641528ea916760d646d78d1a83db004c2b99519040a16f41ef805700ba24f46da8c25087a22543d18e3f26022b6c29283ff081a28ac00580c51b5a10ac6e28fd883bb01bc0ec8205256236d4afb806f03b215cc009916b2bea169416982e90bb2017402b92b104fe5164a8c843d2602345c308815d02d2029c446845314ee0334676406f83ba0d4c20e8ea5084e533c0ee82c100de0cac167841d040a341c125855c80df07741a9841d1d4a07b421381dd01f20dc4390929905820b3c03783c309c61174a6044e389c6296c36594fa89c7280c71f8a3129f62a1a1e1c047078606ec22e8895260237044e241dd83ba01bc20e84e30a59022e68794fb1a022dac3a2838d0fbe1da49b5808b1c8200243f045a59d260b4a296c013144e11745e98cea89c7109ca67424186ae4d320eec1ed00de109c20e820503ba085410882408787011c031801114ae1544580424187c6107c1528d2307860904a6794d71932343c75480fd0f46361c1c787db100a14b45438bc90b4e138a296c4bb123e44bc16485a508ba176a1e1c0472456467458091fb0592115ca60855c83bb07b403783e301f2109c20e8205054a348c68383c30a5a533c3ab81dd042e020401b80930016018c1b080190212093a0eec1dd0426179c1018a512cda2e2ca79452d840a0902220d4f312c90f0e023919d16020b24a67855c84834b4422b94c119c508aea6b841f1932275c3058e790d9907b60f6841d0af20b4466041ed85960b1411581ed00de109c20e820504820854a6081c5054a0b442ae94d71d0235743b58664848308ac21394c1038a01bc20e820505a21574a6b8e811d3508ae1658427299e074caaa82a503da01bc21c8b05038a107410282c50aba1e8ca6b8e812cce22a20f6c2cb048201bc0e981ed042208b4213841d04560cc4a0094c1058a21c2115c1d32aaa090421394c103a607b4108822d0e5608ac0ae841d06860bfc03786210e624b44162940b18263a045e3424180de074c0f68211281a08b20f6c1d325a201bc213841d03da084c434822d04561cac22b815d05fa53045c28b4283db074c0378427083a081410b81ed03d6189412087a70e464c5ca0081d325a20714a608b850c861d24b2582750a5a) (ReplayFast.packedGroup 6 0x2d9c93780ef16ce2d7c03081bd00ba015c23980f701f20b4c1ab88a105a60d5c07c80f70bf6004c0ce80290a264ec466181052696004c2fd85f505a60ba44488285195609142d2428586ae0a2c142410582ba032c08242858082188417d82851065144ea3d84bb123e149c278949488e72d7c5b380ef00c206f4009851308e62e944988b648a270d5c59c8a671a4106f603080ef16ce2d7c00982a30426023c04680571012024c0ba88dd127e00a4169813d06ae06f417c84738b724d2c319862f11fe249217cc0130bf617d416982e905f2330c25680cf048a0a2c65542f987c252ecada8ce90b4906f600985fb0bea0ba41ab82130c6e18c431a845107b60f540688cdb037a23fc8b4888b0dcd0a8e009805d00ae20820dcc0d10b321b72083c527123a195a076c08f011a24fc014847301d903be3dc8b6724de01842fa85fb16be0814009805d00ae06e408380810426002c15182d301ee03e4174838b191e00a408c893f027a148c6ed80ef0b7229e2077c3b907c203bc67494d7088228d411542a3820e084c5b3926f0026024c17c410783722d9c02b805d16be004c08380f9128e14a4a7783eb167e28a2083c5fb042e17d410283b901262e94083852916ca144c2dc863307ae18bc06f8d31124a236c68a8233051243dc15141b996ce17ec030805700ba49bc2fa8b5f002618dc31884510a2a0204109800b05f2024c0ba893f05a603dc298813d115e44b40dc8b8085f314a417c45158bea17ec318863707aa2e3c31a805700ba145416980f904820ba44a38cdb0fcd145610283b901262e9429485150512144c60987f685f30be473d893b1f612e360c4892c8fcf14a444a8b570fce123450795c71c412e0636e852296cf00ec5afc013024e2d9c5c083b907ba08140378b5e97030f7c5b3c6c72c1a0cca093c5fb0bea049a5b1c5230a520234087451396ae2d9c2898b4896bf2e946128db49067088c41946c38bf617d42e489350d8500fe1aa8ddb05ee057401f47b98af601748e746bf926a1b242de86be8a2b094c4968b650a2a299c3dc4931926220aa5a1c0771a2d2cee259870d1b712cce2e786c6965319cc37a87011c4d21ce2028ef9284640c2417c5f70e0e20ba40bcb6716662ca418788728b83170440b47b586ae1ed23b9c5f30ee52b461e7945284a301e41284ab387aa35a2371c0131a25109e38f8ab2804b00943714325864a2b421d2c0ab0749012e02584269377187c5e249538026254a2f5c5eb1375216e0c3885a868b005c1a24a0986a62822582c6d91875257e2c38c3890af0d5442b410f8abe043a3bbc5cb0eed205e3a88b5e8f6b1d344af478da6ea1e323b9c1850ee516be2bd87b489d30ee42d741898312205a1bbc37709d12bee058894e95b7329ca144ab38e563182506c0b1189503c607889b8940f222c4db420b84163eaa3a4c74918623042105cdd704163daa20bc3051419048e549812302423662185c323082e0c2c5034325862e0c2c1928b8c95430934709824a86ff0dfc6b04a939cda408c08f8de0825312eca5d937f26fa223409480288147028c7694a87810a26424c3c5e728c6498a4b3d2d1287610c231fc98715d114b66da89671f55041e5d28c7c807700ec0308d8f0a5a2d9431f8107012e248455f8c491a1a15ec53094d71b7d14b601d860724d600ec0308ba51b1e18fc083809704820b4c5d288950516198401d852d295e4b446f18af694333b747da820d1bbd18fe01d81070c7e28642bd8c491243025c4904a198076181c31f8b6500c2363c42c8a1914ef49ac1694a6f80260f546404a198076181c25f851b097618fc0308d8f184a041c04b81df077229bca578459222e176c50c8dd694df120c92e801f01964654684855c8c7f00ec30381df112a2e942968a510af61814a2a8c490bca28441ab828f295e114c31f4a51912a12ec25f8e3f2976146ca5784828d9b1b347a74a11849a092c064918c8a5b11642964a03882e2c846108ab293d7020c55b49d7810e25ca4ddc227287525367198e2d2b59142e2858b56820f00ec4a681a303be181c1dc8175020e25d44eb91651375271607b89c493774bcc08c8897137640aa4ebc0810c0e05d4083800b0346077c12680e9138b01743ba49bba9de469c28f8480820f1e7c95c81070a4204f24c3c99508962bea4a6c03b02ea077c46f896f2546462c2348107049e4f4c44a892190fe2afa3a4cc2318210f6648090f0807700ec3a483d900de0ccc16582c12bee15ec30085e70bc626dc683824b112a081461283db0b4d0d3e1a78faa922b46acb35490380ba1cca1e7c7211c6d09a67388eef04d209b4781409380ba329201dc9030e9257dc1ec806f0af6576430094b70bce085c6b7901b0076024c48283cf00da388c876843d04ea244ea758a6087b30dac1ec474987b21d24a3f4903ac220f6246bd0451206431a1ecc0610666004c46b857b174a2d941ec885914ce46ccafa8b1a87b32d94612885907b23e62481c6ab0d5a433246bc0610666235c5d28b6510b215cc2e991b30b12436246bc06114ce0ccc1dc82051c3922f644582fc9153348c9bd886c8fc309341258d6f2d1d07ce12681f304951ee682b90510d4e41523c5c0c50491038665a92d70f160382330c661122a513471a4749aa4a0cca287d2ab0a1d18fe31f84b88ddb05a439c90ec8d13)) (q (ReplayFast.packedGroup 6 0x2e241ea8558820b041c04980ef01c20cdc009812705a617ec08c8215042208141dc805d020a473ca6b8db50aba2a7c1458b6b1a0210340454105812603bc0708175066e004c09382d301d2084410a8331020e017402b896d0a0a0d5c49f8041040a0ee428e82f9129a22340ab8159028a0414145912b29f612ec6618524820b387c082817301fa205a0abc2d302ae298438d828b0ead055e16994eb0516169a083c0130bf617d404980ef01c20cdc09382d305d218dc1ab8631040a0ee41ed83d519b61572077c5fd01dd0386070806f0af6041c00994b71b8e289c16786b50d76055c176410781c2041a087d4fb01fa0a22083c7a701260ccc1b482c1059e0cac1a9806f0af657641028d071a46180412585110d4656e444240e1802617ec2fa80e1020e03dc02b810f0ea232dc4a286390ce258acadf410f8026024c10885fb01c2041c02e88912c6a45bc539810f06860b4c0ad87f3172a39f43d8410f81c2024c8b786490d02511424285fb267e004c2fa810700ba015c44883530eaa0b0492f889f0c2e58ac60381bd050a043c6958158821f3a7c8648f251eba1ac480a4107812603842fa85fb0c4e08541dc80130c6e18c422880ed0d4a0b3c16486b5068644cc1aa88ed222e231c068857f090a194c1ed82850a4e041c6a18b48820f3abc0838d4d1935041e7898c6d071103862fa85fb0126085410882050772004c09383ed2c6a2244083834305a60b543f980f900ae017401481b70222038417f859f0516090c446807719560f4c6098db5193205640a28b6b1a0214fc2668d870fae1a9c3f58fd922ea3dca083c2c10126004c09383ed24be1864a6486150c2e17ec3aa894502f20cac1a988912c6a03dc02b805d020e043c239828512960f942804473888e2d940a28d78888f21c40ac8f610d4e3fca087d4fb1449041e2938107273e043a1f6c6310c6e17d42fd809300260fb41a182d305d222bc89982e7050a149c169827b1f150fb69d880930c6e18c41a9832b058214cc10283b90ab90f965c9804086d71af48f6424586660d4c72140ef86721c3c19940b38c325372049c06107ca1ee405980ef07ca004c122857906d611045948673072612c404986e303521f8439e43e5802603bc05982450af217dc37a870106d60f94220958906b217f41f6868314ce1f043118459087a3e621f6c0b301de004c2bc85f70dea1c041b583e50bfa0d647338b2918564b4422c83e087cb256449a8446848b018400980ef01660dac12295250dea17dc43582d2848b1bd42fb886b0bfa01bc2bc8e0505d2241c07492ef289609121b5c0b30bee03bc2bc801307ca0dac00980ef01660f94220806107d9110638086f50bee15e44968b1b0c96389a1f6c0ef01661c0437a8b892a4a17f41f28a671d923e4466b8e67151229841388e4a87cb02cc2fe80ef0af201bc1f2867726890f9603080b30bfa01bca9280ef0e0217dc2bc80132ca209ec1ab8e0512320f949778683239e16942a883ec87cb02cc07785f70bfa0ee4009867b165212c4615861f07b610f47a28fdb1f8a53ac5d78fdc86d7256449a85bd2ca507ce0f381c2816b3b4c7d582711ca902ce03080ef016a01740f980b30026024c2bc80131a0e348c3008dc70952216c6c08625234507ce05980ef1b7203bc05980b50af2004c0f984b109661804ace8093050a330c1ed81ed1fbd07ce07780b3016a371c33884850af2004c1f280810426348c2b1922b0bc2178caad81f321ea0dac10283b90126002c507814f08810f960598cf501dd0bb60b282ec848b4ae410b41b987be076a05ac0b301de004c0378db90e8257642bc84b31a46289c370835302be055c1aa9609037102ce030801301de02cc05a85b90c6618bc492837b02ae059407d40b5802603bc059805706da17d42bc876d14e64cfc4968a6703823e4454480b48373283c1428d3e8167018405940ed8a1e4b9a059c5f501de15e4009821f037202cc340811b1cde050c3a880ed0c7256fc30b945100ae0eda076c11b0c8e1a043a88631118e11440c6815700ba015c9518b63027902ce00980ef0bea087c0dc9281054a189c2bc83b9090a03b435286b50ea2254433888c10afe232c4a2843908a205d416491a9254646acb04813d0102023c00588dd07aa1fc42ac809d033202ca05aca4514c102ce0598fa51f663b2c01a8cc8816702cc05a817307ca272205ac9a5176a2dc412280b4816702cc1f28c0d170630a44e4824522b90f9618d874316a222244cf40b3934a2ed45b880b3048b50243b740ed8af24b9c99f82d302ea017402b80ed128d087e2bc86bd23ee18cc317864708e624320dcc0ef0372046c32386810ea217d4009857902865704294805d01ee473c0de8285141214d41bd8617149906e62fa80ef0af2004c02e805701f203dc1f2875112a219c446082c9128a11441ed83d5048a15649d79339191e1f8410b81b9043e12da1f2c0f701f249bc2fa857900264b9c539933f0b4a0b4c3248647037e4ebc5ca88af24d224146478a0f003e2114ad68527050a3c1c743900704c20f92287c6470af218dc318853508e722bc63b43e5941e0f920dcc527095e21146f889050e521cbc99c81b8850b143c5168a410a1a28f2122d1451c0103be5af80ef0bfa00ea0dec4ff0e3213ec03d89cb07f104164e189b5135e27243e389a081df) (q (ReplayFast.packedGroup 6 0x49bc1698357002632549f6810f05160a24014824f033a0442144d64f2976304c29480bb12761a245ab410f992a004c44a8abf10fe179c0ce8941021e4f4a088c1110f0d07a66268916821f23f417d40b783d202dc386870f021e091601381df0af2009c0098cfd020a3124acd8d430282278205bc0b705a603a41ab810f03d2090425f805d00ae03e4013801308b204145ef82de84831c4c01d41e9804e181c087c0b7002618c408785f30bf207a470282d283d3043c2fc85f30c6a18c405b8027002607a41ea810505a6090445887b505d2302414441e9821e17e42f986310c6e02dc00987b6821f009c9f692e70c6a02dc01383b90026043c25f824501f2015c02e83d5020a4b5c4b682f90516304c0f48a9e85f30d2474542dfa9de3062144c141097e1e34a7783eb10fe278a087c02727da18d4318863708a202dc21c82a5077209141ab80e9051255cc1a48341025e02745c983d525ae0b7c3f6828f0522043c1f782ed8c52298216fc119090a12ec28e8bab24ba02f407e888316ca266c38b8b2e851309141ab80270c6a18c431b83b901f2015c02e8105128e14a42938c93097611c4582859f10c603443c6828f10fe1572122c0b705a5055e65782651679041607c80810016271205bc0270026055c05b870f25ce322428788c4816f055c1b4836706a60b0405b828922ca0cbc37e8027224a53bc7338097097e049c39880f702fa2274112824504922e9c96d801f043247ec8a494ed020a0fba144c027016e181a082cb6b146627040418af6816f0b04013815706d20d9c1a980130c6218d405b91650be617e419787130dfa025c43e8533020a4ce49318245897e043c1f78629031e290a05bc6350582009c64a919d27da18c4228815706d20d9c1a983b9002603dc02b805d07aa271405b84bf12da0d1c0f48a9b1a8608be2f290f707ea30f43728c7a83d312fca7d849b127634aa05bcc9527da02dc08c8687049607f40f481ed81fa29820f4c41f29ae03f42ae8d0104ca32ba05bc3470a52149c05b86a32265071e013860682af49bc013926b0c0d049e2998106820b0d64452886110aa0afa076d3a717ce38a2070c7271a6e33aa01ec8cd0685009e0308093002603840768573004e17f419c870f0bee1c2437e803d0ae6004ca2c8e67115e0aba013c0ed01c2024c1dc83dd00ae01741ef83d7024e17246278573042a08441028013004e4deca5b81ed0bc60b7c2178105168a176c6724105820a059a093c0ed07ae0f7c04983dd0ae6038410a82050772004cafb85f50b7218cc31781b30ac6236c09381b714ce055c1f78f9c836f2e3458d4157890a299c47f8c9f02d210d40ac41278026158c0d981c704660dec49687bb168a299c47f8fa31782196a076c0e10126004c076870f0bee17fc6358d7481db055c04981b7024e0384363857900ba015c0768215040a004c553937b045e2cec45481e9050a3f7a117c3b9043f176c66a41b781c2055c3638eb701da15e402e8093042a0844009937b05be3a246b2412781c2024c07682111512049c0db815a820b1dec73e83430fe604120dbcd23087a47ec915415b9fc23b4c0e68f9882af03b40708dc71ae9049e049805701c22a2407682111a4611648fd81be81db038404980130bf617f42fa80ed0662049c0ab8b1b15121db4512415780ae2d3caab8a73267e24b40e0412781da05d407092090bfa03b4049801301c21b0c1988a2501da024c0ba805701c208440e38a89241208bc077c1630ef503b62fe80e10126084400981b3068603b4b1a955700ae0174077916f247a18ac8bc40ef80ba015c070809301da58d4aab88910bfa06cc1a185f50bf608541088013024e03bc1e9815701d21e943f9850302b2235c5544157ac6a06cc0098a67020a32ac91e8f9902b2185c28140ef80ba58d4aab8891036603bc58d885914ce2fec54c41278126084410a80e10bfa06cc1a180ed2c6a555c02e805711220c040098a89172a03bc1e981050fe639f4281812702ae286c44d8c59081230fa0abca89033221646e78a3f1085049e42c89c6820b0d5406f822e81df0f846a394130fe606da076c5fd012603840d9834306aa17d42fd8215040a0ee400986370c62114407686c307b603bc08282e914ce21642718dce820b0d0c1aa80d122660b9ca948527050a24b4533887281df0d0c1aa8a89169e034489982e70a4e0a144968a671f3d03b63188637118e1afc46140e1812603bc07080ed066e04141b58332820b024c076833701c215cc0778215002617d42dc85c90c6618bc10f892505a60d5c457837d0dba05d400983dd00ae01745d6896c81db038404980ef01da0dac12240ed81c2024c07780130bea087c00980e10b72249431786330bea15cc04980ef0b9216e400980ed020a0d4c000823307ba469c083c0fd16ad04161a18df305a503b61ee8d9e81c3024c07782150026038419b80ed00de0ccc0ba8db90966289c0af813a81db04142fa85fb012603bc0708337042a004c0769635020e39bc34095c10ea245ec31c95bf0c2e07c2083c1070ea219c44a2410782ea45bc99f82d326a219242d2835701d2015c02e894d1b86301c4b640ed820a17d404980ef01c20cc410a80130c6e18c40768107118e570467983db19be35f454f84a1090e31d2083c6b50592254433888cb2436147434f86e706b2) (ReplayFast.packedGroup 6 0x10cc87784511cd518ae1be887d09050efe8369061210e0efc75146258022006403146238bfa01ba310c043015d134e6d28e9d080e3a3a0d3c1a71d720bda268c3ab09a10dce877843702ba05540b184d306e518065468ac507f517be4dd86dc87133d241c48fee8b870eac568459d9bbe36a46ee8dd31bb21a9c2ce8cc88b4f013c37745779b361ea46d5454d8a9a4c2467c454d9d0a37f408f90848a7f15dc1cb45318af601ba292c4ad239d12a614684a90081145640d84bb097e144c37f4501a056140218ac31515b9144e26285930c9a1a8a282c5d91aa214142b985871ae224d4229450f9f4e3e941de8fae897b14dc1da43b79cc64c641db418d886e01ec25e818c88cf1c3441742a988ce0acc1548b6e80f301e40c685ef0c8114162aa854d0ba908f611e88108a033eb47d88fa518a63ea227cc3eb1441138e38286f8899b02c445e43f980f60fe225ec4f907f507562a281d4895301e417788771bf1121e7358a8c88e70bbc3c543238646277c18c8ad2888f39347658fa50a863e0a191c3170646284a0f2cb4b165e07945a340c582be057406244098e521c7c47040c5818a525a185c30b14050fbe88193fb0d3a45ea1f6d31f11650f9644a82fb1405094602080c504a10e2676b8f890d62395a1b5c83522e24fda1b3c0fd0d950ce62be9376866f058c067888c8667025ca0291dc85f303e407b82df806e323a16ccfbb14f63f72141c7451d9a15ac7e0425b8a2e07742ed4245aa223b6a117d2d70f2108b6030800084471c341204221930e21fa0fac751051107a636695dd1b0d077604b81330ee906f62fc85f3188e1ed20d6c25b1c9106960d692d0831703f400d417fa97602da093ccfd03be51543518838820b2f84628840b188903b60bf83fa81c339346f28eca816f12f4335401b80363b347278eb31f09006e9d380ed1db90006000801b0b92009c00983b907be0f5c303893d0ae6041489c94551892176c070817a803700043528013003615e435d86b5016e1bd4440870d03160f84093872719be33cc0058cfb18be35f45f0802b1a4d062e00d80b70dea000435d82c902fa1c34440870f07aa09140abc6310ab232ea093c5111c5d02de000801b0af2009c00993ed0d0a02dc1a9835526ea069465f8cd9149e002a05bcc9513b9006e00080270772004c164940100361ba468e86930d2a467405b83e128ea062c07c80f700ae017474a8129097e25d43c680fd0e26248205bc2a500020b3c164801b110234743498cbb01f203dc0de94d700ba015c21c919d0d2a1d2c99e940102ae1c4c093833503d202dc0ee8d2a83d332ec53741dd804e1e3462082da82af009ca6b805d00ae03dc07c8af3020a29bc0ab41bd80ba015c01384bf097625d422c8713225e29bc5288987124102dea6b8283097e1c4c71f8a6080370004013801b01235004a8d86068037009c303801b00020f5402e805701f2009c167952105921a941dc86270ea211440be8105016e535c9f6801303ba0d041a4822f023225b40de80910a4507764a380bb29e5006e00083d50e3a017402b8027059e5004a9082c90d4a0ee424284bb225e04143038c9527da189c228919d00360d041a4822f02322eac05e81bd152a03f444141bd883e03f44d98d0f1a02332413285811ca1006e64a919d097644bc0098e3f00362afc0abc78d10fd02dea6b8a9e811747f4451822c800302dc045870d0e1e000412240b78002009c6c780010116077405b83e10dd2017402b80270772535c0ab81bd074203c47f18fbb1da63f747f08e550d4e3674a7b41bd8dd2062c9158dff0379062ea6b8b5715e62a7c3d18d8701fa53ec0c5847f1c523b7476a80330d4e18f460d41dd848212fa0dec0f726760b6458086ef16e620e40ce891f0441055e0138cfc8117071c000c0b7002600042bc808b0e62185c30a862f11e21924088d17b28e9022e00080b7004e004c087870f0115043e2bc93ed0cfd006e0fa8860800302dc01383b90026006c2f985f900021cc430b86190c2a18bc5ca88f10f1a413c07b81050eae535ca3a846b15e605140ac917b24ca21fc0c78b3d195e2dac8978713088e1b4408f82648003009c00d85f30e9a02dc1dc80130c72022c2dc892f07ae1c4c07c80f700ae01740828cbb0f6a46744b684bf05a60d4c197800103fa06f44a682db17f9022e3a686390b721ed453b401b8222009c009805d021e015c5878c9506820b4c00d85730c6618bc0f4401b822203dc087802706920d0423482d3016e58d400d878d05c6088c491401b816e004c0138c95021e04441a088fd01ee0d24234811905a6041402e805707724f2c3f9828b005222340ab875700ee05140ac8d870bb653ec04586a70035055e01383b9209e535c0ab822b07ae24ac2f281dc8223043c013835306ce271405b810f058203dc1b38110851358ac31c41119a8e017402b875506a6009c1dc93ed02220464196824b05be0f5ca6b8639044a0a2216fc02727da092c1dc83e10ae63134a6b828985122cf4657904f01fa0992144c0fd157d044601393ed192a004c1a388fd022244bca418e8105c6386c294912d18f64c7c05795ad0c2e56e442b4111992a0d1c47e93ed0222170c53f83e12c6a0894b15917b05fe206ca154111989a009463d8028821f009c93780f905a60d5c4e280b700ba015c01380f9128e)))) (q (q (ReplayFast.packedGroup 6 0x17d4033934b0c6a18bc03b826d0c66476a03bc105001a01cc2fa80670bfa08149a586350c5e0abc03b8213043e10bcac893912c3a1b945c28fab1f4a3ec42058bba843f10ec8a28fbb1f563b4c7b58fcf17ae2e8c184831b119101de9a58073001a17d403381050c6a087c31a862f00ed0abe31a862f04db085410f8077886a10bc03b961d167e2eea10fcbbb0bb6585c59f4105801a01cc2fa934b0c6a18cc317857300262c443418cbc80e718d42b980730c12003403386fb107a1b6c31781fd0026257c2c586d50e521b64377934b0c661824009862507c60f9c5c785e9080234b425f870515cd01ce9a5800d0c6a18cc31785730026153c2ab85e50bce1444abf86970d6e1a543368cbd13020f9c21d868f168a2c4410f40678c6615cc0098137053a25542eb400d80ce1724006835706a60b4c1a98357055d019e31a800d19d633cc317807300ce0f1c6618cde80e733ac0b484350875003631a8cf302ca05a42e685cb001a4dd465f8ceb126e0ecc0398c850412002a039c16519e60ecc9f38942801b16ec2e585cd0c6a18cc3178013040a2494006863b19e64d9c0ec8cdf1a52327401a8073077a356c65e86451af609b4355884e80e70d5c1a982aa801b17f400985bb124a172c2e6863519e605941aa816906ae1cd4317843b086a1bb40068cdf078e32f402484cf08d611dc23a80730a46041453a43b38c3a11ac62d400d8b1615cc1cb9225001a319c1da846b02c605941d990ec894b12ac25245d5893a048400145bf8af2549ca2e8867118916d602389288b1312840f09107000512f601b911f07c6203c1b043b187620c9c1908a588763273418d89ce873721f425e436f8e421d543fa427392d209cc53442a98a9e179c0454191804e06420afc3d3085d024e15485fd067a02c42ff85f702be1c0437a809308ba57241b78ceb07350dbe33785be82bf17f419e809308ba57240c8862304d2057a0c8c5b52449057e154836f011e17f419e80932b9211742ff81c50162081437493670282057c37d8707053a0e6c4a786a50c7606421b7c5fd067a024cae4845d0a7e188c134836f067a0aa405885f70dd217f40e2809308ba572429f86a50b7e18ec102819086df0cf42fe80932abe1624a2b85d506de057c229436f8bfa0cf4049853f0c46557c2c5858d2b9211742fb85ff016240041d8862306de3e6458882aa8bab0cf4049853f0c4617f4ae4845d011a084c13492950baa557cb0c85890b1a24cc508834f1f0e3d147cc827d162d175619e80930a7e188c2fb85ff0162357a0c8ced31fc6413c0c842a98bfa0cf49a585ff0c46024c15445718ae24512154d46f08ba572467585d4854f0aa4153415f82be34ba2dad3e70b691dbe0af800b01024a8a3b3c013002200640d1896c8ec71d8c0a046f3a9de062a323c03706c10f96493813a843b2d6410e8b2686770cec940430b805a1d9c323422185d617ac06840cb88ba18d450685f30bfa1154009926f01961cd467982210c3a170c379422186aa0c2c66c40cb88ba49bc22a8617002617cc31a8a0d0bfa025c43e8a530e2a146c43e848710fa22bc0bf87150a36121425d862b01960f9444a822106ce0efa264c16309911cf65438ae68e3b21fc1f589e48a9b302c2a64705890a464c2464297852e113a28ac1610af6145437cc22d08b916763989669086d15de030845c8a2b15e42b9810689fb16746568dd283d30ca441541618ae603242bc81078d8e35d2064c5f90c6e18c42bd85790ae608b40b082c501f203242bc857b020e22540f482f3a9ae2d5a0f4c10724fe03242bd822d0bf218dc31885790a92121425d84bf03d202040d18097254e01b40058bab025a1ef20f4c57b0af215cc2a4854503d254c419494cf1c1213149c441e99f4a3ecc7d783cb09f9041e06485730af215ec318822d020e12fca0284bb090a189c2a280fd1a1e16740f48ab5156e262429594cf010a448c9c484c713ca108c09741e98c4e1214687859d097e12ec2a289430e2e533c8919389098e108caac812f0a29041e06485790af6535c08340c98ae615e42bd86310c6e17e4116816103a615242a281e9049a44bc0bf824b003e006406491a706aa492416880f905e615dc32982e3225a215c0578423045d15de0d1918b065215dc4d68dd08aef2aec4c88ae713ca02142bb41e98ae615e42bd86310c6e17e411682c502c3189c2a483e701f207a40b086f90c4a093412783572cf60a3c20c868b02720ca4a79416187ce189c68794d701fa16740b0823b8e2e2ad20b0c545299e1c1411d8fc11fee3e3472d94d102c11c5e59b808713311c16a6785ab271255645b2459d9bba374c6ec83cb0b3907a607c83e703d2535c07e8a4312fa29740438dcd1bba365c6ca8da883d31be42a485651a1e535c0f494cf0a56448c21182f385e62a0a0f4ca5b03d24f643d146f98a9215145ce8a568a9b05042a689e48ddf1d342ba86f50be618bc3e08e188dcf44bc98f92da8dc756fc1ca46e18a4223ac09e833522551b461ed935c8d8737e4734824e8d7f0d643a680d104f2026c0d8956c8d631794aff469f80de181a344caad155e290a1a6c34d1619176601792bd24ed17562ec85ff0baa16243a580d10dea1b12341c0eb11dd19ae217843502c6253232dc0d1051e14ca32bc5cd0b96136e51884db16d9191e01681928c83) (ReplayFast.packedGroup 6 0x1adc048800102ea04241aa862506c201a401b824d2cda4bcc1a640918026172427686170c320f8c057401d80ea04e407280eb003a05d4b3f810901ee1e24048832d066a051c17f8bf90e764d2c609885d16ad051e00e80f711f205d4b3f80750f7604e40b18147001e017402d800d1aa208c40ff4147803a03dc3c4809102720cd447c8075002623740fc85c11619024607b813904be4aa44db401d80ea05d435e80fb027259fc3dd81630aea04241aa8013152e4bcc00e95cd1cde051c342891102da0a0404885cb0c050a060758cbd02c6004c2e483df00ba2374140807d12ce2af2048c06907c618640ff401da5e601d40ba86bd01f604e40848013003a16dca96401d8aea0d5400e891080eb05d4b3f8355009603ec75b86c722fa058c03a8139255202443a88d1106f61a4c1de867910b50ef65cb825e827305d400983312cda46ac04788dc812305d4b3f804b0d8e45f407d816300ea4aa412c825e80eb04241de404b82ea59fc084835502320b4402280f708d2024409c80752a420bfc025824701fa102c612891288170b44123889308b2107c21180fd29ae533c0c589b31a0209946314247a8021d4436086930d22546c064885a80eb04e4048817501ee11a4205810906aa004c35a86bb048e4a8c03a86df2c3e2e5c64a8950890f12cc804407580ea0882123c13902ea03dc2348355022504e6048817501ee11a4205810900260cc4b3691ab108e023c09e82fb2b8e1884a908523095e0cda048c175081604241aa8045002602442ab8549048e192c47187511a3e0cc4b3691ab1cbd024616881752cfe0934312912f012204e4173c3db045904e61688625077202f408c86a51fba3f8472a8fdb1da600c4245856b01ae152c3bc8fbb10060f4c8bf8fc4812304e417382e305a205d4b3f824d0c4a007c897809088df2ba44ca843f15dd024621c82cf05a2399407b846902ea04241aa80452cfe004c04886bb10ce0afc2378621086310b4218890a88df37fc47484318afa0f82048c439066205d42058090827305d4b3f824d01ee11a4168810906aa10c4a909401136e012c09c82730872546c612413982ea04e431283b90022011408c875704e6224c11582050ee910c60ba81092c120b44b3f824d045a1892205c109066a4a54038813887e72aac2868a9487db39ac98043c7885e17ac21843bd952e0bfa1d9c5e70a820802184cb0703362c72183ceb718d10bf62f28350852f010417e829701a10c0e5d28b648573469c25d8bca855f19dc29084b884db0b2436342398e420a3c05b4233a542210210dc63d0b4104de50a813714160c0c4fa4137860e0c645924125a2fa3adc654411382c600dc3ba410586b217cc2fc80130c621afc5b08e6b0c6e47ec96884870c82354c0d8811504360cd465d8713065e19341f640a3a7f65302006c07303b201cc00686350c6618bc2b98013014617d411c837d1cc218cc31a80730026028c11c862f020a044c006837d06f6173421d934b096a195c7ee4113820a003431786330c6a01cc00980a304720df42fa85bb0b9a15cc65e805b00aa5a0c6028ded055d0416317800d0c6618d40398013014608e4119837d0bea041427b8113024a32f402d8337086904960398635002618bc2e68105014618cc006823906f60df461e843b001e14fc8d388ff0da62d5a089c0a30bea18bc319800d0c6a01cc009823906fa15cc7304105a69618d403985bb0c5e15cc05185fd001a18cc009823906fa0dec0098bad176e054408988f68147041403985bb0b96173400686350c6618bc2b98013024a01dc09b826d0d46333c1be823306f64fb4b4186e908764d2c588871b014509b60398125020a173431a82b92d0610ec9a587bb04d90ae600680130ae601cc2dd8077026e2d8431781250c6a4ffc87683f302aa004c47b412580e616ec2e6800d0c6a18cc31785730026179409291890be223f443e8e6b1a9d04962b980730b9a00343178633002616ec2f2856306fa0dec092863500ee182443e82af08de410c04b82b90cae063c2468a1d15cd0ae62b985e50c1200343178633002601cc2dd856306fa18d42e6807710fa0abc821809706f604142e5871309ee1d645d2836d0d96280c43f872520410abe65881b7ab5e445a092c5e5072e4894304800f0972146c1fd4105824a0414009862f00e616ec3da85cd001a18d42b980770c124fb409b85e50d42260466785cd087606dc14a934b04db2c445a941b783ae46d2092c10500e616ec319862f0ae6004c2fa81b6820b0b14039c07304da004c2b98073004e16e403b81b300ba015c15787bb07ae0f7408285c9001a18d4319862f14ce0ae43778cbb0e260df41198f9f096a1c64092850a8573182462685e507750abe0828073004e0034317801311620abc0d980e9111d0abe039826d87ba08b212dc525095a22ea10fc0770e2a1822082c07307ba01cc013822d00ba015c1eb836d0b7217241dc800d0c6a18cc3178573002601dc08285e50bce17cc10f4253828a387c15c8158843f243410f80e904a6096c50d4253974a3b246a0953f1ec9087e44f8a67077504161b686330c5e15cc00986090ac606dc37486ef06fa08cc1298a671f463b245768f9280ef178c4184073801a18d4319862f0ae6004c03985f500ce1ca403b858b124a1b741be917b196101de082800d00e6)) (q (ReplayFast.packedGroup 6 0x15141ec81ba868b1ca44f7432b801e0d12172c58b19610b7e01b8a2a857f239c1e8425d8602097210fc551043d0aa63a68e2a83df162c6674187830e07ba0d9c027012d05e630b845482c315040ff40a181d60b7a000c00d057e00040d9926f2492313c3aa967b02f20d4c31380a10c72230c17380f72762189405b80fd16ca0b9425e94d709fa0d1c343816108164ce419585ab071a2ad20b0c16105510d1e31393b129ae13f40b083470766046421f82a98552182221fd4d726720e2419585ab0d4e2de4115432b848a1a247a642e5836659ec9379249057e028400087550c72313c1a988c305ce189405b80fd0656573c24542bf80024924627875524de59ec0d98353057e18d405088c3087e0b9c52d8a8f15220b9432e86870656025c4e88dde887f10fc627800106a61d5415f86350142230c924967b077203f431280b6887f492453042bf880600060d99249189e18bc15f80a10002009c9b3967b189e492431782bf014249bc0d980010656009c17286170c62185405142e58922296a000c6170c62184c31787550c1215ec2bc8001064a296c5dd897f151e2a14548843f0cba3f8a15fd67b249231bc31880a1036653ac08bc6170c2610ec11680270f9d028693792490eaa59ec0bc87130dfa17f42f99165065e361415f811724c60284318861705ca53ac6958b6b08de103c4d842e582b21a3c2468dd6814349bc19786fd0eaa1c3c2fc871303660d4c31c865b01420b92247c971091b2794524897a85cb49249d684bf01fa0b9452f40a18eaa17e493786fd002617cc1a9887d0c7249248b2967b02f217f419782bf022e1c3c38981b3189e4eb4a7d84bf0002126c0508bee857f49243aa926f2cf605e41a98619114a55b449382be891759ec627926f068e122c5b2802714022eec4cc8b2316823a84517448ba4de0d1c013936724920f8c6278b65042a08442fd82050b56141c2458ab31d56340472d94d11fee508476d448ba4de0d1c0139367299d11fe1fd8b4307e911a628a8c4887630ec45408a6506322762091c123152637bc08e8e768817179c10895db134d100e006925e877b003431c43ad972e27748b743a39f223ecc0e68eca870705d44b641d58af6332a016c02d0a9e15140ea86051a46187c217858b0dda15546ac41d5805a187c21783ab075a162c0fa4129806e0b44031402d8c3e43b421783ab0b26162c1d186ed0866153c2a2841502520e0c1de81d5038a00b430e8d2d0c1100b60c78dd91fde3f4c76b8fdd1eda00b4201939b0fd24f520eaccc303a90ef60aa8112871b266404189f282530e8c30f842f0b1604a49b381d58a0e176c5dd41298c3e10bc37685550aa21514094867f18560752094c3a30c3e10bc1d6803700c6165c2c98d030aaa43b41d5820502c605542c58545071a43fc28381290ab90e369c784db0a0e32621c1c61f0a9e17c4a1d90ec86c35644953400980560e343ef877f001217621a6c02b2bbe0474004c00901ad0cee30381df03462c2c04b432d8af60bf40139376863f0034a69431397ae1464511422f8bde21f2065d4012a35026e030809b0bf24dda04dc09b0a420184117874d0bfa003406586390c2e0c9421d882d1bad032e04d87130bf2148437d870d00c21d34065416983b6079ca58409b9c4a026c3a685fd001a0714117806106260c7c31c8455020a17e42f9816913760b141688b87130e153443f861c863f189c318861709d22cfc21d8fbb1bae3f84b1d8f448627074c04dc061045e17e42f985fd001a004c18f83130c620cb419d872901361bf437a86db0d7e498c0ed8d2d12d6165c5d2872516fe2ad219dc3130c6217cc3a6800d0026076c0cc81e70e4e32ec33d837d09710cb63a6923286271d340068313064b18e430b84e8863f004c49a867707050c4e1178061062617e43a685fd001a004c49c89450ce62cfc5df94c7105a0cec5cf43138e9a003431c8f990c2e10ea182c14508de0bfe0c782450d4e2e42140c1410e3908be2fe822f012e14845f487390e9a00349d88638845f17f404b85210bf217cc3a6800d002608bc31886150c2e19ec0b4812b0262018408c93e7087613a43708d04845f17f404b8521034617e42f9874d002601849f396591c4a12dc404862a843f1a64437410184ee04020fcc15d02aa04ea0b6d32312d905a6009867b043d051e2678e650e42476a09cccff092633ba097d2b90459037601980dd22da0e42078c22f08fd039e0ba801300ba015c07b812f12d903967f7848b1fd102be05784a709423fb2057ce5709323962048c32501222cd45608305165502463748ab106260c7c5904075804e01d4363809107aa05d407d81631d6e02bc3588436815f1164048c09100c201d40ba967f07721a940ad8f991fc23b4c72a87370062038c93d8f450afe4672048c06100ea004c0ba80fb00ba039475b967f154e024466185ec8123351c544407582ea59fc03083b9003a16f403a86bd01f6506c1ef83dd07ae0174627802716a6024412f92c50e220d02048c0e501ce004c515843c80eb01d40ba967f0f760f7c1ee83d7012223e421a83b90e7637045a940918026017402b893f02ea59fc1dc801d023203dc020873919be10d424794d719d6092c42e80f080eb05d4030815d02d2037c022958f000100760ba8355021259fc03a801d08d203ec2ee80452b1e) (q (ReplayFast.packedGroup 6 0x1943cc8f4722e21d0406d84a11a01035e00580130c960934178862510ce109421840c384ba465413e819b024101e60058a89033a001c6c882030096556c35a86bb0d4a07f4a7983d129f603dc07c80130f56094403c82f5021a045412e80d70cea220463884eb2936030c184876103920392061cf4d1a76030a06bc00b07a2097454482cf2ab61aec35294fb002609f406b84850cf219c4a4d8a6d090604840cd80c31e9904864f38b0281873d0c79d8f47078a030a06bc3d129f602ecb22876101ca072469d4007801607f4a798a8901f2001caad82cf1b22035c395822710d61eac23981a900960c3a06bc00b038a2a2400382cf2ab61ad435d81fd29e6004c433823110020dec0ae80d70cee1e042cc81210c4a04a4951824d0353283c119832882430714661822d1511035ea7983d129f6035ca8f84871a02128424d825d16ad035ea7983d129f634ac3fc8121093a28ca003c5790016001c0fe8a89038a004c06b864b267e240493587030dee1c2c16940d7800e07f4a7983d115120714009825d01ae16944a981f7256632242908a0281af53cc1e8825d25a2071454480f701f2004c00091db24d620346e08723095e53ac118845b02ba017406781a8800f07f403894fb07a234ac24e94f3024208645b5802b04423404141841126e21f5c3ef879d0efe1da400180d7069a09c412e8007017a343475a864b049a09ec0d54221838a2a240a08b6b07a234aca79812101f2004c01c857d035200644498d7f29d506a64ab81a90e621c8c32583710fe907f6108800b15120674b1e85e70016088454481c5033a0804171825903fa08ec39083690fe907f6005822115120964340819d04020b8c96880f901ee092c0ae8225096612bc067895700ba00dc1f781fc84b3002c0e28a89033a080417192d101f203dc12580430442004c197833505a6169497683b70afa07f6a6781fc8477002c0e28a8901ee03e4112819d05d603441bd824b044208ec1e886810cfe15942be8d01096e09641a492ed058207f428994ce84b3002c0ae8119027600dc25e886307721aca125c00b044a08c4424422180162a240ce80f701f21aec35a8d91042205841128221046107f60cf81fd0002096211dc3d129f6121424e94431a5507f6005819f03fa071454480f700260b4c3fa93190d360eb20fec00b151203e432582e3049637e412782c905820a3c11380bd09c60f4433f83430d0215942be8119090a152c680419f838a2a24a7d80f7033e18940fe82390b0a0b8c12484cf059239ac3658d870d9a072476e8ecf1daa1a9c5e841fd833e2dac07e823b04222a2407b80f903f908ee0f5823a833f4b440e28a8901ee03e402b805d033e02f423c81eb05c6089407e824707b6107c2034247878e18e4123836e88f32a2407b80f9004e07f611281fc880f0f4468094d7235d0f1e1e3875687a3318c72d43c781fa37021b2c0131949067e005819e86b3002c3ba43578bca29f461e4355991e04642a5435382ea251a193c9350647000416943218822047c004414f801615d4006870d2c6652dc2f1814f1b8d0c6e98085f1078d0c66005803703ba4ba41e8845485ef0f4c11642b986462ad4596831d13e50586005816084fb09f415c8b1906422c7a15cc32706322dd213ec9ff13da0c6c502426f92121e1212ac9ad0e7a2792119c1eb05ee0574119421b90b20ae20f1cfe11f323f8c6418e5483973f842c08fc482f305e422e4199838a2e54544416589ae365209bc5cd2361037601393668017317c64280dd19ae04dc67f939319a60984005857d02ca0d5c39a835303321a9467982d306ca018426784d88333317c64280dd19ae04dc67f939319a609840cc86bd16c9066662f8c85026e33fc9c98cd304c2002c018872719f6536c67983cd276233aa09bccf3026e321462f827700621c9c0e488110f2e109c40a8cef1b264dfc66940dd81ba04de67d934b001503761aa835701ba334c9b780dd19a6317c9bf8cef19fe159c354826f043620dc3cd847919090376393827d0396166c152819906ae32140ed825514a9002e0058cdf005e020406e8727026e335c0e58c8512864f543ca875d095104de66f80dd2a9230d43938c85039200d44a193d50f321f742538ceb026e189c37c41378e4e037466f85690b3632140e487c50f2a1d7429595dc81bb55240f1813701ba337c1aa8359186a101c67393a1042d078e09b8cfb0016337c203840d19ce458c675413781ba33641aa83530ede04da09cc05500b600a206eccfb01ba002c66f840d19d618d425640dd8016020462f80dd19a6078c66f40dd99be0d541a9937f272633bc09c8cff018215b488a87db102a12d406e934f29a912d613b8c8483c732144a1826103c635aa256ccdf0822101c67b8ce70e261832254cc7f19e5129e2b488b889371a04b06955b017600749b743658962511a0e8ca37142e27544bb8a210b561d1c0b981d083c7078c66f41d186ca074224cc0bd0051124e006951a80c701241e98062892312a4541414da28e1ecc0a6448d9f223b2c1358e4c891716041e285b0887f148428f94ac884f1e6401882770ef9102e006876c819317ec06443d98e6a169a10fc55f043d01ce2e6807284731cc411c43d18e6213220a8c69d09a1029e0539140818b054406243b38e5e109a1c6c5fb0a610d1e0e08551030a) (ReplayFast.packedGroup 6 0x1822066c02703a9031e00582f8818717d42fd8619002607ac91d912d02ba06c42b188ed0c9e244204ec5e7012b14543044079801605d43a9406b835e255a032c00d23e9018e074877a809b165436440458bf617d43a8800d0026238a015c44525ad00260058185115e0c9c06840078af2061432594a30ac61bd438081e68007002c00180071ee23d340e28a8929f603dc07c801300123f0401c8063276215ec7e594eb078200ac0358fd726ce0cb44a68057004e473c4a581d528ce2522015c00b000e00247e093b129d6071454494fb0072018c7e583c10af6000c7b88f4d01ee03e49bb91cf004e1dd45b5860b081e3f5c69581d50a362532004ca89038a0e1411683e3001200ac695804b16d61044022404b8016085425e40458e8a53ec1e884a1000e3b6c01883910fbe1da40018f7116d6091490588988057002c0e28a89070a08b41f180090c4a53ec1e884a1000e3b6c00180132ae61c4c122802b284235ac7fb8cdd0af202541d9864b294623c4433402b801607145448385045a0f8c004957316d6001c07b80f9081a53441ab94ea801353ec1e880071db6000ca7994cd04e2162408c811d22522daa003c00307a22a24a7d804516d600ac02680651a020a0c1e5838f0fb62014116800700121034a75809d0d4a1a9c03c804b042e1c3464487d2813b0f2c27084c108ba189c664857f0b0616049c48f42800f07140328a8929f60f44001804516d601346808283045a0f2c00380f9298a34ac08f8321092a152c102820910fe3b5405f8ec7225e195416482c10ec60d2471281d080130194a7d83d1000601145b5804d1a020f2c015800700120814104887f1d6a1c4c03c85831992189c303400980ca2a24a7d83d1000601145b5804d1a020a0c1e5802b071e1f7c3cd87690efe1f5c3f5800700120d3408c94e90e2601e404e804b104e3ad42c18cc90c4e1a7a04ec713012a189c0008cc91a6614f416a8a1e812b002c03785be80f3071454494fb00ca1c4c00986a50d4e012c2bc933f19121694000869e80cb01145b583d100ca34ac08f93b129d6103c01c801326ce015c1c18a2c80cb00e40e28063008a2dac001800729f6372c02586a7276215eca759377079a009c032820910fe3ad476787130c1607547684065804e18fc5648afc809b0f44a7d84a3094212740258d011b9634aa022c3d129f6011425184a1093a012c68090dd1a5501160058a890f5a00dcb21800b000600dc0e280650c4a3ab48e88045009a0a0c54494fb1a020f2c1e88033071e1f7c3cd87d70eb61faca798007030203e40f08eb51d9e4ef420a8c8d1da2177c8ba837705aa0b5c31d86c31d8d01960058a8929f601140268d0107960f4414194f30f5a00dc0098057005202f406191ae809b002c54487ad27ce009c3cf404580162a243d68045042a1e7a022c00b15121eb401b83d129f603dc0098d0105060f2c02281191bce152c0218498808b002c17c8a88800f3ce40e48ebe800701c400583d116d600ac54494fb000e012c251819d008a000cb1e8211033e4f4c1dc82d526ce33443e68d0080973b746d88ff68007002c0018039038a018c02280071512067407c8013009a4ec49b383b900ae009c014831b018e17ac123400396d60f44a79811d0096001ca7d8d01083e535c1328003079644147fb8edb1a1a1e5c413404d8016179c5b583d129e604740258007038a2a240ce80f701f2051c02693d3040608141c680271cd64ddca67822a809b479c4fd404596d6012c00383d1038a2a24a7d94c500ca53cc08e804d0016067407c8013019a44bc89582c905820bbc8f38b6513e21eac02289730e8e0274014920d00ba00e421c850713e50136005811d005603dc07c814700f20bbc8f3804513f2025401389e5041a343450c8567009902564f980d909aa12ec4fb4079801606749e980270c4a092416486ca80cb002c544819d05c608449e9404d9db63b7476a86a7092d012e0058007038a2a240ce94fb1b0e09cc36681c923f2012c0cf963c809700dc1078094800f002c0e28a89033a0f44a7d81fd29e6001c025804d04e2097476d91f900ca4bdc03c40c38016071454494fb07a2128401b82711db647e407b80f906a901e600580f91586009ca51804501b2188a032c00b0c96067407b80f903fe07ec2488c8905de010c93582d30e5a017401b92a3057101361e8806500620132032c00b000e2a240ce92f5000e012c76d806503fa53cc1e894fb25ee009c5b5811d26ce340425083cb04c901962d18b64809b002c00381fd038a2a240ce94fb01f201e402682830072018c9d892f70f1a229ca758915004e0fac6a28a22809b01340e481fd29e60f440e294fb032e1e4c3cc875b22e21f742ea8d2b00ca00e4031857d09660e649ae86d11f963f5c1dc93db29d501961e894fb1a0212842c48cc701b60474a6780bd23c62daa026c00b0096001c0fe94f3151206741e894fb1d6a3d34018856b04e201e40cb879922e217540328d2b017a02fc0608f3b1e8e192c1278239095e1a0417882ef01e21c0c06887ab085a013203cc20525e901961e88eb504e200c4a7d85d501b6035469584a11b7a43747a0404b8016001c0fe94f3038a2a240ce83d129f603dc07c955b059e36440b08203040a0b54025807902ba188406b825d232a030c75a8f4d1e7600c42b58197017e))))) (q (q (q (ReplayFast.packedGroup 6 0x802033c11104e6068c094851f0a424ae403381df16ae12048d340678252148495c87070df6044416e827322ca17cc2fc801d00ce3e8c7258f9309562d5a033c013045a0b4c5308067115e02cc001412982220b7400987f9234200dc03c412584e62afa088c0930bfa06440098623004e17dc2ff95c908ba35b40f140f3801a09ba076ced31caa0ea47f140c78416176c1a78aca800f18c43918113000d01465e38be3089226e2007c0070bca009c0ea892b001e0f8402492e900260174602921b01e5003e2f2802703aa08b44958c9500260f8400780c7026a148c02e873301f60fc402840c78a52003e2f28027018e4fb40ea892b07c203b400740f3a4be0d22076c5e50a3a2eb488b83a101d9003e2f280271256001c92f80270691001e2f2861707ea03cc2778007019a18bc30a86170e620442003c5e50c2e0fd407984ef290a2e4c1fc862f0e62001c06381d509d2003c16b821a800f185ca42862f0e62001c007d43f07c5001e30b9485001e17ec1cb8615002608142f28b9307f218bc30c84e907c60b5ca58843b03b636d4003892c81e7185ca428017001e17948a283f907ea18bc30a872b002613fcb1c8129203a04942fd8925072e2cfc89d8617290a003c0794125825204920a5c7fb02ae0912094c1290026185439585e50c2e0fd41fc84ff2c72451487b862f004e07541168b3f02961fec3478245028a055e3548b79298d052e42c8aea8253185c2f283f90c5e004c30a872b07ea13fcb1c9400824b179430b914521ee18bc0ea8b3f09d22b7c21d868e8227179400985f90e261c3c1de86170c2a18bc47883f5290a0fe48a28c271052087ca33800f002e0a248e78b3f01e713a48e795bf29de2ee2063c5791c2902a61898bba81472f5c4d48a2317462b843a185530296068200ec00d003901de2f9840a803b01dc00e8782811b067c3044077803a0d342bc875100261af40468077022a009c10982152a3625148bb83810c2a19c43248c8d014603cc05480c72b9e2eec294830d0f95031e30a801306822e5461b40a9859a0b1c1a093ef186d02363a886b5033e1af42bc80130cde23c410c4077869a1d4435a819f0ebd00769d881290c620d340d58751003a08b435a81fb0dea031c4658175057101360468306803b00041a68071025218d431881ab0af21d4400980a9006e553c02680030ab2556c0ab8925012e068c03b8175003a044ca6782470442274c5fc8485088d013609486350ea2013491540a98ea243c489680a9024904a600981290bea0b442054129a762068c16e8631006e01c473e8777045a04a21a6c045019618d416e834d02521b1a1a6c34d019618d411686c6869b4ec4065c00d01950d065c28a0717150c1e00983d5006e2374894830708a90cfe20d8454865f1c340e3432d879615a41c743278c6e1c1c303427d8c625152117c21d045e13d436e84f10b2e0dd413e43218c522d5a18dc3df08b904861da842902410c560bd92a6861f05d402b805d06b20d4a184c11d2afd0156009805b00aa01e2183c0130846012403c42f98442238a17ac0eb0ef50bc62fc85f304310bbe915800285d70d6c7bc831d082d07f602781fc85c722bc05b40a1933a2d645988f5f1699002e00580a085af002c3d5429780160a5a117c00b045d039e00580e685ab002c18342cf80161eb212dc00b04b50b0e00585408227002c08942bd80160e6a15cc00b0c8d0aa600586ee80cf002c03341258016049214ec00b0cd50a3e005865a84fb002c1b9427180161412137c00b1a490966005878a84af002c34541dd80160772093c00b024d094600588b08497002c73342478016113a121c00b14f908f600582a88477002c3f8423980163192119c00b081108ae00588f2844f002c41c422580162772110c00b118d0876005887c8433002c634420f801622da106c00b0dfd082600588fe8407002c46141ff801622fa0fec00b113d07ee005886683ef002c3b941eb80161f420f0c00b0f85013e005804e83a3002c41241c98016110a0d7c00b0a6d0676005819c8357002c29a41a9801614ca0cfc00b0a21065e0058508830b002c229418180160e720bdc00b07150586005837c828f002c1bd412180161ef208fc00b05390476005817a81a3002c06840418016010208ac02727cd040e583821d133901a600588fa8047008c16486972ca6556c009802304ae1d2c8d180690e96468c00982430db6242417040238016556c8d186970026008c32581030b1a15d435c881282070474081960d01223934164827b0d4a3e447d98ecb0746123408a40238592008c36340698016075c312824f073a2e5403440238206583408e8091234644ac71c82c90d4a2e947d78fb51d963eb42b784890c7a19a441a87dd269632f47d2850f006a008a08ed1a30486556c1648013023a164413785e10af2158a08ec2c9023a45f417087510c0d04768d182430206556c009858d0ae6158c42d927302ba25840b3410385921a5c08196530586047a081cc4f23460484325810306820cfc12787110239040e34b81210d72556c2c691a30c96004c2ba856301d20b2400e88ad02060d24170825703ae51ba090c2c90d2e18b4362874b023f0d2400e8340823b05d43b34115857a00c411e410d8796591a078c9fd13ca039662a831481b32e1444b40d78e52221a06ac5e7004e) (ReplayFast.packedGroup 6 0x22e3a8861900260bc405281250a9e179c6c0808b05a2049a052c12b0c32004c3a880c90d8e34440a3867912ba1a5c0aa80a511ee042a064c12b0c32546c3a880130192089466682d1021504be7d783cb1f4904ae009861905e232543a880130a9e102c34986192a36009c22a92d1015a165c0c682d68253018422a4127ab9a1b1a092c01305e2546c3a8840b01920be2091c3d5067d01a60348606823b1c04068411190520a6a085c7510116179c4a888e28207194ca4181fc8203180443440fb824628b2076cbe30cca2fd2070c71504821172063cd57037502ce1a38002814317f40344093815e393c24e8fbc8103026c9f64043808610da035c70f267d01a6003809680cf02dc12b818080cb009c0cf94f900d100ee0f381be8023004c478400780ce01940ba80070e1e1c3401d8011234205ec3cf822d07cd019e0ba80070e1e1c348d080fa80cb001c387870d0281012e37a87010552092a01dc0070e1e1c343fc91a100a900ae070825d035a38a200dc05b01ee0d62008c0930322004c31185f70bfe0b542fe80272b92024c22e81910c463e6400380130882459428382aa800f00ac0088007067a016c1b240118076148428f801b000e00ac374811900961c4c37d870703be2e946128b5700ca10fc23d848125e6261c88e8011003e00640d191d72b5a07cc06381b908b901968d393b101d9012e003802b007614840258137020d012e39d82f28077001c01d800d020d00ee003801b0e7600ec931802b038a046403282fd00c24f9c230845d00950196003801b22ca1cec01d94ef00ca44ac82188eb15762d54815810280cb413c003873b0056071437481190de60ee4226845d00cd00ee94a833525ee050200dc02b0076013c032956b003501960ba803b00560cf402d8177252601aa00dc01b02ea00ec3c7401b80ca02cc01d8177060201948fd8007005607148b28119009e02042d7801b0e7653bc89588eb0141006e0bb83010e6202042d7873b209e53bc6e0801b01420ee498e945708b6078a059c175007600ac878815d02c604ec02d835880cb05d401d85e71a7a0f9409f403b807602cc3a68064816700ec080843301661c4c290851f000e1ba408c843d04d23f3c08586eb034603b40ef848082172ae455b41018a3e360c8fd83f6816700ac003805b0e260d9201dc02b007617f42bb403b8056018422e810508a9001e01d800700561c4c027d2c502ea04ec0ae80548077001c46f896f00aa00aa003c007009e00ac0e2916502d600ec0598709234209cc0ba813d02f6042c3cf9391020100ee027800722ca05ac37481190a3e148438981a303be00ec240845d2b9203b2059c04f000e45940b5802b038a02cc3b891c3033e4e441398351020308b4a77845d08c2145c07340b3809e001c8b2816b0dd2046437e813102020344059857b0f3e05ec14980eb024d0406027800722ca05ac79b804f000e45940b586e9023202ce11680b281cf3f8c72a8fbb02023b4a059c45d06765724033cf871fc639540c18fba800f013c01580130e9a17f42fc85f3013600340d1812f2572019c05986fd01ce18c400383250a2e2eea073c21d05c60d9ca778320816700ac04d92b90bfa068c3a691650ee205dc8e19391047e09e48d3850080cf00ac04d92b9025e17f400685f90e9a1c4c03383bd06320742033c6170c6218649f58325087614b2027c2d10055012e6bb868f1fc63b4c6eb8fcf0ade0c2a015c02b0096019c38486fd0ae6047c02785d300ea534a027c00d0055012e0158067066a004c8b2804b0e121bf42b985870612047414791b90b49012e015804b269625d2025c02b270208b2015c0670e1200ac0948067066a04440ba80e9016500ae027804b02520494033833517220914657871304da05d4641813b0ff60574073818f154600aca0b404f809604a40928067066a04440098003026a013c9fc82450e26011c1368b95070601742d4404f824a04a400181350096019c088804f0d2e0a4414c8b6502ea052c19a80b2809f04440338335024a04a40258003009e08340688d2d258a1b5c100819d053d013e14a818101a234b400f92ae809704a40338111026204ac0258157009e5374114859e82af055c0888067066a04a4098804b0256004c37e8d3d04a2089c11c83d923f610f422c815a82af04a408880670262012c530813581fa0a2c39d404b8006298407e873b051a05ec3cf822d009504a6033811122ca04a4398872b026a04c409581fd0006298439d82d3003a01a209ac0670e2604a4395817d00ce000c0ba813b290607b2094c067066a04440d486fd044e03f4094800314c104a65c4859503822bfc4524125824a03f403383352256055c0338335225604d4088916502520abc56b41298222019c18083352256265409a812502e606843e487bf055e04a20d0c35d0566292a09ac067066a0c040889165116a06844cb898d13160d7c09a87c9046a44ac3df9043226e264a0d0c067066a0c04088916515b22b3c57e81730e8e0d8c09a87c9046a44ac3df9043226e2be20abccb9234d04d607e812482530cd45668301046a44ac89b904315e104960888abe80cf019c088812480cf019c152811122ca05d409a81290346147c29087072572055c53382a7017211f20abc0e9006e0772033c11102ea019c09ac96f10fe479c059c5e70586)) (q (ReplayFast.packedGroup 6 0x420c2c085670b5a207c40e879b102a39346c990031e0600dc13a86cf0cce00cc0e286e9008e3254580409fa7620f4c0a4843d003d012e4e596830a0607542f281b7180a11c44674043804e0864301403790561b1c18140339c224202018c0490085008e058825f006e1cca00fc04b006200cc0738fe3004615f400f80b50e6e1c3c7cc933f0d76027c001828b01f2040a04fc0e71fc6008c2be804b003e02d4387933f0d4a027c2588fdb090a00cc7f08ed30ad600c47ee8cc31bee3f148bf95950915007e72a80e71fc6008c04f84b11fb6030424280331fc23b4c2b5935b01ce3f8c011809f09663f7c2588fdb0096192c01880331fba056c0018cc30516295c0238e0d16023f1406386e7003e153c26183fd16ba139c7e7404b9f0e012c04fc0e71fc64d1c011404b9caa3b4c13080bf0062008c0738fe31fba12142588fdb19863f143ff8cb2806300cc7f080e71fc6008c2be8e551fba071402580c51e8a3b4c0188395271e0ee47e2809f1f0e098440880e30f261d6c0b2839e813f012c01180e71fc615f401980c5072a0ee472a8ed300623d147f092ef013e1a9405a94da818b3b4c72a8031009607140198fe101ce3f8c011857d1fba0e549c781d30772072c7cc86ad04d649ea04fc64b28e5012e72a80e71fc6008c2588fdb018212140e280331fc2012c1dc83d30026027c76981d30ad61f547cc409f9fba039c7f1802309623f6c7e284c31caa03042598fdf090a00cc7f0857d1e8a0de413185b30c961f943ad827b0ffa206423284630a761394273848b1f9e1a94617847f018a32249b7870f2319012e0738fe30672008a019d34b00473b4c0738fe3021a15d472a8fbb00660b647ee804b1f321cdc08e910501b61ebc05f8fdb1f0e44bc01183b9162259a465e84c70542075c0b540239caa0b647dd803300963e6439b810d01ce3f8c2ba8ed3023a441406d80bf1f0e3f743d78fdb225e53f49d38205038a2d142c68023001a174a025ced3021a004c0738fe30aea0b647dd8e550d7a076406485431f0e012c04f40c987720324588411d8f2e1f6c2b08cc7038a2d141dc816a821b141c16c8fbb1caa3b4c08685431f0d04360868ed31f760b647ee8e5500663f8419687d90eba1f7c3cd850701ce3f8c325811d1e8a000c3a788110d4a45bc05a411d83a60a2c52b8d470c49039e0738157026e3eec769856f1caa09dc08e8507000608dca708f870ab63f6a08ec157026e3eec769856f1caa09dc7ee84a30cb204746da8265040a046404b8dd7045a20b208ec0e7038a04dc1dc8b110b160c7a073c157026e3eec72a8ed304ee3f74251865901ce4e9c08e83b916220764b3e8b3f001a09c20abc1371f763b4c72a8fdd09463e6408686ab02ae1b3c3f187991622201c65e84c109bd055e72a8f991da63f7425186ab026e3eec13b810d038a2d143dd827b001a055c3ef87650f360aec4138205004631620abc58d198e0ee4a6941379da615bc72a827700623f742518659026e4d2c7f086a702ae330c6fb84970c863f6c2ad8f87017e0dac6c941579caa3b4c13b8b650ade3f7425181c5058e1b3c3cb8427102a3f6c9a1962c826f19649a58106823f04dc7bc411d9f763f8472a8fe31b3a0474a6093a6821b056c0868e54823b166c7dd811d03a6453c28382371f0d04762cd80031e8a3eec2c185071fba129435384dc8193162c064410d9f323b4c7dd8fe1021a3f72070c6f50239021e042808713c902e60ab80b90e2602c4233811f0e0e1bec38680e102ae009c08f95c91f31055e08f80b902ae1c34363800702f620b404b880b13562f645df844b08ba37a20bdc70d01721b1c08f824082ef28b44eb89e4823f17f40ab8007012e047c4168dce823f047c389870d017202c403b870707b605da08fc7130e1a02e405880770e0e047c0bbc6391f32216430b8144823f047c31d870d0bfa001c04b80b902ae1c1c374863102c2246c7c98fa31b9e2164331411f8e1a17f400380970172055c65d857f1f3a189c7d08f931f46373c42c849f005e332205cc00d02ee088c0bb80650e0e1bec08f85730e2602c438685cf11f202e464382e10bce17949a5919d197a0eea0bbc00d08ba1ba4386871302ae1c1c37d811f0ae60324352934b02ee0034ae441779c96412c8168e7129ed055e38386fb077205dc0bd857302ad05ee1dc817b0bfe06349bb8182831b05ec1dc8f9d031a4ec46b9418d8df61c4c38381af15f6063434c9388831b17f40c2842108ad05ee1dc817b26ce060e7ce9049179e0f34819417b82ee0ee438980b10a5e17e431885f3014206141e78f9d12c618720bbc177077205ec31a845c82f71c3447c83b902f6489438386fb023e15cc38980b1030a078434a8f9d0bca07bc621417b87724d9c28d870707721c347ce88f90172003422e83b905ca310a0bbc70d0d8d05ae006834a82af047c064414b82820a143a44149804e0bf479b842e828f224427d84ff02ba460c411413f87e62a9209ed3770a8a4e2209dc60508b21794877413785d60c4207dc40501f5019601381c7065e042c28a8469064e019434b86950276001c09b413b86361b1a09bc0270c0a179413e81c70df6077c193912508b2004c116841d04b62a840ae814907260cda095c007038d049e5d281e916c9042e11181c6819300342e8408b801a022a052c0df0461) (q (ReplayFast.packedGroup 6 0x2404d805f239d023605882e7011a007a053c14301c10236058822d05ce10f417b8148811705c4340407b8aa206d408e406f812e535c12a8dd880970b2c004c00900f60b9c22e40318c62007a004c009045a4ec403d402b825e3eca004c04b021a00249b383e70002012c30b802b003e145431b8031033e074406880950126256c003965909f100c60258009003e18dc28a806f00261ca401882c905d20a4435085f300062a8c41f403182fa000c545402b8c2e00249b3800100de012c009801f299e145431b841b0092108c16b802b05a62b54178808c8057167420c819f01a2466c304400980de0814013838d0bfa17d4062817908aa18dc015800300124d9c31285b51a1e00c40bb8203064609ec2ae887916ca16ac7c68ff71cb6214c7f74031871a17d40048729000217f400e82c914e221a408080a9014e5874ae59133068500ae015808b018a18dc1c680130bea009c0bc8323115e0ba42fe820308aa4d9c1f186252c3a00c44948177016e23542e19298816f59d4176408b818a18dc01381790bfa080c9b394ef097e2a7a015c0c5008a06ac04585f500de009c0bc8637071a004c49a80d10592000422a8625267202dc655842305ae29840ab802a818b011c037c00d04de01bc9bc807b803e012e089802701e601ec064804b022608b421c81590c2e001c066815e80f7044c116803900f6012c0628113004e03bc2908c9505dd01ee0898027045a01ec167879e80f7044c11680390096001c089822d0192012c013857b0872004c0669581022e0504074807b01960c12064c04b0256044a03dc3a502d9012e089822d0af6009c21c804b00f6032421e80e7154d032608980270096032430b8159172a000a064c4392c6a497c11383488097044c11680db018a15ec01384390026032417b80390f1a56fc025887f08dd0326670863e818b056c30c8113004e08b42bd843905ee017407b93010192372c0ee846f018a0514b31958105fd032621c81130302056cb31801300ae03e402e80f7004e0d644b680c90459056e0898027045a10e40ad41818226009c11684392c62056e17e8e968227572400681130876056c21c9367030232540c3801307c6596c073418782b606049f693672b9201440c387510cfa535a0c3d5c90876185caa94181ab9210ec30b84392c6d056eae4800d2b9210e402340c781fa1cec10a81a31b0a001c09893ed049a0a3418a4047804e0604013936707c6056c2fd85f50bfa004c0018b95008e546c0a68507040a1dac0638c330516066c98091fb1cd6061c23a8dd4833706fc539855c82b717ec2fa80270302000c5ca80ed02b602d421d41818226007a0bbc71f076631e40c040a98c2e17ec2fa80130592007449a808b2826040405391331aa9028e05480a2824305d421985e51de2072409040bf803e10ec08b80bf00a2372414e416782ba49e20a6c43b003d03be8eb822c81db504c5388d1915b6442a057c85917a9024e05780931f7d03a63878bf1021d02d606f843480eb0c6c00f95c9269608b4ae4805707ae10f418d801300ea03b4ae48061154e0c6c074934b016a03bc97882b711a503beae4831b087a0f5c00985c5004e05dc3024075ab92018418d843d07ae004c03a80ef04fe15cc68b40ed9ade0b7a05ac0b516ed03a60d395c900c22a9c0748b7d01da0ac415692f1189e2ea2076c1a72b92018455380e916fa0c6c21e83d726022c4c0cd859b039e1e843d9828701da2fb407580df242d03b60d395c900c22a9c0748b7d063610f41eb93011626066c0b380ed0d7a1b3461240ed834e57240308aa701d22df418d843d07ae4c0458992f1029a2fca074c1a72b92018402e831b087a0f5c98081670b36556cafa81a101d20b045f989af175205cc589860f240903a698081672ab603a496b801326962c6c8da85c701da3e720d0c1a72b92018418d843d07ae4c040b3955b2bea03a496b8aa700ba004c9a582a503422c6c8da85c701db03b42ba94bb0a05069e18d801e83430c6c00f82a5063610f4ae483d72602059c48740b9817206a20cec747056a2c220bbc5470aae179430840b9849202e412c40fb828203ea044c17713b602220c8c0970801040e6458102831f03f40c6c607003a043a0c1cd971bbe12ac6e940b3838a02ca011c1752356008a0bdc00310b22aa2058c45d016105c62fe842a81af1c7c06b40e593d2039208ec555023904f61e9813c82d7413c3794165a1ea069a0abc6fd06890086010832a829f085c1404137829e301a08ec5451c8d044e4c28a8a811327ac4cd4087810e197c4ed4087810e265c0448978821b115400f4103948e24ea060c1410181039e3b5800281c710f41e9814881b7045404b40ab82e205cc4b94041911a00a402090ec805b02ac214802d076903261948349006500462be864b002103169d8849280f7179430486050e12044a020c07b008103061bf8a2c817f10e4ae49683087502e630c86171cd102d605c81c6813f027c7d740b1ab92007a019c03326cd027e7c886ad1f6500ce9b280330962372c058803927620f4c013809f00963ebc1ee9635028e132c88b801f1f523e9c7d88beb1f5900ce058803926ca4ec41e98027013e012c7d783dd006602d41e18144816b4ec4564809e8097185c0254033813e189c7d7802707a64d941ee83b927621214840906b07d2) (ReplayFast.packedGroup 6 0x9c2bd800927620f4cb1a9557003a56fc040809b25cd0076004936700e64ec4b1a857b01be015c921801d033202cc07080d4803b00249d8801f07a6037c68a815880370d0c1428fb0802f19cc68f400b80ca1172004c02d003a002c003808d001256042bd822d002e00640a640178016001c00e809d001300ac019800b000e00749f68c95011a00bc00b801b006a18dc3188009031e068c033827280130024046800b003a001c64a93ed045a00cc01780170036010400682830c4e071459e8245172232b45ed8485071e1f643ae82ff0a7100d601980170036002c003801d27da3254017822d011a003400f8045167a09145c8803d07922f0c54e40178016001c00e93ed192a00bc1168017005a00240468035007d01160638272806b003414180070c4e07140208ae31f863fdc76e803503261e543ae95dd1e9e04d40e14041801a361c3d183cb14c500fe00e8abe8037002c003801d27da002400d803f034621ea01fc03316ca002c003801d27da3254017808d001a0bfa00dc03316ca002c003801d27da32540178009011a003401f82ff001a0104098801a8083001c9408267299a0244097403f80662d940058007003a4fb464a802f001202340068283045a04640e2816b03161c5caa281831ee63b74ab98207112d00b600e800b000e00b4015822d011a02dc89685e7012a0532016d1fb0bce00740058007012a002401f802b045a0104005402ba6ce0184004401d803a009c015401d808a002c016801d009a00b4022801d0846002c004896f00a901160138215008900760058013009600740a991ab11b9012e04685f50016185c0b3808f2545007604685f50016185c0b392a3071a009c04683970bea004c0168637057e002c30b816700120034ae78007038a084c00e820324fa107c10280070232004c099823b0486223402584852976059444a80d90d962194acf9430809702f420f852309b65714330804b10ca0654a18404b970a3a9a016c08d0c2e002c2fa8027000e004c249804b022a0854047802d085e10d40b38503227a15c40aa81630a3a4e2c05f80cf0c96315a016c00b004e012c0478215011a00240069635000e004c024893f24fa00b407b815100a22492022c04b0016001c0468059044248940048637071a17d4198800d0c2e004c02282c502ea013c05c8523045e136c31482f280b3023406e84850012002c00b804b0c6e17d4198800d0c2e001c00981c505a20b140ba885100b603dc10180b9070601e45d68243083e223423680fd0d962d24269959f1b6d01462358c5d099d012e046803d00120034448800b00a2012c1d5802d805a03dc02a4051801602340ba86170926001c14e95cb10a24da491280be809702340098925001617d41c68017000e00241da8ad101d601540fc94810a4611d45b4404182424c0201ec00b007a4b341f680ad021207aa01ec08d0c2e124c004800d24be58d444880170016001c009801926ce043c64a82c502ea016c1a980f700824f2c89794bb22f60ed405f40198bce17c4a1d95a4802f006400b801302720022017c01325ce089408d402b88aa0532005c02b01ba0024005802f090a023401585fd071a009c102800d038a007c283804b171625941088117092651ec01e82c51d01012e04685fd001a045c92f400b801600ce16880088017023401585fd005e0e34005803328f500fe0d892d080670374015400b8056037400482c50596023431b802b0bfa18c4101802f090a0814009800d054a08240bf84bb124a117c00581d30aba03f41c494cf16ca048c0d78deb09e20794516400b80120b1404686370bfa18c4101817f0596009c102800d042a084c6b780f9112a12ec1048485001600fc46a84f3041e283c36583be805f00ac0178033011a17f41108027244a535a019c08d005e18c401585f5001a0494046802b17c600bc31b84390bfa009c152804b006601640288bcd14422e845ed885e80b326fc4bb89a3137a52ac42f4051811a00ac2fe8103005e10e40468637009600cc01585fd01762f8c00482a500be01640448085010e01bc0ce8b1510be0142044ca39142e1bc40b9949c810f02ec0428c7300df0a945d982c50e7e2dbc425884d0d1a20ec3f78ac70d5e0f2c209405f811a00ac5f185fd001228dc5d88c1f02de02143a1923124822e640618b1480b302340158be30bfa002432e8bb314721d1c0429241033a2c54028c0ff01862e6a019c08d005617f405d8be300120a945b28b3116b626744fb874701561464042924111b248c4a1c80c3164d00be0158027011a48942fe800905a2022c294810329de01442c7402b811a00cc015874d005e017c1de402f811a004c01585f90be6002404d8033244a025c31880a705a2003401782551bba377c0378da91b12365a017c08d002600ac2fc85f30012026c0199225012e18c405382d1030620b4044802f1cba034c51683871f8500be04480870cbe263c575402b80120b2c01793b1011a00bc1948349087200cc006802b014500be02c809701520ca41a48009011a003431381c5003e3e947d98dd1005e0f2420681d3198a3cfa054c033011a100c02fc617029901669b3803380120b2c11683db045a02a404680db0af600240069635016e0f4c02c805f10ea03541a4887f13ca004c01980e50c361e1a05bc1d3001102a6116808d0af6)))) (q (q (ReplayFast.packedGroup 5 0x3efc7f68ed91f3e591c72c401b992a21b4ac0800902fa48ac0c480631cfa02640128d431476006a00cc0190772001400693672981006631a93b1000a533a007c027021900160198007006600c400c8005001e008c22883610545008e0028c95004607c2019c023000a00cc64a81f1000a00640198023001e0034004845113960db40fa80350af2049a01ac019004600cc09e800d08a2003c004836d000a325404b83b901aa18242f295a502ba133407885db091a0e8c5de403380621d3400c800d07aa18e2018c023009258aa011c019000a003c0068013001222ac1d383a1004608ac0189589000e05142378e1f013e0c5c18e89fa8047002400688ab000a003c9f680230cfa00cc1b681268067002417a402380320e84004800d115600140078023222e0db4075806107aa0f4c18781b30a4e064407d82530181008e00c800d24aa0f54b1a4019800a003c0068009003259f41b6825f004622ac01981270d025114973403380460064312900f1986012400985f90e9a17cc0ff86d92cb2065c6ea4023801e002400280192cfa097c1b6900f1986012400680132712164c64a823d030a07fc13c965929de047c01b4019801a002401183af0c2e00cca1486a100f6442c00c896b006900ce68c803e8033002401183af001a00140d28019001e004c03d910b223a23d432a80330ac61794ad2815d24e6093a019c0090c2e0ef43a6800d11a20db42bc82f5024d008e0078005002600fc2cb8d1915ca36344c18617015a179c11580952b4a4b3403e8617002608ac04a83bd001a58d400480eb05ea4bac86f83fa800b0034004802303b6003401180332c6a17d401385fb002600242cb80531a322b94492861700b600146ea847707fd001692b80f5000a442a019c6370c6217d401385fb002600cc2cb80531a32249415e86511ba900ce004803d0047002400985f50816003c1b680270bf617f400680ed00062aa401183b1013d003e00680450066011c01980091986012c022800d2c6a007c2838d110002013400190d9009e003c1f1967d14962decb1e87fa801f0024007815901be5692027c619014901362cb8ca2809700cc022800d002600243a680770e1e012414486392cc600bcaf48c6e80670184022800d007e3464019963522f501161ea800d001201240228ad51a21011631b8631008a08f41014045801a01060048106807f002401ec00d03b500ce26284c7001a00242cb8ae50c2e089c01a840300660bd41a44033801217ec01985f5022100d630b80130c6e05840cf8925012900ce00481db0422260a017c1db02f500b6ae4843901c500ae180809101ae0bea00ed36700e6) (q (ReplayFast.packedGroup 4 0x185c05a4001803e0004007845100324d9c0038013001201dc2fe85f30bf218dc30b8005171e006c06881d1044e09e407086d929de12fc16d811f09b6421200dc0190be6007c31b8005002617e40078617171e11449b38007014218d400480770bfa00845a780031546006a010c0190be617e400982e90e52007c31b800f08a218d400485fd020a05a200dd4cf105a376200cc00f0c2e001400c84370012037a00cc00f003e114431a800526ce533c007801f08a217940048013081618dc31a8617040602ba007c01f001e145431b8631001a004c004801903a21ca400d80a100e2025c9538133280a04b41998c9500da0a5c0c6802b006d006e00c8631001e145431b81d1001a004c004801b0be60864386802f02522d3a00dc013001e000400d86310a2a18dc0e88729012a56042f284550026002402e8057292a149c014894b01be01fa00dc5150012001c12f80952b02037c22a85e50042240a00cc019001e04a431b8515276218c4002801308aa017402b801b0bca43dc411911725d202545c786d909fe053c0b08e251805006e0008515276218c400680130012006c2f982190142350c01181f7020d008e05080070c6200140098009000606f42478a6b1b9d006e31b80010a2a4ec4318800d0026002404a8c950bc621b400d8003027e) (ReplayFast.packedGroup 3 0x240e38cfd000e025c00d85db167e179489c80130215006e00f801b002a006400081c7000e025c31f800f1362374c6ec84a11b2d006e0008c1517c6112c4dc4019800202c200ac001004e02c2009c01311c900460098042801f0004016400d800201a2002c607000300440038019001e009c0008439000a002400683e1002a15ec0a2860919122162008c019001e009c0008439000a002404b800d07c258d400a857b0dc600e4237814510b204dc258801d028e004403580e12b02052a00ac00f004e000421c8013001201dc00a4019801e000421c80050c2e5a0c00686390e9a03341f0400f8012000421c80050876))) (q (ReplayFast.packedGroup 2 0x216460b400d801a00241ef86c710b226f451b8af51552020c9618dcf039a3772001c015001e145400c8001046600446a4870100360714125805707aa000c09d803a803700640308a9e802300540008019001e4ec428a800d001600241ef8eb70022179460c4013802a001c002400f803e003c00c80150002) (q (ReplayFast.packedGroup 1 0xc00b8579000e1c3c386800b10b6025c0a7400b800233f2004c00100ea0102001c001001e002c9d880930026006400780150012000c0068b3307be) (ReplayFast.packedGroup 0 0x2a001400a80090002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33203 : (runProg 6 (evenMask 217) (s33203,get4 s33203 0) p33203).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h48 h68 h72 h74 h76 h82 h88 h90 h102 h108 h112 h118
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33203 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3725,Z7577,(R u1 Z3 1)⟩,⟨Z1074,Z5117,Z1074,Z1074⟩,⟨Z1926,Z5822,Z1926,Z1926⟩,⟨(R u118 (R Z2800 u102 102) 118),Z6989,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨Z247,Z4138,Z7715,Z247⟩,⟨Z1356,Z5267,Z1356,Z1356⟩,⟨Z2134,(R Z6168 u74 74),Z2134,Z2134⟩,⟨(R Z3014 u90 90),(R Z7121 u74 74),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u15 Z622 15),Z4468,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1500,(R Z5419 u90 90),Z1500,Z1500⟩,⟨Z2345,(R (R Z6400 u24 24) u88 88),Z2345,Z2345⟩,⟨(R u118 Z3214 118),(R Z7240 u82 82),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4775 u72 72) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5634 u48 48) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2597 49),(R Z6656 u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3451,(R (R Z7489 u24 24) u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,(R Z7638 u108 108),(R u65 Z29 65)⟩,⟨(R Z1154 u24 24),Z5150,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2009,(R (R Z5853 u48 48) u112 112),Z2009,Z2009⟩,⟨(R u127 Z2850 127),Z7026,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4214,Z7755,(R u15 Z309 15)⟩,⟨Z1392,Z5295,Z1392,Z1392⟩,⟨Z2151,(R Z6212 u82 82),Z2151,Z2151⟩,⟨(R u127 Z3063 127),(R Z7157 u74 74),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z690,Z4534,Z690,Z690⟩,⟨Z1516,(R Z5521 u90 90),Z1516,Z1516⟩,⟨Z2393,Z6450,Z2393,Z2393⟩,⟨(R u127 Z3249 127),(R (R Z7267 u82 82) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z925,(R (R (R Z4845 u48 48) u72 72) u112 112),Z925,Z925⟩,⟨Z1796,Z5710,Z1796,Z1796⟩,⟨Z2657,(R Z6894 u74 74),Z2657,Z2657⟩,⟨Z3508,(R (R Z7509 u24 24) u88 88),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3866,(R Z7662 u108 108),(R u1 Z104 1)⟩,⟨Z1273,(R (R Z5189 u48 48) u112 112),Z1273,Z1273⟩,⟨Z2036,Z6064,Z2036,Z2036⟩,⟨(R u49 Z2930 49),(R (R (R Z7068 u24 24) u74 74) u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4278 u102 102),Z7820,(R u1 Z415 1)⟩,⟨(R u76 Z1426 76),(R Z5339 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2189,Z6298,Z2189,Z2189⟩,⟨(R Z3118 u108 108),(R Z7196 u82 82),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R Z722 u74 74),Z4630,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R Z1548 u90 90),(R Z5550 u90 90),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u49 Z2518 49),Z6522,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3266 63),(R (R Z7310 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z967,(R (R (R Z4890 u48 48) u72 72) u112 112),Z967,Z967⟩,⟨Z1823,(R Z5760 u102 102),Z1823,Z1823⟩,⟨Z2684,(R (R Z6932 u24 24) u88 88),Z2684,Z2684⟩,⟨Z3591,(R (R Z7528 u24 24) u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),(R Z3998 u72 72),(R Z7692 u108 108),(R u76 (R u68 Z187 68) 76)⟩,⟨Z1296,(R (R (R Z5231 u48 48) u90 90) u112 112),Z1296,Z1296⟩,⟨Z2084,(R (R (R Z6116 u24 24) u74 74) u88 88),Z2084,Z2084⟩,⟨Z2984,(R Z7098 u74 74),Z2984,Z2984⟩⟩,⟨⟨Z512,(R Z4402 u90 90),Z512,Z512⟩,⟨Z1471,(R (R Z5378 u48 48) u112 112),Z1471,Z1471⟩,⟨(R Z2266 u12 12),(R (R Z6364 u24 24) u88 88),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u127 Z3164 127),(R Z7216 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4708,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1629,(R (R (R Z5577 u48 48) u90 90) u112 112),Z1629,Z1629⟩,⟨(R u113 Z2539 113),(R Z6584 u108 108),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3324,Z7394,Z3324,Z3324⟩⟩,⟨⟨Z1031,(R Z5079 u102 102),Z1031,Z1031⟩,⟨(R Z1865 u108 108),(R Z5797 u102 102),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6971,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3642,(R (R Z7549 u24 24) u88 88),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3735,Z7587,(R u1 Z12 1)⟩,⟨Z1082,Z5128,Z1082,Z1082⟩,⟨Z1933,(R (R Z5832 u48 48) u112 112),Z1933,Z1933⟩,⟨(R u118 (R Z2804 u102 102) 118),Z6994,(R u118 (R Z2804 u102 102) 118),(R u118 (R Z2804 u102 102) 118)⟩⟩,⟨⟨Z267,Z4158,(R Z7726 u108 108),Z267⟩,⟨Z1367,Z5271,Z1367,Z1367⟩,⟨Z2139,(R Z6182 u82 82),Z2139,Z2139⟩,⟨Z3018,(R Z7127 u74 74),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z647 79),Z4484,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1504,(R Z5430 u90 90),Z1504,Z1504⟩,⟨Z2354,Z6412,Z2354,Z2354⟩,⟨(R u118 Z3218 118),(R Z7247 u82 82),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4785 u72 72) u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1733,Z5656,Z1733,Z1733⟩,⟨(R u113 Z2622 113),(R Z6674 u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3458,(R (R (R Z7496 u24 24) u88 88) u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,Z7643,(R u65 Z34 65)⟩,⟨Z1174,(R Z5158 u102 102),Z1174,Z1174⟩,⟨Z2016,(R (R Z5859 u48 48) u112 112),Z2016,Z2016⟩,⟨(R (R Z2881 u24 24) u54 54),(R (R (R (R Z7039 u24 24) u74 74) u82 82) u88 88),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R u79 Z343 79),Z4232,Z7765,(R u79 Z343 79)⟩,⟨Z1396,(R (R Z5308 u48 48) u112 112),Z1396,Z1396⟩,⟨Z2155,(R Z6222 u82 82),Z2155,Z2155⟩,⟨Z3086,(R (R Z7163 u74 74) u108 108),Z3086,Z3086⟩⟩,⟨⟨Z695,Z4546,Z695,Z695⟩,⟨Z1520,(R (R (R Z5528 u48 48) u90 90) u112 112),Z1520,Z1520⟩,⟨(R (R Z2400 u102 102) u112 112),Z6466,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u127 Z3253 127),(R (R Z7278 u82 82) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z941,(R (R (R Z4864 u48 48) u72 72) u112 112),Z941,Z941⟩,⟨Z1800,(R (R (R Z5721 u48 48) u102 102) u112 112),Z1800,Z1800⟩,⟨Z2666,(R (R (R Z6903 u24 24) u82 82) u88 88),Z2666,Z2666⟩,⟨Z3538,(R (R Z7514 u24 24) u88 88),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3875,Z7670,(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1282 u90 90),(R Z5199 u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2043,Z6078,Z2043,Z2043⟩,⟨(R u113 Z2946 113),(R (R (R Z7082 u24 24) u74 74) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4306,Z7827,(R u65 Z449 65)⟩,⟨(R u76 Z1430 76),Z5352,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2235,Z6320,Z2235,Z2235⟩,⟨(R Z3122 u108 108),(R (R (R Z7203 u24 24) u82 82) u88 88),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z731 15),Z4646,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1552 u90 90),(R (R (R (R Z5555 u48 48) u90 90) u102 102) u112 112),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u113 Z2527 113),Z6538,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3273 63),(R (R (R Z7315 u24 24) u88 88) u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z974,(R (R (R Z4900 u48 48) u72 72) u112 112),Z974,Z974⟩,⟨Z1830,Z5771,Z1830,Z1830⟩,⟨Z2690,(R Z6941 u108 108),Z2690,Z2690⟩,⟨Z3614,(R (R Z7535 u24 24) u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4018 u72 72),Z7697,(R u1 Z201 1)⟩,⟨Z1301,Z5237,Z1301,Z1301⟩,⟨Z2110,(R Z6128 u74 74),Z2110,Z2110⟩,⟨Z2989,(R Z7104 u74 74),Z2989,Z2989⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4420 u90 90),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1481,(R (R (R Z5386 u48 48) u102 102) u112 112),Z1481,Z1481⟩,⟨Z2312,(R (R Z6372 u24 24) u88 88),Z2312,Z2312⟩,⟨Z3177,(R Z7221 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4716 u48 48) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1645,Z5591,Z1645,Z1645⟩,⟨(R u49 Z2544 49),Z6608,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3380,(R (R Z7401 u24 24) u88 88),Z3380,Z3380⟩⟩,⟨⟨Z1048,(R Z5093 u102 102),Z1048,Z1048⟩,⟨Z1879,(R Z5801 u102 102),Z1879,Z1879⟩,⟨(R u113 Z2738 113),Z6975,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3661,(R (R Z7554 u24 24) u88 88),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R Z7600 u108 108),(R u65 Z21 65)⟩,⟨(R u118 Z1111 118),Z5137,(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨Z1942,(R (R Z5839 u48 48) u112 112),Z1942,Z1942⟩,⟨(R u63 Z2826 63),Z7000,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4176 u48 48) u112 112),Z7740,(R Z294 u72 72)⟩,⟨Z1376,Z5276,Z1376,Z1376⟩,⟨Z2143,(R Z6190 u82 82),Z2143,Z2143⟩,⟨(R u127 Z3045 127),(R Z7133 u74 74),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4498 u48 48) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1508,(R (R Z5469 u48 48) u112 112),Z1508,Z1508⟩,⟨Z2358,Z6426,Z2358,Z2358⟩,⟨Z3222,(R (R Z7252 u82 82) u108 108),Z3222,Z3222⟩⟩,⟨⟨Z886,(R Z4792 u72 72),Z886,Z886⟩,⟨Z1737,(R (R Z5668 u48 48) u112 112),Z1737,Z1737⟩,⟨(R u113 Z2633 113),(R Z6688 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3467,(R (R Z7501 u24 24) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3843,Z7648,(R u1 Z43 1)⟩,⟨(R Z1180 u88 88),Z5165,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2025,(R Z6036 u82 82),Z2025,Z2025⟩,⟨(R u118 Z2888 118),(R (R Z7046 u74 74) u82 82),(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),Z4242,(R Z7788 u108 108),(R (R Z374 u4 4) u24 24)⟩,⟨Z1403,(R Z5328 u90 90),Z1403,Z1403⟩,⟨Z2170,Z6244,Z2170,Z2170⟩,⟨Z3094,(R Z7169 u74 74),Z3094,Z3094⟩⟩,⟨⟨Z711,(R Z4590 u102 102),Z711,Z711⟩,⟨Z1534,(R Z5535 u90 90),Z1534,Z1534⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6478,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3257 127),(R (R Z7286 u82 82) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z950,(R (R Z4874 u72 72) u102 102),Z950,Z950⟩,⟨Z1813,Z5736,Z1813,Z1813⟩,⟨Z2671,(R Z6909 u82 82),Z2671,Z2671⟩,⟨Z3566,(R (R Z7518 u24 24) u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3880,(R Z7678 u108 108),(R u65 Z129 65)⟩,⟨Z1287,Z5212,Z1287,Z1287⟩,⟨Z2062,Z6086,Z2062,Z2062⟩,⟨(R u113 Z2955 113),(R (R (R Z7086 u24 24) u74 74) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z476,(R Z4372 u90 90),(R Z7834 u108 108),Z476⟩,⟨(R u76 Z1440 76),Z5362,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R Z2240 u108 108),Z6346,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3128 63),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4668,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5562 u48 48) u90 90) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2531 113),Z6548,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3295 127),Z7321,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R (R Z996 u4 4) u24 24),Z5063,(R (R Z996 u4 4) u24 24),(R (R Z996 u4 4) u24 24)⟩,⟨Z1847,Z5777,Z1847,Z1847⟩,⟨Z2694,(R (R Z6948 u24 24) u88 88),Z2694,Z2694⟩,⟨Z3618,(R (R Z7540 u24 24) u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4038 u72 72),Z7705,(R u65 Z226 65)⟩,⟨Z1305,Z5245,Z1305,Z1305⟩,⟨Z2116,(R Z6140 u74 74),Z2116,Z2116⟩,⟨Z2994,(R Z7111 u74 74),Z2994,Z2994⟩⟩,⟨⟨(R u79 Z555 79),(R Z4436 u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1491,Z5398,Z1491,Z1491⟩,⟨Z2327,(R (R Z6380 u24 24) u88 88),Z2327,Z2327⟩,⟨(R Z3202 u54 54),(R Z7227 u82 82),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4751 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1656 u88 88),(R (R Z5604 u48 48) u112 112),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2551 49),Z6628,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3395,(R (R Z7408 u24 24) u88 88),Z3395,Z3395⟩⟩,⟨⟨Z1057,(R Z5104 u90 90),Z1057,Z1057⟩,⟨Z1912,(R (R (R Z5807 u48 48) u102 102) u112 112),Z1912,Z1912⟩,⟨(R u113 Z2745 113),Z6979,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3680,(R (R (R Z7560 u24 24) u88 88) u108 108),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3793,(R Z7626 u108 108),(R u65 Z25 65)⟩,⟨Z1129,(R (R Z5144 u48 48) u112 112),Z1129,Z1129⟩,⟨Z2001,(R (R Z5849 u48 48) u112 112),Z2001,Z2001⟩,⟨(R u127 Z2841 127),(R Z7011 u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z298 u102 102),Z4190,Z7744,(R Z298 u102 102)⟩,⟨Z1387,(R Z5283 u102 102),Z1387,Z1387⟩,⟨Z2147,(R Z6200 u82 82),Z2147,Z2147⟩,⟨(R u127 Z3056 127),(R Z7144 u74 74),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z671,(R Z4518 u102 102),Z671,Z671⟩,⟨Z1512,(R Z5510 u90 90),Z1512,Z1512⟩,⟨Z2368,Z6434,Z2368,Z2368⟩,⟨(R u63 Z3234 63),(R (R Z7260 u82 82) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z917,(R (R Z4816 u72 72) u90 90),Z917,Z917⟩,⟨(R Z1763 u102 102),Z5691,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2645,(R Z6889 u74 74),Z2645,Z2645⟩,⟨Z3495,(R (R Z7505 u24 24) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3854,Z7653,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1241,Z5177,Z1241,Z1241⟩,⟨Z2030,Z6050,Z2030,Z2030⟩,⟨(R Z2910 u88 88),(R (R Z7052 u74 74) u82 82),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R (R Z378 u4 4) u24 24),(R Z4258 u90 90),(R Z7803 u108 108),(R (R Z378 u4 4) u24 24)⟩,⟨Z1412,(R Z5332 u90 90),Z1412,Z1412⟩,⟨(R (R Z2185 u74 74) u108 108),Z6272,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z3108,(R Z7177 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R Z718 u74 74),(R (R (R Z4608 u48 48) u102 102) u112 112),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1541,(R Z5543 u90 90),Z1541,Z1541⟩,⟨(R u49 Z2509 49),Z6504,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3261 127),(R (R Z7293 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z961,(R (R (R Z4885 u48 48) u72 72) u112 112),Z961,Z961⟩,⟨Z1818,(R Z5754 u102 102),Z1818,Z1818⟩,⟨Z2679,(R Z6913 u82 82),Z2679,Z2679⟩,⟨Z3578,(R (R Z7523 u24 24) u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u68 Z177 68),(R Z3978 u72 72),Z7688,(R u68 Z177 68)⟩,⟨Z1292,(R Z5224 u90 90),Z1292,Z1292⟩,⟨(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R Z6104 u74 74) u82 82),(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R (R Z2080 u72 72) u102 102) u112 112)⟩,⟨Z2965,(R (R (R Z7091 u24 24) u74 74) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R Z482 u12 12),(R (R Z4386 u90 90) u102 102),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1464,(R (R Z5369 u48 48) u112 112),Z1464,Z1464⟩,⟨Z2250,(R (R Z6358 u24 24) u88 88),Z2250,Z2250⟩,⟨(R u127 Z3153 127),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4692,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5569 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2535 113),Z6568,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3317,Z7350,Z3317,Z3317⟩⟩,⟨⟨(R u68 Z1016 68),Z5072,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1856,Z5786,Z1856,Z1856⟩,⟨Z2698,(R (R (R Z6954 u24 24) u88 88) u108 108),Z2698,Z2698⟩,⟨Z3633,(R (R Z7545 u24 24) u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4122,Z7709,(R u65 Z237 65)⟩,⟨Z1310,(R Z5259 u102 102),Z1310,Z1310⟩,⟨Z2128,(R (R Z6150 u74 74) u108 108),Z2128,Z2128⟩,⟨Z3005,(R Z7117 u74 74),Z3005,Z3005⟩⟩,⟨⟨(R u76 (R u68 Z608 68) 76),Z4458,(R u76 (R u68 Z608 68) 76),(R u76 (R u68 Z608 68) 76)⟩,⟨Z1495,(R (R Z5408 u48 48) u112 112),Z1495,Z1495⟩,⟨Z2341,(R (R Z6388 u24 24) u88 88),Z2341,Z2341⟩,⟨Z3210,(R Z7234 u82 82),Z3210,Z3210⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4766 u72 72),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5613 u48 48) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6640,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3413,(R Z7439 u108 108),Z3413,Z3413⟩⟩,⟨⟨Z1069,(R Z5109 u90 90),Z1069,Z1069⟩,⟨(R Z1920 u102 102),(R Z5814 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u118 Z2790 118),Z6985,(R u118 Z2790 118),(R u118 Z2790 118)⟩,⟨Z3697,Z7567,Z3697,Z3697⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3726,Z7581,(R u1 Z5 1)⟩,⟨Z1075,Z5120,Z1075,Z1075⟩,⟨Z1928,(R (R Z5824 u48 48) u112 112),Z1928,Z1928⟩,⟨(R u118 Z2801 118),Z6991,(R u118 Z2801 118),(R u118 Z2801 118)⟩⟩,⟨⟨Z261,Z4140,Z7717,Z261⟩,⟨Z1361,(R Z5268 u102 102),Z1361,Z1361⟩,⟨Z2135,(R Z6172 u82 82),Z2135,Z2135⟩,⟨(R Z3015 u90 90),(R Z7122 u74 74),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u15 Z634 15),Z4470,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1501,(R Z5420 u90 90),Z1501,Z1501⟩,⟨Z2347,Z6406,Z2347,Z2347⟩,⟨Z3215,(R Z7241 u82 82),Z3215,Z3215⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4777 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5649 u48 48) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2598 49),Z6660,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3452,(R (R Z7490 u24 24) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3826,Z7639,(R u65 Z30 65)⟩,⟨Z1167,(R (R Z5153 u48 48) u112 112),Z1167,Z1167⟩,⟨Z2010,Z5855,Z2010,Z2010⟩,⟨(R u127 Z2852 127),(R Z7027 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4218 u102 102),Z7758,(R u15 Z320 15)⟩,⟨Z1393,(R (R Z5299 u48 48) u112 112),Z1393,Z1393⟩,⟨Z2152,(R (R Z6214 u82 82) u108 108),Z2152,Z2152⟩,⟨Z3068,(R (R Z7158 u74 74) u108 108),Z3068,Z3068⟩⟩,⟨⟨Z691,(R (R Z4538 u48 48) u112 112),Z691,Z691⟩,⟨Z1517,(R Z5522 u90 90),Z1517,Z1517⟩,⟨(R (R Z2395 u102 102) u112 112),Z6454,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u127 Z3250 127),(R Z7268 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z926,(R Z4852 u72 72),Z926,Z926⟩,⟨Z1797,(R (R Z5713 u48 48) u112 112),Z1797,Z1797⟩,⟨Z2662,(R Z6895 u74 74),Z2662,Z2662⟩,⟨Z3512,(R (R Z7511 u24 24) u88 88),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3868,Z7663,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1274,(R Z5194 u90 90),Z1274,Z1274⟩,⟨Z2037,Z6072,Z2037,Z2037⟩,⟨(R u49 Z2932 49),(R Z7072 u74 74),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4298 u48 48) u112 112),(R Z7823 u108 108),(R u1 Z426 1)⟩,⟨Z1427,Z5341,Z1427,Z1427⟩,⟨Z2191,Z6300,Z2191,Z2191⟩,⟨Z3119,(R (R Z7197 u82 82) u108 108),Z3119,Z3119⟩⟩,⟨⟨(R Z723 u74 74),(R (R Z4634 u48 48) u112 112),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R Z1549 u90 90),(R (R Z5552 u90 90) u102 102),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2524 49),Z6530,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3268 63),(R (R Z7311 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z969,(R (R (R Z4894 u48 48) u72 72) u112 112),Z969,Z969⟩,⟨Z1824,(R (R Z5764 u48 48) u112 112),Z1824,Z1824⟩,⟨Z2685,Z6936,Z2685,Z2685⟩,⟨Z3593,(R (R Z7530 u24 24) u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),(R Z4002 u72 72),Z7693,(R (R u68 Z190 68) u72 72)⟩,⟨Z1297,(R Z5232 u90 90),Z1297,Z1297⟩,⟨Z2105,(R Z6118 u74 74),Z2105,Z2105⟩,⟨Z2986,(R Z7100 u74 74),Z2986,Z2986⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4406 u48 48) u90 90) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1478,Z5380,Z1478,Z1478⟩,⟨(R (R Z2268 u12 12) u48 48),(R (R Z6366 u24 24) u88 88),(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,⟨(R u127 Z3165 127),(R Z7217 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4710 u48 48) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1630 u24 24),(R (R (R Z5581 u48 48) u90 90) u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2540 113),Z6598,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3325,(R (R Z7398 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨Z1032,Z5081,Z1032,Z1032⟩,⟨Z1871,(R (R (R Z5798 u48 48) u102 102) u112 112),Z1871,Z1871⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6972,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3644,(R (R Z7551 u24 24) u88 88),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3739,Z7588,(R u1 Z18 1)⟩,⟨Z1084,(R Z5129 u102 102),Z1084,Z1084⟩,⟨Z1935,(R (R Z5833 u48 48) u112 112),Z1935,Z1935⟩,⟨(R u118 (R Z2805 u102 102) 118),Z6995,(R u118 (R Z2805 u102 102) 118),(R u118 (R Z2805 u102 102) 118)⟩⟩,⟨⟨Z272,Z4164,Z7729,Z272⟩,⟨Z1369,(R (R Z5273 u48 48) u112 112),Z1369,Z1369⟩,⟨Z2140,(R Z6184 u82 82),Z2140,Z2140⟩,⟨(R u63 Z3024 63),(R Z7128 u74 74),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4488,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1505,Z5436,Z1505,Z1505⟩,⟨Z2355,Z6414,Z2355,Z2355⟩,⟨Z3219,(R Z7248 u82 82),Z3219,Z3219⟩⟩,⟨⟨Z875,(R Z4787 u72 72),Z875,Z875⟩,⟨Z1734,(R (R Z5659 u48 48) u112 112),Z1734,Z1734⟩,⟨(R u113 Z2623 113),(R Z6676 u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3460,(R (R Z7497 u24 24) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3831,Z7644,(R u1 Z40 1)⟩,⟨(R Z1176 u88 88),(R Z5160 u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2019,(R (R Z5865 u48 48) u112 112),Z2019,Z2019⟩,⟨(R (R Z2883 u24 24) u54 54),(R (R Z7040 u74 74) u82 82),(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨(R u79 Z344 79),Z4234,Z7767,(R u79 Z344 79)⟩,⟨Z1398,(R (R Z5309 u48 48) u112 112),Z1398,Z1398⟩,⟨Z2156,(R Z6232 u82 82),Z2156,Z2156⟩,⟨Z3087,(R (R Z7164 u74 74) u108 108),Z3087,Z3087⟩⟩,⟨⟨Z705,Z4550,Z705,Z705⟩,⟨Z1528,(R Z5531 u90 90),Z1528,Z1528⟩,⟨Z2401,Z6468,Z2401,Z2401⟩,⟨(R u127 Z3254 127),(R Z7282 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z943,(R Z4866 u72 72),Z943,Z943⟩,⟨Z1808,(R Z5723 u102 102),Z1808,Z1808⟩,⟨Z2667,(R Z6906 u82 82),Z2667,Z2667⟩,⟨Z3542,(R (R Z7515 u24 24) u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3876,Z7672,(R u65 Z126 65)⟩,⟨(R Z1283 u90 90),(R (R Z5204 u48 48) u112 112),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2046,Z6080,Z2046,Z2046⟩,⟨(R u113 Z2947 113),(R (R (R Z7083 u24 24) u74 74) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4310,Z7829,(R u65 Z450 65)⟩,⟨(R u76 Z1437 76),(R Z5354 u102 102),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R Z2236 u108 108),Z6326,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3123 u108 108),(R (R (R Z7204 u24 24) u82 82) u88 88),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z732 15),Z4648,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5558 u90 90) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2528 113),Z6540,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3291 127),(R (R Z7316 u24 24) u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z979,(R Z4901 u72 72),Z979,Z979⟩,⟨Z1832,Z5772,Z1832,Z1832⟩,⟨Z2691,Z6942,Z2691,Z2691⟩,⟨Z3615,(R (R Z7536 u24 24) u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4030 u72 72),Z7698,(R u1 Z213 1)⟩,⟨Z1302,(R Z5238 u102 102),Z1302,Z1302⟩,⟨Z2112,(R Z6130 u74 74),Z2112,Z2112⟩,⟨Z2990,(R Z7106 u74 74),Z2990,Z2990⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4424,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1482,(R Z5388 u102 102),Z1482,Z1482⟩,⟨Z2318,(R (R Z6374 u24 24) u88 88),Z2318,Z2318⟩,⟨(R Z3199 u54 54),(R (R Z7222 u82 82) u108 108),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4718 u48 48) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1653 u88 88),Z5598,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2545 49),(R Z6612 u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3392,(R (R Z7404 u24 24) u88 88),Z3392,Z3392⟩⟩,⟨⟨Z1051,Z5095,Z1051,Z1051⟩,⟨Z1886,(R Z5802 u102 102),Z1886,Z1886⟩,⟨(R u113 Z2739 113),Z6976,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3663,(R (R Z7556 u24 24) u88 88),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3765,Z7604,(R u65 Z22 65)⟩,⟨(R u118 Z1112 118),Z5138,(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨(R Z1950 u54 54),(R (R Z5843 u48 48) u112 112),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u127 Z2834 127),(R Z7004 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4182,Z7741,(R (R Z295 u72 72) u102 102)⟩,⟨Z1377,(R Z5278 u102 102),Z1377,Z1377⟩,⟨Z2144,(R Z6192 u82 82),Z2144,Z2144⟩,⟨(R u127 Z3049 127),(R Z7136 u74 74),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4500 u48 48) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1509,(R (R (R Z5477 u48 48) u102 102) u112 112),Z1509,Z1509⟩,⟨Z2365,Z6428,Z2365,Z2365⟩,⟨(R u118 Z3223 118),(R Z7253 u82 82),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨Z887,(R Z4794 u72 72),Z887,Z887⟩,⟨Z1753,Z5671,Z1753,Z1753⟩,⟨(R u113 Z2634 113),Z6698,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3488,(R (R Z7502 u24 24) u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3847,Z7649,(R u1 Z44 1)⟩,⟨Z1181,(R (R Z5174 u48 48) u112 112),Z1181,Z1181⟩,⟨Z2027,Z6042,Z2027,Z2027⟩,⟨(R u118 Z2896 118),(R (R Z7047 u74 74) u82 82),(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R Z375 u4 4),Z4244,(R Z7798 u108 108),(R Z375 u4 4)⟩,⟨Z1405,(R Z5329 u90 90),Z1405,Z1405⟩,⟨Z2179,Z6248,Z2179,Z2179⟩,⟨Z3099,(R Z7171 u74 74),Z3099,Z3099⟩⟩,⟨⟨Z712,(R Z4596 u102 102),Z712,Z712⟩,⟨Z1535,(R (R (R Z5538 u48 48) u90 90) u112 112),Z1535,Z1535⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6482,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3258 127),(R Z7287 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z951,(R Z4876 u72 72),Z951,Z951⟩,⟨Z1814,Z5737,Z1814,Z1814⟩,⟨Z2672,(R Z6910 u82 82),Z2672,Z2672⟩,⟨Z3572,(R (R Z7519 u24 24) u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,(R Z7679 u108 108),(R u65 Z130 65)⟩,⟨Z1289,Z5215,Z1289,Z1289⟩,⟨(R (R Z2077 u102 102) u112 112),Z6098,(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨(R u113 Z2956 113),(R (R (R Z7087 u24 24) u74 74) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z478,(R Z4374 u90 90),(R Z7836 u108 108),Z478⟩,⟨(R Z1442 u90 90),Z5363,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2241,(R (R Z6350 u24 24) u88 88),Z2241,Z2241⟩,⟨(R u63 Z3140 63),(R (R (R Z7208 u24 24) u82 82) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4672,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5566 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2532 113),(R Z6552 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3297 127),Z7331,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u68 Z1004 68),(R Z5064 u102 102),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1848 68),(R (R Z5783 u48 48) u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2695,(R (R Z6949 u24 24) u88 88),Z2695,Z2695⟩,⟨Z3619,(R (R (R Z7541 u24 24) u88 88) u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4040 u72 72),Z7706,(R u65 Z227 65)⟩,⟨Z1306,Z5248,Z1306,Z1306⟩,⟨Z2119,(R Z6144 u74 74),Z2119,Z2119⟩,⟨Z2997,(R Z7112 u74 74),Z2997,Z2997⟩⟩,⟨⟨(R u79 Z556 79),Z4450,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1492,(R (R Z5399 u48 48) u112 112),Z1492,Z1492⟩,⟨Z2328,(R (R (R Z6382 u24 24) u88 88) u108 108),Z2328,Z2328⟩,⟨(R Z3203 u54 54),(R Z7231 u82 82),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4754 u72 72) u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1657 u88 88),Z5606,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6632,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3397,(R (R Z7410 u24 24) u88 88),Z3397,Z3397⟩⟩,⟨⟨Z1058,(R Z5105 u90 90),Z1058,Z1058⟩,⟨Z1913,(R (R (R Z5811 u48 48) u102 102) u112 112),Z1913,Z1913⟩,⟨(R u118 Z2781 118),Z6981,(R u118 Z2781 118),(R u118 Z2781 118)⟩,⟨Z3682,(R (R Z7561 u24 24) u88 88),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3794,Z7627,(R u65 Z26 65)⟩,⟨Z1141,Z5146,Z1141,Z1141⟩,⟨Z2004,Z5850,Z2004,Z2004⟩,⟨(R u127 Z2846 127),Z7012,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z4202,(R Z7749 u108 108),(R (R Z299 u72 72) u102 102)⟩,⟨Z1388,(R Z5284 u102 102),Z1388,Z1388⟩,⟨Z2148,(R Z6204 u82 82),Z2148,Z2148⟩,⟨(R u127 Z3057 127),(R Z7146 u74 74),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z683,(R Z4520 u102 102),Z683,Z683⟩,⟨Z1513,(R Z5511 u90 90),Z1513,Z1513⟩,⟨Z2380,Z6438,Z2380,Z2380⟩,⟨(R u63 Z3237 63),(R Z7262 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z922,(R (R (R Z4817 u72 72) u90 90) u102 102),Z922,Z922⟩,⟨Z1770,Z5692,Z1770,Z1770⟩,⟨Z2647,(R Z6890 u74 74),Z2647,Z2647⟩,⟨Z3496,(R (R Z7506 u24 24) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3860,(R Z7655 u108 108),(R u65 Z68 65)⟩,⟨Z1248,(R (R Z5179 u48 48) u112 112),Z1248,Z1248⟩,⟨Z2031,Z6052,Z2031,Z2031⟩,⟨Z2912,(R (R (R Z7054 u24 24) u74 74) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R (R Z379 u4 4) u24 24),Z4262,Z7807,(R (R Z379 u4 4) u24 24)⟩,⟨(R Z1417 u12 12),(R Z5333 u90 90),(R Z1417 u12 12),(R Z1417 u12 12)⟩,⟨(R (R Z2186 u74 74) u108 108),(R Z6276 u108 108),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨Z3110,(R (R Z7183 u82 82) u108 108),Z3110,Z3110⟩⟩,⟨⟨(R Z719 u74 74),(R Z4618 u102 102),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1542,(R Z5544 u90 90),Z1542,Z1542⟩,⟨(R u49 Z2511 49),Z6512,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3262 127),(R (R Z7307 u24 24) u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z964,(R Z4886 u72 72),Z964,Z964⟩,⟨Z1819,(R (R (R Z5757 u48 48) u102 102) u112 112),Z1819,Z1819⟩,⟨Z2680,(R Z6916 u82 82),Z2680,Z2680⟩,⟨Z3582,(R (R Z7524 u24 24) u88 88),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),(R Z3982 u72 72),Z7689,(R u76 (R u68 Z181 68) 76)⟩,⟨Z1293,(R Z5225 u90 90),Z1293,Z1293⟩,⟨(R (R Z2081 u72 72) u112 112),(R Z6108 u74 74),(R (R Z2081 u72 72) u112 112),(R (R Z2081 u72 72) u112 112)⟩,⟨Z2977,(R (R (R Z7092 u24 24) u74 74) u88 88),Z2977,Z2977⟩⟩,⟨⟨(R Z483 u12 12),(R Z4392 u90 90),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1465,Z5371,Z1465,Z1465⟩,⟨Z2256,(R (R Z6359 u24 24) u88 88),Z2256,Z2256⟩,⟨(R u127 Z3154 127),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4694 u48 48) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1606,(R Z5571 u90 90),Z1606,Z1606⟩,⟨(R u113 Z2536 113),Z6574,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3318,Z7352,Z3318,Z3318⟩⟩,⟨⟨(R (R Z1018 u82 82) u88 88),(R Z5074 u90 90),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u68 Z1857 68),Z5788,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2699,(R (R Z6955 u24 24) u88 88),Z2699,Z2699⟩,⟨Z3637,(R (R Z7546 u24 24) u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4124,Z7711,(R u65 Z238 65)⟩,⟨Z1341,Z5261,Z1341,Z1341⟩,⟨Z2130,(R (R Z6152 u74 74) u108 108),Z2130,Z2130⟩,⟨Z3008,(R Z7118 u74 74),Z3008,Z3008⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),Z4462,(R (R u76 (R Z614 u74 74) 76) u108 108),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨Z1496,(R (R Z5412 u48 48) u112 112),Z1496,Z1496⟩,⟨Z2342,(R (R Z6390 u24 24) u88 88),Z2342,Z2342⟩,⟨(R u118 Z3211 118),(R Z7237 u82 82),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z811,(R Z4768 u72 72),Z811,Z811⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5615,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6650,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3417,Z7440,Z3417,Z3417⟩⟩,⟨⟨Z1070,(R (R (R Z5111 u48 48) u90 90) u112 112),Z1070,Z1070⟩,⟨(R Z1922 u102 102),(R Z5816 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u118 Z2792 118),Z6986,(R u118 Z2792 118),(R u118 Z2792 118)⟩,⟨Z3701,Z7569,Z3701,Z3701⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3729,(R Z7583 u108 108),(R u1 Z8 1)⟩,⟨Z1076,Z5126,Z1076,Z1076⟩,⟨Z1929,Z5826,Z1929,Z1929⟩,⟨(R u118 (R Z2802 u102 102) 118),Z6992,(R u118 (R Z2802 u102 102) 118),(R u118 (R Z2802 u102 102) 118)⟩⟩,⟨⟨Z262,Z4142,(R Z7723 u108 108),Z262⟩,⟨Z1364,Z5269,Z1364,Z1364⟩,⟨Z2136,(R (R (R Z6178 u24 24) u82 82) u88 88),Z2136,Z2136⟩,⟨(R Z3016 u90 90),(R (R Z7123 u74 74) u108 108),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4478 u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1502,(R Z5421 u90 90),Z1502,Z1502⟩,⟨Z2348,Z6408,Z2348,Z2348⟩,⟨Z3216,(R (R Z7243 u82 82) u108 108),Z3216,Z3216⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4780 u48 48) u72 72) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1712,Z5653,Z1712,Z1712⟩,⟨(R u49 Z2610 49),Z6670,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3455,(R (R Z7491 u24 24) u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3827,Z7640,(R u65 Z31 65)⟩,⟨Z1168,Z5155,Z1168,Z1168⟩,⟨Z2013,(R (R Z5857 u48 48) u112 112),Z2013,Z2013⟩,⟨Z2855,(R Z7028 u108 108),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z340 79),(R Z4220 u102 102),(R Z7759 u108 108),(R u79 Z340 79)⟩,⟨Z1394,(R (R Z5303 u48 48) u112 112),Z1394,Z1394⟩,⟨Z2153,(R (R Z6216 u82 82) u108 108),Z2153,Z2153⟩,⟨Z3071,(R Z7159 u74 74),Z3071,Z3071⟩⟩,⟨⟨Z692,(R (R Z4540 u48 48) u112 112),Z692,Z692⟩,⟨Z1518,(R (R Z5523 u90 90) u102 102),Z1518,Z1518⟩,⟨(R (R Z2396 u102 102) u112 112),Z6458,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u127 Z3251 127),(R Z7274 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z934,(R (R (R Z4855 u48 48) u72 72) u112 112),Z934,Z934⟩,⟨Z1798,Z5715,Z1798,Z1798⟩,⟨Z2664,(R (R Z6896 u74 74) u108 108),Z2664,Z2664⟩,⟨Z3517,(R (R Z7512 u24 24) u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3873,(R Z7668 u108 108),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1277,Z5197,Z1277,Z1277⟩,⟨Z2040,Z6074,Z2040,Z2040⟩,⟨(R u113 Z2940 113),(R Z7073 u74 74),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4300 u48 48) u112 112),(R Z7824 u108 108),(R u65 Z446 65)⟩,⟨(R u76 Z1428 76),Z5345,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2229,Z6310,Z2229,Z2229⟩,⟨(R Z3120 u108 108),(R Z7198 u82 82),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4636 u48 48) u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1550,(R (R Z5553 u90 90) u102 102),Z1550,Z1550⟩,⟨(R u113 Z2525 113),Z6532,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3269 63),(R (R Z7313 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z970,(R (R (R Z4898 u48 48) u72 72) u112 112),Z970,Z970⟩,⟨Z1826,Z5766,Z1826,Z1826⟩,⟨Z2687,Z6937,Z2687,Z2687⟩,⟨Z3595,(R (R Z7532 u24 24) u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z194,(R Z4006 u72 72),Z7694,Z194⟩,⟨Z1298,(R Z5234 u90 90),Z1298,Z1298⟩,⟨Z2107,(R Z6120 u74 74),Z2107,Z2107⟩,⟨Z2987,(R Z7101 u74 74),Z2987,Z2987⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R (R Z4408 u48 48) u90 90) u112 112),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1479,Z5381,Z1479,Z1479⟩,⟨Z2295,(R (R Z6368 u24 24) u88 88),Z2295,Z2295⟩,⟨(R u127 Z3166 127),(R Z7218 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4712 u48 48) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1631 u24 24),(R (R (R Z5582 u48 48) u90 90) u112 112),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2541,Z6600,Z2541,Z2541⟩,⟨Z3328,(R (R Z7399 u24 24) u88 88),Z3328,Z3328⟩⟩,⟨⟨Z1037,(R (R Z5084 u48 48) u112 112),Z1037,Z1037⟩,⟨Z1873,(R Z5799 u102 102),Z1873,Z1873⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6973,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3647,(R (R (R Z7552 u24 24) u88 88) u108 108),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3741,Z7591,(R u65 Z19 65)⟩,⟨Z1093,Z5131,Z1093,Z1093⟩,⟨Z1937,(R (R Z5834 u48 48) u112 112),Z1937,Z1937⟩,⟨(R u63 Z2814 63),(R Z6996 u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z281,Z4170,Z7731,Z281⟩,⟨Z1370,Z5274,Z1370,Z1370⟩,⟨Z2141,(R Z6186 u82 82),Z2141,Z2141⟩,⟨(R u63 Z3025 63),(R Z7131 u74 74),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4492,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1506,Z5447,Z1506,Z1506⟩,⟨Z2356,Z6416,Z2356,Z2356⟩,⟨(R u118 Z3220 118),(R Z7249 u82 82),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨Z881,(R Z4788 u72 72),Z881,Z881⟩,⟨Z1735,Z5662,Z1735,Z1735⟩,⟨(R u113 Z2624 113),(R Z6678 u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3464,(R (R Z7498 u24 24) u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3832,Z7645,(R u1 Z41 1)⟩,⟨(R Z1177 u88 88),(R (R (R Z5161 u48 48) u102 102) u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2022,(R (R Z5869 u48 48) u112 112),Z2022,Z2022⟩,⟨(R Z2884 u24 24),(R (R Z7043 u74 74) u82 82),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4238 u48 48) u112 112),Z7775,(R u79 Z346 79)⟩,⟨Z1399,(R Z5313 u90 90),Z1399,Z1399⟩,⟨Z2167,(R (R Z6238 u24 24) u88 88),Z2167,Z2167⟩,⟨Z3091,(R (R Z7166 u74 74) u108 108),Z3091,Z3091⟩⟩,⟨⟨Z706,(R (R Z4574 u48 48) u112 112),Z706,Z706⟩,⟨Z1529,(R Z5532 u90 90),Z1529,Z1529⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6474 u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3255 127),(R (R Z7283 u82 82) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z948,(R (R Z4869 u72 72) u102 102),Z948,Z948⟩,⟨Z1810,(R Z5724 u102 102),Z1810,Z1810⟩,⟨Z2668,(R Z6907 u82 82),Z2668,Z2668⟩,⟨Z3553,(R (R Z7516 u24 24) u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3878,(R Z7673 u108 108),(R u65 Z127 65)⟩,⟨(R Z1285 u90 90),Z5206,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2049,(R Z6082 u108 108),Z2049,Z2049⟩,⟨(R u113 Z2952 113),(R (R (R Z7084 u24 24) u74 74) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4354 u48 48) u112 112),Z7831,(R u65 Z452 65)⟩,⟨Z1438,Z5356,Z1438,Z1438⟩,⟨(R Z2237 u108 108),(R Z6332 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3124,(R (R (R Z7205 u24 24) u82 82) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z735 15),Z4656,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5559 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2529 113),Z6544,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3292 127),(R (R Z7317 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z985,(R Z5059 u90 90),Z985,Z985⟩,⟨Z1835,Z5773,Z1835,Z1835⟩,⟨Z2692,(R (R Z6946 u24 24) u88 88),Z2692,Z2692⟩,⟨Z3616,(R (R Z7538 u24 24) u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z4034 u48 48) u72 72) u112 112),(R Z7700 u108 108),(R u65 Z221 65)⟩,⟨Z1303,Z5240,Z1303,Z1303⟩,⟨Z2113,(R Z6132 u74 74),Z2113,Z2113⟩,⟨Z2991,(R Z7107 u74 74),Z2991,Z2991⟩⟩,⟨⟨(R u79 Z550 79),Z4426,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1483,(R Z5389 u102 102),Z1483,Z1483⟩,⟨Z2319,(R (R Z6376 u24 24) u88 88),Z2319,Z2319⟩,⟨Z3200,(R Z7224 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4720 u48 48) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1654 u88 88),(R Z5599 u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2549 49),Z6616,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3393,(R (R (R Z7406 u24 24) u88 88) u108 108),Z3393,Z3393⟩⟩,⟨⟨Z1052,(R Z5102 u90 90),Z1052,Z1052⟩,⟨Z1894,(R (R (R Z5803 u48 48) u102 102) u112 112),Z1894,Z1894⟩,⟨(R u113 Z2743 113),(R Z6977 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3665,(R (R (R Z7557 u24 24) u88 88) u108 108),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3773,Z7614,(R u65 Z23 65)⟩,⟨(R u118 Z1122 118),(R Z5139 u102 102),(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨Z1977,(R (R Z5847 u48 48) u112 112),Z1977,Z1977⟩,⟨(R u127 Z2837 127),Z7008,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4186,Z7742,(R (R Z296 u72 72) u102 102)⟩,⟨Z1382,(R (R (R Z5281 u48 48) u102 102) u112 112),Z1382,Z1382⟩,⟨Z2145,(R Z6194 u82 82),Z2145,Z2145⟩,⟨(R u127 Z3050 127),(R Z7137 u74 74),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4512,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1510,(R (R Z5490 u48 48) u112 112),Z1510,Z1510⟩,⟨Z2366,(R Z6430 u108 108),Z2366,Z2366⟩,⟨Z3226,(R Z7254 u82 82),Z3226,Z3226⟩⟩,⟨⟨Z888,(R (R (R Z4795 u48 48) u72 72) u112 112),Z888,Z888⟩,⟨(R Z1759 u102 102),(R (R (R Z5676 u48 48) u102 102) u112 112),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2635 113),Z6706,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3489,(R (R Z7503 u24 24) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3848,Z7651,(R u1 Z45 1)⟩,⟨Z1235,Z5175,Z1235,Z1235⟩,⟨Z2028,(R (R Z6046 u24 24) u88 88),Z2028,Z2028⟩,⟨(R u118 Z2897 118),(R (R (R Z7048 u74 74) u82 82) u108 108),(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨(R (R Z376 u4 4) u24 24),Z4246,Z7799,(R (R Z376 u4 4) u24 24)⟩,⟨Z1407,(R Z5330 u90 90),Z1407,Z1407⟩,⟨(R Z2183 u108 108),Z6256,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3101,(R (R (R Z7174 u24 24) u82 82) u88 88),Z3101,Z3101⟩⟩,⟨⟨Z713,(R Z4602 u102 102),Z713,Z713⟩,⟨Z1536,(R Z5541 u90 90),Z1536,Z1536⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6490,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3259 127),(R Z7289 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z952,(R (R (R Z4879 u48 48) u72 72) u112 112),Z952,Z952⟩,⟨Z1815,(R (R Z5739 u48 48) u112 112),Z1815,Z1815⟩,⟨Z2673,(R Z6911 u82 82),Z2673,Z2673⟩,⟨Z3574,(R (R Z7521 u24 24) u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),Z3885,Z7682,(R u76 (R u68 Z175 68) 76)⟩,⟨Z1290,(R Z5222 u90 90),Z1290,Z1290⟩,⟨(R (R (R Z2078 u72 72) u102 102) u112 112),Z6100,(R (R (R Z2078 u72 72) u102 102) u112 112),(R (R (R Z2078 u72 72) u102 102) u112 112)⟩,⟨(R u113 Z2958 113),(R (R (R Z7088 u24 24) u74 74) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4376 u90 90),Z7839,(R Z480 u12 12)⟩,⟨Z1447,(R Z5364 u102 102),Z1447,Z1447⟩,⟨Z2244,(R (R Z6352 u24 24) u88 88),Z2244,Z2244⟩,⟨(R u127 Z3151 127),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4680 u48 48) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5567 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2533 113),Z6558,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3299 127),Z7346,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z1005,Z5066,Z1005,Z1005⟩,⟨(R u68 Z1851 68),(R (R Z5784 u48 48) u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2696,(R (R Z6951 u24 24) u88 88),Z2696,Z2696⟩,⟨Z3620,(R (R Z7542 u24 24) u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4042 u72 72),(R Z7707 u108 108),(R u65 Z232 65)⟩,⟨Z1307,(R (R Z5254 u48 48) u112 112),Z1307,Z1307⟩,⟨Z2121,(R Z6146 u74 74),Z2121,Z2121⟩,⟨Z3002,(R (R Z7113 u74 74) u108 108),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4454 u48 48) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1493,Z5401,Z1493,Z1493⟩,⟨Z2329,(R (R (R Z6384 u24 24) u88 88) u108 108),Z2329,Z2329⟩,⟨(R u118 Z3208 118),(R Z7232 u82 82),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4758 u72 72),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5607,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2569 113),(R Z6636 u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3399,Z7425,Z3399,Z3399⟩⟩,⟨⟨Z1063,(R (R Z5106 u90 90) u102 102),Z1063,Z1063⟩,⟨(R Z1918 u102 102),(R (R (R Z5812 u48 48) u102 102) u112 112),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u118 Z2783 118),Z6982,(R u118 Z2783 118),(R u118 Z2783 118)⟩,⟨Z3686,(R (R Z7563 u24 24) u88 88),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3797,Z7631,(R u65 Z27 65)⟩,⟨Z1142,Z5147,Z1142,Z1142⟩,⟨Z2006,Z5851,Z2006,Z2006⟩,⟨(R u127 Z2847 127),(R Z7017 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z300,Z4204,Z7750,Z300⟩,⟨Z1389,(R (R Z5288 u48 48) u112 112),Z1389,Z1389⟩,⟨Z2149,(R Z6206 u82 82),Z2149,Z2149⟩,⟨(R u127 Z3061 127),(R (R Z7147 u74 74) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z688,Z4522,Z688,Z688⟩,⟨Z1514,(R Z5514 u90 90),Z1514,Z1514⟩,⟨Z2381,Z6446,Z2381,Z2381⟩,⟨(R u63 Z3247 63),(R Z7264 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z923,(R (R Z4819 u72 72) u90 90),Z923,Z923⟩,⟨Z1788,(R (R Z5704 u48 48) u112 112),Z1788,Z1788⟩,⟨Z2655,(R Z6891 u74 74),Z2655,Z2655⟩,⟨Z3498,(R (R (R Z7507 u24 24) u88 88) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z88,Z3861,Z7657,Z88⟩,⟨Z1259,(R (R Z5183 u48 48) u112 112),Z1259,Z1259⟩,⟨Z2033,Z6058,Z2033,Z2033⟩,⟨(R u49 Z2920 49),(R Z7057 u74 74),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z406,Z4266,(R Z7808 u108 108),Z406⟩,⟨(R Z1418 u12 12),(R Z5335 u90 90),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R Z2187 u74 74),Z6292,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3112,(R Z7187 u82 82),Z3112,Z3112⟩⟩,⟨⟨(R Z720 u74 74),(R Z4620 u102 102),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1546,(R (R (R Z5547 u48 48) u90 90) u112 112),Z1546,Z1546⟩,⟨(R u49 Z2514 49),(R Z6516 u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3263 127),(R (R Z7308 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z965,(R Z4887 u72 72),Z965,Z965⟩,⟨Z1820,(R Z5758 u102 102),Z1820,Z1820⟩,⟨Z2681,(R (R Z6918 u24 24) u88 88),Z2681,Z2681⟩,⟨Z3587,(R (R (R Z7526 u24 24) u88 88) u108 108),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),(R Z3984 u72 72),Z7690,(R u76 (R u68 Z182 68) 76)⟩,⟨Z1294,(R (R Z5226 u90 90) u102 102),Z1294,Z1294⟩,⟨(R (R (R Z2082 u72 72) u102 102) u112 112),(R Z6110 u74 74),(R (R (R Z2082 u72 72) u102 102) u112 112),(R (R (R Z2082 u72 72) u102 102) u112 112)⟩,⟨Z2978,(R (R (R Z7094 u24 24) u74 74) u88 88),Z2978,Z2978⟩⟩,⟨⟨Z484,(R Z4396 u90 90),Z484,Z484⟩,⟨Z1469,Z5372,Z1469,Z1469⟩,⟨(R (R Z2264 u12 12) u48 48),(R (R Z6360 u24 24) u88 88),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨(R u127 Z3162 127),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4696 u48 48) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1627 u24 24),(R Z5572 u90 90),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2537 113),Z6576,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3320,Z7379,Z3320,Z3320⟩⟩,⟨⟨Z1023,Z5076,Z1023,Z1023⟩,⟨(R u68 Z1860 68),(R Z5791 u102 102),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2700,(R (R Z6956 u24 24) u88 88),Z2700,Z2700⟩,⟨Z3639,(R (R (R Z7547 u24 24) u88 88) u108 108),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4126,(R Z7713 u108 108),(R u65 Z239 65)⟩,⟨Z1343,(R (R Z5264 u48 48) u112 112),Z1343,Z1343⟩,⟨Z2131,(R Z6154 u74 74),Z2131,Z2131⟩,⟨Z3012,(R Z7119 u74 74),Z3012,Z3012⟩⟩,⟨⟨Z618,Z4464,Z618,Z618⟩,⟨Z1497,(R (R Z5413 u48 48) u112 112),Z1497,Z1497⟩,⟨Z2343,(R (R Z6392 u24 24) u88 88),Z2343,Z2343⟩,⟨(R u118 Z3212 118),(R Z7238 u82 82),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4770 u72 72) u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5621 u48 48) u102 102) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2575 113),Z6652,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3418,Z7460,Z3418,Z3418⟩⟩,⟨⟨Z1071,(R Z5114 u90 90),Z1071,Z1071⟩,⟨Z1923,(R (R Z5819 u48 48) u112 112),Z1923,Z1923⟩,⟨(R u118 Z2794 118),(R Z6987 u108 108),(R u118 Z2794 118),(R u118 Z2794 118)⟩,⟨Z3703,Z7572,Z3703,Z3703⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3730,Z7584,(R u1 Z9 1)⟩,⟨Z1081,Z5127,Z1081,Z1081⟩,⟨Z1931,Z5830,Z1931,Z1931⟩,⟨(R u118 (R Z2803 u102 102) 118),Z6993,(R u118 (R Z2803 u102 102) 118),(R u118 (R Z2803 u102 102) 118)⟩⟩,⟨⟨Z263,Z4146,(R Z7724 u108 108),Z263⟩,⟨Z1366,Z5270,Z1366,Z1366⟩,⟨Z2138,(R (R (R Z6180 u24 24) u82 82) u88 88),Z2138,Z2138⟩,⟨(R Z3017 u90 90),(R Z7124 u74 74),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u79 Z646 79),Z4482,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1503,(R Z5424 u90 90),Z1503,Z1503⟩,⟨Z2353,Z6410,Z2353,Z2353⟩,⟨(R u118 Z3217 118),(R Z7244 u82 82),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4782 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1723,(R Z5654 u102 102),Z1723,Z1723⟩,⟨(R u113 Z2621 113),Z6672,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3456,(R (R Z7494 u24 24) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3829,Z7642,(R u65 Z32 65)⟩,⟨Z1171,Z5156,Z1171,Z1171⟩,⟨Z2015,(R (R Z5858 u48 48) u112 112),Z2015,Z2015⟩,⟨Z2859,Z7035,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z341 79),Z4224,(R Z7762 u108 108),(R u79 Z341 79)⟩,⟨Z1395,(R (R Z5307 u48 48) u112 112),Z1395,Z1395⟩,⟨Z2154,(R Z6220 u82 82),Z2154,Z2154⟩,⟨Z3085,(R Z7162 u74 74),Z3085,Z3085⟩⟩,⟨⟨Z694,Z4542,Z694,Z694⟩,⟨Z1519,(R Z5525 u90 90),Z1519,Z1519⟩,⟨(R (R Z2398 u102 102) u112 112),Z6460,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3252 127),(R Z7277 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z935,(R (R Z4859 u72 72) u102 102),Z935,Z935⟩,⟨Z1799,Z5716,Z1799,Z1799⟩,⟨Z2665,(R Z6900 u74 74),Z2665,Z2665⟩,⟨Z3536,(R (R Z7513 u24 24) u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3874,Z7669,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1280,Z5198,Z1280,Z1280⟩,⟨Z2042,Z6076,Z2042,Z2042⟩,⟨(R u113 Z2943 113),(R Z7076 u74 74),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4302,(R Z7826 u108 108),(R u65 Z447 65)⟩,⟨Z1429,Z5350,Z1429,Z1429⟩,⟨Z2230,Z6312,Z2230,Z2230⟩,⟨(R Z3121 u108 108),(R (R (R Z7202 u24 24) u82 82) u88 88),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z728 15),Z4644,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1551 u90 90),(R (R Z5554 u90 90) u102 102),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2526 113),Z6536,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3271 63),(R (R Z7314 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z972,(R (R (R Z4899 u48 48) u72 72) u112 112),Z972,Z972⟩,⟨Z1829,(R (R Z5770 u48 48) u112 112),Z1829,Z1829⟩,⟨Z2688,Z6940,Z2688,Z2688⟩,⟨Z3613,(R (R (R Z7534 u24 24) u88 88) u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4010 u72 72),Z7696,(R u1 Z200 1)⟩,⟨Z1299,Z5236,Z1299,Z1299⟩,⟨Z2108,(R Z6126 u74 74),Z2108,Z2108⟩,⟨Z2988,(R (R Z7102 u74 74) u108 108),Z2988,Z2988⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4418 u90 90),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1480,(R Z5383 u102 102),Z1480,Z1480⟩,⟨Z2300,(R (R Z6370 u24 24) u88 88),Z2300,Z2300⟩,⟨Z3175,(R Z7220 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4714 u48 48) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1644,(R (R (R Z5583 u48 48) u90 90) u112 112),Z1644,Z1644⟩,⟨(R u49 Z2543 49),Z6604,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3378,(R (R Z7400 u24 24) u88 88),Z3378,Z3378⟩⟩,⟨⟨Z1046,(R Z5088 u90 90),Z1046,Z1046⟩,⟨Z1874,(R Z5800 u102 102),Z1874,Z1874⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6974,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3649,(R (R Z7553 u24 24) u88 88),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,Z7596,(R u65 Z20 65)⟩,⟨Z1110,(R (R Z5134 u48 48) u112 112),Z1110,Z1110⟩,⟨Z1939,Z5835,Z1939,Z1939⟩,⟨(R u63 Z2815 63),Z6997,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z290,(R (R Z4174 u48 48) u112 112),Z7733,Z290⟩,⟨Z1371,Z5275,Z1371,Z1371⟩,⟨Z2142,(R Z6188 u82 82),Z2142,Z2142⟩,⟨(R u63 Z3037 63),(R (R Z7132 u74 74) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4496,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1507,Z5463,Z1507,Z1507⟩,⟨Z2357,Z6424,Z2357,Z2357⟩,⟨(R u118 Z3221 118),(R Z7251 u82 82),(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨Z882,(R Z4789 u72 72),Z882,Z882⟩,⟨Z1736,(R Z5663 u102 102),Z1736,Z1736⟩,⟨(R u113 Z2632 113),(R Z6686 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3465,(R (R Z7500 u24 24) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3842,Z7646,(R u1 Z42 1)⟩,⟨(R Z1179 u88 88),(R Z5163 u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2024,(R Z6030 u74 74),Z2024,Z2024⟩,⟨(R u118 Z2886 118),(R (R Z7044 u74 74) u82 82),(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z4240 u48 48) u112 112),(R Z7782 u108 108),(R Z349 u72 72)⟩,⟨Z1401,(R Z5327 u90 90),Z1401,Z1401⟩,⟨Z2168,(R (R Z6240 u24 24) u88 88),Z2168,Z2168⟩,⟨Z3093,(R Z7167 u74 74),Z3093,Z3093⟩⟩,⟨⟨Z707,(R (R Z4576 u48 48) u112 112),Z707,Z707⟩,⟨Z1530,(R (R Z5533 u90 90) u102 102),Z1530,Z1530⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6476 u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3256 127),(R (R Z7284 u82 82) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z949,(R (R (R (R Z4872 u48 48) u72 72) u102 102) u112 112),Z949,Z949⟩,⟨Z1812,(R (R Z5728 u48 48) u112 112),Z1812,Z1812⟩,⟨Z2670,(R Z6908 u82 82),Z2670,Z2670⟩,⟨Z3560,(R (R (R Z7517 u24 24) u88 88) u108 108),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3879,Z7677,(R u65 Z128 65)⟩,⟨(R Z1286 u90 90),Z5207,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2051 u48 48),(R Z6084 u108 108),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u113 Z2953 113),(R (R (R Z7085 u24 24) u74 74) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z455 u74 74),(R (R Z4356 u48 48) u112 112),(R Z7833 u108 108),(R Z455 u74 74)⟩,⟨(R u76 Z1439 76),(R (R Z5359 u48 48) u112 112),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2238 u108 108),Z6334,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3127 63),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4660 u48 48) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5560 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2530 113),Z6546,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3294 127),(R (R Z7319 u24 24) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R (R Z995 u4 4) u24 24),Z5062,(R (R Z995 u4 4) u24 24),(R (R Z995 u4 4) u24 24)⟩,⟨Z1845,(R (R Z5775 u48 48) u112 112),Z1845,Z1845⟩,⟨Z2693,(R (R Z6947 u24 24) u88 88),Z2693,Z2693⟩,⟨Z3617,(R (R Z7539 u24 24) u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R (R Z4036 u48 48) u72 72) u112 112),Z7702,(R u65 Z225 65)⟩,⟨Z1304,(R (R Z5243 u48 48) u112 112),Z1304,Z1304⟩,⟨Z2115,(R Z6136 u74 74),Z2115,Z2115⟩,⟨Z2992,(R Z7108 u74 74),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z551 79),Z4430,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1490,(R (R Z5393 u48 48) u112 112),Z1490,Z1490⟩,⟨Z2326,(R (R Z6378 u24 24) u88 88),Z2326,Z2326⟩,⟨(R Z3201 u54 54),(R Z7226 u82 82),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u15 Z760 15),Z4732,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1655,Z5601,Z1655,Z1655⟩,⟨(R u49 Z2550 49),Z6626,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3394,(R (R Z7407 u24 24) u88 88),Z3394,Z3394⟩⟩,⟨⟨Z1053,(R Z5103 u90 90),Z1053,Z1053⟩,⟨Z1896,(R Z5805 u102 102),Z1896,Z1896⟩,⟨(R u113 Z2744 113),Z6978,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3677,(R (R (R Z7558 u24 24) u88 88) u108 108),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3774,Z7617,(R u65 Z24 65)⟩,⟨(R (R Z1123 u82 82) u88 88),Z5141,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z1978,(R (R Z5848 u48 48) u112 112),Z1978,Z1978⟩,⟨(R u127 Z2840 127),Z7009,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4188,(R Z7743 u108 108),(R (R Z297 u72 72) u102 102)⟩,⟨Z1383,(R Z5282 u102 102),Z1383,Z1383⟩,⟨Z2146,(R Z6196 u82 82),Z2146,Z2146⟩,⟨(R u127 Z3051 127),(R (R Z7140 u74 74) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z669,Z4514,Z669,Z669⟩,⟨Z1511,(R Z5509 u90 90),Z1511,Z1511⟩,⟨Z2367,(R Z6432 u108 108),Z2367,Z2367⟩,⟨(R u63 Z3232 63),(R Z7256 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z889,(R Z4797 u72 72),Z889,Z889⟩,⟨(R Z1761 u102 102),(R Z5679 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2636 113),(R (R (R Z6887 u24 24) u74 74) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3493,(R (R Z7504 u24 24) u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3849,Z7652,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1236,Z5176,Z1236,Z1236⟩,⟨Z2029,(R (R Z6048 u24 24) u88 88),Z2029,Z2029⟩,⟨(R u118 Z2899 118),(R (R Z7050 u74 74) u82 82),(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨(R Z377 u24 24),Z4250,Z7800,(R Z377 u24 24)⟩,⟨Z1409,(R (R Z5331 u90 90) u102 102),Z1409,Z1409⟩,⟨(R (R Z2184 u74 74) u108 108),Z6260,(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨Z3106,(R Z7175 u82 82),Z3106,Z3106⟩⟩,⟨⟨Z717,(R (R (R Z4606 u48 48) u102 102) u112 112),Z717,Z717⟩,⟨Z1540,(R (R Z5542 u90 90) u102 102),Z1540,Z1540⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6500,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3260 127),(R Z7291 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z960,(R Z4881 u72 72),Z960,Z960⟩,⟨Z1817,(R (R Z5749 u48 48) u112 112),Z1817,Z1817⟩,⟨Z2678,(R (R Z6912 u82 82) u108 108),Z2678,Z2678⟩,⟨Z3575,(R (R Z7522 u24 24) u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),(R (R Z3959 u48 48) u112 112),Z7684,(R u76 (R u68 Z176 68) 76)⟩,⟨Z1291,(R Z5223 u90 90),Z1291,Z1291⟩,⟨(R (R Z2079 u72 72) u102 102),(R (R Z6102 u74 74) u82 82),(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨Z2961,(R (R (R (R Z7090 u24 24) u74 74) u88 88) u108 108),Z2961,Z2961⟩⟩,⟨⟨(R Z481 u12 12),(R Z4378 u90 90),Z7850,(R Z481 u12 12)⟩,⟨Z1452,Z5366,Z1452,Z1452⟩,⟨Z2245,(R (R Z6354 u24 24) u88 88),Z2245,Z2245⟩,⟨(R u127 Z3152 127),(R (R (R (R Z7210 u24 24) u82 82) u88 88) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4688,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5568 u48 48) u90 90) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2534 113),Z6566,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R Z3316 u112 112),Z7349,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u68 Z1006 68),Z5071,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1854 68),(R (R Z5785 u48 48) u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2697,(R (R Z6952 u24 24) u88 88),Z2697,Z2697⟩,⟨Z3632,(R (R Z7543 u24 24) u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4046 u72 72),Z7708,(R u65 Z233 65)⟩,⟨Z1308,Z5258,Z1308,Z1308⟩,⟨Z2125,(R Z6148 u74 74),Z2125,Z2125⟩,⟨Z3003,(R Z7114 u74 74),Z3003,Z3003⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),(R (R Z4456 u48 48) u112 112),(R u76 (R u68 Z599 68) 76),(R u76 (R u68 Z599 68) 76)⟩,⟨Z1494,(R (R Z5404 u48 48) u112 112),Z1494,Z1494⟩,⟨Z2330,(R (R Z6386 u24 24) u88 88),Z2330,Z2330⟩,⟨Z3209,(R (R Z7233 u82 82) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z787 79),(R Z4761 u72 72),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5608 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2570 113),Z6638,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3412,Z7428,Z3412,Z3412⟩⟩,⟨⟨Z1064,(R Z5108 u90 90),Z1064,Z1064⟩,⟨(R Z1919 u102 102),(R (R (R Z5813 u48 48) u102 102) u112 112),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u118 Z2788 118),Z6983,(R u118 Z2788 118),(R u118 Z2788 118)⟩,⟨Z3690,(R (R Z7565 u24 24) u88 88),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3800,Z7636,(R u65 Z28 65)⟩,⟨(R Z1153 u24 24),(R Z5148 u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2007,Z5852,Z2007,Z2007⟩,⟨(R u127 Z2849 127),Z7018,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4210,(R Z7754 u108 108),(R u15 Z308 15)⟩,⟨Z1390,(R (R Z5294 u48 48) u112 112),Z1390,Z1390⟩,⟨Z2150,(R Z6208 u82 82),Z2150,Z2150⟩,⟨(R u127 Z3062 127),(R Z7154 u74 74),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z689,Z4524,Z689,Z689⟩,⟨Z1515,(R Z5520 u90 90),Z1515,Z1515⟩,⟨Z2384,Z6448,Z2384,Z2384⟩,⟨(R u127 Z3248 127),(R Z7266 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z924,(R (R (R (R Z4822 u48 48) u72 72) u90 90) u112 112),Z924,Z924⟩,⟨Z1789,(R Z5708 u102 102),Z1789,Z1789⟩,⟨Z2656,(R Z6892 u74 74),Z2656,Z2656⟩,⟨Z3505,(R (R Z7508 u24 24) u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3864,Z7661,(R u1 Z102 1)⟩,⟨Z1260,(R (R Z5188 u48 48) u112 112),Z1260,Z1260⟩,⟨Z2034,Z6062,Z2034,Z2034⟩,⟨(R u49 Z2921 49),(R (R Z7063 u74 74) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4270,(R Z7809 u108 108),(R u1 Z414 1)⟩,⟨Z1425,(R (R (R Z5336 u48 48) u90 90) u112 112),Z1425,Z1425⟩,⟨(R (R Z2188 u74 74) u108 108),(R (R Z6294 u24 24) u88 88),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z3115,(R (R (R Z7188 u24 24) u82 82) u88 88),Z3115,Z3115⟩⟩,⟨⟨Z721,Z4628,Z721,Z721⟩,⟨(R Z1547 u90 90),(R Z5548 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u49 Z2515 49),Z6518,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3265 63),(R (R Z7309 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z966,(R Z4888 u72 72),Z966,Z966⟩,⟨Z1821,(R Z5759 u102 102),Z1821,Z1821⟩,⟨Z2682,Z6931,Z2682,Z2682⟩,⟨Z3589,(R (R Z7527 u24 24) u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z183 68),(R Z3986 u72 72),Z7691,(R u68 Z183 68)⟩,⟨Z1295,(R Z5228 u90 90),Z1295,Z1295⟩,⟨Z2083,(R (R (R Z6114 u24 24) u74 74) u88 88),Z2083,Z2083⟩,⟨Z2981,(R Z7097 u74 74),Z2981,Z2981⟩⟩,⟨⟨(R Z485 u12 12),(R Z4400 u90 90),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1470,(R Z5373 u102 102),Z1470,Z1470⟩,⟨(R (R Z2265 u12 12) u48 48),(R (R Z6362 u24 24) u88 88),(R (R Z2265 u12 12) u48 48),(R (R Z2265 u12 12) u48 48)⟩,⟨(R u127 Z3163 127),(R Z7215 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4706,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1628 u24 24),(R (R (R Z5573 u48 48) u90 90) u112 112),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2538 113),Z6580,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3321,(R Z7389 u108 108),Z3321,Z3321⟩⟩,⟨⟨Z1025,Z5078,Z1025,Z1025⟩,⟨(R u68 Z1863 68),(R (R (R Z5792 u48 48) u102 102) u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u49 Z2719 49),(R (R Z6958 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3641,(R (R Z7548 u24 24) u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z244,(R Z4134 u90 90),Z7714,Z244⟩,⟨Z1355,Z5266,Z1355,Z1355⟩,⟨Z2133,(R Z6166 u74 74),Z2133,Z2133⟩,⟨(R Z3013 u90 90),(R Z7120 u74 74),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z621 15),Z4466,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1499,(R (R Z5414 u48 48) u112 112),Z1499,Z1499⟩,⟨Z2344,(R (R Z6398 u24 24) u88 88),Z2344,Z2344⟩,⟨Z3213,(R Z7239 u82 82),Z3213,Z3213⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4774 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5623 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2594,(R Z6654 u108 108),Z2594,Z2594⟩,⟨Z3420,Z7478,Z3420,Z3420⟩⟩,⟨⟨Z1072,Z5116,Z1072,Z1072⟩,⟨Z1925,Z5821,Z1925,Z1925⟩,⟨(R u118 Z2797 118),Z6988,(R u118 Z2797 118),(R u118 Z2797 118)⟩,⟨Z3706,(R Z7573 u108 108),Z3706,Z3706⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33203 ok33203)
