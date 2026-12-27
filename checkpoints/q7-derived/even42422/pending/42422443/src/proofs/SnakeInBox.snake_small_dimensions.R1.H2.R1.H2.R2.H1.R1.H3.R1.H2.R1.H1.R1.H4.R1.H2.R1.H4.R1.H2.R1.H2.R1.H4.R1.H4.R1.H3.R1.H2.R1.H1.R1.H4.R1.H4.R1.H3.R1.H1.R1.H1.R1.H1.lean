import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s31125 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359063) (lf 7453313349478921994260) (lf 57349)) (node (lf 4362346521) (lf 8264925050528321617936) (lf 4362346521) (lf 4362346521)) (node (lf 5436383245) (lf 8265105217603160948794) (lf 5436383245) (lf 5436383245)) (node (lf 1076488969238724782) (lf 1062954527768805432) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 9731907719) (lf 878287698908119056) (lf 8707745998485074772004) (lf 9731907719)) (node (lf 59926672416805) (lf 7600923333064909127704) (lf 59926672416805) (lf 59926672416805)) (node (lf 12544308434414017740820) (lf 129755190755423) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 13872528070710259515448) (lf 1098993770618060882) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 87970662154376) (lf 14362894422) (lf 990899676335603760) (lf 87970662154376)) (node (lf 65424767508531) (lf 14630469676) (lf 65424767508531) (lf 65424767508531)) (node (lf 139103053766813) (lf 122605479002132) (lf 139103053766813) (lf 139103053766813)) (node (lf 1958079) (lf 8707691939896383438856) (lf 1958079) (lf 1958079))) (node (node (lf 1269787) (lf 1008919579315667022) (lf 8707908139066776682552) (lf 1269787)) (node (lf 1581121) (lf 100061195714604) (lf 1581121) (lf 1581121)) (node (lf 15369543845) (lf 909832139229970470) (lf 15369543845) (lf 15369543845)) (node (lf 3211559) (lf 7231952416195958210572) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597579) (lf 3473761) (lf 1062930883168305172) (lf 1597579)) (node (lf 303139) (lf 9298023783451228373008) (lf 303139) (lf 303139)) (node (lf 100949364644900102929432590) (lf 1116998268758130752) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577896691) (lf 1062957277017636932) (lf 16577896691) (lf 16577896691))) (node (node (lf 11476885643) (lf 1116999919636250640) (lf 765703199339659302) (lf 11476885643)) (node (lf 1071961176664227982) (lf 1116976278525575192) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 2040023) (lf 990866690986729480) (lf 2040023) (lf 2040023)) (node (lf 8255135803) (lf 1099008059235991647) (lf 8255135803) (lf 8255135803))) (node (node (lf 7748434236364146507923) (lf 113262784528428) (lf 134148203872304) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 123157516910646) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 945837291984273428) (lf 1843297) (lf 1843297)) (node (lf 17249018049) (lf 8560280116893024223240) (lf 17249018049) (lf 17249018049))) (node (node (lf 18143888187405) (lf 1008926174237950042) (lf 9003002007648207601732) (lf 18143888187405)) (node (lf 11953940565910645915652) (lf 1008926169741606956) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15503777959) (lf 882798991828877354) (lf 15503777959) (lf 15503777959)) (node (lf 3522871) (lf 9002902897670079692812) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11074084997) (lf 3457393) (lf 6789167521225479897124) (lf 11074084997)) (node (lf 1368103) (lf 1134986279256981520) (lf 1368103) (lf 1368103)) (node (lf 7584096337) (lf 117655261069396) (lf 7584096337) (lf 7584096337)) (node (lf 13724918087124272316500) (lf 1098987168514957382) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1171471) (lf 1116999920173121560) (lf 828755793683021866) (lf 1171471)) (node (lf 11289920815357227327522) (lf 783712104586002460) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 138003542139083) (lf 860285394758287372) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067245805) (lf 6789068426640514777096) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 5838675991) (lf 1008913530592428078) (lf 9002902918560800620594) (lf 5838675991)) (node (lf 136902151184537) (lf 123159127523406) (lf 136902151184537) (lf 136902151184537)) (node (lf 1876163) (lf 105014366699556) (lf 1876163) (lf 1876163)) (node (lf 3293449) (lf 738667307924226060) (lf 3293449) (lf 3293449))) (node (node (lf 8117288054694580748428) (lf 7084234350616960499728) (lf 8560280153176907939914) (lf 8117288054694580748428)) (node (lf 15637995717) (lf 9150449847353957941294) (lf 15637995717) (lf 15637995717)) (node (lf 15906726091) (lf 6375997488) (lf 15906726091) (lf 15906726091)) (node (lf 3195205) (lf 9003001976861882023948) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355786375) (lf 3219847) (lf 1098968476816900132) (lf 13355786375)) (node (lf 90068884478223274941366282) (lf 10201464856) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 981902380672499858) (lf 9150593986731289870426) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130791) (lf 115461539381328) (lf 16712130791) (lf 16712130791))) (node (node (lf 13892968591) (lf 360483) (lf 8707854088174666743850) (lf 13892968591)) (node (lf 16443138213) (lf 8265105201110486532124) (lf 16443138213) (lf 16443138213)) (node (lf 51133398294557) (lf 1044912086343999500) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007711) (lf 9002749773083725561864) (lf 1007711) (lf 1007711))) (node (node (lf 31337759285257) (lf 107214866874426) (lf 8117450199120411656248) (lf 31337759285257)) (node (lf 2072763) (lf 136354072559706) (lf 2072763) (lf 2072763)) (node (lf 7047258149) (lf 1004423674189283364) (lf 7047258149) (lf 7047258149)) (node (lf 3440925) (lf 8560054939110678544396) (lf 3440925) (lf 3440925))) (node (node (lf 1269911) (lf 105562780467216) (lf 9003002015344788996178) (lf 1269911)) (node (lf 981897982089117834) (lf 8265069186607118663734) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15906717924) (lf 97862910869554) (lf 15906717924) (lf 15906717924)) (node (lf 3408207) (lf 8707628896098669903892) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490135) (lf 8707691946493453205524) (lf 77978150488493595035746308)) (node (lf 6510092321) (lf 7600878292670588829712) (lf 6510092321) (lf 6510092321)) (node (lf 7315628101) (lf 927847083871420480) (lf 7315628101) (lf 7315628101)) (node (lf 62129722695729) (lf 1004411581708681284) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 684626317392527492) (lf 107212047745040) (lf 9002920925262728740900) (lf 684626317392527492)) (node (lf 11068532859376786292748) (lf 8265069170114444247064) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12618104422856248672278) (lf 666607518017028104) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130745) (lf 1044957723861254236) (lf 16712130745) (lf 16712130745))) (node (node (lf 5570207763) (lf 15033983072) (lf 108857020432432) (lf 5570207763)) (node (lf 101717107957927) (lf 16912449580) (lf 101717107957927) (lf 101717107957927)) (node (lf 1135030266232520860) (lf 882810540257738772) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658067553) (lf 9002902895471056437256) (lf 8658067553) (lf 8658067553))) (node (node (lf 3959644171) (lf 1135020368882270286) (lf 8117477227315245695044) (lf 3959644171)) (node (lf 12953526433) (lf 102260219002924) (lf 12953526433) (lf 12953526433)) (node (lf 7986815079) (lf 1004418176765280294) (lf 7986815079) (lf 7986815079)) (node (lf 3391789) (lf 8117396131735627300876) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1089541) (lf 3162467) (lf 9002956945263654748180) (lf 1089541)) (node (lf 1351843) (lf 963849490866536464) (lf 1351843) (lf 1351843)) (node (lf 131405532684431) (lf 113257214541902) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880275) (lf 1098986069003329604) (lf 16577880275) (lf 16577880275))) (node (node (lf 24740957921293) (lf 13087473688) (lf 909818389160394790) (lf 24740957921293)) (node (lf 62125695688749) (lf 105563585773596) (lf 62125695688749) (lf 62125695688749)) (node (lf 1843353) (lf 1062924286098661384) (lf 1843353) (lf 1843353)) (node (lf 16846315739) (lf 6272523563778688778248) (lf 16846315739) (lf 16846315739))) (node (node (lf 46731190542357) (lf 123156241842220) (lf 1044956066809086000) (lf 46731190542357)) (node (lf 66524279136281) (lf 123157785346106) (lf 66524279136281) (lf 66524279136281)) (node (lf 106390194929471084095471648) (lf 1004423673115541524) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3187075) (lf 9003056017858387312648) (lf 3187075) (lf 3187075))) (node (node (lf 10478164982626875818004) (lf 123156241973344) (lf 990900775847329862) (lf 10478164982626875818004)) (node (lf 56630687948871) (lf 136347495825452) (lf 56630687948871) (lf 56630687948871)) (node (lf 1621361843598311524) (lf 990885382885965866) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3391803) (lf 8560199054298754662412) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221601413) (lf 3178869) (lf 8707628904894762926116) (lf 13221601413)) (node (lf 10847144907794593103878) (lf 7084252369413516525592) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12396716473473078771728) (lf 1117015860944044116) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16712114419) (lf 945866978798223434) (lf 16712114419) (lf 16712114419))) (node (node (lf 5301739535) (lf 89620667007004) (lf 93463857463338) (lf 5301739535)) (node (lf 12282388627) (lf 9150404801462079504412) (lf 12282388627) (lf 12282388627)) (node (lf 9224371956933029675210) (lf 882782499154460684) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224719069) (lf 666607517010395144) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10268893319) (lf 878304194132918326) (lf 945853783786258482) (lf 10268893319)) (node (lf 67623924949035) (lf 14630469716) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892547) (lf 882810541331480612) (lf 1892547) (lf 1892547)) (node (lf 3490065) (lf 738667310071709708) (lf 3490065) (lf 3490065))) (node (node (lf 778273) (lf 9150269686876188377104) (lf 9003074068540780544074) (lf 778273)) (node (lf 15637995657) (lf 963865985285799982) (lf 15637995657) (lf 15637995657)) (node (lf 16846250187) (lf 122610311200816) (lf 16846250187) (lf 16846250187)) (node (lf 3162439) (lf 6272631656766815633428) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355901063) (lf 3441021) (lf 8707664933691781955620) (lf 13355901063)) (node (lf 837765199679471754) (lf 819738698689380376) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 51132995625029) (lf 1135043453861691504) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880247) (lf 127556167467088) (lf 16577880247) (lf 16577880247))) (node (node (lf 44531361882121) (lf 11678277678) (lf 1062947375842476080) (lf 44531361882121)) (node (lf 2007225) (lf 8265123215508996046876) (lf 2007225) (lf 2007225)) (node (lf 6510321749) (lf 1062972117002059788) (lf 6510321749) (lf 6510321749)) (node (lf 2105595) (lf 8117333079141820743688) (lf 2105595) (lf 2105595))) (node (node (lf 10330428900450345582600) (lf 107215269298240) (lf 891813886658396216) (lf 10330428900450345582600)) (node (lf 16980123805) (lf 138553498501216) (lf 16980123805) (lf 16980123805)) (node (lf 7852564549) (lf 1098983323445657636) (lf 7852564549) (lf 7852564549)) (node (lf 3359007) (lf 882782497342357516) (lf 3359007) (lf 3359007))) (node (node (lf 1237135) (lf 9664593936) (lf 9003074085033454960744) (lf 1237135)) (node (lf 5436432453) (lf 1116992771199762486) (lf 5436432453) (lf 5436432453)) (node (lf 1957999) (lf 1062954527366152242) (lf 1957999) (lf 1957999)) (node (lf 3178833) (lf 909808493555744788) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1335429) (lf 3440987) (lf 9002893894868871446548) (lf 1335429)) (node (lf 15100813469) (lf 9297978747454954586128) (lf 15100813469) (lf 15100813469)) (node (lf 12249052440094292082700) (lf 1135012667535818816) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 111225898279995991999184976) (lf 107758515519556) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5033385995) (lf 927831143100301328) (lf 1062939679261327396) (lf 5033385995)) (node (lf 91277957943850287122169870) (lf 8043744270026546003992) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430134423) (lf 1004393985495842824) (lf 14430134423) (lf 14430134423)) (node (lf 17249018089) (lf 1098999268176199772) (lf 17249018089) (lf 17249018089))) (node (node (lf 10403094675) (lf 16644333688) (lf 111056043720752) (lf 10403094675)) (node (lf 135802102669463) (lf 113261375242286) (lf 135802102669463) (lf 135802102669463)) (node (lf 794719) (lf 891794096455729172) (lf 794719) (lf 794719)) (node (lf 8658034753) (lf 9002920909869565952008) (lf 8658034753) (lf 8658034753))) (node (node (lf 12550643867) (lf 13087146068) (lf 990899676335702084) (lf 12550643867)) (node (lf 581699) (lf 1116998268757737516) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 1062954526560845862) (lf 6912794663) (lf 6912794663)) (node (lf 3162419) (lf 882782498147827724) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4630585349) (lf 3178857) (lf 9003056024455457079316) (lf 4630585349)) (node (lf 1351717) (lf 8265105194513416765456) (lf 1351717) (lf 1351717)) (node (lf 1071978770998018190) (lf 9298122896727891165262) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16309182643) (lf 122608834707526) (lf 16309182643) (lf 16309182643))) (node (node (lf 86321394720907) (lf 878301993096364056) (lf 1044926379994775590) (lf 86321394720907)) (node (lf 35737416605713) (lf 123155772080156) (lf 35737416605713) (lf 35737416605713)) (node (lf 1794139) (lf 666609717040283660) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 630578719991365640) (lf 2072701) (lf 2072701))) (node (node (lf 86321931657363) (lf 136352529055788) (lf 1099005860212703280) (lf 86321931657363)) (node (lf 1405189058732695576) (lf 12885590080) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1153045214564941984) (lf 1062930883168428052) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3293443) (lf 666609713886167052) (lf 3293443) (lf 3293443))) (node (node (lf 86322065875085) (lf 136352529055856) (lf 8707854103567829532742) (lf 86322065875085)) (node (lf 12027736550504384708614) (lf 819750795330633774) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16712016101) (lf 105015306240048) (lf 16712016101) (lf 16712016101)) (node (lf 3375425) (lf 1044912086343876620) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1105927) (lf 3342709) (lf 882795691481890852) (lf 1105927)) (node (lf 819750800901554310) (lf 9150287705672744402968) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 102158438020456222141603906) (lf 981902374027870294) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712114405) (lf 1044946177043005514) (lf 16712114405) (lf 16712114405))) (node (node (lf 9731956875) (lf 878307490923020316) (lf 1098971775351783466) (lf 9731956875)) (node (lf 8929061901273685835922) (lf 864776897878818844) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956382669815962) (lf 1004411577950584844) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139104664527069) (lf 8707529810309797806088) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14429642899) (lf 963877534855512118) (lf 9002956961756329164850) (lf 14429642899)) (node (lf 16845856947) (lf 16912449620) (lf 16845856947) (lf 16845856947)) (node (lf 1925283) (lf 909832139095752740) (lf 1925283) (lf 1925283)) (node (lf 3277077) (lf 9002749775282748817420) (lf 3277077) (lf 3277077))) (node (node (lf 188431) (lf 702640712344371216) (lf 1098993765584617552) (lf 188431)) (node (lf 1908873) (lf 1135002771931398190) (lf 1908873) (lf 1908873)) (node (lf 7584194667) (lf 129749620613168) (lf 7584194667) (lf 7584194667)) (node (lf 3293511) (lf 7453223277486374420500) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13745036271621) (lf 3383707) (lf 7453313358275015016484) (lf 13745036271621)) (node (lf 8633913991695749628042) (lf 1134990677302935576) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 46734814781461) (lf 105014501302310) (lf 46734814781461) (lf 46734814781461)) (node (lf 9150697582724241866934) (lf 129757338239056) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 82209907429036952849072136) (lf 12483584058) (lf 909828284765110320) (lf 82209907429036952849072136)) (node (lf 1351829) (lf 9150593952646429409308) (lf 1351829) (lf 1351829)) (node (lf 6510321693) (lf 860277698713649172) (lf 6510321693) (lf 6510321693)) (node (lf 2105535) (lf 909801896485978120) (lf 2105535) (lf 2105535))) (node (node (lf 12416393367) (lf 1008913531800387648) (lf 7748542339243313807416) (lf 12416393367)) (node (lf 532543) (lf 819750793317302316) (lf 532543) (lf 532543)) (node (lf 16443580645) (lf 860285396503117862) (lf 16443580645) (lf 16443580645)) (node (lf 3522847) (lf 945832893065068556) (lf 3522847) (lf 3522847))) (node (node (lf 1826959) (lf 864770297587662864) (lf 1826959) (lf 1826959)) (node (lf 6241738821) (lf 1008906379606097974) (lf 6241738821) (lf 6241738821)) (node (lf 7584210991) (lf 882810542673657912) (lf 7584210991) (lf 7584210991)) (node (lf 3342673) (lf 1044916484390125588) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 8560199058696801173524) (lf 1335431)) (node (lf 12953329809) (lf 7896071233846752313360) (lf 12953329809) (lf 12953329809)) (node (lf 1695823) (lf 8265123235300205346880) (lf 1695823) (lf 1695823)) (node (lf 1990771) (lf 990899682979577924) (lf 1990771) (lf 1990771))) (node (node (lf 11476770955) (lf 1008895936393117712) (lf 8707854084876131860516) (lf 11476770955)) (node (lf 131403384938639) (lf 8265123213309972791320) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798001593970114710) (lf 882780300131205128) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615731) (lf 1062977070374420584) (lf 8389615731) (lf 8389615731))) (node (node (lf 14161207443) (lf 107214061027372) (lf 115454224498736) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 11677859886) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843423) (lf 1004413777510744084) (lf 1843423) (lf 1843423)) (node (lf 17249050873) (lf 1062924286098538504) (lf 17249050873) (lf 17249050873))) (node (node (lf 14698373275) (lf 1008923975214694486) (lf 8560235113882099269700) (lf 14698373275)) (node (lf 1630403) (lf 123151745450028) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 105014769352746) (lf 16040911047) (lf 16040911047)) (node (lf 3326259) (lf 8707745985290935238668) (lf 3326259) (lf 3326259)))) (node (node (node (lf 2483200005) (lf 3244397) (lf 747687703466000420) (lf 2483200005)) (node (lf 1315106069256880132) (lf 981863891120898064) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 5436465169) (lf 9298167932724164952142) (lf 5436465169) (lf 5436465169)) (node (lf 66528306159701) (lf 1004423676470984774) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 79174300680324) (lf 963877532842246168) (lf 8560199068592405823526) (lf 79174300680324)) (node (lf 11216124826914795126800) (lf 819740897712635932) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 104576584825608357357961242) (lf 860278797688422412) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14020102025499227619436) (lf 9002641686692668473352) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10268876933) (lf 927848737299611694) (lf 9002893911361545863218) (lf 10268876933)) (node (lf 106115288719513) (lf 12885819456) (lf 106115288719513) (lf 106115288719513)) (node (lf 106994141370981130044981282) (lf 1099000914557960212) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3383707) (lf 8707529812508821061644) (lf 3383707) (lf 3383707))) (node (node (lf 10537312397) (lf 83572547584016) (lf 1062960569982255178) (lf 10537312397)) (node (lf 14430036103) (lf 864786791604420654) (lf 14430036103) (lf 14430036103)) (node (lf 7315742763) (lf 122608700391472) (lf 7315742763) (lf 7315742763)) (node (lf 3506497) (lf 8560235083095773691916) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4765048839) (lf 3449251) (lf 945846087204601892) (lf 4765048839)) (node (lf 8486322024707295297670) (lf 100065759117336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102158438020456222074355730) (lf 9298167937122211463254) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147479) (lf 1062960569982378058) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745222795) (lf 1008895937198424092) (lf 8707755008982864412714) (lf 11745222795)) (node (lf 1466533) (lf 927827292662120476) (lf 1466533) (lf 1466533)) (node (lf 68725987057755) (lf 122604942393356) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445872513900345131228) (lf 7453223270889304653832) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 7896026202252887867526) (lf 1116999922186387510) (lf 9003074055346641010738) (lf 7896026202252887867526)) (node (lf 1581243) (lf 136353804124246) (lf 1581243) (lf 1581243)) (node (lf 1876069) (lf 945860936114782244) (lf 1876069) (lf 1876069)) (node (lf 3424537) (lf 765688905688498188) (lf 3424537) (lf 3424537))) (node (node (lf 1319063) (lf 9664036880) (lf 1062977062656868432) (lf 1319063)) (node (lf 99740291233317385788735498) (lf 7600923349557583544374) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8389500973) (lf 1004410480989077554) (lf 8389500973) (lf 8389500973)) (node (lf 3244363) (lf 8707601874500905631764) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1188963496369373188) (lf 3506559) (lf 8707691955289546227748) (lf 1188963496369373188)) (node (lf 24741897609229) (lf 7600878297068635340824) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327672045589) (lf 122608834625599) (lf 64327672045589) (lf 64327672045589)) (node (lf 70926621122665) (lf 1004423677276291154) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 720655664502898824) (lf 13826023502) (lf 1062950674377408560) (lf 720655664502898824)) (node (lf 1098979476094877844) (lf 12885426220) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 68725718556701) (lf 1004393986301149204) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023663) (lf 1062924286098276360) (lf 2023663) (lf 2023663))) (node (node (lf 12416393365) (lf 113262784577614) (lf 1044936275599687736) (lf 12416393365)) (node (lf 1581247) (lf 981880382318559276) (lf 1581247) (lf 1581247)) (node (lf 15906676933) (lf 882810541465698342) (lf 15906676933) (lf 15906676933)) (node (lf 3260709) (lf 1098955282677366796) (lf 3260709) (lf 3260709))) (node (node (lf 2214830097) (lf 79172353753104) (lf 2214830097) (lf 2214830097)) (node (lf 6241738765) (lf 864793388674187322) (lf 6241738765) (lf 6241738765)) (node (lf 16040943791) (lf 101161445752888) (lf 16040943791) (lf 16040943791)) (node (lf 3277139) (lf 7748434233061047418900) (lf 3277139) (lf 3277139)))))) (node (node (node (node (node (lf 155653) (lf 3408215) (lf 828743700665794580) (lf 155653)) (node (lf 6509830169) (lf 783705507516235792) (lf 6509830169) (lf 6509830169)) (node (lf 7315628113) (lf 1008908578629353530) (lf 7315628113) (lf 7315628113)) (node (lf 62129856913457) (lf 1062950674377728056) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 84122371432581) (lf 10939924496) (lf 7748542328248197529636) (lf 84122371432581)) (node (lf 59926672416781) (lf 8265006119719660945432) (lf 59926672416781) (lf 59926672416781)) (node (lf 1761367) (lf 860264503768612872) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259417144) (lf 1098993765584724050) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1204243) (lf 14631067738) (lf 1044942872669356080) (lf 1204243)) (node (lf 65424633258023) (lf 15033172012) (lf 65424633258023) (lf 65424633258023)) (node (lf 139103322218653) (lf 860285395295158292) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445859000902036996286) (lf 7748515291257270468616) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 3959660571) (lf 113260637323342) (lf 7453376426261984362564) (lf 3959660571)) (node (lf 11806492703664705568800) (lf 100063074762796) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 9003074085041038983332) (lf 1004413778718703654) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3309863) (lf 7305739392490930634764) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335443) (lf 3490145) (lf 1098959680724140052) (lf 1335443)) (node (lf 319523) (lf 927820693713305616) (lf 319523) (lf 319523)) (node (lf 131405532717255) (lf 1135012667536048192) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846332147) (lf 1062957271447494724) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624500363) (lf 1135014318145765392) (lf 828753594659766310) (lf 13624500363)) (node (lf 8781505959233624260750) (lf 1134990677303492632) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761433) (lf 990866691188293640) (lf 1761433) (lf 1761433)) (node (lf 16980599027) (lf 1099008066416705644) (lf 16980599027) (lf 16980599027))) (node (node (lf 1220629) (lf 13086916652) (lf 990907372917112880) (lf 1220629)) (node (lf 1515577) (lf 12214730806) (lf 1515577) (lf 1515577)) (node (lf 12987084341976450695248) (lf 1004418175557320724) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 17248821441) (lf 8707854069482969071624) (lf 17248821441) (lf 17248821441))) (node (node (lf 51129237020685) (lf 1008926176385433690) (lf 8707908145663846449220) (lf 51129237020685)) (node (lf 15369543813) (lf 119854284357676) (lf 15369543813) (lf 15369543813)) (node (lf 1908841) (lf 1004410480452206634) (lf 1908841) (lf 1908841)) (node (lf 3277113) (lf 909804095912099852) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13221568645) (lf 3482023) (lf 7231889378995314442276) (lf 13221568645)) (node (lf 30239724199943) (lf 9298275985030361579536) (lf 30239724199943) (lf 30239724199943)) (node (lf 6510223377) (lf 1008926169741606996) (lf 6510223377) (lf 6510223377)) (node (lf 13724936101522781798484) (lf 1099000917913403462) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1140973579) (lf 1135014318682636312) (lf 882798990016774186) (lf 1140973579)) (node (lf 11289920813158002606098) (lf 7084369465202851627036) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 121510733373595) (lf 860288693293219852) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599021) (lf 7231790284410349322248) (lf 16980599021) (lf 16980599021))) (node (node (lf 5838659591) (lf 107214061568046) (lf 909824986633027634) (lf 5838659591)) (node (lf 1116998273120780440) (lf 13825343566) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1876131) (lf 90166329212964) (lf 1876131) (lf 1876131)) (node (lf 3326217) (lf 6789140486433576091660) (lf 3326217) (lf 3326217))) (node (node (lf 270363) (lf 7600743184681767469072) (lf 8707854105766852788298) (lf 270363)) (node (lf 13356277897) (lf 8265069182209072152622) (lf 13356277897) (lf 13356277897)) (node (lf 15906726059) (lf 115461539381296) (lf 15906726059) (lf 15906726059)) (node (lf 3260741) (lf 8707908114877520871436) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208351879) (lf 3375485) (lf 7453286336677250744356) (lf 11208351879)) (node (lf 90068884532266470469812234) (lf 136349643374616) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1089988771729391762) (lf 9298167939321234718810) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130775) (lf 115455096930384) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187857) (lf 1335340) (lf 8707908131370195288106) (lf 1187857)) (node (lf 16443138197) (lf 963856089681149980) (lf 16443138197) (lf 16443138197)) (node (lf 8389369947) (lf 1044957718492545036) (lf 8389369947) (lf 8389369947)) (node (lf 974959) (lf 747672308155727880) (lf 974959) (lf 974959))) (node (node (lf 10330320810210796666888) (lf 1116999922454822970) (lf 8560172056890246201400) (lf 10330320810210796666888)) (node (lf 16980074653) (lf 138553095848026) (lf 16980074653) (lf 16980074653)) (node (lf 7852630117) (lf 1044925280483532836) (lf 7852630117) (lf 7852630117)) (node (lf 3473693) (lf 8707628891700623392780) (lf 3473693) (lf 3473693))) (node (node (lf 1269903) (lf 113259361976336) (lf 9003074072938827055186) (lf 1269903)) (node (lf 1053955576127045770) (lf 927841586313281590) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16913375466) (lf 945860937054306354) (lf 16913375466) (lf 16913375466)) (node (lf 3440975) (lf 828743699055116308) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1106053) (lf 3539287) (lf 882786896194338836) (lf 1106053)) (node (lf 10805813401) (lf 8264961079325340647440) (lf 10805813401) (lf 10805813401)) (node (lf 6241689613) (lf 9150512907644345892928) (lf 6241689613) (lf 6241689613)) (node (lf 62129722499121) (lf 909834889686761540) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1138699) (lf 878297594512916496) (lf 945846087204864036) (lf 1138699)) (node (lf 1433647) (lf 927825093638864920) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248573974) (lf 860277697908342792) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17249018101) (lf 1062970471157170268) (lf 17249018101) (lf 17249018101))) (node (node (lf 3422740499) (lf 1335408) (lf 990900775847247920) (lf 3422740499)) (node (lf 101717107957911) (lf 100067235512366) (lf 101717107957911) (lf 101717107957911)) (node (lf 138553297944732) (lf 882786897200971796) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658067521) (lf 7748542312855034740744) (lf 8658067521) (lf 8658067521))) (node (node (lf 6107389979) (lf 119859854393428) (lf 8560199085085080240196) (lf 6107389979)) (node (lf 17248559289) (lf 927847081589604396) (lf 17248559289) (lf 17248559289)) (node (lf 7047274567) (lf 990896932522786854) (lf 7047274567) (lf 7047274567)) (node (lf 3457325) (lf 8560117989505461846028) (lf 3457325) (lf 3457325)))) (node (node (node (lf 872488965) (lf 3195235) (lf 8707854076080038838292) (lf 872488965)) (node (lf 1368227) (lf 1008885487811330064) (lf 1368227) (lf 1368227)) (node (lf 1071978770998051014) (lf 8043744299713359953998) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577880243) (lf 909835982755938374) (lf 16577880243) (lf 16577880243))) (node (node (lf 1946296333) (lf 89620398571544) (lf 91264834207782) (lf 1946296333)) (node (lf 35737416622097) (lf 113260167282716) (lf 35737416622097) (lf 35737416622097)) (node (lf 16711950489) (lf 1098983321566609416) (lf 16711950489) (lf 16711950489)) (node (lf 16846315707) (lf 630578717843881992) (lf 16846315707) (lf 16846315707))) (node (node (lf 10182728842672787832836) (lf 123158389325868) (lf 1062970465587003440) (lf 10182728842672787832836)) (node (lf 66524816023577) (lf 12483166266) (lf 66524816023577) (lf 66524816023577)) (node (lf 12987084341976450596896) (lf 1044940126843371540) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3195139) (lf 9003074032256896827400) (lf 3195139) (lf 3195139))) (node (node (lf 10478164982626875817996) (lf 123158389456992) (lf 1044943972181082182) (lf 10478164982626875817996)) (node (lf 12027736550504854511682) (lf 138546787516460) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1621361844068098150) (lf 1004423674591936554) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3506491) (lf 8707773006888699510796) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074183301) (lf 3195253) (lf 9002776810074652622884) (lf 11074183301)) (node (lf 10847144912192639614982) (lf 7895909108658213191704) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1728595) (lf 1135030259721961556) (lf 1728595) (lf 1728595)) (node (lf 16980549875) (lf 1004418179181199434) (lf 16980549875) (lf 16980549875))) (node (node (lf 3154239499) (lf 107212853051420) (lf 945849385739485226) (lf 3154239499)) (node (lf 16308953267) (lf 7896044218846057807900) (lf 16308953267) (lf 16308953267)) (node (lf 8191345281055680184474) (lf 1004410478438940684) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224653533) (lf 7748299118475156291592) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12282175639) (lf 878307492667850806) (lf 990889780731052082) (lf 12282175639)) (node (lf 11584834533905444192282) (lf 15033172052) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1892515) (lf 882795693293994020) (lf 1892515) (lf 1892515)) (node (lf 3522833) (lf 8117306059743079727116) (lf 3522833) (lf 3522833))) (node (node (lf 221207) (lf 9297843639466133225488) (lf 990907372917112912) (lf 221207)) (node (lf 1908933) (lf 8265123225404600696878) (lf 1908933) (lf 1908933)) (node (lf 16846250155) (lf 127556167467056) (lf 16846250155) (lf 16846250155)) (node (lf 3211591) (lf 738671705970737172) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13356032135) (lf 3506557) (lf 9002812838871671652388) (lf 13356032135)) (node (lf 1053944579064422562) (lf 864774695634173976) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 64327672045651) (lf 105012756471820) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577781975) (lf 127550328922192) (lf 16577781975) (lf 16577781975))) (node (node (lf 44533509398541) (lf 13087653934) (lf 1098976173398310960) (lf 44533509398541)) (node (lf 12416491669) (lf 981870488190664732) (lf 12416491669) (lf 12416491669)) (node (lf 68725987057749) (lf 1098983321835044876) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105591) (lf 8707628889501600137224) (lf 2105591) (lf 2105591))) (node (node (lf 84122774184073) (lf 963875884313002048) (lf 7748524324844804292664) (lf 84122774184073)) (node (lf 2072733) (lf 16643981424) (lf 2072733) (lf 2072733)) (node (lf 7852564517) (lf 1098968476817285156) (lf 7852564517) (lf 7852564517)) (node (lf 3408159) (lf 891789696731316236) (lf 3408159) (lf 3408159))) (node (node (lf 1564823) (lf 136349106503696) (lf 1564823) (lf 1564823)) (node (lf 6241787979) (lf 8043744286519220420662) (lf 6241787979) (lf 6241787979)) (node (lf 7584211051) (lf 1062947375842844722) (lf 7584211051) (lf 7584211051)) (node (lf 3211601) (lf 81369229557780) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1597573) (lf 3473755) (lf 891794095449096212) (lf 1597573)) (node (lf 10805780625) (lf 9150422809263519252496) (lf 10805780625) (lf 10805780625)) (node (lf 12249124504285802479628) (lf 8043744292016778559552) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 111225898279995991999184944) (lf 122608700489796) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 5033517067) (lf 107212048072720) (lf 1098968476817162276) (lf 5033517067)) (node (lf 96218744414351) (lf 963853890657894424) (lf 96218744414351) (lf 96218744414351)) (node (lf 16577650887) (lf 105012487651336) (lf 16577650887) (lf 16577650887)) (node (lf 17249018041) (lf 1098999263142862940) (lf 17249018041) (lf 17249018041))) (node (node (lf 12013707411) (lf 16644595832) (lf 990902974870536240) (lf 12013707411)) (node (lf 100617327796375) (lf 11677630510) (lf 100617327796375) (lf 100617327796375)) (node (lf 778331) (lf 1004411578487455764) (lf 778331) (lf 778331)) (node (lf 8657969249) (lf 945830694042075144) (lf 8657969249) (lf 8657969249))) (node (node (lf 14698127515) (lf 136352529055828) (lf 1044942872669454404) (lf 14698127515)) (node (lf 614467) (lf 1135012667535654956) (lf 614467) (lf 614467)) (node (lf 16040927463) (lf 1062972118746890278) (lf 16040927463) (lf 16040927463)) (node (lf 3195187) (lf 7748515293456293724172) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1409392645) (lf 3211625) (lf 9003074038853966594068) (lf 1409392645)) (node (lf 1315075282931302404) (lf 963849492611383312) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 8781650092016033906830) (lf 8265123242996786741326) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224480056519836713138) (lf 945864779774967878) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 86321394720901) (lf 878307490654584856) (lf 1062940778772693030) (lf 86321394720901)) (node (lf 62126769446957) (lf 10469900316) (lf 62126769446957) (lf 62126769446957)) (node (lf 51133398278219) (lf 1004384090159480844) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732084845) (lf 8117197971152999383048) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10268876947) (lf 138549404860460) (lf 1099008059235991600) (lf 10268876947)) (node (lf 12953526455) (lf 117660629778496) (lf 12953526455) (lf 12953526455)) (node (lf 843877) (lf 1062972117538930708) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 7748299120674179547148) (lf 3350935) (lf 3350935))) (node (node (lf 10537361549) (lf 138551552344176) (lf 945866977925791818) (lf 10537361549)) (node (lf 14430101703) (lf 9150404811357684154414) (lf 14430101703) (lf 14430101703)) (node (lf 136355080093924) (lf 105015708942384) (lf 136355080093924) (lf 136355080093924)) (node (lf 3408193) (lf 1062926485121794060) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2617319431) (lf 3252619) (lf 891802890870849572) (lf 2617319431)) (node (lf 1035927981531652258) (lf 9297861658262689251352) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 102157552558725185994768402) (lf 9150566962934502342742) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16980549861) (lf 1044946171204460618) (lf 16980549861) (lf 16980549861))) (node (node (lf 9731956871) (lf 927848736091652124) (lf 828755795293700138) (lf 9731956871)) (node (lf 1515699) (lf 9150449837458353291292) (lf 1515699) (lf 1515699)) (node (lf 1810525) (lf 909804096918732812) (lf 1810525) (lf 1810525)) (node (lf 16980549869) (lf 9002677715489687502856) (lf 16980549869) (lf 16980549869))) (node (node (lf 12282159239) (lf 981891933365026870) (lf 9003001997752602951730) (lf 12282159239)) (node (lf 12550758555) (lf 119861129461846) (lf 12550758555) (lf 12550758555)) (node (lf 1990851) (lf 909817291058266148) (lf 1990851) (lf 1990851)) (node (lf 3293461) (lf 6272640659568023879692) (lf 3293461) (lf 3293461))) (node (node (lf 778263) (lf 7895909104260166680592) (lf 1044956066809086032) (lf 778263)) (node (lf 127556637982856) (lf 7084387493895012302902) (lf 127556637982856) (lf 127556637982856)) (node (lf 8389533805) (lf 134153237332016) (lf 8389533805) (lf 8389533805)) (node (lf 3342663) (lf 738671708118220820) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9739988966106397196292) (lf 3408255) (lf 828752496758816804) (lf 9739988966106397196292)) (node (lf 26941055131685) (lf 6715398552731947221016) (lf 26941055131685) (lf 26941055131685)) (node (lf 64327135158293) (lf 105015306608690) (lf 64327135158293) (lf 64327135158293)) (node (lf 2039929) (lf 134148203995216) (lf 2039929) (lf 2039929))) (node (node (lf 79724190736521) (lf 13087752250) (lf 101160438923312) (lf 79724190736521)) (node (lf 2007205) (lf 11677319212) (lf 2007205) (lf 2007205)) (node (lf 68725987057693) (lf 738671709124853780) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056439) (lf 74772159791112) (lf 2056439) (lf 2056439))) (node (node (lf 88520954912905) (lf 107215269527616) (lf 8707773031077955321912) (lf 88520954912905)) (node (lf 516155) (lf 864786790262095916) (lf 516155) (lf 516155)) (node (lf 15638241477) (lf 1004400584578973734) (lf 15638241477) (lf 15638241477)) (node (lf 3178789) (lf 990868890009862156) (lf 3178789) (lf 3178789))) (node (node (lf 8191210140627507527822) (lf 927820693310373904) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7315480645) (lf 9150593966940080570422) (lf 7315480645) (lf 7315480645)) (node (lf 7449927727) (lf 1004410481391730744) (lf 7449927727) (lf 7449927727)) (node (lf 3162451) (lf 1062930883168043028) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1597575) (lf 3375457) (lf 9002920916466635718676) (lf 1597575)) (node (lf 15100813457) (lf 8265006115321614434320) (lf 15100813457) (lf 15100813457)) (node (lf 44535523139655) (lf 981890279399964736) (lf 44535523139655) (lf 44535523139655)) (node (lf 7852679251) (lf 990899676537126980) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624254603) (lf 1008913528579162128) (lf 9003001990056021557284) (lf 13624254603)) (node (lf 855780147877691534) (lf 981868289167409176) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1843415) (lf 891787499385962504) (lf 1843415) (lf 1843415)) (node (lf 8389615707) (lf 1099005865245966440) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013756563) (lf 107214597963820) (lf 120952453726256) (lf 12013756563)) (node (lf 9076653869361651925158) (lf 136351119769646) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827035) (lf 81370236452884) (lf 1827035) (lf 1827035)) (node (lf 17249050849) (lf 1098953083654373384) (lf 17249050849) (lf 17249050849))) (node (node (lf 8043618171440365453450) (lf 1008923977362178134) (lf 8707809066472044118084) (lf 8043618171440365453450)) (node (lf 1663171) (lf 7516880940) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 860285396771553322) (lf 16040911015) (lf 16040911015)) (node (lf 3359031) (lf 8117459182130410602508) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630683653) (lf 3285391) (lf 8707610890496253411364) (lf 4630683653)) (node (lf 10773348923200854310916) (lf 1008885488885170192) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 62128917192783) (lf 1117005965339525198) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727597867093) (lf 1044943972181205062) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 85771571798154) (lf 1008895936929988632) (lf 1044926379995037734) (lf 85771571798154)) (node (lf 1466419) (lf 864776894657429532) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357895706) (lf 1004393985764278284) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14020102025499227619420) (lf 6051198663690790535176) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 702645114753925252) (lf 107214061338670) (lf 7453376416366379712562) (lf 702645114753925252)) (node (lf 136902151184567) (lf 136352327729216) (lf 136902151184567) (lf 136902151184567)) (node (lf 1892581) (lf 860278799299035172) (lf 1892581) (lf 1892581)) (node (lf 3178761) (lf 9002677717688710758412) (lf 3178761) (lf 3178761))) (node (node (lf 121506572181645) (lf 684626311150501904) (lf 8117513259410799607882) (lf 121506572181645)) (node (lf 127008023109831) (lf 7896071250339426730030) (lf 127008023109831) (lf 127008023109831)) (node (lf 7181262891) (lf 111063492804656) (lf 7181262891) (lf 7181262891)) (node (lf 3522881) (lf 9002956940865608237068) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9597689991) (lf 3506553) (lf 990882084149395492) (lf 9597689991)) (node (lf 1400875) (lf 105563317338136) (lf 1400875) (lf 1400875)) (node (lf 133605361377491) (lf 1135024762163953750) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147447) (lf 1062972121162809418) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892706443) (lf 1008913529384468508) (lf 8707773023381373927466) (lf 13892706443)) (node (lf 1466517) (lf 981870486714220572) (lf 1466517) (lf 1466517)) (node (lf 53332555816989) (lf 945832893937762316) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056891) (lf 738665111048454152) (lf 1056891) (lf 1056891))) (node (node (lf 1253401) (lf 1135014320695902262) (lf 7453367412465659838520) (lf 1253401)) (node (lf 12953542813) (lf 138552827412566) (lf 12953542813) (lf 12953542813)) (node (lf 7315726437) (lf 945846088077295652) (lf 7315726437) (lf 7315726437)) (node (lf 3490073) (lf 6567806579146423091212) (lf 3490073) (lf 3490073))) (node (node (lf 1319055) (lf 95667175669776) (lf 1099005860212703312) (lf 1319055)) (node (lf 129207314800843) (lf 864791189650931766) (lf 129207314800843) (lf 129207314800843)) (node (lf 110016824881924623630630956) (lf 1004411580500721714) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3260747) (lf 9002749779680795328532) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1188963496839159814) (lf 3539327) (lf 882795692287361060) (lf 1188963496839159814)) (node (lf 59926403964965) (lf 8264961083723387158552) (lf 59926403964965) (lf 59926403964965)) (node (lf 64327135043605) (lf 111063492976714) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926621122617) (lf 1044950569250971730) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 79724123619464) (lf 688163) (lf 909834881834975280) (lf 79724123619464)) (node (lf 1499191) (lf 13825065004) (lf 1499191) (lf 1499191)) (node (lf 8389369885) (lf 860280997248581652) (lf 8389369885) (lf 8389369885)) (node (lf 2023647) (lf 1098953083654111240) (lf 2023647) (lf 2023647))) (node (node (lf 101715631349897) (lf 963883583041880142) (lf 1062950674377605176) (lf 101715631349897)) (node (lf 1564859) (lf 95665028186156) (lf 1564859) (lf 1564859)) (node (lf 15906676901) (lf 1004410480183771174) (lf 15906676901) (lf 15906676901)) (node (lf 3309861) (lf 8560090967907697573900) (lf 3309861) (lf 3309861))) (node (node (lf 4362346525) (lf 1116971880478507024) (lf 4362346525) (lf 4362346525)) (node (lf 7315480589) (lf 864793390553235514) (lf 7315480589) (lf 7315480589)) (node (lf 16040911055) (lf 945860937456959544) (lf 16040911055) (lf 16040911055)) (node (lf 3293523) (lf 9002812830075578630164) (lf 3293523) (lf 3293523)))))) (node (node (node (node (node (lf 286725) (lf 3424599) (lf 8117396136133673811988) (lf 286725)) (node (lf 4362346513) (lf 6863008529720864587792) (lf 4362346513) (lf 4362346513)) (node (lf 6241787917) (lf 9150593969139103825978) (lf 6241787917) (lf 6241787917)) (node (lf 70926084186217) (lf 1098983324787834936) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9731907717) (lf 13087408144) (lf 8117477209723059650596) (lf 9731907717)) (node (lf 59926403915789) (lf 864774698855563288) (lf 59926403915789) (lf 59926403915789)) (node (lf 47834326425623) (lf 630578720997998600) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130805) (lf 1044956072647655516) (lf 16712130805) (lf 16712130805))) (node (node (lf 1812111379) (lf 14631329882) (lf 1062957271447273520) (lf 1812111379)) (node (lf 93696104730989123407855638) (lf 917548) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138553499295962) (lf 1004400583371014164) (lf 138553499295962) (lf 138553499295962)) (node (lf 8658067577) (lf 9002893888271801679880) (lf 8658067577) (lf 8658067577))) (node (node (lf 6107144219) (lf 113262784806990) (lf 909834882237677636) (lf 6107144219)) (node (lf 11806492703664705503264) (lf 1116992771199516716) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1892455) (lf 105014501179430) (lf 1892455) (lf 1892455)) (node (lf 3162411) (lf 7453313345080875483148) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597587) (lf 3514795) (lf 8117513229723985657876) (lf 1597587)) (node (lf 352291) (lf 8265069165716397735952) (lf 352291) (lf 352291)) (node (lf 113813078204559) (lf 963883575726997582) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662547) (lf 1062972120760156228) (lf 16443662547) (lf 16443662547))) (node (node (lf 1155085) (lf 878287699444989976) (lf 882796790993518630) (lf 1155085)) (node (lf 35737416622125) (lf 10469343260) (lf 35737416622125) (lf 35737416622125)) (node (lf 16711868569) (lf 1004423672310235144) (lf 16711868569) (lf 16711868569)) (node (lf 16980599019) (lf 5460866824533992112136) (lf 16980599019) (lf 16980599019))) (node (node (lf 15944596496403) (lf 117660831105068) (lf 1062964968028782640) (lf 15944596496403)) (node (lf 35737953558553) (lf 136351656640566) (lf 35737953558553) (lf 35737953558553)) (node (lf 12986944728738600452128) (lf 990896931314827284) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 1157563659344150720) (lf 9003001974662858768392) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 10477894764999764770828) (lf 119859854573658) (lf 9003074065242245660740) (lf 10477894764999764770828)) (node (lf 125357547602052) (lf 123152819290156) (lf 125357547602052) (lf 125357547602052)) (node (lf 13282196226605860044900) (lf 93464864358442) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326265) (lf 7748542315054057996300) (lf 3326265) (lf 3326265)))) (node (node (node (lf 10000375941) (lf 3506545) (lf 765702101975515172) (lf 10000375941)) (node (lf 10846928735012479320070) (lf 85772107743256) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7583965201) (lf 1135026961187029076) (lf 7583965201) (lf 7583965201)) (node (lf 13724936103172250566740) (lf 111057050402890) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1140973575) (lf 10940022812) (lf 891806189405732906) (lf 1140973575)) (node (lf 11289920815357025861650) (lf 7896026204447548293148) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 138003407855819) (lf 1004403881369075724) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599005) (lf 7305577260705321746440) (lf 16980599005) (lf 16980599005))) (node (node (lf 5838921751) (lf 1116999921649516590) (lf 8560199075189475590194) (lf 5838921751)) (node (lf 1531963) (lf 136353267253326) (lf 1531963) (lf 1531963)) (node (lf 1925351) (lf 860285396368900132) (lf 1925351) (lf 1925351)) (node (lf 3375377) (lf 7231862344203410636812) (lf 3375377) (lf 3375377))) (node (node (lf 270359) (lf 8264825971336519286800) (lf 9003002010946742485066) (lf 270359)) (node (lf 1908935) (lf 1008901980485746734) (lf 1908935) (lf 1908935)) (node (lf 16040943819) (lf 120959097602096) (lf 16040943819) (lf 16040943819)) (node (lf 3293509) (lf 9003056020057410568204) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355835527) (lf 3391869) (lf 801730898994544676) (lf 13355835527)) (node (lf 102816082649227) (lf 138548666662936) (lf 102816082649227) (lf 102816082649227)) (node (lf 1089990970752647314) (lf 1117015860944175200) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130743) (lf 120952655151184) (lf 16712130743) (lf 16712130743))) (node (node (lf 26939175854093) (lf 548908) (lf 97861903990832) (lf 26939175854093)) (node (lf 1515685) (lf 9150548916650155622428) (lf 1515685) (lf 1515685)) (node (lf 6241869853) (lf 1062926485121654796) (lf 6241869853) (lf 6241869853)) (node (lf 974943) (lf 765686706665242632) (lf 974943) (lf 974943))) (node (node (lf 10330428900450345598996) (lf 927848738507571264) (lf 8707746009480191049784) (lf 10330428900450345598996)) (node (lf 1581213) (lf 15033303136) (lf 1581213) (lf 1581213)) (node (lf 7315693637) (lf 1062954526426628132) (lf 7315693637) (lf 7315693637)) (node (lf 3490077) (lf 801717702841729036) (lf 3490077) (lf 3490077))) (node (node (lf 1564827) (lf 9664364560) (lf 8707908158857985982556) (lf 1564827)) (node (lf 1053962173196812426) (lf 9150512902146787754038) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 138554371817700) (lf 990896933328093234) (lf 138554371817700) (lf 138554371817700)) (node (lf 3457359) (lf 882786895388868628) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 7748515297854340235284) (lf 1138821)) (node (lf 10805813393) (lf 819734304535265296) (lf 10805813393) (lf 10805813393)) (node (lf 7315431437) (lf 105560633147456) (lf 7315431437) (lf 7315431437)) (node (lf 70926084153425) (lf 909834883244310596) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 2885787659) (lf 878301992559493136) (lf 990882084149657636) (lf 2885787659)) (node (lf 26941189349415) (lf 9150512885654113337368) (lf 26941189349415) (lf 26941189349415)) (node (lf 14430134471) (lf 738665112055087112) (lf 14430134471) (lf 14430134471)) (node (lf 16712114409) (lf 1062970465587028060) (lf 16712114409) (lf 16712114409))) (node (node (lf 5570453523) (lf 917571) (lf 1062958370958917680) (lf 5570453523)) (node (lf 101717107859607) (lf 102266258800686) (lf 101717107859607) (lf 101717107859607)) (node (lf 138553499295900) (lf 1004410478975811604) (lf 138553499295900) (lf 138553499295900)) (node (lf 8658034801) (lf 8560199052099731406856) (lf 8658034801) (lf 8658034801))) (node (node (lf 10537361555) (lf 123156241842260) (lf 8707773037675025088580) (lf 10537361555)) (node (lf 1153027620231119008) (lf 105558753935404) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047274535) (lf 1004423674323501094) (lf 7047274535) (lf 7047274535)) (node (lf 3359023) (lf 8707691942095406694412) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1409359877) (lf 3309923) (lf 9003001981259928535060) (lf 1409359877)) (node (lf 1400995) (lf 79172354080784) (lf 1400995) (lf 1400995)) (node (lf 999912930287337614) (lf 8265105228598277226574) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846315731) (lf 1004413780866187334) (lf 16846315731) (lf 16846315731))) (node (node (lf 3020038157) (lf 107212584615960) (lf 945847186716229670) (lf 3020038157)) (node (lf 62126769446959) (lf 10469670940) (lf 62126769446959) (lf 62126769446959)) (node (lf 2039961) (lf 1098953083654496264) (lf 2039961) (lf 2039961)) (node (lf 16846250203) (lf 6789032397843495747592) (lf 16846250203) (lf 16846250203))) (node (node (lf 10182981044251920580612) (lf 10939662380) (lf 1098999263142838320) (lf 10182981044251920580612)) (node (lf 1405158271937331224) (lf 136351925076026) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 17248821469) (lf 1044916484390510612) (lf 17248821469) (lf 17248821469)) (node (lf 3219847) (lf 6051198665889813790732) (lf 3219847) (lf 3219847))) (node (node (lf 10478164980977407000588) (lf 1117015865977405536) (lf 1062958370958999622) (lf 10478164980977407000588)) (node (lf 12027664488512300269574) (lf 1135043453861691436) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1621361844068098148) (lf 1062972119015325738) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3522875) (lf 945832893065330700) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221666949) (lf 3277173) (lf 801730896981262372) (lf 13221666949)) (node (lf 100617059360903) (lf 8264843990133075312664) (lf 100617059360903) (lf 100617059360903)) (node (lf 50033618231379) (lf 138546787516500) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028069) (lf 990902975072010314) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3154239495) (lf 878297595318222876) (lf 1044928579018031146) (lf 3154239495)) (node (lf 16308986035) (lf 7896071240443822080028) (lf 16308986035) (lf 16308986035)) (node (lf 9224371956933029675162) (lf 891817738975625228) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249050861) (lf 8117233999950018412552) (lf 17249050861) (lf 17249050861))) (node (node (lf 14429659287) (lf 927848737836482614) (lf 1044932977064804402) (lf 14429659287)) (node (lf 11585104751532957843482) (lf 917588) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1990891) (lf 891802892548751396) (lf 1990891) (lf 1990891)) (node (lf 3178773) (lf 8560027917512914272268) (lf 3178773) (lf 3178773))) (node (node (lf 221199) (lf 85771570872336) (lf 1044950569250865232) (lf 221199)) (node (lf 1613961) (lf 1008901981559586862) (lf 1613961) (lf 1613961)) (node (lf 15772246187) (lf 127550328922160) (lf 15772246187) (lf 15772246187)) (node (lf 3227975) (lf 6789140490831622602772) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1122313) (lf 3539325) (lf 7231952429390097743908) (lf 1122313)) (node (lf 1053937981793255562) (lf 83570400264216) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 51132995624981) (lf 105014367084580) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577781943) (lf 127558314950736) (lf 16577781943) (lf 16577781943))) (node (node (lf 44533509398537) (lf 12215148598) (lf 882806686598234160) (lf 44533509398537)) (node (lf 16443187365) (lf 9298140883638609985564) (lf 16443187365) (lf 16443187365)) (node (lf 53332555767837) (lf 1098955282677751820) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105583) (lf 828737101985349640) (lf 2105583) (lf 2105583))) (node (node (lf 10268893333) (lf 963877535526600768) (lf 9002902921859335503928) (lf 10268893333)) (node (lf 138551351525532) (lf 16912449648) (lf 138551351525532) (lf 138551351525532)) (node (lf 6778560549) (lf 860280998456541222) (lf 6778560549) (lf 6778560549)) (node (lf 3473695) (lf 909804095509233676) (lf 3473695) (lf 3473695))) (node (node (lf 1826967) (lf 138548129792016) (lf 1826967) (lf 1826967)) (node (lf 7315529803) (lf 9298122883533751631926) (lf 7315529803) (lf 7315529803)) (node (lf 7584211047) (lf 1062972119552196658) (lf 7584211047) (lf 7584211047)) (node (lf 3244369) (lf 945837291111579668) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1138823) (lf 3490139) (lf 9002902902068126203924) (lf 1138823)) (node (lf 12953329817) (lf 7600923328666862616592) (lf 12953329817) (lf 12953329817)) (node (lf 12249124504285399777292) (lf 963875880890449984) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 111225898279995991998988336) (lf 945863680263340100) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 9597722763) (lf 963877532305375248) (lf 8117513238520078680100) (lf 9597722763)) (node (lf 131403384971431) (lf 9150548914451132366872) (lf 131403384971431) (lf 131403384971431)) (node (lf 14430036119) (lf 74773166424072) (lf 14430036119) (lf 14430036119)) (node (lf 16712016057) (lf 1099000919389798492) (lf 16712016057) (lf 16712016057))) (node (node (lf 14161191059) (lf 16912769148) (lf 1044946171204288560) (lf 14161191059)) (node (lf 135801968418967) (lf 117659421818926) (lf 135801968418967) (lf 135801968418967)) (node (lf 778327) (lf 909832138022010900) (lf 778327) (lf 778327)) (node (lf 8657969217) (lf 990866690986868744) (lf 8657969217) (lf 8657969217))) (node (node (lf 14698111123) (lf 138551552344148) (lf 1062957271447371844) (lf 14698111123)) (node (lf 680003) (lf 113257214492716) (lf 680003) (lf 680003)) (node (lf 16577798375) (lf 1098983323579875366) (lf 16577798375) (lf 16577798375)) (node (lf 3277107) (lf 8117450174931155845132) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2483134469) (lf 3309929) (lf 747687701318516772) (lf 2483134469)) (node (lf 1315106069726666786) (lf 9298122862643030704144) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 6510223439) (lf 1008919573745631310) (lf 6510223439) (lf 6510223439)) (node (lf 2007157) (lf 1004418178912763974) (lf 2007157) (lf 2007157))) (node (node (lf 702640716170477700) (lf 927848735823216664) (lf 9002812839971183280166) (lf 702640716170477700)) (node (lf 62125695672337) (lf 136349911810076) (lf 62125695672337) (lf 62125695672337)) (node (lf 67626072694859) (lf 860277698176778252) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727329366109) (lf 8559919828922833928200) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 86321931657349) (lf 878301994572759086) (lf 9002839868166017318962) (lf 86321931657349)) (node (lf 12416639129) (lf 119859653066816) (lf 12416639129) (lf 12416639129)) (node (lf 942181) (lf 1098983322371915796) (lf 942181) (lf 942181)) (node (lf 3449251) (lf 8117234002149041668108) (lf 3449251) (lf 3449251))) (node (node (lf 10805813389) (lf 1135043458626453624) (lf 990902974870585418) (lf 10805813389)) (node (lf 15503843527) (lf 837765193840148526) (lf 15503843527) (lf 15503843527)) (node (lf 1925227) (lf 107764957872176) (lf 1925227) (lf 1925227)) (node (lf 3440961) (lf 1098955282677628940) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4764803079) (lf 3375481) (lf 909817289648767012) (lf 4764803079)) (node (lf 1035923583015338118) (lf 10200907800) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 102158438002440724053245970) (lf 9298140915524447191126) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135043461982863588) (lf 1044957722653294666) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 11745239183) (lf 107212853379100) (lf 8707691958588081111082) (lf 11745239183)) (node (lf 12416606357) (lf 7896134290838605381660) (lf 12416606357) (lf 12416606357)) (node (lf 53332555817045) (lf 1004413776973873164) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980549853) (lf 6272631650169745866760) (lf 16980549853) (lf 16980549853))) (node (node (lf 14429642887) (lf 1008913531129298998) (lf 8707908135768241799218) (lf 14429642887)) (node (lf 16845856939) (lf 123159664394326) (lf 16845856939) (lf 16845856939)) (node (lf 1990819) (lf 105014366961700) (lf 1990819) (lf 1990819)) (node (lf 3326229) (lf 8560036924712169029644) (lf 3326229) (lf 3326229))) (node (node (lf 86441664369572614215221262) (lf 702640714223419408) (lf 1062970465587003472) (lf 86441664369572614215221262)) (node (lf 1663051) (lf 837769591886659638) (lf 1663051) (lf 1663051)) (node (lf 68727060930605) (lf 882810542271004722) (lf 68727060930605) (lf 68727060930605)) (node (lf 3162443) (lf 7748371182666264117268) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9739988966106397196292) (lf 3441023) (lf 8117396144929766834212) (lf 9739988966106397196292)) (node (lf 26941055131661) (lf 7084333434206809341976) (lf 26941055131661) (lf 26941055131661)) (node (lf 64327672045637) (lf 105015709261880) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528440393833) (lf 990907379560972370) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 88520417976457) (lf 12886237248) (lf 990893079265738800) (lf 88520417976457)) (node (lf 2007189) (lf 12214255660) (lf 2007189) (lf 2007189)) (node (lf 8389369941) (lf 1004392886789505044) (lf 8389369941) (lf 8389369941)) (node (lf 2056431) (lf 990866690986606600) (lf 2056431) (lf 2056431))) (node (node (lf 10805780629) (lf 1116999922857476160) (lf 945857082321141816) (lf 10805780629)) (node (lf 516151) (lf 927837185984806956) (lf 516151) (lf 516151)) (node (lf 15638241445) (lf 860288695038050342) (lf 15638241445) (lf 15638241445)) (node (lf 3195173) (lf 1044912086343614476) (lf 3195173) (lf 3195173))) (node (node (lf 1318945) (lf 79170474704912) (lf 1318945) (lf 1318945)) (node (lf 5033730061) (lf 1116992771199991862) (lf 5033730061) (lf 5033730061)) (node (lf 7449731119) (lf 1004411580903374904) (lf 7449731119) (lf 7449731119)) (node (lf 3195219) (lf 1098959680723877908) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1204363) (lf 3408225) (lf 990873288056635412) (lf 1204363)) (node (lf 15101075617) (lf 864770300809052176) (lf 15101075617) (lf 15101075617)) (node (lf 43435743043599) (lf 1008911877164236864) (lf 43435743043599) (lf 43435743043599)) (node (lf 7852679219) (lf 1004423676336767044) (lf 7852679219) (lf 7852679219))) (node (node (lf 11476787339) (lf 89619862257680) (lf 8707908128071660404772) (lf 11476787339)) (node (lf 1071961176664260774) (lf 1008889886931681304) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16711950551) (lf 1004411577682149384) (lf 16711950551) (lf 16711950551)) (node (lf 8389615675) (lf 1099005860212703327) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161240211) (lf 105557613084716) (lf 127550328799280) (lf 14161240211)) (node (lf 9076653869361651925142) (lf 138550143057966) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827031) (lf 122605479264276) (lf 1827031) (lf 1827031)) (node (lf 17249050817) (lf 8117513223126915891208) (lf 17249050817) (lf 17249050817))) (node (node (lf 1286173) (lf 117660831318102) (lf 9002956971651933814852) (lf 1286173)) (node (lf 1728707) (lf 138546787287084) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 860288695306485802) (lf 16577781959) (lf 16577781959)) (node (lf 3424567) (lf 8560181039900245147660) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630814725) (lf 3375473) (lf 765702099828031524) (lf 4630814725)) (node (lf 15369281669) (lf 9150593946049359642640) (lf 15369281669) (lf 15369281669)) (node (lf 53331750412305) (lf 981902372551442516) (lf 53331750412305) (lf 53331750412305)) (node (lf 112434676557187077582389332) (lf 1062958370959122502) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 85771370446980) (lf 1008913529116033048) (lf 1062940778772955174) (lf 85771370446980)) (node (lf 32439284424723) (lf 85767544471580) (lf 32439284424723) (lf 32439284424723)) (node (lf 121510733439179) (lf 105012756086796) (lf 121510733439179) (lf 121510733439179)) (node (lf 14020102025499227553884) (lf 6272559592575707807752) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1237015) (lf 963877534318641198) (lf 891810588123512882) (lf 1237015)) (node (lf 12953526425) (lf 138551351017536) (lf 12953526425) (lf 12953526425)) (node (lf 1925349) (lf 1004393987374891044) (lf 1925349) (lf 1925349)) (node (lf 3211529) (lf 6125057699778824273932) (lf 3211529) (lf 3211529))) (node (node (lf 14832345237) (lf 6715299469142098378768) (lf 8560235117180634153034) (lf 14832345237)) (node (lf 8486466157489704943750) (lf 8265006131814288850990) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040960235) (lf 5369225264) (lf 16040960235) (lf 16040960235)) (node (lf 3547567) (lf 8560280119092047478796) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134560903) (lf 3539321) (lf 1044925280483147812) (lf 10134560903)) (node (lf 32438747504683) (lf 10201235480) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410953375891) (lf 9298276023513268551766) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986667575) (lf 1098989372571549770) (lf 7986667575) (lf 7986667575))) (node (node (lf 11745222791) (lf 107212853608476) (lf 1044928579018293290) (lf 11745222791)) (node (lf 2007219) (lf 1134992876326518812) (lf 2007219) (lf 2007219)) (node (lf 6241869909) (lf 990868890211549196) (lf 6241869909) (lf 6241869909)) (node (lf 1056863) (lf 8117306057544056471560) (lf 1056863) (lf 1056863))) (node (node (lf 13745439023113) (lf 878307492936286266) (lf 882806687403638840) (lf 13745439023113)) (node (lf 16980123835) (lf 123159932829786) (lf 16980123835) (lf 16980123835)) (node (lf 7852597349) (lf 990896932388569124) (lf 7852597349) (lf 7852597349)) (node (lf 3375389) (lf 6789167508031340363788) (lf 3375389) (lf 3375389))) (node (node (lf 1564833) (lf 100065222246416) (lf 1099008059235991632) (lf 1564833)) (node (lf 120410416439435) (lf 8265006136212335362102) (lf 120410416439435) (lf 120410416439435)) (node (lf 138554371817700) (lf 909832140035276850) (lf 138554371817700) (lf 138554371817700)) (node (lf 3391821) (lf 747678905225494548) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1188963496839159812) (lf 1335363) (lf 7748515306650433257508) (lf 1188963496839159812)) (node (lf 59926403964941) (lf 819738702581776408) (lf 59926403964941) (lf 59926403964941)) (node (lf 12544200348022960848916) (lf 115461539487826) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 66528306077753) (lf 1062964968028889170) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 87970662170764) (lf 1597524) (lf 107757508788272) (lf 87970662170764)) (node (lf 31339772796967) (lf 688172) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103322218715) (lf 105013292957716) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023615) (lf 801715505831755784) (lf 2023615) (lf 2023615))) (node (node (lf 12416393353) (lf 981897981551394894) (lf 9002956965054864048184) (lf 12416393353)) (node (lf 1564855) (lf 837769590141796396) (lf 1564855) (lf 1564855)) (node (lf 16443547845) (lf 891817740720455718) (lf 16443547845) (lf 16443547845)) (node (lf 3326245) (lf 8707664920497642422284) (lf 3326245) (lf 3326245))) (node (node (lf 6509830173) (lf 7084333429808762830864) (lf 6509830173) (lf 6509830173)) (node (lf 6241787973) (lf 9150449853951027707962) (lf 6241787973) (lf 6241787973)) (node (lf 16040911023) (lf 990896933730746424) (lf 16040911023) (lf 16040911023)) (node (lf 3342675) (lf 7231952420594004721684) (lf 3342675) (lf 3342675)))))) (node (node (node (node (node (lf 155655) (lf 3473751) (lf 8560117993903508357140) (lf 155655)) (node (lf 6509830161) (lf 7084369458605781860368) (lf 6509830161) (lf 6509830161)) (node (lf 7315529741) (lf 8265069192104676802624) (lf 7315529741) (lf 7315529741)) (node (lf 62129722695761) (lf 891820484734795844) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10268844169) (lf 89619861700624) (lf 8560199067492894195748) (lf 10268844169)) (node (lf 11068262641749675245580) (lf 7896134288639582126104) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12617996332616565440534) (lf 666607515869544456) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16712130793) (lf 1044956066809110620) (lf 16712130793) (lf 16712130793))) (node (node (lf 3422724115) (lf 15033720928) (lf 1098986069003108400) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 16643981356) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123160135155868) (lf 860288693830090772) (lf 123160135155868) (lf 123160135155868)) (node (lf 8658067569) (lf 8117459179931387346952) (lf 8658067569) (lf 8658067569))) (node (node (lf 3959644179) (lf 1117005970372755534) (lf 7748542345840383574084) (lf 3959644179)) (node (lf 96718788228421268019740704) (lf 864793387331960876) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7449944167) (lf 945860936248999974) (lf 7449944167) (lf 7449944167)) (node (lf 3375405) (lf 828739302619283468) (lf 3375405) (lf 3375405)))) (node (node (node (lf 7158066364012550996100) (lf 3539297) (lf 8707809040083765051412) (lf 7158066364012550996100)) (node (lf 417827) (lf 9150512881256066826256) (lf 417827) (lf 417827)) (node (lf 131405532717199) (lf 1008919572671791182) (lf 131405532717199) (lf 131405532717199)) (node (lf 16443662515) (lf 1098986074036666436) (lf 16443662515) (lf 16443662515))) (node (node (lf 1140957195) (lf 10939990040) (lf 891803990382477350) (lf 1140957195)) (node (lf 26941189365777) (lf 95667980976156) (lf 26941189365777) (lf 26941189365777)) (node (lf 2040033) (lf 1044909887320743944) (lf 2040033) (lf 2040033)) (node (lf 16980599003) (lf 6051162634893771505672) (lf 16980599003) (lf 16980599003))) (node (node (lf 46730922074131) (lf 119859854393388) (lf 1098993765584617520) (lf 46730922074131)) (node (lf 66524816023607) (lf 105565599039546) (lf 66524816023607) (lf 66524816023607)) (node (lf 12987084341976450695200) (lf 990873288258060308) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3162371) (lf 8707908112678497615880) (lf 3162371) (lf 3162371))) (node (node (lf 85837127537679366701088780) (lf 1117012567442522202) (lf 945864778902536262) (lf 85837127537679366701088780)) (node (lf 1630279) (lf 1135030259721961516) (lf 1630279) (lf 1630279)) (node (lf 1621357445551800420) (lf 990896932791222314) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3359035) (lf 8117477196528920117260) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074117765) (lf 3539313) (lf 8560054952304818077732) (lf 11074117765)) (node (lf 10847144912193109418018) (lf 6715317487938654404632) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 62128917192721) (lf 123152819290196) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104933028083) (lf 122609103142986) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3154255887) (lf 13087506460) (lf 909820588183650346) (lf 3154255887)) (node (lf 12550856883) (lf 819740901605031964) (lf 12550856883) (lf 12550856883)) (node (lf 138003407855771) (lf 882810539720867852) (lf 138003407855771) (lf 138003407855771)) (node (lf 141304224719085) (lf 7453151213295266594824) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10268893331) (lf 1135014320159031342) (lf 9002920932959310135346) (lf 10268893331)) (node (lf 32439015923739) (lf 14362001492) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990887) (lf 860288694903832612) (lf 1990887) (lf 1990887)) (node (lf 3457297) (lf 7305649320498383061004) (lf 3457297) (lf 3457297))) (node (node (lf 270351) (lf 684626315713904656) (lf 9003056054142271029322) (lf 270351)) (node (lf 1630345) (lf 95665028497454) (lf 1630345) (lf 1630345)) (node (lf 16040943787) (lf 120952655151152) (lf 16040943787) (lf 16040943787)) (node (lf 3342661) (lf 9003074034455920082956) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208417415) (lf 3416479) (lf 8117369123332002562084) (lf 11208417415)) (node (lf 129205167055019) (lf 783709901133545496) (lf 129205167055019) (lf 129205167055019)) (node (lf 8929206034056095482002) (lf 1135030259722092640) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880279) (lf 122610311200848) (lf 16577880279) (lf 16577880279))) (node (node (lf 26939175837705) (lf 1597484) (lf 1044932977064558640) (lf 26939175837705)) (node (lf 1515669) (lf 9298122869240100470812) (lf 1515669) (lf 1515669)) (node (lf 68725718605853) (lf 1062926485121916940) (lf 68725718605853) (lf 68725718605853)) (node (lf 115457138689183988937637950) (lf 7453250292487068925960) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10330428900450345598984) (lf 105558753960000) (lf 9002893914660080746552) (lf 10330428900450345598984)) (node (lf 2072769) (lf 136354475212896) (lf 2072769) (lf 2072769)) (node (lf 7315693605) (lf 1062939679261450276) (lf 7315693605) (lf 7315693605)) (node (lf 3522845) (lf 828739301008605196) (lf 3522845) (lf 3522845))) (node (node (lf 1826971) (lf 123154966773776) (lf 9003074078436385194076) (lf 1826971)) (node (lf 8634058124478159274122) (lf 1008906378532257846) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16913375460) (lf 1004423675128807474) (lf 16913375460) (lf 16913375460)) (node (lf 3490127) (lf 891794094777827348) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 8117450179329202356244) (lf 1204357)) (node (lf 12953329821) (lf 9150404794865009737744) (lf 12953329821) (lf 12953329821)) (node (lf 7315628045) (lf 1116998268757901376) (lf 7315628045) (lf 7315628045)) (node (lf 62129454063665) (lf 1004413780731969604) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5033271307) (lf 878307490117713936) (lf 1044925280483409956) (lf 5033271307)) (node (lf 25841409253391) (lf 1008889885857841176) (lf 25841409253391) (lf 25841409253391)) (node (lf 16577650899) (lf 860278797419986952) (lf 16577650899) (lf 16577650899)) (node (lf 16712114361) (lf 1062972122370768988) (lf 16712114361) (lf 16712114361))) (node (node (lf 10134659219) (lf 1597552) (lf 1098987168514752560) (lf 10134659219)) (node (lf 135802102669479) (lf 105564793733166) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826911) (lf 891817739512496148) (lf 1826911) (lf 1826911)) (node (lf 8658034785) (lf 8707773004689676255240) (lf 8658034785) (lf 8658034785))) (node (node (lf 10537361547) (lf 123158389325908) (lf 945863679390908484) (lf 10537361547)) (node (lf 565315) (lf 105560632983596) (lf 565315) (lf 565315)) (node (lf 7449927719) (lf 1044940128051331110) (lf 7449927719) (lf 7449927719)) (node (lf 3244337) (lf 7453367388276404027404) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483101701) (lf 3342691) (lf 8707908119275567382548) (lf 2483101701)) (node (lf 1466531) (lf 8043744265628499492880) (lf 1466531) (lf 1466531)) (node (lf 1071978770998050958) (lf 9150548944137946316878) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846315699) (lf 108858027147334) (lf 16846315699) (lf 16846315699))) (node (node (lf 3020136461) (lf 878297595049787416) (lf 990883183661023270) (lf 3020136461)) (node (lf 62125695688721) (lf 117658213859356) (lf 62125695688721) (lf 62125695688721)) (node (lf 136354475983000) (lf 860268902083624972) (lf 136354475983000) (lf 136354475983000)) (node (lf 16846119099) (lf 7305541231908302716936) (lf 16846119099) (lf 16846119099))) (node (node (lf 10182981046450943836164) (lf 136350381572140) (lf 1062977062656868400) (lf 10182981046450943836164)) (node (lf 1405189058262908952) (lf 113262583201856) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 15101304993) (lf 1062954525352886292) (lf 15101304993) (lf 15101304993)) (node (lf 3285391) (lf 6272559594774731063308) (lf 3285391) (lf 3285391))) (node (node (lf 10478164982626875768844) (lf 1135030264486920288) (lf 1098987168514834502) (lf 10478164982626875768844)) (node (lf 12027736546106338197510) (lf 7084369475098456277038) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712016103) (lf 1098983323848310826) (lf 16712016103) (lf 16712016103)) (node (lf 3350935) (lf 990868890010124300) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3309941) (lf 828752495148138532) (lf 13221798021)) (node (lf 127005875364007) (lf 702645112269930520) (lf 127005875364007) (lf 127005875364007)) (node (lf 47834460741651) (lf 8265123247394833252438) (lf 47834460741651) (lf 47834460741651)) (node (lf 16980582645) (lf 1004423676739420234) (lf 16980582645) (lf 16980582645))) (node (node (lf 5301985295) (lf 878301993364799516) (lf 1062942977795948586) (lf 5301985295)) (node (lf 102816619585683) (lf 8265006121918684200988) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956933029609626) (lf 891789698409218060) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249050845) (lf 8559955857719852957704) (lf 17249050845) (lf 17249050845))) (node (node (lf 12282159251) (lf 107214598209590) (lf 1098976173398556722) (lf 12282159251)) (node (lf 12550824107) (lf 16643981396) (lf 12550824107) (lf 12550824107)) (node (lf 1925315) (lf 1004411579561197604) (lf 1925315) (lf 1925315)) (node (lf 3195157) (lf 8707601870102859120652) (lf 3195157) (lf 3195157))) (node (node (lf 778267) (lf 6715317483540607893520) (lf 1062964968028782672) (lf 778267)) (node (lf 15637979273) (lf 1116988373153480750) (lf 15637979273) (lf 15637979273)) (node (lf 1941613) (lf 129755190755376) (lf 1941613) (lf 1941613)) (node (lf 3260743) (lf 7231862348601457147924) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13745036271623) (lf 3359103) (lf 7305739405685070168100) (lf 13745036271623)) (node (lf 1053944578863022218) (lf 1116976278525018136) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 64327135158341) (lf 122606687084582) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577650871) (lf 129749620613200) (lf 16577650871) (lf 16577650871))) (node (node (lf 82209907429036952849072140) (lf 13087719478) (lf 891813885987192880) (lf 82209907429036952849072140)) (node (lf 16443187349) (lf 1008892085954936860) (lf 16443187349) (lf 16443187349)) (node (lf 8389402717) (lf 1099000914021089292) (lf 8389402717) (lf 8389402717)) (node (lf 2105567) (lf 882780298319101960) (lf 2105567) (lf 2105567))) (node (node (lf 101715094462601) (lf 981891934036115520) (lf 909828285167910968) (lf 101715094462601)) (node (lf 1564735) (lf 138555109113976) (lf 1564735) (lf 1564735)) (node (lf 15906709733) (lf 105014500917286) (lf 15906709733) (lf 15906709733)) (node (lf 3490079) (lf 76971183046668) (lf 3490079) (lf 3490079))) (node (node (lf 1564815) (lf 783705503087034384) (lf 1564815) (lf 1564815)) (node (lf 5436432397) (lf 8265123229802647207990) (lf 5436432397) (lf 5436432397)) (node (lf 7584211023) (lf 1098983324385181746) (lf 7584211023) (lf 7584211023)) (node (lf 3293521) (lf 990873288056373268) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1204359) (lf 3539291) (lf 7748542319452104507412) (lf 1204359)) (node (lf 15100813465) (lf 864770298930003984) (lf 15100813465) (lf 15100813465)) (node (lf 12249124504285802430476) (lf 9298122889031309770816) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 111225898279995991730552880) (lf 1004418178778546244) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10403029131) (lf 981891930814890000) (lf 9002956954059747770404) (lf 10403029131)) (node (lf 131403384971407) (lf 9298122867041077215256) (lf 131403384971407) (lf 131403384971407)) (node (lf 135804116164807) (lf 860288693024784392) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445854497302812360888) (lf 1062977062656868447) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12013723795) (lf 16913031292) (lf 1062960569982206000) (lf 12013723795)) (node (lf 135801968320663) (lf 123156980039726) (lf 135801968320663) (lf 135801968320663)) (node (lf 778319) (lf 909808494965243924) (lf 778319) (lf 778319)) (node (lf 8657838145) (lf 1044909887320621064) (lf 8657838145) (lf 8657838145))) (node (node (lf 14698111115) (lf 981902379597906006) (lf 8117513256112264724548) (lf 14698111115)) (node (lf 1614019) (lf 119852807913516) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 1099000915765919782) (lf 15638257831) (lf 15638257831)) (node (lf 3309875) (lf 8560172032700990390284) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4630618117) (lf 3342697) (lf 6789149506826970382372) (lf 4630618117)) (node (lf 10773348923200854310916) (lf 8265123208911926280208) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7583965263) (lf 9150593980134220103758) (lf 7583965263) (lf 7583965263)) (node (lf 68727597867123) (lf 990900776048754758) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 702640716170477700) (lf 963859940656201752) (lf 8707691956389057855526) (lf 702640716170477700)) (node (lf 62126769446929) (lf 138548935098396) (lf 62126769446929) (lf 62126769446929)) (node (lf 104575551798932480008470554) (lf 738667311078342668) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 114852675792889672658419804) (lf 8707493781512778776584) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10537345173) (lf 878307492130979886) (lf 882803388868755506) (lf 10537345173)) (node (lf 16711622839) (lf 123158187999296) (lf 16711622839) (lf 16711622839)) (node (lf 942183) (lf 1098959680724262932) (lf 942183) (lf 942183)) (node (lf 3482023) (lf 8559955859918876213260) (lf 3482023) (lf 3482023))) (node (node (lf 121506840682637) (lf 5756068777307456864272) (lf 1044946171204337738) (lf 121506840682637)) (node (lf 13893165191) (lf 7600923345159537033262) (lf 13893165191) (lf 13893165191)) (node (lf 7315742795) (lf 107758515421232) (lf 7315742795) (lf 7315742795)) (node (lf 3473729) (lf 8117513225325939146764) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4764852231) (lf 3424633) (lf 90165322580004) (lf 4764852231)) (node (lf 1035927981061849222) (lf 95667712540696) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 102158438020455122562727954) (lf 1008923971792142422) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147495) (lf 1062960575552520266) (lf 8121147495) (lf 8121147495))) (node (node (lf 13892722831) (lf 981891931620196380) (lf 8707746001783609655338) (lf 13892722831)) (node (lf 16443187379) (lf 8265069172313467502620) (lf 16443187379) (lf 16443187379)) (node (lf 6510321755) (lf 76972189941772) (lf 6510321755) (lf 6510321755)) (node (lf 16980484317) (lf 738665108900970504) (lf 16980484317) (lf 16980484317))) (node (node (lf 14429905047) (lf 107214598438966) (lf 9003056040948131495986) (lf 14429905047)) (node (lf 9224227823600260169882) (lf 14362214486) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8929278100447367282850) (lf 90166329475108) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375385) (lf 8707610877302113878028) (lf 3375385) (lf 3375385))) (node (node (lf 1319067) (lf 9150287701274697891856) (lf 1098999263142838352) (lf 1319067)) (node (lf 6107553867) (lf 837769593765707830) (lf 6107553867) (lf 6107553867)) (node (lf 7584194605) (lf 882803389875388466) (lf 7584194605) (lf 7584194605)) (node (lf 3195211) (lf 8117306064141126238228) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1188959098322862084) (lf 3473791) (lf 8560118002699601379364) (lf 1188959098322862084)) (node (lf 59926672416811) (lf 9150368770466037219352) (lf 59926672416811) (lf 59926672416811)) (node (lf 51132995510293) (lf 107764958093380) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528440393785) (lf 990907373118521426) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 720655664502898824) (lf 13087801408) (lf 1044936275599491120) (lf 720655664502898824)) (node (lf 16443023509) (lf 12482723884) (lf 16443023509) (lf 16443023509)) (node (lf 6241820701) (lf 860278798225293332) (lf 6241820701) (lf 6241820701)) (node (lf 2056383) (lf 1044909887320358920) (lf 2056383) (lf 2056383))) (node (node (lf 10268876937) (lf 1135014321366990912) (lf 990893079265935416) (lf 10268876937)) (node (lf 516143) (lf 95663149137964) (lf 516143) (lf 516143)) (node (lf 16443613413) (lf 1004403883113906214) (lf 16443613413) (lf 16443613413)) (node (lf 3227941) (lf 1062926485121531916) (lf 3227941) (lf 3227941))) (node (node (lf 2214830105) (lf 1008885487811002384) (lf 2214830105) (lf 2214830105)) (node (lf 7315628107) (lf 1135007169977909302) (lf 7315628107) (lf 7315628107)) (node (lf 16040943823) (lf 105015709139000) (lf 16040943823) (lf 16040943823)) (node (lf 3227987) (lf 801722102901522452) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1335435) (lf 3440993) (lf 1044916484390387732) (lf 1335435)) (node (lf 1335331) (lf 9150449830861283524624) (lf 1335331) (lf 1335331)) (node (lf 100949364644900102929465358) (lf 9150593972437638709312) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7718199347) (lf 1044942872669577284) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624270987) (lf 107212048302096) (lf 9003074047650059616292) (lf 13624270987)) (node (lf 1071961176664260750) (lf 9150593950447406153752) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15101255833) (lf 74773166686216) (lf 15101255833) (lf 15101255833)) (node (lf 8255332411) (lf 1099008064269221996) (lf 8255332411) (lf 8255332411))) (node (node (lf 14161436819) (lf 107215269134380) (lf 129749620490288) (lf 14161436819)) (node (lf 9076653869361651826838) (lf 105565330604086) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827023) (lf 945860935041040404) (lf 1827023) (lf 1827023)) (node (lf 17249018081) (lf 9002956938666584981512) (lf 17249018081) (lf 17249018081))) (node (node (lf 15944730714125) (lf 1117010368419266646) (lf 8707854102468317904964) (lf 15944730714125)) (node (lf 1613893) (lf 117655261069356) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 882810541734133802) (lf 16577781927) (lf 16577781927)) (node (lf 3506487) (lf 8707754992490189996044) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9463472261) (lf 3408241) (lf 6567806592340562624548) (lf 9463472261)) (node (lf 125355399856260) (lf 1116971880479064080) (lf 125355399856260) (lf 125355399856260)) (node (lf 62127843434513) (lf 1008923970718318676) (lf 62127843434513) (lf 62127843434513)) (node (lf 13724936103172250681444) (lf 1062972120894373958) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 85771571798148) (lf 107212585173016) (lf 801734195516145706) (lf 85771571798148)) (node (lf 63225878470707) (lf 7600842270470639566876) (lf 63225878470707) (lf 63225878470707)) (node (lf 121510733439131) (lf 122604942131212) (lf 121510733439131) (lf 121510733439131)) (node (lf 14020102025498824900700) (lf 666607514862911496) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 3691192343) (lf 981891932828155950) (lf 8117459203021131530290) (lf 3691192343)) (node (lf 16711688377) (lf 13825114190) (lf 16711688377) (lf 16711688377)) (node (lf 1990885) (lf 860280998322323492) (lf 1990885) (lf 1990885)) (node (lf 3260681) (lf 6272631652368769122316) (lf 3260681) (lf 3260681))) (node (node (lf 14832345229) (lf 6862873421732043227152) (lf 9002956974950468698186) (lf 14832345229)) (node (lf 1630405) (lf 864786793483468846) (lf 1630405) (lf 1630405)) (node (lf 16846266603) (lf 12818448432) (lf 16846266603) (lf 16846266603)) (node (lf 3178821) (lf 8707854071681992327180) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208302727) (lf 3187075) (lf 1062939679261065252) (lf 11208302727)) (node (lf 32438747488267) (lf 123155503644696) (lf 32438747488267) (lf 32438747488267)) (node (lf 1089990970954113218) (lf 1008926170815397978) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130803) (lf 1098989367538212938) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892706439) (lf 1116999920441557020) (lf 1062942977796210730) (lf 13892706439)) (node (lf 12013838485) (lf 8043744272225569259548) (lf 12013838485) (lf 12013838485)) (node (lf 68725718605909) (lf 1004423672578670604) (lf 68725718605909) (lf 68725718605909)) (node (lf 1007727) (lf 8707601867903835865096) (lf 1007727) (lf 1007727))) (node (node (lf 18143619751945) (lf 107214866645050) (lf 7748515317645549535288) (lf 18143619751945)) (node (lf 1532061) (lf 14630649946) (lf 1532061) (lf 1532061)) (node (lf 7047258181) (lf 990882084351082532) (lf 7047258181) (lf 7047258181)) (node (lf 3391773) (lf 765688907835981836) (lf 3391773) (lf 3391773))) (node (node (lf 1826977) (lf 102264245534736) (lf 8707854110164899299410) (lf 1826977)) (node (lf 1053962173398212802) (lf 864791191529979958) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 138554371817700) (lf 105015306485810) (lf 138554371817700) (lf 138554371817700)) (node (lf 3359055) (lf 765693303735009300) (lf 3359055) (lf 3359055)))) (node (node (node (lf 84122371432583) (lf 878285499884830736) (lf 8117450188125295378468) (lf 84122371432583)) (node (lf 26941055082509) (lf 7084387477402337886232) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544308438262509879316) (lf 127556167467103) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 113643749955258445950943288) (lf 1062972121699680338) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 87970662170760) (lf 14362632278) (lf 945863679390810160) (lf 87970662170760)) (node (lf 31339772796951) (lf 14362001452) (lf 31339772796951) (lf 31339772796951)) (node (lf 123709890977949) (lf 81370236190740) (lf 123709890977949) (lf 123709890977949)) (node (lf 1958111) (lf 9002812823478508863496) (lf 1958111) (lf 1958111))) (node (node (lf 6789122479188201341064) (lf 1008919577168183374) (lf 8707854095871248138296) (lf 6789122479188201341064)) (node (lf 1564847) (lf 864791188308672556) (lf 1564847) (lf 1564847)) (node (lf 16443547813) (lf 1004411579695415334) (lf 16443547813) (lf 16443547813)) (node (lf 3162407) (lf 9002812825677532119052) (lf 3162407) (lf 3162407))) (node (node (lf 2214797329) (lf 7895990169053459496976) (lf 2214797329) (lf 2214797329)) (node (lf 7315529797) (lf 8265069188806141919290) (lf 7315529797) (lf 7315529797)) (node (lf 16040714415) (lf 1044940129259290680) (lf 16040714415) (lf 16040714415)) (node (lf 3424597) (lf 7305739396888977145876) (lf 3424597) (lf 3424597)))))))
set_option maxRecDepth 524288 in
private def p31125 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x167c2cb8696a63b15e41d24197832e48ba14cc703053207ca98dc06b0b420ef298cc0dd01b2009a1d0c38f07414c5e0098541017d006e2a4801b04a94c5628887170a4d4c3638b84ed02524c1494a930c88c70e74231531389da4bca988c22900824b7c29d80bea61f08a42cb92a10016095a986c1fb030606a28ccc473232d200e23d847323310716387851525ae1134406880f10e2219c40d88030a4e0714244530b8e1e13b498281fd104e06a43b3c7bd0ecd4bce10492f2a5af062c350844d097141fe043907d842605fa7e7d2d720fa3f3c236907e8a571444295530986fa052c18c5307903e215e42c8856a60b14440fe84ed0a4d4c0e9818a5b064e2962981c32b06522c7a980c8a9065623da97fcb311666113459a52fba5f6303297ec1fb25e62d2a97dcc15089a306a97cc5970b654ade2c092b6a3c340b48d0847123c14bde1c7803b025a4ae41d044638c62118a592cb2514c54bd68838ff508e2449a231c11f08c54bce28887170a4e49d41c252f1873617342ab52ef83ae07840bf52ed8082017c0444b2596760c9459252eb83be07b40bf52e9822a1192973c01300360222972d2db25bd4b8e00b8088a5c3147428c84aea5bf017c12b52dd8a36147422f52db8b3e166c38142c3844e0b0a105c20b02fd4b661ce811508c54b5e96b8fd508d23f5a96bc47708e2425296ac39d08c54b4e2c580550b5201e4968c8350e8320643a052cf8456165c12952cd8b9a028c13742a186fe0a82965c55f0b514b1e2fe85f90aad0e36391838ca58b4b149638f9507e63efa963d2c5258e0fc47cc52c98abe0e82963c3f7258b3eac7d384091f1d4b0e202840107de4622960c7070d754afe1fc83f5233d1f1640c87c4a57b042401c8473247a4aee91c812c8ea720643a952b98f8e1d563d78754a56f013c05f4f1d9e3a11e42368f1e9e3b3c742398f24a4031684900442f8a32035c21752b58be20ddc15780c705214ace383869b0ba6138c35e861510ca219c41f52b181aa03f2957c5f10baa1852956c70b07054aae2888713088e14a2954c5670b720894046823b04c21e143b9507ba0a2182c83d46a58d4a1c6438152a78732147c28e83bc974f086c11f479190be1e42080c5d70ba62e9a07dc10103b603ea3f1c2130e73035c07c47358a22200440287390e6a206c3f18529038e1082952c11f08cd0c161ba8304a5471cf43e052a18aea02fa938c37124e101961cc806501c20ef294fc575253b011c05f529b81360f8294cc51d02a2009c0c681f28f1b21c43c652978a2214a40d39295903a1d7e433875e8fab1f543ef46a58d4a1a8c2ab5293843208fe06a80fe817f08a411f40bb8176003405f425584560952948c09b07c548061159200a51f447c1f99110a51b0de4390833b07194a2e945919525064612945d28b07ea0fcc7d9528ba37210347d1528986f20e32943c1cd01dd4a160c284baa5070fec1f98f90a447147c0709222a503026c1f2527fa4fe46542058fb2a4ff10242078f90a4fb3ebc8ea840d232149ee2b792798b82178293bc511041249c429492758f72208e4128822a4e7086407f527184120e1a937c0450222009a936c51b06f61abc381526b81aa086407b526988f6041c09752678ac208e2932c59100b20ec2931c23724c301dc92fc7750e7b218439e525d833a142a92dc19d09624966358850aa4af08843b98238a4ab06fc05e52538e521efa928c6d70bc5493e1398236a49b1b5c1b6524b8d6a11e4321423b844200d4142823aa4930d4c0f9483990a620e2923c1b5248b03d405a52438cde055c18e52418aa614fc1d2523f88e60424097523d8ad608ea91dc1fd03aa149c3b48871103548e63bc875190761d4291bc1410cb2059c34192358eb6209442d523383b6076415086f9063d48c61ba813f0cb60c1c341879b10e22152917c6a7099948b6916828104fe3ada916cea705063b7a915c09901691a1e34386910e05489e1cd9226a453165c186806704ad489e2e680a307c5487e29b85a8800b0014001921e8223044408781f2a44b15cc2bc909ca42b1e4442f8848a417163490a85a90eff482c3bf52238bfe10ba910c37f053d487e30e82c2a43b052c19a817ea437147c2175219828e07ca90bc2f11fd51f4640c87d08fab21c441e47c990be1f52394c7290f91485600280010b1a0922909c7c92417217c41847f9872e482a3c2c85f0f091e961fb9100829b05340f947338e661e92397c72f0ff148462c583ae906716a4396c72d10651e5639787948f971cb43e547818f0221843c9520f90c21e02906c5750b0215ec8d1520b8afa0e9214dc37f0535482642f877ea40f20843a3c8430e8d179e10680b3038105460a88155004d178e2f3853d0bc548160a9814f004d051e0a48147004d480e3538193099948060358256a3ff1e9c4388862870b0dc41c247378be211043898513018e081c294881b10421ce439b880d0e8e210425d80ef07f618528fecf631eb20a148674f63850209fc1398f62a3f73d0482f827d207947e684f906105063d428fbc60f0c1646028fac18f03260f9211bc221046d47c68f891f392e6223c1578936a3e347c44a182ab113d47c615682b7111547be37886ef00c6019c0f951ed80920e92752d1ed1d4a00ac0178f2c9d4b47b475d80351d4947b6016803300723a9a8f5c2090705) (ReplayFast.packedGroup 6 0x4ec638a93b0a7970a6c15085f904dd4f260c181ab0ebe207429253c78efa1f1a9e2c2b5018e097407792b50f1a1d129e1c1e902fd4f0635083d709754d6e1c1935b02cd4efe35784d0a77b143426753bb830613cc0fe881d0ebe02ac0d553b9842603da9dbc14b06394ed67a48f5f04e63dba9d9c045016d4dfe1c2937f01dd4ec69c393610c294de62e9870709f6061434d83d70d7a4de425d53af8ec21d640b253ad8d7a21b63b3886ca757035c07f53a9850a3d7a3b1c1ab0ec603ba9d3c18b09754e960439328a747017c12a53a184da0d5a9cfc27b21410f261e480fea73b1c2427785d927374d342945287a50e06aa9ccc59704a94e5e0a08166a72b08442818530a727064c26753918bde107a9c7c1e301f14e361e380fea6f31ebc43547e3810e1f8a9aec1fd26f14d5e10385ef247b4d7430a483d8d3a48f42f8825d107a1e343d3935705214e2e1d9842ca71304a40d4538783f64e029c2d37b27071ee4411852aa7031c541c2537f8e921ee29bec0d524411e2e3c587b6a6f71c5c1c25379a5564dde94a81aaa6eb1c5c1c292750a514dce00a826ea6e3060c0d5536fa20210047b9536d807e4dae04d80bca6d30ffc7b4536783564a5429453658eca06aa9b1c6a7099d4d863dd8846a6bf086c298535da6aa14aa9adc75b0f714d660b681f2a6af07341a644b9830a1a6c22684b8a6ab208c42253538bfe48823b1c7470ec54d4639787c2a69f1a6c25c534d8d7a4c06426881ca5cb213435e52d78282493a1c6c37907194b263dc88232629016e02d805d03e54afe004876ea57b15bc2d952af842a4a22956c1d5105d4aa605585d30e0e07e43a5c0ef0c2a1d2c4235297802a0222942c569264d4a0e828856920c149fe384927d89e64d2293bc46f1fc949a64208614a4cf0d343d6c7ad104d493e3ac816685330dfc14c523b8a2248ea39bc4d70e6d0a7e115829e838b19640e2524b84564b92923c1fd252d149e3878526a47b1c1c95752338ac6492a918c37124ed48461949230a3d749fc93e4b258a264b5a489c3fb257d21ee01892c890f34c0448943a587360e9243bd303164921d61b892ac90e3088495e4867850a4aa2432c513250921860ee923290bf0e449084859807248f2429c22124cd210e1f69282904b00fc9234819807649a240ac561249d08ce1108232870f0dc41c3429186ee0a42131c22504c50986112826087b30e4c1ec45298a2214a21d5c39107550ec61c883b0860f0dd4183424b8446092a123c223048d09261118248848b088c1224239844208e211ac22104690b1611382c48583089c16047bd86e247aa1c1c371070511561ca8454875b0e441d643af87220eba228c39508a111661ca845888a70e5422944b78a2612da25dc5130975107e28b841e8ed31ef43b447bb8f7a1eea3d6c7bd0f591e863de87a08e971ef43a541d5904a07523b2c8250ec91f9e41287e68f5f209440a4749904a1d223adc8250eb51df63d7877c8e871ebc3a147998f5e1e62004c81900111fbe40c87ee8ff720643fd4841908621023f2c8430fc91e2e421878a8fff21643ff480590b22012426c86710c9203e433880e8fbb219c3ee47a990ce1ea23c4c8670f1120ae438882a8e6321c4398480d90e22032400c87110011f7e43887de8f4f21c43d3479b90e21e6a41dc83b10991e8e41d87a28fdb214c3f647d990a61f623c7c8530f1d1fae43087ea9053217c414472790be1c9a3f9c85f0fe51b9e43b86e690e721ec373486f90e61b9a417c8790dcd20b643a86e6905721bc3734539905614e2414c8290a711dc641785388edf20b429c41d58ede07523b6c76d03a91da63b881d48e631da40ea40098e620022395c72b00111c9e3938008a69701349a1434b86e60d2a1a6c373069912e628984b88913145424444878a2a121a245c5150915108628b842088af0e5422b53498a22149a291c5110a4514962888524a63b0e5c98e41978a36065a98ac209262948be28d922e871b08741c652df84564b7a8f6c39723d94bc611692f0a5d30e7497452ab840e4aaa938c71724e14d1e10c92b0a5370e6c94d52a58c624a92940c39b250108ee2b3823aa5230e6c948526587224992920c049248148962c09224a4071404901429d86fe0a72151c37f054510ce28f843284d308b4134426d845a09b2135c22d04d54d161cd91ec8993146c2645343872e0e921f3c39b07cd0f861cd83e087bf0e6c1ef442d8a3e10b2215c51f085510c628f843086370df418d431f86fa0c7a190c37d0641117e1ce845e86af0dec1ab42578456095a129c22b04a50966115825884df08b41374467873a119a230c39d08c1094611582508933147424c431986fa0c6218ec37d06390b4611782d084e308b413843bd87320ef21f1c39b07c50f961cd83e488cb0e7423244d18a361342266c51b0999132e28d84ca899f146c26751f5873647d2298c5190a614c6e1cc931aa68315ec94e52dd873a4b72966c22d2599490e1be9242a45308ac914533f809a1fe299ec0ff2677018c12a533982ca4cde40f875990b21d6214fc25104ae166c14f53358536037406a8088a66712fc0f9476b8ed60752998c4eb25e54cbe01d83a0a65b04bc95c83a090132094404479d90b21e72995c06303e54ca610980fea64f1904992c3a10f8a213a991c10725ed4c863a9884ea63f)) (q (ReplayFast.packedGroup 6 0x20ec5c986410c7e1ac417a8d9506f60de41b681bd29792e4e17a8d9506f252e431d8b930dae52f66c583cb08ea35e2a5cc379166152665fe94991a7516de2dc85b71ad952b62068d790ae652b25efcc2106522f7a5fecbfd008e4a84a5c82f119ed52e617994b91b1e36542ae8d9505ca35d495b8d79007611eca5782d91ae152e66c782e51aea1bc437e83791ade0bcc6c28d950d2e183c33e8c20a96b0bcc34b4a7f86f60dfc1bc8a7f14ea097453554b386f60dfca544bfd85ca35d41bd86f10dfa0dfc1bc8cb905e63654a5a94b32972363c34b867d17fa2f0412e8d6d27a236441418d6ea97352cc1788cf705ca35d40f581dd06f24a840208c8f296f05fc0b08a5aa96752d465c82f119ee00cc1798d9505b235c41728d75296e363ca5994af0ac636449e88d6d04ea35baa59c2f3296552de65c82f119ee00cc1798d9505b235c41728d750aba52bc23d94b6a96b0bcc6ca82e51aea52d4a5c8d8f0cfa2c1aa5cd4bd19720bc467b803305e6365416c8d7105ca35d4a5c94b1295d52f61bc8af8a96b32e41788cf700660b646b882f31b2a0b946ba8379296a52e4a5dd4af15f152e61798d950ad252de95b8d78a96b0bcc17286f10dfa1a5ca59cd9505e233dca58c47b29212e465c8832517094f461bd837f27a152be30e8107295e0b0c3cb87910ea62124096832b0c8152be1938325264304b49908640a95b10349a58d788b6f0dec1bf85b50b6e09c40518d80a95701f40748d84a953026413454a7825a48e442943b18b1601541d854a5807204b4a51d239047152862c592caa93f123496c549d8afa523aa4dc3c72596162c6be5499807a5242a4bc83b0ef152566c882851971524e2b69491879635e2a47c0432685523630e8640a9171dec3a0807d055635baa44c37d06fe521e02f8250a90b0dcc34e882a8f371e6c3d8537f8e2a081415b937ea90708b4115829c8c5f11341eb84dd237518ae317862aa9031a7435e4233807208ca39bc2af0e6d4f9606793e4891719640a0848aa843081c06494210a5551fe017856b28fb01e492f8238a8f7066435784cca8371c24a0d408381a2034c013407f810601fc0135411843a5042a3cc66d064151de26b83d7086a46d28f7c6ed23de0a829f7c207087a4fba183c65d028a0c1aa23c25d27a550be10c837901aa4d1ca17922105361bb49448365288d51d627981aaa8e7050432c8488a8e31ea4437546f86ca02f2a36c35904dd1dc63be8770a75b13cc9d6546b8ada0e82a33d3010d7d519619f8721251150be1b2942e8f4314aca3087a1104d50be10c80d5268e0264a338295045a5194199942f25121bac1ac826f0a9e51a401f9292a8d3481401382c90639519e1ac93caa8cb4d1c04c80d506b24f2c137854504ae002c05e526f813208b49374c6798ce04045d2546383fa061426d9377a6ee4d22a04c1fd281151461949450a4cf1a740c19266a8c30ca409f865b060d517ea2f828505064172a2fcf7505023d32a2ed45d1ece0a047a1545d850a0a0c827545ba13a44bc13f8fc298cf04042ec8c66a8b3055c24c54578d364e6aa2ac20302cd514e32c8680a8a304fca245189a58a244c8c4840d2385047608e811903e5513e5958b6d27a62aca5d6c5d70ba62eb2a26c2832131512e27784f109d22b72a24c70f279b080c9e6544786660a7ca22c00b002a02f2a21c0e30175510619e817ea5831a6c26f92c0a87f0dec0c881f2a87b13fc2985433a866319251eca3d18ca28fc21e8c3a947b28f4223843f186d28f651e843b144d50ee2ff80e1086150e613c8d40a82b0514a0a5437813250d62e1826ca6f708249bd5433886a30eaa18d431147a110451f543188861114632540983061a8426d834d281206aa934c4fb0ba61c1c0fe844127aa49a49cd53d783f21c1c05593d6a50f07e43a48765250d481e90380eea85f037412682a08edb1db4077542d80a6092aa0bc5ff282d50ae2e5826ea85307f422093d4a84f02ec2f18f76a75f4ebc0d7542581564eb2a11c29b04ca4812167c2cf2631508620f941f8fca2082a0ec2b5160d506e9a493010d754e6e384939aa8330e741cd84caa82f038415054158cba0c12a09d223259a4d4a927d24f0ec150463918530a81f1ba437684cf281b078c90d540b90da06aaa04c7650f554eb60c1869d275a06aa934c8210dbe49a2a03cfaf04fe4232a02c86d0d75500e0f184cea803039c0d7535381c24d4a9ffc04926394ff602d8088a7f74c049a453f983c603fa0b4c1fd025205a4982537584124dd2947d28f21f94fde81091dd08f611cc8ca91cf2482126c22f53f58252069a9f9c80f10394fc61c281ab0eca1ee29f7c0c901dd4f1e9e383a0a7af174c9eb53ed9002206c29553e181624a660599298831f06340c780268edb1d1c3b65337901e1f820b4d33702d14ad62f880c7103620843c6874710824ad49f080eea7d73dcc7b483f11ed94fa63338702a7cf0f5c9f2c5f5083d18ae3158702a7c717d414853e184fa18529efc5a927bb1cb43ba53dba7b6102c1fc90faa7b744041fa9112a7b31dcc11b53d7818e17c43a553d589e61c2429453d383061a741a653d18b8609aa7afc27f1ebd053628e814ca79f1c2c1c286bd026b21343d94131826a04c4013482d905a201424553958e364e529e6c52b266e059a9a6c713269a4aaa9e2c0a92789) (ReplayFast.packedGroup 6 0x52c62bb8be98caa15342ee4251819609445f454ab8a7615142f054a786f60df408982d0a9430504a29949ba46a0592a4cc6d30bb92fa65f4948907a552562e09290a92711c423d84771ab235a46ae8625292315dc3688654a91712f422f532388f64c8a6c8c03d1b2208e29efc05500f1487e01c816128f9365631292d89b231dd439694a09b1f4f1c11c4d8b80aa058403c4d878f8a0e826c2c09904e136060df80b69afb0ad43a542538b9a028c138425181960df41bf82510a76094a6bcc02f10a535d69ee85a69ae3003c9a14d6f8e4e495a6b6c6d50ca9094612880ca9a771cbc3e74cf78ac24f7c429473783161a8439b4cb9a4be01e2647d25f046d2ff628b80cf03a926f64de832713812fe63fd877a84a30df41bf9343001609425f4c37d06fe16840358258970f00e40b094a692cf170494040cb819633dc4b38d8b170e35e40268d8508064c746c84b93802a02da5c3c9671b160ff46c2496792ce35e46c280cb19ee10041f48cb91b0229fe02281bb26d5259e6c280cb19ee1c040f7804d26964c7429e8d91080e0fb465c8d8125220efc21848718ae64d2a119d3c7046d03362c583aa8197361406680cb1b2a11ec6bc82330af2364429e84791b1611cc6c3840707da32e46c08771897a4a02119c0cd0196365423d8d7904661dec3a08bfd1a7600e48f6948f1972323c1df8d7d1b0a01540748076819703344388bfd1a7600e409181eb0dee1bc40ee81e50ee2032c6c584771af215f4a4782330ef61d4c09581a309da138465c82e9268a05fc26785311531032e4b382e90195259e2be85771af236441ff8d84819708cc3ba872d0ee203344b38d7908e2361c31286d5297e19546c7867329362ff469d80390246032c0f581dd06fe323c0bf948b14ad259e119877b0e821dc45fe8d3b00722ee4a478cb92956323a3b8c2e9019a35d40b08c8f293a35e423b8d8b01960cac066887117fa34ec11986d50ee61dd4a4887910e5a363c53f8561243d03364388bfd1a7600e4065837d04661dcc3bd87790f221d4c41d812f025a259c3b88d9505d235d4192832b17d219440664a7f81960ba416e8d751ae20c941614771819607ec3b886430c821c2c19583831aea1ed4169879d1ae2518416140cd819a323c4b38bfd1a7600e4119877b0f8a523c5c940cd97fa34ec01c88710199259e5fe8d3b0ada15846bc83cb1b1d16de36b83cf837e0db2180c77b0ef21d4c41d8300819b08cc3bd8753025a0584066423397fa34ec1e78232819b0ba46ba40cb97fa34ec0668d8f0ac20f3c53f803910e208dc3bd87530b6e362c5c38d9512ce04bc27d80ca92cf29fc5c38d9505d2259c2db8d8b08ee52746bc4b878b6e362c5fe8d3b019a363c2b083cf14fe00e411b877910761dec3a988710ee211e4180c12f0c861ac418045b797f22ff469d80cd1b1e15841e78a7f007208dc3b982211ada36543b88b871af2012498e8d91077e16dc6be83910b1620a25c3cd6d1b2a0f3c53f847b170d35b65fc8c71837e0dec1bc8c0f8daa0db25fccc71181e35e465c8bfd1a7603346c78561079e29fc01c82370ef621c41108bf9263a35b4021808d191e0efc6be839100aa0022638cd91293232e2607cc0f1971304623d83a0981f2ff469d80cd1b1e15841e78a7f007208dc3bd875310e20dec1bc840d1b22102c1fa8d8b1b021b5c2e0836d0bca06742bb812f08f636525fcc37b06fe170c98e800d04e12ee62be91ec94ff33dc1738a7e975f05e41a14a7f85ea29fa55dc37d06fe0de453acbaf065229d253fc0cd1b1e35d437886fd06f2365434b867d16750f3e5fe83cf1a75259e647812303d607741bc94b71ae903365fe8d3b019a0f3e1e78d6e8f3f058453f43cf97fa34eca5993d129290c060ce837b06f20db2066cbfd1a76524c5fe8d3b060200e41bc82370ef60f3c6ca94b101965304066836b1575033636a84f71b15032e3a9887117fa34ec01c822118e20dec1b7837d06fe0de4096812f03ee30445fc8bb917b6259c3278183027e303ca30879f03aa03340658008a9630f3c6ca86b1298252c41bd837d06f22fe45ed82bf05ba35c2a60c301079e52446ca54bf8ae211c46c3868d297b189432a54918ae21a3432a86251b0e11c4a4854b1879e36545fe8d3b060200e411b877b0ea61dcc3c8887106f204b417482dd1aea35c416183290d1a303a5c3c37917191dc630e87711ae121c608481071b0e52e46b843cf97fa34ec1808039046e1de441d877b0ea61dcc3c883cf05a635c4083861d058652c43218bfd1a7600e42d18641025a1c1490843cf8c6a2ff469d8301024635d417c94b91b0e21c40b08c8f079e2e1c65c54b986f60df408f863105a10f3e1e78d7908023612a56c5c10bb952662038d84970f2ff469d830100722e1c11b877b0f8a0f2c5c9c3a11af12e1e23d8d79123b15cc8f6477186f60df430c861b05a2047c6c3430199ee2e4c6c88301295a32e2180ccf7172636442db82db1ae20bd46ca861d17fa34ec2b582e71aea31c437b837b0de20dbc1be837f06f202940dc94b306da35b435886d904f6134c5b9891d170e2dfc55d8349068e0c040d6875d0ee218fc428877d079608dc01e8d788ee315ac110867b105608d42f9877097272ff469d8b9327a235be6b682731add2e4ea4c82db1ae20bd46ca861d17fa34ec2b582370ef2))) (q (q (ReplayFast.packedGroup 6 0x34d406585db0b220f1468742c1819616342b282c11a4a06fc1b78d070bb60ba469a45db8ada00f41c780cb0446187423782391a3e1dcc41485b50b761dc468a436f819616342b6803d05fa08e43b992090f22092c00382c30c3a0dba160c0cb0b1a15b401e84751a6a0ba468382fd04721dcc90482c1048d15962b6803d08ee11ec11c877324120dbc0df8e9105d2032c2c68dfd05fa1594123436f819615b401e82390eee20e41bd837d06f20db4358836f05d21b543698dfd1d160bf413d85b90bb62df45bf8ab90c1218141a3863f83f64fc21b7c37906f60db43588e910dae3a7c13d85b90bb618246e9432da9660dec1bc8cfb08ee11ec6d38daf04bf06fc6074233a96608cc67d94b31b36041c2b6803d04be36741748daf0603187415ec3010471097e065837d06fe0de417e8bb117b62e041528d98846708cc6d880cb06fe0a3458942338ada00f4a78825f057a0cb42b6803d046609cc6e942bd8ada00f406582390c3a041c3b9877b0ef21e443a9883b05860b1440c812d0c86190417e8303068e07dc27d870503561a0c42b876084bf097c1398cfc84bf18fc065837b06fe2e245bb82bd04be19da196c32d01960dec1bc83f306de18fc17e82e91c021b4c1b681bf07e237f233bc56d007a0e3c11182431add18fe1bd837d06fe2f545d8825d17010dbe1bd83791bd21b4c1b681bf07e23792196c32d0ada00f46ee8d15020e0dbc72b827b04650dbe2b6803d06f60de4369836d033a0f3a196c36f065a37a4065837d06fe373c1468bb105d20bf470043cfa94604ba196c6d306590dbe13d83cf1a06163c3b987f3081234940df86d50a1612c425e8d1f021a0dba2c7c56d007a08da1e7c27b0ada00f417482370ee61fcc1ff8409079e032c1be837f1bca37f417e8bb10acb0a346e243cf837e1b5428584b1097a39840848ddf06df187c22b434997fa20ba197d4b31b3d0cb62bb94ac85830a3467e428f8e221a041c382458f762172085c711070d01ce35a8d4900e6351c6a2810b06f60de417382e919e235a4083803b0c3a0a3c4278753025e0674122836c851f15a401d837b06f2190c358836d033a4cb2122cd690c3a15a401d86b1264a190a085c2e705d233c423d8d6880e732d43fd807306f60de40858cf108ee0f3a085c37b06f206e41b640738d62042c6ac836b00e60bd43278d8480e701cc6a280cb05fa0c8c6b482f90ad2187431f8045022a214409d873302b60cba085c46f08d235a436a8d5c80e7351406582fd00e6056c1958abb06fa0de41bd8bd329662dfc12e8d3e80e719cc6c280451aaa35942b28d4501960e3c63682f51ad2187423784750cf619dc6ac8d5d022a06ec09d81771916534c02994b31a7e16e4085944300e5042e06582fd04461cec39f92090f2220a43d182450586163c196810b0582032c147836f06fa0d1c1a4825d105e2ae40fd81d49b0f14f42a686549b0b33c4238847b08ee35646b48d5d0daa18946a280cb05fa0df41bf86550a7a361469f8d41051a2c2a6aac6731aaa524c6784d5586f60de417a8d6908ea35740dd924c9aa312cc22b47fb8ff632d252cc16114b12de6123853705851fee6a08d550ff60ffc6b247fb9a8a032c17e837d06fe53a469f828d17611d561618d870f2d1ad65bc82d90d6a0b746b446b596f252e416c8d590c3653bc65a8d4908de1ad4a538cf106f60df4168800f0206007401d8d510ff635944b384b108ae1ff43aa812f033a02f23fdcb7929720b646ac861b29de32d46a4846f0d6a529c678837b0ff6190c358837924660f3a6a8cd5908de186c3fd864300761bdc0f284d11aa21f0c1d04d518d6200ec3a8872f025e115c0ce84e70a1635723fdc03b08de4c9235ad4b91ab211bc30d854d0a7e1ad46b287fb299a190c42487f308ae12c49408d51096653f46ae54cd8a9a14fc35885e48d6b1ad43fdd4cd0ff51ad635a87fb85b633c235ac54d29723564237861b0ff6213c32186b10d691fee30d87fa8d6b0dec1bc86b5079f0f3c6ae47fb88e21fec22b84b107e64a046a8550382c24bdaa77cb7929de15a416c8d48a9df2de416e82d91ad12de65bc856d0ad653baa80c03d047153fe238868d1d0153de00a80b8a8fb003c00e80b69823014ca3e4b79a9ee00f416d94b906f60de46088d1f195e0b7469a846f0c3608e43bc8cfd1076190c358836d01961bdc0f2837f037e52cc2668d2519f6138c146827316f13046a7b803d297208e43bd87c51822532423882dd1d0153f636b85e4a9f70df41bc817d0d2a0d0aa7cc053254553de6638db501960dfca598d9f04e60a345794a73864e0cac5394d8586f60dfc6c254f588de37eaa79c67d0c8153c69e38852a9df0b7471354ed9b3e53ae1468db4a9d30dec1bf85c31b09539e3b9877b0eea1ca43a0872d29cb162c02a85a700ee10fc1d754d980aa5362a71c58b29c3181c2d354df8b16536aa6ec07725a2169aa6dc60f0b4d536620d83aea9af0a9c1588bbea9ab162c2d352cf8c4a4b52128c32516e1032e065837d06fe4b3c12854d3807a00c464554d1837202f2a67c2f91adb15c434686251ad9533608381091a8a52e46ac52a380620e849518076a99715a4a64c03d1b1d531e3e8876ea59700c43e387c10e861cb403c832925955316194832b16fd530e00580bea9831d049ef54bf8a8a1772a5bc7e5100d) (ReplayFast.packedGroup 6 0x8da681ce3f2636364a284c1bd0a32146c2844cfb8b8609ba67cc58d0b1634f498d8d4e99e3082438b92c9070d328e0bc92e08a4f322c68c852707f634ca645cca31915338e28e851f0b1a162c67c931b1a25328e65183f9080a391a666c51d0a3e16342c58d83263638b2661c00d04dd32ee28e851f0b1a162c6bd931b1c1132d628e851f1b2e4c6c7214ca39c9e32d45e98ca2996b0fec7474caf84fe3722655c51d0a3e16342c58d8d263638e2651c3f51c3932869aa8614991734a41fc8d18990f15dc5b8c6d316e1320e28d851f253531c602c8591075d2ec67368c7119c60fbc2038bb098e3146c28f929b1caa0fac6078e8897632ec472a4c0f8a32146c0df850697fb14fc6b84bdb8a7652fa5eac6d10a32146c2824bd38af24d2a233c51d0a36147c1f083df003a15342334bb58a36147c05185cd07cd2ec632b8e988a131b542844b9d8a32146c283836b0a092e5e28d851f07c20f7c006853d26852e262208a8a970b215c3414b818a3a146c3a64b7d85d21b625bcc0cf27c52dde28d8519037a141a428d3550c2d20e628e851b1071213e31292dc90730454230474d873a4a92359ccd1263632ea25ac657096a149c66f46578a36147c2f9c5c107bd149e28c851b0dae141225ac3f108163352002c5691092213c3c887c5000a0e821d4d3db27d50d0610a834125110e8e28884eb0c76149c983868084c3075c9c7423b80b209220d0c2791dd5015e021804d00ae3b4c021804d03423b44021804d080e3b220d0c043009a0e8c11d846b1d9a09840d08ebc84c3013402183bf1d8a0f2c767858b1d92013c75d856b00523afc3078d75102908ee0278043009a3aec014800b04763af4130804d00860e8ca7e8ecd080a3b22130c08d04f216d42a285c11d8e0fe476686d7075209845ce43a99d8e186c2b5822109624f641ca87c90fe620a41ec845108320ea424183bd1d8909862e7861b0ad608846438c89072a2e5c25a82370ee61de43c288291076098432085f30e0a195c972886e8477010c02683a3001a112c2e1823b1d8e0f942e181a128f609ba11dc043009a0e8c0d083f91d99068636b8b7080af08ec359804f0086015c1d181a10d7a3b641f78eda8d7b1704a7e41a18086013c02b8edd080a3b6a0a1c6a70991015e239861b02120e8c0218029044215ac41c8057247e1d343a887530fe61de4427845710b2190c13c86b10bca170c2e08ee909663b9a02bc8390ad60884239861b0b9e04241d18043005200341ca81a1033e068c6518ca110a22dc47748279011a21643b987790fe61c9c41d845508ae050c32186410d361c1435e886b077e075402b8f0696e3170c2f24851834615ac11086b10c8621443be885904f23ba42e18abb86c209ba41cc02910712ae62e185e0907320e42b58238907315ac239861b02122aea359c04304760e8c78d86b31e3617041f78f108d671014a7e8f2486df17041f1423b8796010c0278029001a20e411d8edf080e3b6a11dc4730c3604242b5836f1e4e08ec3b9877b0ef21fcc3a9883b08ae48fc91986430962067492c8f2086df15ac239861b02120dbc3598f2315722aee3b9877b0ef21fcc3a9883b08ae48fc92d86429573088442c827f1df11ace11084730c3604240d1923f0e9a1d443f9877908ae216425884b304f23c3c77586778b9a0f921b7c56b08e6186c084823b06de19dc3bd877908aa115c3a9883b028248fc91986430c8206840cf86b30cfa059c3ab880d07f612ea41cc043009e00a47958f291dc20a1478d83bf1e121fee2ad94e30f634f7411b47818a0a064c28647338a0a1434395c19309a117462e885a68cf71ac492e46778ffa1df442946058b1601541d745db8b1653622dbc58b0b511596907872a86df4aec11d43478cde5162196c01d01790c0625e92e8857f15b4a80425f87060914340424786f60de42db423380e61ad406582331baa331c68494b30072041c6cf825f29d6091a15ec56b0c3a08e416187910ee5091e15e8773047214d429982c30f02091a15ed2090f222de212fc07304be331c35a8dd501960bf46f882bd057e0ba471342bfa966367c23c8e19037e11e470c837b06fe0de41b686d71c4209ec57942bd8196331ca5994ec84bf331c18086b51baa032c663825f05fa37c4083837b06fe2ed417482bf057a389a180d4b31b3e53ac06542bd807215ac15e425fa966367c065837d06fe53ac5d8423380e61ad4065803d0ada08cc6608caf020e0c0412f8cc286030c0423d832c86030c04196c2e919d50c0635a8cc1020e15b401e830085831cc43d8425f85fa08e43b992090f220b0c29b824b00a6016464183c7199908ce1bd837904660b04681847708f6379412f8dee858308cc19682c1068e11dc23a84691a5634d468f85710c4a1a3432a86d3081234ba1a3c233065a0b04065837b06fa0dfc1bc836f08e211ec2b28e911d0a39d42b886250d1a1954174836b0da637f474582fd04f62df45bf8ab9170a2dc41a381fb0e220a349f8456588f611c4083832d0ada00f41c780cb04461c040f782390ee61e442b28e9b1d020be4a7d8cab00a61c9c0498e5d097a1dc494d854d08be1234218456588e2032c1be837f0daa0ba42b2828d0bb637fc17e8b0a8bb711ec2388107019615c4a6794ff1bf6195417e8619058515966e594cf1b850dbe6958d2518e2)) (q (ReplayFast.packedGroup 6 0x31c22392072555179e10681c10bce02c40a34b718e2e48c254fc5d50e0e1852439c2b3270d213e064843f0bde108241cc6270ca920b604c826e8f471bb437a86d886831c841a04795843603f237dc1850d651bbe59293f30a491ace0fe81aa8cf307ec9b84589864e0c9454f458797fa11822c2c61d0585149e387820327da51ca28cc1091aa10f3e01c83ce8a132cfc5a5843b169912d6387946288cf110421b8b4083e315fc0f844558fa21dea198c02d1b150bae0dc93b285830dac05d41f1808202fa0efc56119164f7411c40c58b16163428c851d0b4603141608cbb079a32fc0ef846705d6149c3598c0f02f24ffc01784af1a0619cc66241df8b1616340ef8cb50b0a0b0465d83bf1afe0e5c06284b50b12161c29985370dfe07c428e850f0a3600b42848c0f04721dcc3bd87790f221fcc3a9883b0df6115419892a508c24b746ed8103003a005c2a682c504b20d14137922088ab04242398455025a115c3208643028219e434d882c83bf0b0465d858b0b1a0314299868f109e52749708331197e056c084802d03be04b43a8877904720bb460741df8b160b0465d80c50d1e0efc71892e102b652740ef42c18b16163416086ef08f611c465a884f06611bee17d83091bb6041c16146ef858200ec17f8c0f0a130b9406244b58a3a147c63c931b18dd0bfe2998d8e8583162c2c680c50a66168c1758527181e20e43ca803d066232d42378d8e83db525c11c40c58b1a162c6598533018a2e040f68cbf05820bfc0b08331021212d465d83bf1c62077c5c382e1181d077e1df858d0b1632fc016853303be303c5dc823919a21dec074874100f912d608484712a050cc628e851f1b124c6c71a42ff858203142d18b70858316342c58cb303da32fc0628b810a6616142d18cb50cfa0b0423382eb0a4e1acc60784b5005e056c11c8cc50ef61de4681874110764ffc6658331197611bc71a42c18dde1bec2d1869703da146428e812325d612ba0f6c0c5170216342c58cb30a6614dc1e38e350582338c0f682ff0a1232d433e83cd264e32ea284c0c51702162c1e38e350582338c17f81ed0a660f3465d93c703da14cc1708239181d0cc6299853729e50bfe2c5858d08e211cc65d949d19690b060bb84b483db00ec1e68cba818b16342c58cb30b0a07b437d831d10e6338c1608d7f018a00b496f8c9c818b21cc0628c0f19de1bbc37d85a3296a4b820efc58b109e38d42c68cbf03e2077c2388cbb009e2ee498e8e3119a203e42848d028583163429985850a3a146c28f931b254e0f1c6b98c91077e005c083816119764bdc23884611b1103164398ce30b1a162c65985330b0a147428f82390ef61d04062931b078e32440b08cca818b16342c58cb30a6608e43ba872d0ef21e8c3bd87410ea61dcc3c8887319de338c0f686fb063a14dc2878c791bb6041c16282c305fe2ed465f816102564b840c186730b5a0cc403e921f0e2a07ec06282b705820e125dac58d0b1635fc2c286ff03e2017c12c9221176a33341e68cbb07d238c2677c1ed0df60c742c5858d0b0a4bac1e392df1afd21ce0f686fb063a16342c585330b0a168c0918873181e12d40ad8177197e00bc11c877b0e82332c6bf807900a2095a665d2a700a201e265fc51d0a3e327498d8c90896b16342c585a3024621cc60784670d6632fc9708673096a340c662803d005e32ec1df83cd193933162c5853304721dd439685ad0c0e331465d83bf1c61331628d851f07e64a6c6664cbf8b461bbc28c851d0df61a5c2574cb38a3a147c6fa931b1aed1ace28e851f0d6532ae904873a9947153429f85e4981f147428f8cf897ab02641364b7185c6149a3cac68f19451d363a187d2896b149c5d8874d096a19cc2b08577267e32ec6dc85a9106e1df411a827316e2368a25ac74d0ce6119c5d8851b096a259c01e856104721dd439685a9199a2f541f88caa8e9b2ec42b085271072119c28d8795007a12d411c89670ef61f141d08bd50e9a11a47278a3987d2399a3caca390a4e2ec499f8561107232ec70b8d7b194637cc1718dd90c3e043417e82c30f261e5490787790496000411c4a398a3e147498d8527267e4b840bb83d28e9b39e41f88e4a8a4f119c659874d1a66149c9ff8d0d0a36259c68c83f117aa34a2293cd390a4e146c2338cb30e9a34cc4b38d1907262ec41758cf50ac208846718d1d147234342bc8c0f0a721cb46808c8b8ac2536a607c74d1a6616d42f04a398a36259c1f48d188e9b119c659851b0a3e1d341f68d1c8e9b4a6c68c45278a3a146c30d861d1a461d3468242eb85d6303c29348738a4e0bac0dd85190a36141a175c46719660bac662887319d22ec437786fb197e182417b869719de19f45b54873896a2f4c665452785e2149c233851b0a3e32cc6998d2925360fdc68c452788ce0bc49a08cb288cf149c32b84668a13181c0748a3888cf119c2938b970a111d9e3b388728a1310342038e1288cf149c5d884670abe2e5c71244679762149c69984671cfe2ed46d68d030a36147c1ef85b5172e389401b8c8b0f7e0e84205846f0a123a3a645c2251915340e28e851f0b1a162c6814c8b872a20a430f861b1bda0b8c7514c71806a158413f82369473147428d8a3896ef106c63845098a123a8a293c52716ee322a684c58d00a6092251cca2d147211345194d078ac2) (ReplayFast.packedGroup 6 0x35d24edcea3056a0aa44ed49e193c236426b9ce3105ca35ca736c085010e03542a087010dfe03d473683431baa07cc186920501323622736c2e51cd9390e84882831e9138c63aa82e51c8638c47704f0f89e6377a718c5730ae216c429e853b1c62180406b80ff04320a961528b0f85660aa45874e318ab21bd437c80d5252603fc0eb81d9042608341a182fb05ce0b4c718832104ee3544821904b207e0d5c7e4847b0c3a00141b686b10c853c2660e843518113c1e0cc83569dc33b8472187550a7a14ec7838601054a035c1c480fe9e0f4a4c2ff8ded06462ce45a18b65086a37ca76dcedb21390a9659c82a516313ba603582549ceb019c73a4ee79ae24202770c2e51c4d390e1728e430ea93b7682482751e9d3b6e13b90469d7b09dc8254e1781b2385a721cebd1c8633e476cc365017533e667c89e88eff14f42ac8edb211e3b1481c858d1a121dfc2d34ecf84ee3b52763c28304ee3cfa762d0911d760a0c14a8bd51e913af67218d908f371c44100879a9d77424413b90449c87156471385710ae6278415a82e705a60d9c19e89ed1372175472149e1856a0acc4f043a38cb60e8a71ac1e31c6a0a6a751c9e9054e2c62167c2cf03d2508a167c7010dfe1be40f982cf0641287660e82a51799280ea6b8a1d054a280a74fcb651bba2ce26c8cd9113d132ae0168caa80d317fc38086ff077a019400a80689d3706149854e999d32183c305902e9d334084304901e9d231bb437c86510d2d3a2e04d83c708593a2632d813f255939b61e68e6c9ae70ba46b94cf999f23d240738eda9727002c5c94e8589a61b6270cd43f016638623aac755160939fe0d980b49be304fc9e647d18a7a14ec6f8406980d24f2c924829a8f071e0c3e89264997732ec6c44e75861a095a736c68f0b0539864ec82af15e5397606a93a49caf0fec20f4dd5812e06cc05e4cbb86a64f2a3aac6ed0eaa37541ac836706ca0e346ec8cba9aeb35d484e4cbb9612174c57b8aa51606276434e8cba8d67060c359479ba8c21e6c1c14a69864e29a271fd2250cfa427a6eacd8f1baa1d5472b8e5d14aa084c6fe80d51c7d39765838e2520f2182c8394e578dda1be472ac6510b621a5a725c32515f11d566ea82e905ce0b4c3aa8367067a295471383d10ae615646c68e438b46420484f8fd920d23b7c718803b08f61874942870d2422014c72190909bdb086c29e853b174e37b2721c0ed25451d566ea82e905ce0b4c71386950ae615646c78dfd01aa1d549d28a549c7f021c07f475582b60d0c17d8e310c1641ec7e9803b20f6424c3aa90649c63420484f8fd920d200ec3aac47b0c3a041c3aa4e279c4e38c484e4e3586a602849e54e318c16423a716c35304dd389e3048d749bab37545824dfb840237726eacdd51bf60d9c6c64dfb85ca37546fd8d8f0aea15fc37c86ed0d2e182c2c0823d05e20b645838e271c5a389452a93b715ea0c9c57c4e2da2c610347c54e279bfa1be43768697160e150437a86ff1c4e295410993b715ea303c691917921760bf48a64c0f8e021bd437f86ed02fe4bbc6078e189c4f45e4712c32b15f138660f481471c2f026414d4e0983b606d4915829a9c034ce42954dffa83a27ea6fecaf9055a2bca6fdccd11ba937ce1048ddc9bab3754582857505ca15fc37c86ed0d2e47a490685591be537d610780ba9be746043768df31bb20bc416c902f22aa00ec23d94ba9be71bb437c8d8f2512076410a918105b20c7457a8b07065229526eacdd51609368e6d180f783d203da6f8d2931bdb03fc6f4c0d70c0137965d28ddfa62a1ef693a87bc9bbb1c5c9c187bc9bb74b4403b4dd58aea15fc37686f905ca1a5c2bf8dd49bb308649444dd58c1e36bc5834db99e02039c7c64dafa2f619f48ee4dad83ee4eba4f7c9ef055e0ab44f849ef96e60adc4f74da7837e02ea6d1c53d0a761c0413080f717fa03543004d978cb61a0a5c2c81f0cb62e126c9c19909a136461588b38972b10f45ca4d8f93b20adc57c4d8d8ba62c226c5d3730535362606a829a9b0b208442086109b070aac5bd4d7f96d60acc59d4d7b81aa083407f4d77813202e26bac60f212135ce1e685829ae300c4655c0531a1232ac03b4d6f807e02e26b4cb051acb17645b64d5d807611ec30e92849ab305049e64d518a7a14ec6a84d55841a03da2c2c1070b09354614a8255002a09b26a7c55f2a05351615a92b49a7f1574a7946ef89aa1bba17fc03d05fd34f62ad94e087471c141d14d3989b2515a69ac43d284134ce2af8d909a5f517ca2d4d2b83fa51d2692c44527ad348ea44924a99eb33d44414b87840e2e1a37dc4db0df5347e01c82388a3311b428c4d1d842a510268cc0dd23dd345606793e69a27062c9e044b989c212e2683c02f1a0d343e108943c9a1b07f49ea487b871e21ea42cc22110b11ef638b87bc9a0b01049504d038a36480a680c1d703c603f267cc0eb01da3a9a67ac2a711c533be47a82a511c5338e024936a99a318245824ccd897a0f92665d3cb04d1331626a9314997f164c2ca8702997713cc9a643058cb60c1265ac099012a4882659c529283e108264ec7130ba6519ca144c918326133263cc1e103b20702637c20d01a607ca124c58d0491303e96d825702924caa5fec51f01ae07ca2f3c1e10bcd22e61008164916f22dc45c8556976b17dc2ab4b87855e)))) (q (q (q (ReplayFast.packedGroup 6 0x8246868e3f154a363c6fa881d0ebe19e41b08af69c7f37f471ac0d50a8214ec38086ff041a02c4059818d03660d8c0f98f25279534366fe85ff15f62c0c21d80a50dea17a45848e35154a343440d881d0fbe1d7c37d8d2b160207340c0841f07aa4ef271acdfd0bfe2bec21d8af90412035438a80a50a8214fc29e87010dea1bfc10680b101664a442e984ef0a5220743ee841307ae2c040c984d103e604640a892d49ae7035c6f6803f1d1602f20d7c4f715f906b60d681c3035d1d9e1818d7306ca029455286ed04320c8c58285e906ce0cf419f833306b22c2452a8b0715ea2bdc38381f7027e196c1ba81830d3a1d9c5818ded00da14c4269924f03551d9e28887671a5537d621d85291b1f13b457e4d73960a37f42ff8afb15f21c5419180a5060614ec2f482e9049a2a940fd83830f721edc4118765108235cc58184371b722bdc1b08b090ba6363c3084db98dea1bb41a286791d0a0db26c7cdfd0606168c7368dec9ae710ec2948d0d09a61e8c584424d81aa083405881b306be36bc9e5418d8e021bfc902943f03e64f2c0c6824d004d0c0e0348d7306053546a508ce589362bfa433c1cb03510c0e67c85ff10c21bb4181838d251207d41078cf9051621841ac83671b1e3424433828104fe0ad44ef89e713da1c4c9d6486793b236445818af7161213cc68681830d3a206c9ae934d0f4e219c9e943039b7233e42ff88610bd20cf419f833306b20d9c1698303160a2d0c5598b6d16d62c8c59582730a2e1c149e983750cb638d2181ccf90bfe17a46848df5050209cc7b1827f056a35c46738ce51aa23df44f689df13ba1c347ab830327a638d634e94709beb276457d8b0915ee29545838af503f2145c064870706e6060c34e8e889b730d944304daf8dea1bfc37686f91cea0a626c8c9d9087e2bea6c7cb05168627a45b68b2b15662d941408d8b887a35d634e84f3273535ce76c88609a13273415a8aa499f3276c7308b0490c327846c78b048eff4c6c032829a8eab0acc15a8a16859f0acc15a8a1e849309dc82040698efe35cc3aa853d0dda01a4124838d251237640ed821513b60b3c1e889db0bfe35d45a189e916ca10f472142cf80824bb404483591b1509261e882a513c209247188f451aa2035471380fd0426218476e424993c21bb437c857f0d2e0b6412482cf0636021c43b4a0396720c9c59142cf8df21bb44f082a501aa1bd437f8d23063a076407e42498df21bb42bf86971afe0b644f082a501aa3cfc6a8831b01fa27840368213181e2ce45918a610e2204fc79040698efe35cc376824907a201a2124c03f2512376410a9297104901a63aa8d730efe280c01f85410a7a1c0437f89e1054a03cc07a8e2700d209246c48e35105a02640f982cf028e3b72124ce2713c2354412480871e4e19446bf42499db61bb437c86970b0635fc71f867d1d7901a6145803f0a82156429d87010dfe41e483b82772082354404c8e35206e07cc2c6815100d241bc2d38059106248241244a038a761bb437c8cf9251237641b28a0313b533e616c86f90dda15fc34b803f0a8214ec38086ff13c20a946bf80f301ea17fc67c8d91012e02640f98d891e4a4edc79382b31a122cba6c8c7010dfe1be46c88e35063607cc0a388769b231bd437f86ed0df2348c02f94689a13175c21b8daf23b133e64f080f501e61be4376857f0d2e35fc152803f00da150438086ff181e33e46c48e35013207cc09e814714c2290459c4cf993c2303c15285ff0df21bb42bf86971afe0b6401f806d0a8214fc37a86ff1aa2348c02f8f3d276e0c749219469027a0784058809b06ae0db467c8a4114c133e637a86ed0db2302478484fd1836117c97d83d722e129063888f208eff35cc3aa877f1bea1bb46ec838d13b617fc520857519f20ad44f389e30876390a520c6ed1bea37644ed828b0ab229049168e311a5e3d146a88d911a12163490488311d2235c433e91f90afa169c15a86091dcd35c64f582b516d529063768dd9251208540ec86f90b0215fc34b902f1e7e354437c86ed1bb24a240ec82150d2e40bc60789db05160d9c6dc8a410bb235c26dccd691b7140be81c8a6116d60ca48178b22a0730ad44f589b906522774817c2d906393cfe79f8f8d04ea43527a2d45d20f13cfe14182771eb937d607d89e08eff35cc376877f251237646fa4f3da2f609dc8694ec5856a2792704c9e913c610ec4f34a0383b2011c05a8e0905b2005418e825693fb280c15982b5055227f2607d1f722f618248bc477f9ae61d544f08ded0efe15cc2ba85b11afe278415280d50bfe14f407f8213181e21dc793886105663b14795cb2f08762cda607d07920da0ffc839477f8eaa35cc60789e11bda0a942ff828b1c4e1dfc794cb431e0310d45b24c0f854a27842a086f9008e0bc416c8c0f0df21bb42bf869705b216044f08ded0a7a3c02793ca6106562ce2792c06704ad3c064f082a501aa0a2c07183d301fe0764106831d10ee48046c4882d06c235c47638b3916ca2acc7878b6c9ae3460478091651ae242da76eca6116720c945914c0f84264edc6074ec78566175459e4e319d8e3b726b9ce3107a235ca6f4c53d0a764d1c6f480fc9e4308049ad4e7f812e39fa788c09b01713b8684082831e8935965308b6d1aca2d945af8ea3840634e26c8d03b05063cf26bacd2f0c12) (ReplayFast.packedGroup 6 0x1c04040806d1b0630340b48ad097eb0cac1928bf49ab308345fe4cb3865637ea23fc14d00da01a42b785770dda1be443081af0bfe11fc159871515f6021c52a8cb3160e1a5c25384a106462c0c57f843b1ab132ce23f82b3029a21840438a55035e17fc57d871501aa38946ed8cb31605376e0a68861010a11fc15981af0bfe2bec06a80690a7e14ec376821b082614c407e85e3093613f405e8e17012e10dc57f8afd1602117c6d7844d22e932ce0438a551c4a02040368701087651240a08aff1b062bf40b48aa488ff21840d780d50bfe053403680690ade15dc37686f915f2021c52d8cb3166e359423f87130d2e12841918d59166532ce597853f0a7a086c29880fd0bc6126c27e9291086e2cd497f845f07ae46ca23fcb3b0e1a021c52d85cf0e0217a459b8d65040632cc742881f0ffe01b459d808714b62cdca288b1f01020f1c257834708962cc46c18aa902d204a4276867d08fd360e1068d8301f9368e21d8cb384063612209d3950bc50c1e1938d96829b21846f68307029a06bc43080d50bfe01a42098b4316ca08242b78577265227f421a8e9e93fb1bb437c83231e4e1a5c6bf4413829a2c12183cb39029b21846f68307056606bc2ff8afb0e2a27f443080690ade15dc37686f91606082421d814d19661a5c1918ddc829b17fc6c4922715f603542a185410a7a1bfc1098da31c2e20b470c80a50b9e14fc38086f5154a02f4278800f0a5220743ee841307ae05345804cb3860e0acc58381af0bfe2bec581843b1d150c1e4308ded15f206bc43089fd1b12038c2ff828b00d215bc2bb85cf0ab21bb42f486f91aca2cdc38985e3244e38d452d8cb3040619cc34b84a106462ccc1838d850282163490593cd0b52014c6ed4e358bfe36249138b2f01aa150c2a0853d0dfe084c6d18e17105a386405285cf0a7e1c0437a8aa9017a07f4278800f0a5220743ee841307ae2cd40a6c19909a2053496a4cb396761c4c2ff8b2f0a861bd42f48a5b04063614742881f103a1d643ff875f0fba32cc554820d1c6a368a659c203015e13c420986b307ae2c9c59a819909a2112c5988129248e11fc0e5867d02c927f60d785ff00d215e42b789fd19653a466f98b02860f0c8c59b8b331662296c38984e9040614a440f879d060e0cdc58f4cb390c237b40d780d50bfe32cc1598b0715f62c0c21d93291d1729547128dfa996721846f681af0bfe01a457c8d7f1aca17a42b785790bfe03546f68b370e1a32ca0cac4cf0992065496a4cb3965e03ec99480ff07a6029452d81f5041a0e9c5548b31025213b46594e8984061e82742c7130a5539b638985229cc313c49b34cb3a48e07346594e5589fa133a6c1c5430a824f824fec3d309424c6a4f7c9fd13de27e46c18b8e94cf29ac53382ad14d938fe2c58cf69bfb01546ed94d49bd304440ac4db98cb60ca43414d858e26361429540698a8601a26c7c4f50d7d35ce06b93289a1b0ecc30047d1823607ca3dec43b28a11d9e0178d0700aa498237dc167246a1a02308c28d2179105e0ab831e8607194c2c1423b805e00d475b418d8b2208ea034c303031a01a410c8de880d306341818069082e0a047b1827f054a0a5c2ff8611168603f47d9821b1e01184613f8281054a17fc1598b2f086e3eca20bc4171609179e0fd8874882f0c0c6fe80d5031a105c3ca8b02882f105c2f383230dda1be452a8e251caa2c1a2f3c213010e368a20bcdfd01aa03f457c82091bfa17fc57d84370e2a083455284f10f7a14a2126c11d08c906be1528dfd160906360c683030a7a14ec3b3818d060601a40d78273050214f429d824d16ca50bc3008bd501ae105c01f90df0bce02f404d90db085a0fa41e190d68bcf0da40df8b6d09de438220bc2190fa109360c68069035e09cc14083030a7a0aa4a178bd5162e110486f418d8606105c10d81af054a17fc0348273050214f43088b43252206346f6803f017a026486f90db07d2106c86b83c321b1063606a85410e021bd437f80b1016606341268e35036606fc0dc8b6d03e6133c2f38b5f1dba138c8bf4611860606bc034828104e6105c15285ff05662cbc21b8d8f1bda00fc05e809921bd105e03481af054a343420b85ff014a14f437a8b3916862d9455982090e2e4a4427884350a5220743af86fb0cf206ac5af8b2b0302133c1b0850c882f17fc14080a5046214f437a85e90566359459b8aa90e2607f494884f10a522074410875f0fba210437d81ab082e184459a8181073e168c26785830c6a1b5464e8b3c9acb0acc7954d0d860606bc15280d50bfe01a414085410a7a1c0437a86ff041a4a4471a81b3037e06e40f984cf0bce34345a18b65086a3592686c2b3166e2cbc52d8b3d166a10ec75147679a1a1d9c3004d0d9a1a35ca3b3cd0d0a761d9c6f64d0d837e50423b3c6ed0432376401f80bd1baa021c04c8daf26691d763768530849b14ec12641af814a0c0c3768b050ece37646fe85ff15f6343471f9395154a06bc57c865306c21e8c57b84fd1b722c043ae880d1a2538fe1818b050dda1d9c6ec8d0d043637f42ff8afb01aa150429f853d0a761c0437a86ff1612363c552836d2522174c9bc8b01033213440f9811d15fa4b540a6815502ae295412b8af502523624725926f201137d61a782f89b1f086c37681bf0a6134366fe85ff15f62be438a80a51606)) (q (ReplayFast.packedGroup 6 0x17fc14585e9056a360c6d189dd0876080c0a68ebd0c122e128bac33310c145c645983291295458e16a806922c62e54963942f11ef243c15988f6a2c701a47b1916310c20b540348011045a007c114836506ce02d48368e30a2c74b1c1cc839725ce0f4a8aad0db095d43866848ab29837306c5b550db8df2055c86d834707324b1c115822f0641436e2fc85fd0df20e7449792c704560c8286ccb6d056a27b2762cec51699435e10693aaa1a704e405e50bd8da2179285bc13302fd1d5e19a8756a13f081c21e852aa10307ec43a82451bfd41ee2a3854d0c0140fe28b8d130d4240fa433c1f710ce0e0a0e5c12903ee0e0c3da87b90eb21d940b281cb09ee06a283bc129040213e443a88678f6a1ee43ac876510cd41be09f865b1db50b5616a8b04a0d313a46ef503b886a3452712d29d017e010407d4153863a0c6c0a98254971707a407f4b0183d203f2436c44b16011a6627c886c85ab0b540d782d51c4a1a643768dd9067a295a3ced06917151e5e2a786008d330b540d786990dda389419f8dd88d330b5481d81ae860b04a476d41258406144432d813f06ea1c342799349103e206c3ac879d290a20ac0b2830528c21a64092802d058a014c03b87410f2d40ee583836506ce1bb47128dd900d20b9c1748f63154a2c2457e863b025240ea836c5bd0bbd41262768129209141a61568b74a09708ac117831aa09307dc9a4881f103a1d643af886790ce0592821c8630d7540fe407886ea07740c4805c60f20453d8e2c985b29e7f00bc9308d069d3716f42f04e4ba51207643d04bb58bf62ed2712c2d519f132ce659881e8827104c2104dff8e0a18ec3404ddd8026008405e4d978e021bfc6c8c111027532ce42b865d0c6a514a5c8c04502752c0631a8632926353145c8418d9d1206346cb492f845e0e743188556925704a474d48ab915622b42ab4929925e24c42ab4801925224ac2ab47a185960c7216ac7a105a9197632e81450dea1be4402879d16011e863d08e5d10c11d5e16593b685ab2c143d088611966086c06a806914aa129c24d8ba701fa2c1c8f6806d0f42389438680690dea1be457c8d9115fa2bfc10081410cb248dc0b3860f0eae1d6c400885b0912514c225846f0c6a11cc319915d05aa402a672c20302524ce49824cb38f42218406a806914aa2c0c6c88cb31bba339457a4ddd960a17fc57d843b0f422be41008e4b1bb9339637686f90c920cdc1658697063a0f440ec80fe99671e845818b050bfe2bec21d8b0714aa32cc57c4b95845a08ac6c44b018912505422582bb0c651e86a178dfb0f42129c3d085e90bfe37fc1c68323160a360c28b8ce5160a1c3457e8b0106ce2c22580c6590c76514c58088548f433d8c58185fd00d22bf43d085b3040617fc5ca86ed160a2764742881f103a1d643af84a115fe050419f9289041e2a9409484ed2802058a6c8c8e311ce4b1a580d485109f0d6457b47a186ce1e847b18b0315fa080c2ff8b950bf217f403486f50dda17a44718b051b0627644738b090e263a1469a8557103a0f5442685650c6a1a3c312928903ae4b042688b008f433d8c58185ff0bf217f41458069095e37fc1018b951d7a206c3ef870f0906238c5828d8313b2239c4278557074e104c3d08af5068e18c479f9242972b36445ca4f639b4629b26ffcdff17513aee7b18ebaa0731a7431d86baa06f021c07d4dfb8dda37ea817c09d04d93a8e10184e908f63a8a800cd13266e34527bec4d103c212627b1c2811ec521b635d886d03513c860a08f208f53511c0c187a89ec7437c13990908f531ea43b54f57865621d27a2d3fb29010f3e08483ce9e7f0ccc57a4f3d960610d457d4f01a7464cf2775c2731dd5363e382863b1b1d1afe05781290d7d38c67b18e30835b04a40d64ee78a024e4a76dd49b0d011afe2ec84fb035a21b435f4ebd8e1e14aa751d3390a493a2e16392429c6b055c1904e19a7463ba41e94e01810e35ca6fdc33d255d295e52a82a914ad368e52a82b51371362e0a2848899571b5ca0848e59c2e4f2a470ca0d17c62fdc5eb8d8b158d159637686f9067e1a5a0a6c2030e26306c6c18da3029a0ad44ee813f0f7a3a240c6ccab1c01053610187130a56206c3ef851113b223844728af51a6a03244278375027e1ef47448731031a01647008071020a02442b24069829a11fc0344ddb887a2d0a6d7c33b0d2d2e565ca89f89b07278c15a8afa9ae3279c15a8b02983735c46ff4ad1a52a4d224fec70f16d51e0e02a83b10e9b1d3403b447f86ce178a209c783031905a609f870d28a25154307875b10b6365a0a6c14d08fe21840b4808714c105a643080690dda05a410d92510a6105a620981af0bfe11fc0a6806d00d215bc2bb86ed0df205a434b84a106462d0c5b28b570e2e050421a93cc82d3104c430814d02b606bc2ff80d508fe01b4034856f0aee1c045828d7f168627f45b2871115a205045ab808100da360c5a6816915652b4621a944888270534430808502b606bc2ff80d508fe01a429e853b0dda2e3c6048ddb0826086c56880fd0a62178c2539291017a385c04b84fd181a35fc00e8daf183604a4793813b07ae40026edc06d0ade15dc37686f9183a080c6ed869709420c8c60a8c0d028251543ac881f1e1213a42924ddb983a056c0368d7f1e4e1c3c6ed8c1502823c249e64ddb8e1e) (ReplayFast.packedGroup 6 0x2f22500ca011475286650c82ad14652f3660e82ab17992ef6647807894370abc5de4a0194020ab450d4d098022007c05b4cb3859618ca610c6f50df23df2523ca49064e291a458d171064e22c24acc975064a2562604c4f31e892fee2bb85dc97ef086c06b80fc96030284580454b8a9615443004bf58e220e0a3cbc3990f2d2f8e08a813a97bf15e41e94bd7939e2b4407d8701043637b424d80ff17fa47b406983d317a316641de4bcf885a0ecc2574bc78ba634e25dfc5d327351e5e1cd87971717035c2164b8588822c5621b8ad6950b0154017926294fb29f41938a84961f2fd45ef4aeb89e2135c5754b0b841207f41018a489603171c13840f783b203da560c53b15812b460ec8b8a959f2a0c0fb8ace958f3cac7844ac18a7a18023cbc5490f2d2a6e2e283e294af1c0437f8a43812e02540f949e3888610d44f14a11824a284416a8dfb13c128f67758ede9423049472e86ed142206ba50ec5c704d9284e1e984a30779284619e8dd891c302840f9414d828e42dc0134125829a04943d6ca5714c11eae38288e0824b053416a81250f5a06bc5b5885506b20d9c0fb8b2b16da1c1427d87aa941b17149484a0992e210d44b24a0586c209aa4eec04513af02f44eac01d0275273e0eb93f893970b3478346b986521ae23d5d447030623843d5828326c91eb6092814d05aa2f3c3d68ac113960da44e793951439273e5e38369177e0cac83449cb829a04943d68ac1179e0b545e883650bb22efc1008f570f6621346c78bc68f5b04940a687ad17a22f3c5e389c106ce2efa4e0c71103970cac0e547ad824a05345e782d50f5a2f1a4dfc1d916011ace279944711c21eac14187650d652386a2391ff290121b605d8e3090ab0d94559480989b6061491d44139f9209dc7ec418d89e62b446954125829a0b541528367029a0b541548b1b024a0b540a68b0e824b04940a68cf9031a0b52189c5c704d5063637682a9163a175c5898dd906461c341548d8f0c7621a442b945309362c52092c14d05aa2c3c16a82a9162e33e437682d51bb20ad415485e9163a04941b28aa6824b0c8c1998125161505360a68a61029a104c16a82b314b5053603488e1031a053410d8b9501aa104c2fe82d50e021bd437f86ed0df2126c5d3939501fa14c447b8085017a13f4963801d012e385c23081f325be0c4c36a86328a4f04a427b8dac831b104c16a8d7f0826149c0a688e110120cac24d8ba716ae01b40c648098bf217fc37a85e91842308c3828c090a2e086c06a8c0d093603f4793863b182a4a4432c945310b62154404948528e62fec2258d9325f50536293814d16c9149e03488e10a4e26fc74d82d50566104c10d80d5174e4e545548b31010a365c094886c937f0b541598413029a2cda4dbd49b0d05149e16a841305662cf4376852711c201a416a814d08260acc59b906d0bf217fc2ea820d01aa03f46878b2f25222cd4495c43707ae46e2293c2d5082635fc16a841305662cf416a841305661c345548527166123864308413a85e104c5308da30827104ca178c1a80bb01740ac486d9ec63a62209c365285e0d9c20982d51566436476287ad8e0a149a35cc7050d711afe140827f1e711ae60fb81290c7641ba209d42f0825149e31d86be88271c3416a82b5029a17fc2f48d831ae2145c1a589dd06ce0d941ac865b21b234244ef94850baa218ca4084f91d890d2e199838c859f07f40c18e850f5a0d2a0c6c141148105360a68a6105aa0b3c6bf82cf029a3c9c2ff818d0a42080c74f418d886a2d0a0a6c2d5059e05346bf4169850209cc7f0414d85aa053415982cf14b5053616a85210bfe0b3c6b282cf08260b54159814d01c617fc145818c824b04940b4418d84063af440f88570e262cbc58f93030f7a04fc0c6441385aa0acc0a68413285e296a209c71305aa0acc8b185210a2217fc37a85e90df2080c16782cb1aca3af440d841306460c6c3d09243052a078459983570cb2149c593948508962cf433ac64b0c65104e16582d505661c4c29085ff1aca1ae4599924304063af440e884d103619d42098aa88d73080c75e881f10ae1bd437c852710da514a33ac71305aa0acc28885e906be2c9c1b58b3d1d8e521434e8d850cea1ae2209c52105aa17fc37c8d6505960acc37a82e90c66112c2938b3308b62cc44958b34859f50bc0a6c14d16d605345c291630bfe0b5437a86ed0bd21c3c65982cf138e29f454582b10cb62a1494481d7041e293c054909f1a6a12d440f83d515362014268844b08b6362c54942cf85aa2784659870f029a2e148b182d50dda4a2410782cf141a2754194813f19ca28b2167c6ed2512083c101870f0bfe0d641b3841306520b3a209cbe3158e23845eb8bf7213e09dc93342cf8bfe104c5a1414d970a14842ff82d50dda0ad40a682cf147a27249448203041e275c1ac8367142635d4521414d85aa0ad41598b850bfe1bb40a689c113864a2421d81f5041e26dc1ac8367137e35d44e5414d85aa27841018cb305aa0ad45c285ff0dda4a24107814d06520d641b389ce829b32cc0a649cf9412273c5028a11087635d62ea8d7499670b544f08b8522c61bb437c8e4a970b0c8c8b18c1b22ea053453085ff168627a4209c70f0bfe0a2c2f4909f082632cc59144138e1e376c84f80c91646206c74487df0825053616a8c1b0e1e))) (q (q (ReplayFast.packedGroup 6 0x101c2934e9f9bf64e02748ce9115f135966b28e9e9bf74d846fd4e85832e0dba6b2cd651b262ac26b9c36b155629ac6b28ec709e22d926b2cd9327622cda659cf4120a2102c82d4bff80ea03ea555ca4515622acc55582030876364a5c2c5791d351e8684a8fd708e6426a092c14720f901d65c2807500d20d9c37c836b06c206bc16a85f90bfa03545ca88e511ee155c56887a102492e1603a836706d60d8450881af066e17f406a812511c92b065898b31055a2d32497c58f0ada00f49e347578d2a0f4a319c67d1a6514662b59132852b1bd437c859b04ae072c65992c6824b511412b4075824a47b403a86d505290b2e2b085670ada468a14ac0750c9e3c0c37c8b7d06ce0b7417a8ac08397166c12a407586d601d44ee82131ac901d616584a70dea1bb4781836706d61b6428384a10ce6049494e8ddd17e6511414a84d306c20cb407186f903960f1434a8b8508c6273c5688e8509a20c7c04d82d1017a186401480751dde3bec28c928480eb19d45ff8ef71c863f2c580807483970f4c5e88423251e19d449781cb1dc63b5c7618eee839719d477b8ec70396181c309d13308f63fca165c1251ec64a74781836b1bba2fcca22829506ce038c37c861305962b447be461387a616646b98a1285970b4c37c834315a20c8214ac6f50df2166c12a82570bfe4b1c14a82cb0eae184c3198e1905f20cdc7b183d29e07049474d4ef7a0a23a248524ec3807a2f5e2c68cf6925f3bdc82e8e8921611dfe4978be305f119d6941856b0ada441a309c59b04561bd437c83990efe4804963848d059619d2300c60108f611c48be4601a2ce11cc8af45198a323b0c765846f1da5146628c847b08e23c7a28ccf0508e63c0a0e5caad25fa2cc2092c5430c2601242a086530a320dac19680831baa338c2b9853d0dda1bd436c83670a7e14ec05280e3077e2e2c5eb93290c02072c96a84a102492f3e82f905507da415a309c6f90dda194c30985750a320b9434b82d905e20d9c560407580620e843e3874302c201d2560cad120fe0c7443b8a1ba1e643e41ff90ec8c27146418185b10dda1bd432986d915a23c1c0fa81db0436084c3098bcf1581184e18185a30a7a0d8437686f50ca61b64269836b06ce17a42ff9291251e2b1c9798a1b1806184a7bece85063e21da03ac075000e4bda70cc04517c5146632985790ade386428c4eeb86c220b270cc53d0bfe4a4406a86f507a63c1c5d39329041a51145e8848d13ba072c7258e190a122c0658092f49c333fa47f783f11fc92c06239847b21fd14662b78579268214f429d80e30dea2b0406b8d7301fe273c1e98e190436083458084230dae133c28c432d801e0cb228cc53f0ab212bc4ee845f0ce63bac28c8ed7206a41447e794f88a33146401e802f1ddd146611c8cf70ee614dc2c687f321523f74857851921593d5e30d86429e8b3be476b827b1dc93a1687c90a31dda3a148274f2ba23e09ec8644f2796ca0ab458b4f09812e02f2783cad1139e1c0407f8bfd01aa2b02775d11522060fc48944a0394062daa76fcb0325e62be2763cb6525e62ce275ec5f725022e2a6b2c17902da04dc6b24ea99d5209ec7534a79864e29e274cc27921c5068675b81a11dbd3a260298e42940b171c5024e8580a63a1250ec29514393a162b38e43805e498411c4bff80aa014c85346318c62283a5ecc56704712e1636a82f894372f64577495983fa29ea460ce4305023ecc13f8e4283972e9c4e78a1a824b134c09285ff0dea12bc241850709a212341e992b706c23a1456388c125e61ee43b28959039610dc5c2867917fd3a167799057221244746cbc02f0f05319682e90cd04f644ba601c3ed07fe43ea567d0c304f64142564d05304f64312535cac9159d24c64988a6a979f17dc37c84af0766365c5e74b7d8dea1bb45be4b798f1a2de25eccba5015e319460187111617060c31f48478e2a175c4234a6f86522f62534c93114d229ba528cf8d07de45ca523ca4714a129ee3898a7a959f2c2c5674d398e021bfc0ab9333068d072e38892f3188e2a740e58aee948f0cac5234bf38022007c05e4a7b8882175c91e48c1959234e438883848b1316245f9832b14f522c645888c09cc34094237900e9cbb1c541c348b191620cac8b84e4ba22243f41f8911a9bf71c5430a4deda2060fa488a4ddba4ee3fb20b1c20102c536b69c192709b47044c09d4d978ee212626c9c713247928660fe80af1431363e65085249b1707dc9fa4d858412360e38b9384908f18544238d7f8f760e126bac6ed0df235c632786968c271c543099361270135960bf8a5721a534e6564937b27023192602ca5701792b26585820103f62932528cac9064a29425f9c58917e52bc6220943292b32bc433c8c04918325644604d0d87ea45ba580c5991a1909c638086ff0b8e09c4580809d03e531162218207188934ae1fd9480991f18ec275941a92274b148c48913081e102c8c64c458156398260ec0590495305627c9388979b1c1493e4bc98ba652025ddc4ff272528ee27d84e509ee3112519c4dd207d287e1038ebc943713442834a19888213c49e44a0f823e1192503c4fd0db1272609b820a937b27244de832b0652281a4e4ca1f13920c9450749ff83ae14c2155c2ab143227fa500ca1b14010aae51982af0556305250dcbcd056e286a519cbbb056e) (ReplayFast.packedGroup 6 0x17de3538ee6882f19bc20b45a18b423ba22c9c43f26ad149e36982f8871f101c1f68f8486274a2c14ccc0507fe101c1f68f8e852b0a5414c83ff080e3e0214ccf87081a457214ad17b22ca10047c641cb850a41020cdc5ff07363df454d400597fe00142c9808706ce1be40cd81cb052a21dc16e831a852b2ffc1c783cd000a164c5088a1a8397066c5ff838f07a20f340028593010a021c1b386b10df20dac5088a1b10ee0c6c18f82db137e19149b5863283372ffc1c783d1000a164c040808706ce1bd437f86ed0df208ac2cd81cb06c217e414a86530c960c4c2ab821b06d64d7c1cd8021004a21e43e384fd0bee02940cd8c0f0532264445f88dd027a149a14acbff01021bd437686ff1a460e3c1e883cd000a164c042808706ce1ac437c836b14220a5416c82f1063a26fc9b585f70c661916890911d0cfa3592319cded180644cc33e8f1e8bef43e487983ed21e10a56508836b039617e42cd822b0606286c43c877f05290e3e5ff85bd000a164c659838e8b270f446ba438f871e164c95e438f8dda0e3c10d8fce8a97102c1fe8f86871f00141b38bff010e020419083cd078e17dc4df8a110d621be436b838f0c6621dc18e831f05b6072c2ff854b08ce3592319cbff079a001487683fd21e517de5ff86ed01ea3f3c36b8bff064228441e683c70b9e0214043800506ce17a41b5936b17160e3c1858d728a97119c88e867d22410e3e87a912d2252416c885863322010c860208f6486170ff41f590fa859747ec76a91fd04f23dda02ccf051e0e3ecc13c9090800b2ffc1e68bff07a20c2c02c85ff0bee00145ff8b01010e2df437c83c717160d9c3278b1f059613f4940430b80b217fc0028367035e0dac5028bff160202140438b7d09a60b9c17283230d620f1c5c5936b17ee26fc19086730c8a3c7c6b286071daa37945c742cb86ce26fc69c408b933a2694226899080b30d9c0028b7d0cba13f424d8e7520f6117c502854b0f2e2ffc040808504360dac50784a714220f1c1e883cd010e0b9c1728343064248140f4830b01fa022c04d8bcf04420b2c02c8c03251d01667f9912f21d24414867910d2166445c892803b020e0e3c2c580590b76187c95f4e7597fe0204042865d04360dac50780d506c23f5c07e4ddba13a3a647e14c05980a0fbc200918c980b3e641f48faa941f166c73a8c050f8d19761b5865c8627193c37a86ff0dda0c4c691465d800a2ffc1e882e5079a0c0c04382e716fa0c8c3588a0f0ce6193c19f84a1066e0d847d1865d035e19146b284d30c0e3b0a322d131220619147f8465d810e134c2fc8ddb045a09bc01092c708ce19726edc6f50dda1bfc6ed4fa3800a283c3278bff0ce60f3417386b108ce3e8a7ebc0d511c93e8e8ee91950c8a40827bec01f258d3c7e7f991050c8a44ca507cbff078e021c78f8367141d1ef65818afb15ea2c1c52a87bd1609283e83d8bff160200145be832103b207a45074f1f800a2ffc043942f06860f4417283cd06060f1c78f8b7c82df05bc0f94ddb9a4636226b2d12121fa19147f54cbb8ade1782659c6530bc12c0602f81ca957b1bd437c849903c2133252bc3f11f4500161b3800504361bb47e747c7a562072a189cf7d039500165ff817d0df20014189864f163d19162b4803b08f64c9432246759602376c97a43139aca3fa43398bff14ae0f1c04283d1079a3d940d786750d620d8436b836b05ce0c4c65d8cb315562af401e83a10f8e1f0c3be883b0b1e19147eb4d6594ae035407e81f5041a0c8c2ff85cf0bd23a6c0348d649fd300145ff8a57137e05f4190400597fe295c04083cd02fa1bd437f86ed1a46072c18482fb066e3df40024f1f895e3c7c283845b21b5001636b80049ecb15ec05f400594221ac4172867505ce3f7455580051e53101420590fc800b3da47b28f790c3a00143214d659aca119e2338f28957b2af47f24fdd9ee6446c20091009faf434413c8f78957b430c7b4827903462af2555caab1fea11d47f24aab88f211dc8834a5797fe03d43768fcf17fe03cc07a8367079a02041e38fd707a24d0401f817d0b9e0c8c37a85e91fba19cc250833714ae07840ac811906c21b5c1b588e5099a4dac0d78b8b1555295e5ff80f501e63f74250867306ce0f341e38fd707a24d0401f817d0b9e0c8c37a85e914ae06bc36b836b26d62e2c83d8195155732ec5358aab1aca142427684e116b932ee894905b221634cc8804a5797fe03d452b870101e61bfc65d81f29fbb2ffc07980f506ce3f5c0be83430642055c2574fd7807e1c0437f859b1cea37540f94fcf8dae14c27bec6530c964552190c32106853c1e78290de86431be41698320832f06541b7801d25aa065a77bc21b0e7137ce09483d71b1f113480b4ca18e2632847364d399dee0d0a599c7131b1d283e1a186f91e0e3c7c2578d39141d2c7e16b8f068cbb29ac32e8a5f1be6296a32ec65d166e2ac45a58f7d16c91976292881f1be62c7c32e8b329e4f3c9c59b4dfb9bf639727bec71510cd3c7e1a18347095d3c1e1a18e35095d3c16782827b27513c167a4827d20893c0e2b080551c853bde16b832090cf04a44334eef95f22c1c1938af49dc72be452a832b160d3b5e83c8f8d04f2435276ad1fb04f647f2763caf516062954a288b069d533aa413e82851da93b0e5638ddf18ae2a745778c470282)) (q (ReplayFast.packedGroup 6 0x339a2b9c2ff00a210be95b91ed291e359c6568ce701d232a217fc2ff08020bfc2178a7f0aba15cc2378e411bda00c43fa8ca90f9603341e38e3c8ae715cc1f48e588ae70ff41ea8e7d1d1a38a425e854d25d23a4c698442f80a20ff41f4927924a2393217fc0511c460bfc66483ef080a383435e8e1a85ff014421782ff0bc10f6628b8513012616ec1ec42ff8a2e144c28885b50b82170c7068da101260f643eb87cb0fd6033470385730176038c17f45738ae617dc2f145738a2e144c28a8511189e0ecc619442f80a229fc28b85130a2a17842da85450b7e16f42e085c31c1a368404983d90fae1f2c0668e07085e4e545dd8e5f0936129c62a863b18a510be05d9445085e08d624d83bc80a301442c085590ae6205411a87e91a8615642c08815046a32346bc88150c0e0fb42c180490a2e14443b9877b0e521fbc066844901c6352c1df8e2a9a97026c6c04c8d8806371a3f4c0510ae615642c08815046a0f3464a42358c0e145c28883cd046a323407687e9089108d630382811a9608d43b98729019a35ae1df8c9a9a97145c28880ed1b5a341a40ac5790b02145c2888d671ba2183c1e68815195134de00b813a995b14541e683bf1952365c71e4c7b8c1e37422c1c5790b02160c6b38407196d1fa63f48729019a0efc6a645838af2160c67383cd190a00bc5ec87f18ee61ca406683bf199d160e2bc8c71080e37422b9c0510ae6160c67085730af2101c74b458380a215cc2bc8e970b06100c0df8e868b07014402485810ae6358c2bc8e970a7a29fc28b85130a2a14446e6860b0502160c05b80e308921fa43f887f30efa2164696840307da3a1c7298771252239ec700861b08b2040c09d458381360fb472940518a7a29fc28b851100a2160c9288e23080e0fb46648e0d01361dc494892811c2a130c69b87f50fd631ec656844898e3145c288860f18e203ac6d64cf381da36da17fc2ff089120d60df8ded016e11cc41a4c7b81c6369a2c1c0510b06387c2b78e2318db100c70d4835808a342a2c1c0511c36100c711857b1a9636dc2ac85170a22183c2c194df1c0e0f1c64c881581da11243f8877d1af1160e30785170a2220c441a87290fde03342248e0701da0f1c64c42ff8c1e36da030c4550199014653f8d7300a20182087c3ff1d19018603083ff07fa3a32030c53f0a7a15642bd840107fa0fa46af8e4d19ba00f49488e411cee0184a4f8d2708f60bfc0ef8dc680c300f471b943b019a50dc3e98da90efa20546e340518802160c6b98a7f0a86150429e85590a1e31ec74e846f1c8237b4014803100761fd43e580cd07fe0fa4030857b1a6238f46408ca91cb206ec028810e80c3150c2a0853d0a1e31b46468cf31a9a354c03081bb021f026c9488027021e35aa74ec58318f614f474e857b1ab61dc41f48d529d3b134c29e83ff07d238a263dccb70af60ffc67345839ae6168c11892510b05025e022850f016e51f404d8095012e04ec63d93589d2711ec72f4e83897a0fa47294d739ae629fa72fc5130a2a144461e849b1885014628b851500a201841d68e3c9c8311bc72f4d739ae611d423783ff08020fa47204d738ab210041fe83ff07d235cc7208e5f87424d446f64e418a7a38a42b78ce11d0e394c3b88e7a9c533a346738e590ee239f26f6c5130a2a186c2284d73807a35cc2b785751acd35ce01e8d630af60ffc74b4d6b807e4a04212809b098649140f94d378c3631dc2a185410a26145422c81030212342c02281bb004e02dc09d814902ea2ff2676c09b004d32b63058db694ff29fc69b85130a2a32b4714803b08020ff41ff83e919da3a4c7508e5f0b824a4404d87711d06042423884530e5e1f0c1d0855f0ada3a746b580471a0a02e486b80bc995b0f2c1e68cad1d3a0efc6f68e410fa63b0c02a87432686012467680e91ae53b0e2ac85810af235ac6b28ea09d3317046664e75812a026c90d40cd8a2e14540664e19a6a2144c28a810908a537b628a83cd077e32b41d88e409bcb01541d64a7f94fe379472f4a7f94fe38a41f68dec9bcb38646f28cec9cab1df46834e1994fe38a42038dec9bcb29fc714809b1bca06ec74984031bdb2f4c7504de594fe38a402680bc94ff10041fe83e919da3a4c53f8e5e9b5b11243f687769aeb187c1614d73805601da69cc7731a7135963e987290efa34e64188d070bae5352692c58d00a61efc9659209285932ce27e9410981b0df433287028cef028c33b4c058cc61a5a5ffc3552855037614e922101ba095a5e7d227179e0f8a314c62d0c521c0a5fbc36f244e2f3e06c9220971b165c12b434da3fe0d325bec6230c421c0a330c20505620e1232fc6610cbe155a58fc5ef087e1852580c2b71cb92aae0a086590e220e1c3da8759100a215c45c947308e61a02371c7211bb101f6389807c8c2f1b8c30b407d840e111c295407b80fa000403d4a378b3a1c0a50bd483004e4c6402f82a0854708ac1514a0f829605fa095c039047248e40954a05a1fa446c23b8fea8eab28143aa82b705622e6a502ca17145a0acc4fa4755971a1d5460649cb95564404896847b1fdd21e621f937e907b4e542208a368f8f08246d647978ada11c408494a48eff1c4c3848c228dff3dd413c90cc8d570abc692465d855220f20e2c4d503890b2e71882ca8ca706ec70c46458d4e3952319c6ab1395) (ReplayFast.packedGroup 6 0x12560b38097013e1aa428885170bee2b5c28a8c2d094614542888517185a2a2409484a1186e1254356c32b06ce301a354c167013e014435485170a261444613898d1886263c1d986671842116c5da46a98b2a059e25381668ae71df45ec41678936025c53f85130a2a12a40b38c530ae62a4431d8c55272a2b7c094849506560d9c60946458e3619120b3c09f02ce1aa43568e0d07fa3932356c3e907d6386a354c09f012e01443e741678952126c04f809700a229fc0b384fd0d5a1aa43ad87cfa3da0f2c67083ef1ca51d6e04f809700a2387c70683c507da10ac8368e228d5b29fc0b3809f0a2a1d6c1df86ac8eb72e2c514844518811ab604b8a7f078a0f7c7418e1e8c8b13f44ff86448d530ff4237840107d211ec7268cd31a2e194c72446678856486c24683bb03c618e4268463d984210aa31cc6a90d5a155a2dac5d31d19027e04f80970b6a3a1c31c83fd1c3d18e62da809700a218e49a28ce08c73027c04b85b5080a3a1a2dac0510b6a0ff420183cb24f2388a2dac3cb013e386c1ff8e8d0b8201442f045958a2a14445aa44c38a2a144428b84a71859125637281c903a61b744db44498dca072436e832b055a1a0c1228e5c875b035c21842438a2a2d1a0b3c5170a2a144461684a709fa3094617863b1861027e53f8051012e027c25e82430796059c70a83ff24f639f20b3ca7f012e027c25e83df00a2090c1e883cb0a26145430d8167075a1f4c3e787430e5e37b422c846f0006001c64c8cf300ed059e703816719350eb628b851507560eb4299800100aa390464c424387be145c28a8e3b1cf6090c1e68e1f0ad211bc7208ded00021122121ce7b07be38ec28b851507a6329c12180551bda112669d83ac87bf0efc1e383c5194e387c73d8167806205962b48e40813f027c04b8a7f0a2e144c28785150a2230ac62785730a5e129c2548c53152218ec62a939515be04a46288445145e035c0028431078e0f1477b8c7f1a5a04445c8409f82ca059c1ef83e5013e144c288849b0766141c282843118be1114002883c874b1be4211849885ff0c8c123c32924862fba0b3c49b05fe0f7453f8167097a091c23d846f1a420e942008cda874b06ec022850d016e035c1d980050861091e028809702ca059c1ff8401048e0e942f08e96848f31ac1238c80874b01440b2816707fe12f41d285e11cf90e960b2816714fe10041ff84c1074a339c2248493837e1432224cded0fe621242b486b11ead0e9653f8ded0fe6212430d80510ad2143c2ee86b10d9618f465f867325790bfe53f805102ca059c25e85170a224a441ff840119ce336c23785dd09fa309a0b3c49b02cd089e0088023027506de00689d482cf12f41138a7f00a2025c25e8167048605941cd81b684874d2c1e58e7b08e634b20dbc3b30942025c0288a7f0a2e144c28a8e1f1c2a381c1e8861b193201541d687cf0e5e11640868dd7045e06dc24c81e91ec610c2113c1650736025c02885170a220f8c948897f186a003422283a5144a387c1e883c5036e03dc24c4167897a126c0b341b78b2a199c2ab41678942145c2888c27012e014453f81c903a61b7462484a307662a3c1a3943b17ce2f149088db90652090c42d875b02ce06dc8f692b70796358c670856b01d2390a0dbc5151c2a381c6f68d3b24c905962e485c10b8a06dc25e83db02ca126c28b8511184d0596113840709a6126c250809714fe145c28781cf0392074c36e8511186e18ec61c8d0315ae128c544812927ea1d843ac885702ca36e41958be1180e0df4337871d0e05089e04b8a7f1d2e39f41e58e230ad2390401883d1195106de2e081b7012e3a5c1e58e2314fe126c28985111886141c200847b19ce06ec69841b7836e126c28985110bae2e820dbc49b0a26144462f409794fe143c17f860707fe089c2da863918ee0fb42038e0d1992026c3eb8e150892025c24981b70b921714381852d0766145c2888c34836f125463b850f25224a0421284c303e606dc05d40979c1a026c3eb8e150fd24a0428a851118ae145429784ff012e342c2398c408fd3145c28a85110a8a1fa41ed83bd185a13fc5c947e98a26145462847d7891a12f4666854d08bd11261ff8607037e038c28b85110fae1fd43f584488faf37b42398d0b008a4daa31cc3bf044d16d611383bf05fe0ffc70d840305fd089e17f83ff044e31b417f822700a2169620184072686012466e422785fe0ffc02882271c0e101c3eb422785fe181c1f68a7f07fe157402885170a220e442c580cd0f9e1f3439487cb0e5e1fb441884490b4a101c07182270fae38547068cc9013620d2113c55d0fae383466484bd0ee218c472f85b51bae18e411385388faf523c8f692b70fd116ee024809b016d15ce289851518790bfe17f85bb0ae51af62e085568b77014453f85bb26864adc9ff8bd3291e00a41df87e90fae11cc23c86bc8fd332146678cb700c235e235ec3bf00a24d0c006948f27fe4adc35e47d78a2a322468880e90f051af63eb87e9019a31c43e9877d0fdd16ee0288a7f0b764d0c00680490086013c1df86bd1bda1f5c2c580cd0fa61ca43be88310fd2322c3f7cd7919291fa665b8d5b1abe0fbc74c8d528faf38dc6678e3307de3a6471546bd8ffa1fd43be87cb019a35ac6bc8d4c8b7701449a180490086013c2028cb7190a1fc46bc4583880a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xefc1e282ff06061a9c1ed84cd0aae008c96a43038a261454609832b15210bfe028857f05fd0aae15580f700a215fc2b8857d05ff15dc18142ab81ee165402882ab0daa5042155c0f70b2a025c02885130a1e14541558c1312da25ac27e864505fe0f6c29886210aae076c2ce843085571b9424b86dd00a218d404b85950d0221743dd850f039214541c382450a624d7c0ed81dd243610c41da82ab16fa4bc49a9424581ee165404b85130a2a13f45a940f7892e19cc04b80510a1e145407b86550c461884122842f0e060de41be8c1717da0c9c262442f8a2a091404b85950a2631546878ae701ee014483684a9152e04a417a867e848b014424b867301ee195431086250c46186441c8595012e18d437286e10a261b7428a82451a1e10bc27a869920da2b8c2e986b71cfa37ac434810d0952215c22c8a4b0d021ff419487991ae91a6668786e50a1e1b7428a870324da0de41be8acb159a2b1481c832710d2215c6ff442f80a2125c33980f70caa188431286230c3220e4289850f0a2a10bc38180cb18fa31cc08684590ffa1e6416185b585fa13161748c748893101c2008e22885f165407b906d00a2125c33986550c4a025c31a86e1039e072436e84a90e72014431a8515152613142e983cb085d091607b8595012e144c28a8245268601240218ef7145e11146284245812e014424b867301ee19542a685130a2a014462894b10ba6388c20083e919ce4a0472c40f78b2a025c02885130a2a14f42be8577048a343c62a8c510ba61094711928101ed091602885770ae2025c28a824515ce2b8c2e98c7b1d2d09162ca84a90b2a1aa42da80510aee15c42be80970a1e145434c8c5b152e10943f7844902520f7425e82450fda19fc29780d71b211a6602885770afa18d437081cf03921b7421284bd0e72131637081cf03921b7428a8a930ba6131434c46a980a2165404b86350dc2144c0e781c90dba145462a84a90e722a422dac83d00a1165624b8673012e014428985150a22313c2ca86a90b6a2b8437d8655107b15f42bb810e8df7188c3128c908b6b14542888c5909f214542888c5918ae52c42da46a98b2a125c33980510d5252442a68bfa8d53025c28a85110b2a31644cc899b0a26313c24b867300a2143c354857d18ae14343c084250fde11142e983dd097a28c43f680d70df51aa60288595092e19cc32a86250c46134c28985110a2a025c627850d0f021cac35493452686010c04f87f19462111462b46a98a26144428a8097189e014431286230e560f74310859518b226644cd84970ce6143c3f786a9084e315c22285d314621fb437dc20d243212ba2cac0970b2919fe0288d31080e0ffc6588bb91a15165628985110a2a313c35380510daa1b4c2ca810f0afa4d14331c5a50b07160c7464595832a18943e744c59cfa11c47114497812e165404b80510952144c28a84a718a62a546878ae509ee04a424b84fd0a62349c0eb8d95245d125e28a8ae5152a18d437081cf03921b7439c8c5c85ff1a9c27e870303ba14c204bc0970936144c2888b5c812f126c04b42458fda388c05b80f78802339a04bc0f705fe10a42478096844f0e1c122867e812f0bfc07b8429092e10ac1ed839b0cd6198c33781ef0a1e01445be80d70a22128c26286550aae340c44c88bb11b2089c6848096898b014431a86e50392074c36e85110afa15c41e9943100da13142228a0b0df62712262cbf10df62a7224bc6f3092e059a214c1ef03d2143c38183b30932131421542ff8df203dc0f4842909320144312839d084e035c24d8511084a1fc207bc0f709360bfc1dd8511076610b4218883d135211140028898907b0e6c028883d074a189425e8bb5092a216e2be810e907b1a9c02881e109221b54266442f80a215f42178e9681ef126c17f80510a2212841d9943b085a10c4a5886bd107a52742be93450caa189455e83a50a1a03dc1b28a0118ce374241ec3dd0736144408784bd074a054463387ec8d7b150c2aa8654821f1af4087483593ce11145b2481587ba0e6c0a8802708ba0e9237dc3290df51fbe63b83ff19011fb673e8e2308e21004698804519cd1ce627c940518291af61fe84031c451aa628787030982043e0878e1a85ff4e2c35e80510c6a1b9428981c903a61b74288839b0936128c25083b30d5226846308a99086218c45da857d0ae20f4c03682ff0df517ee2b88654877717ec1dd84308d7b014431a86e50a2607240e986dd0a221894354c49b094612841d98a9918c210c41a38c5f17de0ca476d86810252217457487bb142239741b28c18892b0e6c2bb86bc88930ffc3038e1e884b01442bb857d084a39641f48e22884b0fb41ff8e0c82cf078c21284d0813f083439c4097825202ac6584051812e29fc28b85130a2a144404f81670d5201446278c3324462f2c62f84a309422a64630863b0892318c1b38c1888b710ac21686f907bf07a424c4051813e025c53f849500a20f7c215842d0dea078c2684051892a027c3f7842b013e12543f78b8b073a059c02885110fda116c3f8cbb51352111444c47ed8a2a14443f68c568fdf1aa404b8a7f078a0efc70f84751d063a1a3f6c5150a222e2c2228a308fd71a9c26847e9885610b437a94028f9f132426586f528191256354816714fe145c28a8511185a125461c863b094230da3adc199277d) (ReplayFast.packedGroup 6 0x2bca122cdb527a2074c6cf837f048a331c9a08d4904e62bca122cdb527a2074c6cf837f04ea2bca0e9c0cb051a367a0e7c38114d107261cf91eb08020ff47df40c58b1a0bf42d4883124121e4412580070585000673380011906195c66f84071d1d000672780011d1e0fb47334001800235849a08e6707de337a000c0c5176215840008e670c1e3722062c1d307963872000c1cf03a638746418e4f039203142d38831106e1ca43be82371a0e000465283c31c72217c20d8e6683a7147c0e7851b14724a6c72741cf99be073c72783ef1ccd073e32b8e8f081a2e5c70e41c983a6073c64381c9039f36ac1398dc8839307246578cde83933a5412281c9039e026412f8de705561e441628345048d0aae01c856b24ad097e04c834f048f33ec0e942459a52372413f824483db15ac0f68f56848b337c04c8227808a53420e9ce8f050237220e4c109020e07220e7c61d0c3607266f38b811cf1065e08484730c36115a0b3c1671ff611bc7fc416788f611c48a841258ac2341c9ee85b6821f01f493a8b00812f135466293f3164901460fe93768047145c02880230a26025c28a849b185501460b381d3012e008c028810f04224e5468781930df61ba426786550a7a4a4417a81c0821f059c04b802300a2049438d86a70a62075c26686250392043c24d8196839318942be9343001e126c96a4125812e008c02886350dc2145c0e781c90dba145409241d3812e008c24e84c282cf025c01180510c6a1b8428b81cf03921b7428a84ff09fa049624d84a918622b546128739150d03de27e922e812f008c28b85110a2a30b425085150a22145c0118c2d012e2b5c07b80510dca07240e986dd186e309c09286350c4e128c54481670609055601f8cec824b14542888517185a18d437281c903a61b7425084a3184e195461b8a8902521ab476d409782aa145c28880230a2630cc09285011872134c07b8515185a014431a86e50dc21b7425084a30caa30dc41c8a890a9a188c312872b2522025c35b886910ae1a040b3c3230652490c5f04097880e025a0aac0230a2e144c2888c33024a140407b8515185a01449a1800d094219542a686230c4a0f8c395412582aa03dc8f6805102aa145c28880230a2630cc07b86630df6064c4c0897f0249055602880230a2e144c2888c330df6064c07b898112fe043c092c1250a8a5262092c639092a133a07bc42500a215dc2be853d00464a4407b80510aee15f422440f799ce025e1ff8cc880eb502c35d402380a2008c345816700ea055437686eb0a2a144411386c90a1a524439286bd0caa15042be8425097a0f7404b833d026e03dc61f8c5718b211142e98a310fda021c0924097812e12ba113c07500460144a078227021e15dc36394ac844f008c03a940f02aa01442be93450b4a1954363858282cf01d40aa802300a21c7c38d852d281e0f6c5fd810f0afa195203ac02300ea1c8c113816709360ed203ac02302ce089c28985110a2a313c19186ed0dd60ecc2518075153218c412342278a2614445ae81670a2a008c289849b18a21c8c60982270e3619cc0aa80510c6a091432a82d70aee380a113c0510c6a1b940e486dd0c0e182c11341678046059c28985150a22313c38f8c5282cf126c01180510a2614443458c6082ab008c37686eb00a218d4313862502aa059c38f8723012e091637586e50a26072436e85151826314c12f85150a26304c1918303064e4edc5f541358d7604d45fa41678a22055428980230dd61bb402886250a2a025c627415582ce008c37486ed00a218940aa947b192213340eb81e30862072436e85150a220efc08785cf0d8e0ecc9c68c3f18b22b846008a3109ee50920b3c0230dd21bb4028862502ce055426681e3086214fc38d94ad077e043a0aac02300a21b2437486ed0c4a059c1ee85550aa61454288815505561434122843118ae11143458a310e4a12bc10687e3010e0edc19e80b302990aae2968022848b035c0aa85150a221fc20b3c42b02ce486a121c0ab0c7d055601180510c4a03de37686eb012f0ecc03ac3df0861008e0288097048a189401183b308b5008e07b80230a26144462183dd00a2091431285550aa6090c04b80f7004614441558701084e0e9462381d902aa05442228a2b010a03e494c80750a190aae313850f0a222df41be80cb18e616d45f34245812e03dc0118511048a0aac4c682ff176a199c1ed85570cd610a41dd42ff8a2203dc0118051131a091404b857d0ae2311c21284451456035c1d983d308620204042881485570e741cd83990c79091607b80230a26144462142438a2603dc28882430046310a121c09704861f3c24687e88487025c12181e3084e10a4379848f0999090e04b82430dea0ecc21842438a1e014404b824307760f6c1cd82450556216c2ab42ab81ee008c288898c848b143c028809704860eec07b80230a22263424a42438c4a13340f081e5074a2df207bc49b012f090c011c5130a2a025c2ca80f7272a008c56f84fd26be274c2228ae28047025c24b859501ee014431a82ab0dea0914298941103ae085c2179419099a189496a8023176a15f42b882fe885f1b9428981c903a61b7428a8303060a2a42155c0f700a21b5415543b589520c0a155c2ab012e125c2ca80f700a2143c298941103ae076c0ee8217243610c45be839b076a)) (q (ReplayFast.packedGroup 6 0x1f3e21489370be2223c8f88207088e2cca355c52911a225a43f1896f0d620e641cd839d12e609dc2e9892b12ca116c5c5896d111e113422291ce8d53252c09f88b28a531aa429486ab12e514a64b881fd0e1213ec214893707360e744b28a090a52206c40e87df0ebe213468a93e512de1d6c4ae8d2b26e11aae214893707320e6c3558b8b111d1aa64b98429126e0e641cd86ab111e1aa43a2cb8b12c91aa621489370be21c1c27d839b073a145c9bc896f0eb6257420d88630e8a5212214c7b7085220e442f942f12ca23444bb851712e617bc383887112ba1a7427d85d3083610dc43186a9290a25c43a2c7450f9d21c642f8429107250bc4bb89730f6e2594468839b073a1d6c9bc896e90bf10a4a17887112de050c36b885e90e3217c36b887112e21edc4b2839b28ed21c63db896510d225bc1eb883911a20094009839b073a25a4254849b116604ec4b681291b1d21a627e814290bf20e4010839700260e6c41fc0bd062520e6214942f123e217c4bb89730baa1edc4b285410a9e177c1cd839d11ee20e43ad896f07ae445a41cc91f11ee25dc4b987070bde257421b8a9f256620fc4b7884d0f4a134c41c485f8a82153c2f087b7085250bc4b2839b0bee25bc1eb891f12e6175c47b911690bb0d7c9e5485b86ca231a422c5d51b2510a642288c706ca10a2428c30f04ad2116214884510a1199e10a83390296199c18e485191ce06740108013016a4c5c2a0854f0bbe0084a3682ca908b0d9c214483d92aa0d1c4cd48398baa520240ac88d068e2252409c87f1102339444944ed89da13543f8c8810f4a225a3f7c7ef135a1c4c4d847ef8e1a1c3c4d547ed84de0a720a1c39b073a050a3f2c5ef1b251f563ea84f909e6263a3eac8d509d6236a3e8d391266e21923a2c399073a196c32c894b068e25b22c9c36311a110a64b9888f08520ad448f44298b261edc4b289730bde223c21f839707361f443a287ed0faa211430a85d312ee43ec3f2850308511f964478021072e004c46880b701563da23eac43f01921d243f380ef272202ac1eb87e511a11d1621f80c90e8a1f5407787ed83fe12a445947e592de1f8e27f87a48fab10fc06483f5081a4e443ea8b1e8e8b17bc3a287490fbe21149c883f30c291f4638687cf894e25d22c9c88f0f6e25944b9843f072e0e6c4b887130b26173c94747b78bfe0e641cd80e108651e960c994188f330e5c1cd89128edf0b1c12247398676199418e81d9251912e634d84b90e0a18ec40690428c5b18b422f472ba402505a38fc2b7166d1b9610c928c8dc318a423246dd830613c405780508d6f186418946ad89ae13c42748ada8d5313cc0fe939a8d3313bc2748b508d0716f42df87028cff06bc4308a110b69199e37592888cc7063c10681f301fa02c4902464d8b7a170c9be464785662d9231ed417153618f21c5cbff07161c0a31ed227053918d6323864d0aad0dee1bd8fc306f618d47d8463187fe18c231ac37b07fe3e5a318c3ed2315189e034906c813b170c04e462188722d0230cc0d701a20f8a135ccb50179027667d826b013a0a822eeccb5142d17462b694c88b6b035415044db83fa136c29445a58b2e113a29cc5c31059122632c8141087e17bc064841f296e1222227c14b1e490e5630e80c4844b19bc71a408d842a283a015c0550b160e54015855b044a02342dc85390ede1f2c004844f0761029e053840d080e44da2cec5c909820f92053c59d0722029c20383fb081e452c7fb914326964cfc43885590a7e16048a7914d060241942c5914904420a1430d83cd1dfa341c69c877510521cb42e8459d880e0efc89e40a7880e0fec207859d001e00749a1853d014e112c2ee459d8b6a167420383fb081e1864053c59d256e00cc20385a5077e41948a4913d04420a146838395021201543b38773014e1c9a30cd2b725aa123430c914b0b2a0f2c8a246198ab64b5424186190b2a188483346198ab6418c30c913a8c4344fc30ccd650761185ea60877a8b6b167495b854d0a7e4d0c00685b48bbb452c8a18ccd229116d620383fb0b4a41948a182851a0e0f8c1df8773083244f42d3c7290c0916961e5914c8b3b101c1e68efc8b2b12f4232458393da0adc59e451d8a3a4fa22bfc0af0c7d071e1eb86a10316344c2178813038e1f9420f450f8c3604249904501961e2a82262c70d0f6a1edc42b88410c2e1a0a1bac375027e1da2261c441178d12ee25d8a9d086e2a2225dc4351711125e385818509ce18fa24ac0c910f1112626b83d7085f14a49f984ba88530fcc3d24427854e031c077442597b64af220dc70717910f7e06a8d89244207cc2fe8f24849b0384314824c87bb09a404e88e080fb0abc2f8871300fa111c42843db8e2601f42238d44877707e49e243b7872e09dc18943b5880a100c7cc43a5821a35d21bdc37b080210348ec437ba346101c8c9432f8cfa3e82182c5c107c90c0e1008aaa85ff37a40f942d785ae3e047c383e91f090b5e16b915d07de456a16bc4011a1907261ff81c8839f073c49842c58bb23132161cbad1752176463442ab8a8a14f42d942a38aa2150c2ee42778a9e15042ee4247845a0a8a0a7c37d029e1f44122c6650639074e1228e211b6a074c1418277065e331a0e9cdb5048a38841bf81d306f6091a12fc32514d9091e96694b3198e0fec70541d383a6) (ReplayFast.packedGroup 6 0xe641ce8347093e22c41c187b90eca1ebc0d48d13025222d20e2c02b272a0e5c1cd8ddd01e31b5c189407d805600841cb801307364e5441f89a500564e5438d841b0e1a235c4c584f70dae060ca08935f028a225c15b82428057109c20d8399073a071c18387b7005626444d589a51286227c0e285110316031c2218207133a287c1a3882712ae0dd425188be8057071c18387b70fde0dcc20d802b0a261a8403e883d131e25042c9889b0dce21bc26e80c7055e11143a38841101e18549d38b2507f6266c07784a303fe22f203ec18b0d42144c3db87ef06e6106c1cc839b09ae11042918827104601f441785e90be210cc49d888b0182071410387eb127a0dd425188ae80fb196432d87eb0e6e2052015c37308360e5c1cc839b073a262c4d1893f09aa225c27485110882148c06382af00fa17c41038b8710362084599878d10561d1c1fd840d05221a7c07891830056461a0e3c7ef072e0c9c21483a90bde10dc0e3898b134624fc44b84e9055e081c69a8b871666029442143278fde0c9c0e3898b1346269444b84e9086a148c10482b71a6a2084599874711ed109e3f781a7060e11242928429064e071c4c589a3134a235c21393128a4b1fbc1d485ef038e268c46b86dd124d0ea64d589a5128610d41d44449834e0c1c22485250bde17d44a145258fde071c4c589a3134a24fc2748369028a0ab497944d587320e7432c865b0f25112621481a7060e1fbc19381c713462694104844914f6249a224c9a50852109e1598926838f109c26b8435038d109e1b9841b107a28cc4c743278dbe17bc4d589a5041210d40c58448860f1fbc1b9841b12f226044c2897d0a22071422084d50d4220e4291865b103e208c41788570be224e42148327060e180c5b8441b8736264c46c89ad09d2109c29289b1088239b440d881d101a21344688963083617da468c8d907360e743ad88df0a0a234246fc3630a4922861598a7a8bef26d42fb89a71a26069c4c3452591be14944d38185114223644d6899309d2244a292c8a10a4a237c46c89ad132613a43a2818112271fbc02848a191be154c2a0854f0a9202bc494452591b2143446844279142153c2a085530a9224a446c89ad0886264c27482070a4a20843a380ad084e25143db8429130e0ac49f748f787f64fba470d2130b6d23664c9855300420e5c009839b073a26c446c88e1136a4e5446f88f7114202dc22280ab06263eb47c8949108de3ed247bc8e1136a21a44d389b113260e641cd839d1716261c21b83d72366113424d899e91c326c44c985530a820e5c1cc839b073a1ac42e9865504ee23845c58987086e47748ca846f239d23862a985410d6219544c982771362174c1db88d90042004c45080b7088a1f8c0dd93f691b326c44c980210026234438d8869272a4d7c4d388df016e228426e80ab088a3eba468c5530a821954468462f87360e7431748d19362264c1cb839d136a09dc27a85d323be467c23791e68c7f0e641cd863e91770cac52048b386ce051243fc71d1bb11fc63f8887e911f17c42f788af0f6e22d21edc20707b521e6384866124ea427a41ec399073a196432d883c90e322d40a0897a876f0e6c1db4865833a218e2a0854f072e0e6c2f2885f9bba0c4a41cc399073a25341a3897a902b0e641ce88148fe3069c45a47eb87320e7449a834712791f861cc839d12020d1c47743498bea0d223e7c32b17e91e661b281448f27265c1a389528ec710a445746ab84ae0a82354c7170e1626ba31fc0d70865164e2f785f113021edc4a045918886491a294c1fb030a06a226dc2b1015218fa0f3c1e70e0512ce19182bb04820bf4477831b8cca0c6a210c2fd074a1e4c9078420890b10a447544598a2a144c22c447d88fa243a0c6c709031911f62e989168843164460e441f89a613cc26c87f08753135c8004145875205140d3c39907362e2a0a2c4b312e214441d4852912ee10a449b8377073a259450485f5019e136c4b78d0302861d1446884d312d206040eb81fd0a4a207c40d881d0ffe1f7c398875f0842107c2c9896d028212140a288b31296021c90e8123034e0fd423e459387320e741a384a30d51136e2598a0912ca25c42948977085224dc26b83d71a2a40043f087df12ba203c40d859310ca1b6c26d44b3875214a44bb802500260e641cd839d10d225bc254849b12d22e2c9ca88b3027625b44b28df311a10ea62598971075214a44bb802100264e5405b44b38a5225dc259814312de0ea4052842912e624dc44784d7170d12ce1d480a512e6223c214893709a61d8c5c389708753223c29489770d5625c425983a90a061e62259c52912ee1aac4b8886912de10a48f8839b073a1f3c7b684b31ee11f3e35589710ec610a48f88f728ec714a44bb886912de10a48f88973126e223c06384d30a06234422281f9030a1d8a355c973111e10a449b86ab09a62e1c447852912ee0e743e7896f1a061e623e7c4b1085224dc4b9888f0a4214a44bb85070e6e0d8c4ae479981562342355c88f0d56081c214893712e617c48f887990b9e364a3a2c39b073a1faa1d4c429072e0e6c8f983a88a5314a42ec891e8d57111c4b9452992e6247c35589710a52134c3e78745085224dc2f882a9194114a635589710a5223443588429126e1e944b784d904ee247c154912a8e8b0e641cd843b0e89))) (q (q (ReplayFast.packedGroup 6 0xacc242402b921e009400987131be24f3409e814112a20cec01541c592f6069c44a41c389da224a0b1c02502871c5c3e34025804a022e2568012804b22a400984a71212243c0a18013039a022c0d3832302c61b8c101808b034e00940a28325129225344a7895b0d3a10ec2758bbe82c7080c012839d06ce05141928949129a25444a7843b0dde4c344a98d03119d050e04581a7004a0e7417d814306ce051447c8201121e1f84479890911fa10ec377930d120a340c463414382c6004c348808b0646070c0a1416382c60e5c1cc83d283871aa4012847d11e6242448b86990385058e04580250646004c3718145064a129c0d388f9038a1f8447989090cca05044878717040201b421d852b103e20743ac884d02c60f4438b820100260e5c1ce81c711fa245c27593310d3a506ca408609100507362508012838f1c646b841c5864a23ba0d0d0571a6643f20c5c0a904ba3d6204bc2d90e71022e00984a709420094010854f04de0e74479888511ce240447e890901161edc21488f905624c4c04b8879118e24146818916811723cc0098397073a006c475825d054e428486590c3096611bc23890bf21a20b8c7ef407d9d520682012c025064a23bc03e802500260c8c3b7813d06c20e741b8839b0eb6241448b870b01162424404835f118d022e253801280fb0094192820100fa1edc009808b129a255c2f784a712aa228448d408b804a0c94100807d0f6e0d8447c89170e160e641ce834712020e6c3ad890506c2245c48785ef0d3607440e68013094e242447e84d9087610bc226841d0e6a121a03ec32300fa062c1b0808a8317030400980210a9e0e641cd80c7019224e43b782c70485022e03e8323031601f40608323002600842a783990736022c0e3888b0ede0b1c0e2824383c210cc37a93a0838f004c0d381c5094e25020e2c70b039a0e741cd875b019e25f441c8985055a25e426f844d269e35fc40b418b802600844a388a3019e1dbc163898903c2071418d408b80fa0c8c00980210316022c4a1876f058e033c0f0831b130a071631f86f5143a0d5a0c5c38123e2107c979408b873a0e6c3ad808b098624fa045c2ad09de4bca03ec399073624d406380cf111a2e2c4a6402b8cca0c7a012c3590289004e015802508360e6c1ce807d12c21d6c4d2818b0fde26ac009808b09ba0e5c1cc839b073a116c4c2843507ae4614291930707320e741a389570cb6128c45f813f06523a8c3404013883600ac03e802512c20e741cd875b134a1374009818b038e0e5c0e29197230e463c8ce85050da20fb48cd41c5883600ac03e802512c2004c0e385530a8207141b08654838f18ec1b189b2838b0e6c1ce91bf07d247420c5c013073a0e6c012807d12c21d6c015841b0aa615041cb818b01164e5432a89b304ee18ec8f191d107fe46720c5c07d0316071c4c2418b80fa0e741cd802512c21d6c4d283d7038a004c015807d073a0e6c01289610eb6269426e841b0aa615041cb91bb230e140c8d98655136609dc1ff863b2391004e015807d073a0e6c01289610eb6269426e841b11ba06140c589ab002626141eb849b0116267425b8811100a12a4a3988be802701f41ce839b004a25843ad81a711ba00841cb801307360e7405b889f0156071c0458f931f4a0fa47d641c787320e6c1ce845a838b126c045418b80fa0e741cd802512c21d6c4d288dd030a00ac26e841b00420e5c00985210e1e4c14283881b0fbe07144a1903b130a069c05b889f031602ac7ca84710b2107161ce839b0eb626943db94771309062e1cb839b073a46ec8cb83f51f6d01f603e82770aa6150432a802b08360e5c1cd89170c76174c8e491a507d2477203ec07d004a23ca03ec5410a9e0e5c1cd83630bc2217a015c0250836257c015899513221c341b188d506ba01f40a282b3124501f61ce839b0eb6262c1ae814512460614272857e805700ac3588864805700944af835f11a900960c580250486062c012807d038a00ac46a87e31316138c14881c70a82153c1cb85e5233d0a4646a87e31316138c2a0854f07360a442f291c307d24752148c1c711a9071603e818b08361c14012898f09de0714121c5d9124507164c788d50f32070ea409301262900960c584f5083618ec2a9854100561954012839700260e7412181c50f4a478409d84a903850716121807d038a1f8c46341c58316106c015850d06ca05140e289088487062c27a841b0c76154c2a0802b0caa153c1cb839b048647148d083f30bca479a121c02b0a16071e0df83b6838701f420d818b11b6235431d87d50e0a1a740e38c8f0d76070c1a641c780fa106c0c588db11aa071421488cd04ba232a0e2c69d0412323a0c5c02b122d01f60ce8863005700ac1ce8d030042004c05e807d005634043a241439bb2051203ec07d073a00ac681888110d2236c103841b0e1e050c2699349104e1eec3878367028a1984465407d883601f438888b280fb0d9c0a2802b0286134c3a2818110d201f444d86dd111101f62a985410a9e152462284db100100ae03e802b0e360084009839907364e540e2853126be076c10b80b7085a062c46a88d3110213741eb84392369062ea0884e50316224c4bc80ab08723eba0c5c14509ca106c2a985410a9e15240c581a9116e18bc45a41a98e220cac433418b828a07ec20d87110316) (ReplayFast.packedGroup 6 0x1b821c5c0010715004e000801285ff000417f45f580021a1a1eec00107b90f7e00083de829f00040a745e98002290a2efc0010c5117760008b7c8b5b000460645ab800231ba2d4c001197d1666000862a89670004259411d8002047202dc00100b5164e00092da8a370004691447d800211f2088c001022107ce0008702833f00040f9407583061a7403a418b8aba146c3204105820a067c097400183162e740004591805e33da2c2c0e91e0515fe0178c108a3f15a4a81451b9066212a24bc61d05fa161490a8d3e883f013c98e43c98ad24c8a03cc02f00a601e21d2c2fd0749097606485ef0baa35f210fc03919ed031630f80c483cf153429f85e083ab1b4c2f1418b831607541f583f11c26079c0c581d507f20fac9ff8cd88317195c0c541d5843e0754723840527fe3352126c5790bc1087e70783fd1c8d079e0c581d583aa100c1fb8e4683ab396c1f58e708317146c28f929b0316100c2078cd8831733a42028e708313035c1e48430830f17fc28f837f049905ee27e935e82df003400a80a1011205ec0b740c7807e4ff2038c52115e100ae32886490891007e47083b0803305842874009803e00640048914803f238c20f80f1045e08a4115822d02b6079c476801f118a0d7c09b88f104ba3f7c81e90a1217e041c17e812b218215ac17490d0803f079c4768019122a238c20f888301e208bc00f822b045a00440ce80a9016a00ac1ac833d11e209747ad8f5305fa3d7200cc8e3083e220c078801f045a00441b0836b11e202d40c588c48013220c45381ff048e0064008808911c6107c07880c710fa0ddc114821f045a125c462836506be23d447883d7048609743dc87b31dca432481e81d50f1203a403780710312061c14480090ef62f6224bc88303fe091c471841f01e2031c1bb801f0022067405480b506e200ac1ac87a911e100ae0ce86b111ea0db424b802b1205155e22185528aab174c6fd455389de4dd22a7c0ab250d152605185cd04d915062f782b3108d037e06f802685270d5c0f98293267514ce01e8cb9057d0ebea6383ae88af042422b4525a5221d6a291c6f90dda1a5a281c5cb089113b62d685330b5513ae2cc8a368027004c33144df802618d20aac01302a9136e009863889b3004c50b418f8026063a26ac0130cbd0536009814c8987004c5da407f802601fa041c013010512de00994688263004c09844b3802649ba242c013258d11f600986a488b7004c90241478026051a0a8c01302a1009e00980268893004c2ab427584ea09cc7af4275a08a09d47a44433886647e221ec013010a177407e427f84fe0a047cc443384fe0a047e341e7845e08ac19a930883cb07940f3430b83fa0c2a0c6c1fd03190ce619b876e811b0ce4046442f8ac2347a214c2051601109e38b877e883f33d4078441d99de03c220dc09917fd0f6e0118d1a87af008c6e043b7804638421d4c023193d0e760118e6a8737008c7324399804637821cbc0231bf10e0e0118da486eb008c6ab43718046335a1b1c0231cdd0d360118e44868f008c7314327804639ca18fc0231c5d0c6e009828b01e24c62185c70918110c1e75e83ac85630e0452342af8e121aca153c4ef19390a8e0fb8bcc85330c943cd42919e56415a13bc0d72435091e117822b027e0504476822511fd073610b853083371c2429540f191d203c41238b95039a066c21e889c848f23a41238b951105091e12380e311ea08a42a1801f0aa208b4008836506ce02d447185df0595091e0788207048e242a0cdc19b1305091e15b8d8281e303c448342438e1619820e6c0f111d2066c12181cd1131090e07888e90336111c21f897e839b10ec448419b81c217fc12340f191d22e54115822d29061bb414d81db0aaa150c0cd81cd0a62342406085e9045200449a180f109fa0a8c1658299125a232444382d5255224ca078c0110a864d0c4748b95045608b4a4186ed0536076c2aa819b039a14c468480f10a1508261eb87d0839b1bb42a18011272a14c41519343037e0c4a0e2c44109e24dd2015c1990055070e2cb92de834f1a14345870282c706ec04d93b2828b16342b085a8827b242c2e98914821f392c185911307d24402015c22f045a1abc1ab402589a2132c353850c80432d2c5568b311e1e2d4200dc445086e270a009c02504ee00ac0a2890f0412043c38a801b002612b40e685530a8200842a78549124a22ac49188890282069c6728921119610ec0b182ad05aa24649be808b86be09ba015c01b0026129c2a985410a9e1524400801b1246006c00984ad115a243c38980252092216a00dc90f004a022c13b8713039a006c0a2890111fa0d940a08ce5118d006e0158013039a006c036808b04ee080c0ad813d121e00941cb8399073a058c93881c308761ed40d383d30eb225e4438868d0c0222e2015c0130486006e14884290036051404582770406243c389852102b600940e6802b0876111c0e2814128aa1d6440f934906ca1f5440981a706ce2622148c08b04ee080c09e890f004a058c938810f08761ed40e692d7038909de00984a71211090e036839707321d5a045c0130486022c25388bc8487004c256890f111e04f412187f10876058c0a2836506ce229446181fd1089090e09e890f01c6081c1ed87630387243c0128cf1021e134c0e141d18ad20e8209ec90f0552)) (q (ReplayFast.packedGroup 6 0x129ca0884d3037e04cc58c8ab316562dac5b68d690f5504ce01580dd855210dc58840d986b201a205ac20d038101a601582a480cf28f41408ece80cb1b14367402b80560d9c032802b00ce022c508406780ca019c0158069053a178c05a931125da0b6433340b5a44203640348d6f1c6101a69be8d89043228442fe928d25bd00ae0338065051603c41bf886101aa4df46c480810df21bb450885fd0bf200ac14f406780d20d9c03480650116178c0328a11244207a40ed937d00ce01a41b2833325121bac18e82d910d90276300802a811b0b1c000406980ce019414580f110c24df437c86ed142217f42fc802b866e00ac34b4063811a1c74361806280cf0194033808b00d1018e1bf829d2442018c3b1408d97b6189c06e408b851603c4a3281db053648842cd85f900561592034c06500ce284414e92212402018c1b3825717b601a471892b707a501a6033836500ca284491080d900ce01a414e9201016a01241e9406986fe03546c4821924d60a7c1ef800b03661a92033c9e100ca0a2c078837f01aa4df46c4829f0dea01a40058067090a022c04685ab03663552046c00506d9022e04581910d49022e166835680ff151496f406580ca0d9403f4017802a005a032c07f013a0a8c1ac92cd082601fc032808b0cce0b6c046408b80fe01941a08a1102660bc404583591a3a0a840a482570a76151466180be826701fc04e813324d6141a099c09902660bac20d807f00ca0d04508821506fe0a8c1ad81b3105a15142a684a30ce207cc1c58d1906361aaa151c1330175019603f806505461c8439c82dd0b310a8e032807f0b2649ac12d8c1b06ce0d941a582a28567087424d869a80cb01fc2c9926b013a141c95b83d32402505c15a872109420acc15080d917fe0192159d2b700d2530c15942b5a402096c5088c1b054203641b38bff099e0d94151c3170eb6436487082a310361e9c1ac93d3289e0ad44ef45079a5e48b428388c08b2704cc76c807e8a0f183c07689e8899f1c8c24d806486ab0d6459542b38b260f4a132c359105904cea17807e811704cc172831a80ff218406a808b00fe021c9dc407f90c2022c14580f10132051c196807f04c9051e14580f1036602cc0a3426590c20354994808b8116218406a8265041a03f2045c09904ca022c43080d510b9022e04c886104ca02cc14580f1041a0dfc06a81b3033e116c792854501150996159809d04ca1c92159c35504cb0994a228647038e09941b08861013202f401f8ba700920f4c4e7867f0836029412d92cd0566504c26785072635191e20d809910c203541bf86470e321d8c00282a08c8f19fc12b85451575099604e82650c8e1c961e3886101aa1e54a1d8467244e230495b83128c8f09941aac0fb10c109961b6835504ca02f4a228049007e191c430837f15a22e9c19c8a110e4a07cc3bfc66f095d191e43080d507a64804a0b82a10cfe164e2508bd0838f199419b81c68567164c1598b2715522cd4a0486468b27164c323476f8e3216b2387c337061a1c9410d819e8b272d7c55984b516d50c5e4dc82b514c102762f1836710c20d8467d800d1eca036400a92cd0e1e1b0c36b84cf0a720dac1b386cd06fe001404e81f30b26095c18b819f0436191c3b7941308ce501a323c647166d1dbe57584f105662aa219ac335276d1d8e2c982568eb7279c15a8b648eaf11dc23446e188d211ec8f0466b8242009a28ec2d306ad005e005801688931474335844889d72f743708c1e89bf137c291406586fe13ac03247458bbe1cde08e92d48d9f1b3c0f9466d86a606cc1b646698cda19a42244413879a0c4a0b4c16908251cd65ff86e68d7f17240f9427f84fe3b82133c28b01e20d3c133802b05f10a0e35f8f2d05063f6238bc36128251c0e2e1844882b300740ac4151851603c41bf826f02a21c0a387c353014233ea381c353033d1bbe36186cd03e50b0616085e28dcf1a2434981f2828f0dfc0a3862e8dc30ca454146dd8bf2022a0f7c1dd03de03fa351cbb3064a29da2f2c5e50d46112235dc16d02ea067a157cb2b16322acc5b282af16d90e5633e855d07291ace1e9848d095d1aa691383128d4b3c2413046a18b3e2142012c4910049055e33781570bd212da283c48d004b009428344d984ae063c22d819e802f005c26c469f8de61ba434b4525891a4c6a1f3c0990b9a4b3429283e68d3705640cf44d58aee42f223ec4d508f91a4610c80fc8d0f014c2c694dc8d0715bc55c40b98bd202e2340cf4d0cfa3d42089c113004d198e3318f4f0ab63d32331c5610ace3f0a308c611223d19867a5944d20b5197e36185a88caf07740f780fc8a032c3c53e8500898f302c1928be485232b2488642758ad6347a0f2cebb052106c69da80a504ea415c13c90c882e7131c0f2416b89b6133a098c04502d605cc2f48131016e06c402d46418ade52b231fcf6921fa0fbc87d4639a51e18d6601911707d2441218dc1db278504ce0998139063518be10980d5033d18ae19a89c8826300242f48045026202da314c06700c6067a30ac569265d180e23d881925720742234c60308d240a423a900c88d311a423590108c07398481645998cca36ba281c3e307c21724266429386f21ce42d685990a0500060008292818f000406344eb800213aa0b7c00102dd069e00081a68c03000434145f78002) (ReplayFast.packedGroup 6 0xb5216bc2d700560004771421f8b1a087a154d44b05522da2015c02b0c7e44441fa8f6e8a0f003494b44eb807e53dc04444e98812446a04bc09704560c6219ac069236a3ebc1fa919080d30cd403444cf88da1d5c8ce44c189823ddc9b48f6e8983130487e840d223d13062038401220912165a78b3106562972224cb3716ce0cac52f41358e0a04d2209c2a5082610147c044338b1213aa08dc11b033d10962068cbc88270a948b043eb89ee13ec62543df96d2297c5a58b3720ee2ac21eed1e10dc24664234434b823a17da034c34b258601a21c7cf1502c240721c5c44903e50b26164808281fb0df407e80130569072e12080cb0426273c0e5438985f20d841684357816202cc013435396063b7c27784f116120dac55242ff80b6067c17f811705f10c9657c8a55064a2bd21a7c4c10a090d2e8c892c31f2903e610d80f8855313bc154434985ea08ca04ec665013902d613080b48677297c59b832516410cd620283eb07fa3e3a02dc05b0d350c5e1638334861f13c42748aac86072d742728ab085d72dbc5328b3d16a22d6c166c32b06050abe2ee8654855313ec55842a58a9645dc2008f88853b050445d429b9ece43cc20090ec85070fa487842819ede43f4205911a84ff00047b4905104f2430a139c5611d1109a6000939f2069099e1f68fa884cb09ec1428f60849315841244257a1ba09ec8474249805e37f210ac53b0a8e195200cc02d0031072e3178f00831306fc9b540c78002031a0b7c38f14a105a67a6827d208d054e0008cbd1b9e0a146a041399dae04e413e81ca82733d0c13d8f5c82670b9416c8152818f031c88240f180023d12031d3d100c5031e0008ace80c700046cc9439197900ae31f840107d23db2011c50d021d00562b38518800300ac00080150ade276c4f08023018e03c419d8e9b00c503c606380010056005401189e113b61c8494481db24420d9c31340c7802a1a0c01540978cd20c72033c1eb03ba08cc1728d0502fd0056000802b002a019c4ed809707a212a406340978056005400089e10682284410a89db196a0bac1e8833d012e05fc2d282a081430284716409787a20c6a033c015000200ac17285751a0a4a84178831b001a276c4f0834106b24be49e540158056019c34a802b01e204e40338097002a00041c683d1018f48b41e288c1287603b470440978e420b94950928906b2025c00681db261e4f2a033c015000200ac03383cb04fe031c76282e705d20a0c23d8432818f0054033800100560f4491688c101da03c41e2943b02720e347044067942204e4078802b0aea4a841ac800d05564be43f64015805604cc34a80f106fe04cc015929f000204e4390928903b60c5c00a82eb018e019c0b7835919950056000813301e204e43909289062e076c1bf80150132385c124829f05b61ce2099c02b0002284409c837901e206241c48169053a04cc1998b8c8313000450880f1196a0bac01583d1253e05a4033831682d300ac09c82ab04c904e60008860818f209406340f1800233e206ec51d06d9008e2b7842525f21b3433f83790045000601583d1000203ea011c0dd0849000601180f1067a008c10980f100560a9434a837f14220aac33f937d105a165c914841b06a60d3c0004023805603c401181390d2a2844155937d196a2aea09cc023285e008c078802b0d2a03541bf8a110cfe0d0c9be830f083619b438781f281bb197c95e4023854a0864078802b253e0cfc199836506b20d9c50894a9084a06240f2802301ba0d22078c16904ae021c10c80f10271095e0b4942f005605a437182ab17aa08646ec86ed031221fc212838d253e3aec12b81b9049212ea12bc02b07a200ac0b486e310fe10941558bd51bb21ba41c689cf0f5a092416d8357053505a615280d506fe10740158169041a02c40d980b304d20a8436e8d8882d30a940b4864d197600aa0b4c02b07a20a94015929f174e05a49a984671d7505a6a228ad100564a7c20d8099017a01141338597143a095c139876f02d20912139c02b0b660aac2b88df504dd099e15280d500564a7c15088e50cfe17f413342698b2e18a426c4139a74a034c068813906350926015929f07a2019a0a6c31b265104e609c814c832305843cb416f8836026450e85f482d30b1c1b6406780ce05bc0b0816882430b4c173812080d30fa47d3402b805601a467c416f82de4354139907882df0a0412440d9a86a170c817816e818f00fc73f80c680d301a401582a50432519401582a501b20e341b282a881b300ac15280d9137e08641bc82cd05ca0b2c1ac83dc81b3036401582a5010e0b340c88365055d064606c8a11078e0eb4172802b06ca0d64199826901320642157c02b054a0e34154c35905370abc14d82a90baa2c72134c2e500560d6419982690323064475d802306931eb45b58b6d16562c645918ab316861c141b981830d3a04fc32d81f706910b362f1806986ce01a215ac5e9017903c607882a912150a6e15782a90535056600a81588547177c96a40d98546036407d42a38056276a14dcb0d163a2a9c1858b1683230794713860b0c1e09cc871414997e60cb404180fe81b3036476c806881b30364034804704320de456885e928dd036601580d913b504ce0058e7f0c51036603483670bc601a410c837900562b444e785e917fa036413481e508ce)))) (q (q (q (ReplayFast.packedGroup 6 0x3cc07a9489079a12841e38013290e0a7c96f943b0a76151c39b83e700b5036617c841b034d016e55c86388027016c00b803f00be022407980f5291208ac009814f02aa008e0e3802280b7005c01f805f01121a4c19b8027853e106c28d4025879a016c00b84690102009401380f301ea00fc06c837906ca044409d40d9802e03f443b81af01b103f607980f506fe12cc1a540d9802e43b40dc828280b7005c23480f501e600941be8111007e016c1b2813a80b7005c012846901e603d4040837d0966016c036c2d5244206ba02dc06d00b623d448888a7048e22ea02dc01708d203cc1be8081007e004c18a8469002e03d4079802506fa044404081550bc61b5c087402785ce0096234808100da09bc1e3802500b6009c00082d5035e0eb41c687bc804f005c07980f5007e0dfc287834b0132009c08b801706960264a178877000203cc07a803f00da0b5433f80d925be0be42a28c8702a2303c14e405b804a005c234826f01ea020401f805b06fa06bc1c68dd90dd6412c0ab84ae80b711a40408017007e03cc1be850f002609bc16a826a804b005c234826f01e603d4040803f05ca0ba407e834306ca005c0528233000203cc07a8081007e2fcc6ea832d056a016c1598155092200941ee8afc81fb0ccc07e867e822f045c08d426f84de005c01f8365060a02f404d8638860b11fc137c30508d202041378017061a21dc8768283a1e600fc9b58282861b0c14234808104de0c3418ac017065a2fcc0aa86388623181c87c430d899e005c07a803f26820ad42f185a5062a149a182c46901020d0c00b803f01ea0df4137832d056a2fcc0aa831106a618e207ec22b061a03f2137c06d002e00fc07984eb099e02c407a836b06be178c137830510ee43dc87990f90c0e35a2182c4170026244448588a711fe0c1447a426f84561364009854504de0a7a275c19d06860df4009822b045e089417481050bba244448588a711fe23d4306859a899f0df443b8db288d313ac00b43dd87ba11a423c84ce896f1bf4378869687f30004497437b999a15342ca434b853e36220b9c17306950dbe15383e485af1c6434b42a78b8a1afa140c28113950a6e5a58b4d088e279214ac2d526fa06ba140c4bd0ce909fe25e846084e33e441fc9184838720d4221844113d105160a285610f6106c6216842b2876076c0f4827081470aac65d409d880e0fb47d3408ba8760f8a042c6010a9101fe042808b00fe3dda045c40707da3db2042cf6f22220fec88f407f87de445a00bc3cd002d010636f93ce802f028c1e3809d002e01041c6806d06260b5404586e3010a02046ec942f0d2201fc1d686eb0a92034429e84b71c4a119c2fe408b878e0b541b28367001233e40d8827f0386022a0d8c313052a00041c68cf905aa438460d943b179e0aac1bd867d16062c141538b088147130404ec47f008301040d883c701460a02020c1b1078e028c04e804104fe27ba0d8c4c101470c8404ec0a303620f1c04e428185aa06bc9be827fa8761aa20d8c4c101470a0405183c7002e178c16a81af0c9a16d465d85e10a764b7c0e382d7075a2fda051c017005649ec2f1827f0536028c0d842818a0e005c430827f8bc600ac14d836f24f61c5ca1a81b183623b8c0e38324836309fc0d8840107fa1b5c7b9407f8d6e1a4200bc2810002005c19983d10b620c4c1bd807f285e521c2a48b0515e61824307861121bd01fe16a850719f216bc31e807f179d16c623f801688ab11549324281802e11fc26040d9835e4c442da401785020f1c00b809d8626218406c81ae802f005c140869501390a06260801705021a2432b835285030b942838017066e1304015836f0b5e129c01584c10bc6152414045af8e5650ea06cd43b244e0b549be401781b20f1c1a1837d05aa06bc430867f002e4df435083ad0d520d4e2d285e281b30b9406c84c10056178c2e0861906c21e54966828081b3036426043058e2a166a06cc5c30a0e079c2f180d90e36126c01592d5060a13f44ff80f681b30d0c1be85e30a0e0f1c015836f28760364140c6d705020d4c9b783fd04fd0a8633284b6852729842fc8b38838716bc2d8872128ca076c15092210526070a300d43b244d177e8978ff320be087c859429d971e2ea4536829d173d0cfe59e82ad16390956342868b0c022fea062c55f0189010602085df13dd027616a833f013a095437185b5035d095623f8860813b0cfc04e864f038e1c6498f92de813b017ca44822b067e2f6c96f809d0e4221844df808504a90cfe16a8337067e21840d785b525be2f6c38c948900be1a8496f86010a76178212ac6e325be095419c80d500260db2305cafd161229545838af50d722a92185caa516062c241858af6820b440c8739131020a3fc2301c4c3086117f60d88ec68bf30cac5b545dfa5da4cd22eed0fd21ca44840828fea853f522402f948701aa0a7a2e1c00f25c5169600286ee85230004148401988e600622a0c4370a81166e1958f208b33000453d4593800231921f5c4f107d5051e0588146820b00ec3014033806604122c4c00112b115be000931285130004144428780020a1a15cc001057115960fe927e8a97052c315417b8e3605ea28ec03d28d5143e5ca800888cb12f429e83e5003a14fc23244e188e6143a25cc4e1097112de82584b68a33488c2d042d58002) (ReplayFast.packedGroup 6 0x44d419081731dfe3fec0b085c9010e29522e4c47f10c243aa2e3c00121d517161df91408b87000466845b580b627ba2d9c0db271516c601a802f1d5516be27b84f1173116ae2ff92230cee48821d7c06f075d14e61b08538851f080432c832b051d15562f784370aa9044619581108b3737ec3dc87490fce395c0774589810e004c07d4547810e004c07f42ad855a1c4c4fe42ad96ca1c345b342638b72098a12fcf2f1e7209ec796425184be0ab4128425f810e097c5c143b985fa0af218dc10f292a037a0acc02f17790316062815884db01dc96885b684d7172c136421384364eaa0e5c4e314762b6a07ec5e10b8203f20d9cfd32026407c7818ec882f347547d78285211905360a6911c82e30fb482a414da0ae3bcc7819108828f0f4c25786b3077219aa0a1c4910e6d02ce0008a67010f021c0f79037010e02cc10981b9029902ce0598213206e05c40bc84a9123a0c8c0d981bf028e16ac9cc833d05d2016c4e581428167021c1098137029a03ec99482130166128c19180d501ae12a4135854727fe4d0c29d853d03960c6a2a3c0d701aa034c19183d314264c6c2a294ab063740bc23381e5067a1622135c0d701a64adc2a38e24844b0894a3c83bc84cb3ffc8b6847322d508fe1fd91b68427021c10942278cea118c17c4213895a08fc10980ff01f60c6c0688226847f03ec109817103de08fc02382b4847f0cf411f821301fe035c132832309523cf4135423f842607bc0b880fb056a012411f8001042603fc06b80d10556028c1f18638847f03ec10981ef02e20ad402480ff01ae034c11f84a91426119c2a294ab205e07922c4c05b04d5160e8e98f1523523c0c8464571a35a3c648488f0323b1151e29d8a128a8353d470244998af6178214ec29d0931146e58a8aee8a330c6418e859f1e010c2e0ac830a802b005482f855b20b9099611f81ae82d3376c0b482651bb5143e2f8858889e72c242798b028a0f0ff4882445588aa0afa281c6ff20b9068688e81a1221113ae36b80de89bb0b544f7837f03e5136628184ca89a3178c36b836706d6218405d80de899f11345b044c78aee0aba227ca79150110fe10a94bd04e1095612a94b0824b46a478a908d024a474a12ec4cf098d054e383825c813b100c04e406380c6054a14bc5c7052d044e1178112845b08b4381408d86fa02321d7c391075d072e22781ca84bb10fc12e44cf865629ba262c6a3178112ce79a8fc108e63eda194cb6716420ca452f4469815627d214bc297205d0a263c58288887b10f4220844313f110f64fb844517490a76375829c887705dc009441b9f363ef47a581251d65105e80d83ef1e75104e75880571e250f9e0fc844501561d2a182c42b085a1bb418243b59ee644a482d8ef50b0a442a1c5d13120c2443c77d85851ef10d5e75f8f311fe23f9c2c28fca86a70d4c222843918750d4e51f8437144d0d2e0c78dbe866f160c5b64335a2463fbc239912c826712442478132862b05f40094311810e004a186c71b26bd0c160ed853084a702045168439185106c612981b0860711ec87e42ff891a118a06fcfdd1e523da41fe8f6e81b7036c06f42c58d5a0c0a159ce850be50ac6353862c8223131408842a58dd227fa150c4f709ea2ada14fc4f509ee1374576414396962cc40a18b4c8017002c69b41438882050a14ec6f30df21bf41c542838b924a42138c4db09a109be2ec8642803319f42ae801884d72c0c0a18af884d3415c123c5d121f9071e0e394d483e30ac45618a4906522b4a0e4c9f113f60cac4dd41c79caa20da05bc5e9016d063e4f1862113cd05ce0258f6482b33634582415787f645ba0aac0af015a27420a8c58b0b21053e0dd80ba827b4eec2b2413382e6067a08ec0af015a273208dc5710b65045e28c931a8223080472e41058a8230da07ec4c304ed03d6314939881b3035481740c58bae35a2058c413054a4572044c4c3085501a68f581c9076a467c2038f94804b01a419a802504e1020621b84451445017e21d87e480bb17c42f78abe804b102c52b4023862243da009c3d10025005e13490b2802711a40128013002e03d4a32401388d2008c009805b835e0b542da4023879a008a013c4db0999008e00b846901e603d40128673007e009c02e80230276368c5f181111b86032c0e98dcb1b6203146d94023804a01740138469094e005c07a8013007e128401181f1096e148c2da80bf0a76016c33281328047005c07a803f014a08cc05e805b0136008a02ec027002e27741728025066e009c234801701ea00fc05282330942016e05e81590569009e0128469094e005c07980f5010206740588227004e08a40f8835705ca12dc2918117078e17741d68466804f005c01f8469010202c41138025094e03cc07a80130ce602941198027054212841e3805b0ca2192432785e30bbe04f46b486030bae119c19290f280b70be417f822f031d009e00b802508d203d40798337033a004c33980a5046612843478027023a045c33a81050bba0dac2f185df0c0e0b145cd402780ba02941728233036a06cc0cf4013804a005c01f805f011203d40098721251a009a009c017007e017c04480f301ea52240128013035e0b5421e92210222045c02d814f2622036202dc017007e017c04480f3291206bc16a9221196a1cd2009c025002e00fc02f8089094e)) (q (ReplayFast.packedGroup 6 0x1e06581d300ce02cc1198db304a21ad465e80071b62029c67e825904ad05fe0f581dd06fa324c0bf8a5884af0bcc6e9425183a602cc13742338166074c172823304de32f2119c0a504ad02ce13380a5014e08cc17286f70de21bf41bc84dd04ce029405382332966000403385a301960dfc0598d9d051a37dc3078b7a81670de41bf80b3010e0004065837d04c6073c12884b716e60b841468d9a80cf01cc033426386f20dfc059800101960df417e825116fd019e136826303a633f401d8277197a1ad411994b31b620bcc1728d991ba634140338db30ad211eca57879f192509de0e9826f880236fa136c263014e09b465e826f1b9e074c20583f51b8a36ec36b864084df074c13680a7084909b605382678cae1bdc37886fd06f21372131cdcb00e7032c120837f06f216d2003c0cb0b1a074c35a834900e608cc01e8853014e1dcc6758cc124120bf4003425988f6125a12bc0a70465092e312949e847f1234967423d8cfa16da11ac0012126477478d91db235e18240e341a39eee03a488f40ed83463c8a073c0e701da3eca0cbc08714c10076246827f003a1f5a0b4c05504d9051e1e9853b047a08d40a3408b8666182a003c2bd000e092a005c00b256e3d32005c0951f62100c7de800b1f72010e2329343001a003c1bd400b80163cdc0458fc50ff2010c75a8567077e3e7402a921f05d23e2a045c00b1e6e00e47d884031f7a159c11880950b9e065c23984b10cee05a442c877b0ef21d4c41d923f0cf63d5a005cfb108063ef404a933f26963f1429d853d08ca3ee416d8f7b021a06f41df8f9d079a0b9c75a8f8b005e0154a3f82bd0842056c17d8f55036e002c0458258846f159c3fe87f30efa21241fb8236812b08fc04a83f3012609ba05ec1291549024e13b8267012a0fb45dc80491cd2476c1e69241077e024c80f81bb0179024e12b8f1723560154017856704420e4c90f91790a5e1dcc3c287290132437404982630e4e0d1408181070696453424182d124ca0c2485d42578462095a297c8590002447212bc2570133026492a43f78bb23d5a13bc09507da0fdc8e9426784ce02541f9826f87da464a133c09507da4adc8474095a36e18c411f84032382012472881bf012a406405ec0b713ad0256318823f080647045dc91c704ce012472892b7248214342859087093614bc2588197237a1cdc04a80bc832f158c30d8473032e1ff43f9877d109209bc42c426787da18c4133800504ee038c5dc91c70ac64adc8f69087062214ec7868e892172146c10d846684cf0fb42018da7238108fe11f840704cd08fe11f8fb08a37093478044e380024cc208ec71b0239135e20b8d7689ab0e7c31c411d8d4e281a055c11d154a02ac4ec44358a36110421a8ad8896712cc26a81b908da3eea26ac46b08f23cca244c46b1d9511263d084491fb611b484b444988d611e47ea44178b120fe629c85e287d315e4a5643b980022bf21a5c10302124b548e641b9a04606e4819834b07fe40420dcd02307720d2c0dc9010877340c47fa800120162c121a5c3cb06960f34769434b9fea0ee4818834b1e76012400083bf202a1d9c7ed83a58b024d0a1a5c0a5074a0d2c0a29032877303b481143a5882e408a1a5c407204500fe01f8f1083730fa493d901a820b078c0ed81c0814f029408280a705e201ca053c1b9014e021c05d40a7814a041435a81d3057e1dec3e287730f2206e417a80450a3a032c5f1813b05ce1504081834b014e0e94740434b807a032c23783b91bc504160828087037212a41a5410587f204140dc834b86fe0de44f78701276639d41a543f98de207741be8379079a14c40dd934b036e129c95b855927660d0c43b8d4701960df41bc80e3010e3a2443b8c96878700043308f73050a44aa15cc5c109a9093606a854683df135c2718b6883bf118c88c4175a02611cc8d741739dc63a4202fc08700be296a0b7c44908820a4a082c31103dd01c6563943300e204120a2c5c1049900d601a814482af05bc8bd81571f0d017e59c8b37165e080c02f416d8da213546518bdb0b7a52442bb81a70b7e1792037c00700de04aa05bc08702ea05b405b416788f6185203dc42f02c201ea098c56b005e08e203dd25f00f503ae2db94d50c0a0ec424493de814f029c83580eb216a453c0b991570b1a04c477f802f03bd04c60b380a720d637bc15c8039006a3fec0988f7e857303ac85a817322ae1634053906b03be453a0b3c31102cd077e0ef90ea82cf029c83580e301d642d40b991571dfe014c2e38f3e81d70ae407180a720d643ac1e191590ada44e48a780eb1efe0fe41fe83e922a6451c0b185c10ee2059a2b6c2b921d6453c07685c287870ae407180a720d643ac0b99157000215b41e19141229e03ac3fd8f7f00720fb47fd9147037216ea1e1c56d057243ac8a780ed07863bfa2b6c5c522710ae6053906b21d605cc8ab80010ada44e42c787770f1e172c77f87672282168414585c90571172e8758001062227622e2c3ff229d15b62b685c3879a3bfa2b6c0a720d643ac0b9915700021d9c2e24173a1d60f4477f8173014e41ac000856d078a453c8a080ed150904c60988012838f15840e341598ac201540ac42d78cca0b5a0b9c3cb2271029e0b991590b86029c7bf45c3808e05cc8ac90eb2542170c8ab45c98c1e453a0b9c5c705ca) (ReplayFast.packedGroup 6 0x1a343e694bd0fb204641b183f3069a102404d839b097a010ca454119806e1b1c360815524f608b41a683d90705000e15383b7000611c4099811900c104ce1ed80cd806e0b8c1cc400380061efc39480cc8007144c28a811908a611440018535074104663fa87cb019b033410283d1073902661b88099006e10341b1811907ea0ae41a6411981320e7c14b410d89fe064c10881c0813302641db8037293a0ea41ed92b707960efc1ba839d063e158402a921f05d20e5a04cc037267e0eda030c61f021a1162021c48f0d92082201bc061064e0dc40b2803700860d1c09983b708f60f6c023c045037602dc329404388de11cc1db83db009206ec01ec0b713ad00de0b2806106e20c9c01b83b7009200f41a38ded0fee1f6404c81bf07060f64671834c807b05940308371006e0edc02485170a26145428880432686150c01e8c27188630fc22e85b2807b00dc1db816500c20dc428b8515007a126c612403da482126c13b92d504fa12fc08c821b02e100de0b28327006e0d8c0308371008e0dd401e8347031206fc1f9834d0ee21534a3e859483130fcc1a684bd25360074183403d807a08dc6f6404780c20dc40b28037008e0d8a0b3c3f326da0d32023c04707e606241a64165806e0d8c1cd813308120eda099c03706c64adc1ba8133079a0ea2099c3cb073a00bc1df831f019a15cc3e94061806e0d8c20683b707960f3495b839d07520dd41df813300c20c7a099c2851a0d00de1938133054e0edc1b8803702ca0d1c1fa834d0b8232ec1ce816707b60a4423a839b03ce0c020b3c03702ca0d1c1fa834d02ce11ec3df872905220e741e883c505190a4601b8291063e0074205839a854f0f2c1e683bf073a0ea418f80cd0fa61df46bc92b706e90a8e2b481d1250a1f0429b8832852f0dc41cd840b076d0a460e8925301990a3618f8205850e0ea2099c3d705221704160861912ce525419383f90bc64ffc288800126a60edc0bd8b991e4e08640f385e3010e04cc1b589dc826711ec237828d19fe348436582d502660812148d3ff069a0edc1608087064e0a4423a846f08f60e6c1a3865307b50a461fc838307b21f243df87db0e5e0c9c16080871bda0d1c1f8839b0ca6059c1ed428d88ea11ec69342878a2e14546f2427d88be4b5427f947c84f7021c009820d04dd09de2c3845e84e72b043aa828b04d709ac1398b4b010e29741008b4d0e2a0ee49c087b9104611042954273818e2c4a137c0fb0bc609b600b80fe833f137c0cf426b966250bc58942678c0a01543a64263a1de43e48798eed21ee413c30381c684ab0cd412a8fed08d606e212ec25f04fa0a147e440ed9da203b475b42599e3a06e42448ecc84af35e4017861684ab0cd42368479224d094659f8b4d166212544f242338da608ca003c0071ab102de00380b682db001c0b64143800e050a119c007098d088e00382548267001c099421f800e0a8a104c00706dd0816003873683e7001c15341eb800e1bba0f2c0070b49077600382ae80cb001c03241d3800e0ad20d3c0070d75067e003847c82ff001c0d3417d800e17da0b8c00717f9055600385a8828f001c0f940f5800e067a079c0070e8903c610282b70bde03242cd842881b3129c28640d58dea324494040d1800e17d2065c0070dcd031e10d824c817f0d9455240b9800e02e2059c3110425029e55980a9160901de0aa8469154901ce272820880a744742c59108802f014c00b804701a603cc06b80d103d2078c05f8229010e14ec2c0857507a60ef425082f1028d014e16c801780a6005c06c80d5052e03441358039800e00e2029c01700020294029905720be417430380d504b6000406b82870f0e2c645bc8b4280a7000403380d501e6005c2a480531df23bcc1f68ef080cf159c2b0912e80a7005c0008073014e019c02980772165029e00080e3014e01dc74490aa814f00bc07186070d0e03542a4800100ee0fb4854407781b215140ed851a80e7005c06c85450002076c03380530a3642c2033c0e31c85018e1df910c802f000407980d701aa076c07181e501e2018c2c980170a3616842a2829100aa019c017824900ee181c39d87290bb64a4488b4067802e076c28d854503ca000406b80d120be0fb41f19054802f03cc07881e500c6164c00080e3002e088c2c6806720be40f41ff86070ab634f42dc80c7121a242c3438831009220a4041802d1f960b6c08a904d0c3e4162033c0e304e5018e00380f301e2079400080d701aa03440ed81e301c603d400b805300ce0f04148806300e600bc03b873b0e522ddc863827b222d01ce0b8905e802f000400b40678002035c068863900c7001c14183e3153600e62fa82aa806b09742278a8c800f01cc0338db305ca00e46e98007293a350401a80b31b96158433980671b66032c1be837919260d0c0ad857e806b001c1e580cb1b96350401a821f19f900e66a0803519fa00e406580b31b962f5c0658d410ad6019c6d9806302b605f42bf8c9280c719cc0338db306fa0de41a140359a82029c031803500ce36cc1be8379175d00d606580b31b96029c65e86730069019e0338dcb01670f2c003406780ce36c416e80671b620b6c67e94b91b86032c2c68dd30cfa186c239818a80cf02cc17a8066816705fc065406781960bf4059806702ff0e546e940b399fa0c8c0bf4067a93a))) (q (q (ReplayFast.packedGroup 6 0xe54855852501b6069c90d813b0a4613fc257411f8b460f4c77990fd08f611c4890911905da08fc879811f029100c687e8ef3006243f40b68feb0abe174482b82e521e605c489082e121ca041c97b8d4f02b6004c77941718cfa0a8a0b6d0fd0abe0e842e887c320ae20ec16f82f721ca448430e82e51a7e43ca0b4d12122320f4487e816905ca415c23885d082d343f488c847102123bcc28f90f2822f415c87e82bf0ef605a403cd0f30e82415c0918ef3025609a40b0833100f2281488490ab091a007408b4169a0ae43f415f816922421dcc394812302da19cc1238a0508e244641e386252212014ca4886390982522c25e809b09060f8420c83aa82db0f1c0d04169a1fa11ec1344165a7be44220a8c3bf2211052687290fd02c20f241799120828715442a185e0824305840b24061830a01846c540bd810e02f202ec5ef0be209ac02e8b75176e15bc5e14119862203f41d98bde817331e410540938e221c2c634408384ba097c7ec82791fc10196203800a809305145c2842a8043132c15284c8802f1ba42984015879a00541b585e3002a0dac01083cb256e01243fc83bf018a002482f912f221a3be487c816d02a1005605d8049074a005c1e583bf002a0dac071800919c62e2c0a1401580420f2c02487f927fe038c1df8009018a005487c816d20be44bc8868ef9005e05a200bd3ff0796012495b8021071a086c2538087077e2e9c5688547002e21dc28c822f0591005e10d8547002e0024131405180920dac10d8148804301243fc8083004201449ff811c80a302e40108213043601442a393ff002e051a028c2e700a2008402487f901720b9407183cb077e4ffca08814d0366160c13984790469014605c80210436020c172808701c60f2c1df91ed27fe13fc2a3814d0ae206cc29e861900a2024c3048b4d02522aca010c0210926012405c802115a2046404186a7010e00140658343095e19bc0324021810602e4010836b139e338c9b140218312020c05c82e506460f2c05283bf073e2b444e780e30552048415480870fd205c41ea81f504320f7c0108427269220743af87dd082210542208051035a2aca0c4c0830172064c0048ad104f6001c79e80e52235020e05c83bf07960b94041830701c600240a1c4670299048623385828107012405c821b15a2273c2a3849b23da09dc2a181210105046610c836b03a503560f7811916c5025604a91e48173012406a80bb036a02e206ac0490ff20efc0ec81e905ce47b429f81431b4e47b429e93ff017606240c8842d01aa10c20c8c0a504a2002412a418986d650440728009018a44aa0bec433039e1664280416ba03a45dc8e58f1523a600648eb41038206478c23c9026828f2bec09fc4371609039634c8b6909ea2d2a05fc60309b102f60a381cf03e2140428784328037006c5458439138d016ea1d81b080a329942e98a608087400c0288ffd07963f8c02880431ff9014602883ff201101461fe92512009010e02183cd1d81010e00090072006183c1df8fff038e4adc7e640098002002405e804316060874a324043801202f4390805b05aa00040218af50dca4a3439c85ad19f227640ed820f05760d449108447154a2bdc12d82ce8087000400480bd0682295409f800900020d9c4278373001202f40008b0906822954101805b0e2614841b29465154a08642b2818309e6276440d805101ca010a05ec0bd001200041b3836506b20c2a05ec009071a0c8c02d8001160e1c340b58b090952295457e863b017a27640ff8d510012000409480be817b0004583816b16122bf431d84a914aa00241c682e72822162417481bf017a06e20b5c3670011016e0008b04801300045828861035e0a2c135819102d6000402d84a115fe050438a8861031200240438013035e2b446bd8aa5261a339457b8339064905ae0008af880b7062400481a308820004430819100b609045c78ba902d60a645c1416b90c200040c48009010e3b8c00981af1af62a945c78f0f17562ea42c480a5139e016c14a841d049e05f46ef84b50a7a1734269816b1745068e43081890002021c0b9419190c2021c0008a54831321840438013174e06ba0beceeb0b1105b6899867d225d059e7f58ef3224244748848161005a05962ae92d282ab0d9443b4147898a29cc53a4133882e4df2095d0f31de63fac87e8191223104662778b5c819b05f410f848f0199039e07381a2820711ac23681b8819b136c0a340b7816e1302030c75f00c102663fc800f259d000e001876c80c3000c3b5404380061cc201fc0030ed100de01b911f0a0e44aa01bc03721fa100c880403787fe13a2004c0011605000e00483c500060c7a004c003063e0e7408c83bf076e00241ba856102660e5c04c803700860d1c125823f07b6040c0b0807b0256038c01f404380860f6c06682bf17f20182099c133077e0eda099c119001200dc1ba839d0d1e04cc1ed8043068e18942e8847707360074a48834d07e60d8a099c2ef006d04661d48003078e0c7a021c4711c3221ea01fc19d28f90026179803680070a9c0018099006e0edc1a380090a7a15dc1b183f3069a10243b8839a80130a9c1db80430622026401b803f073600241b1811902cd0026004816c807f0c4404c83f1007e0d3208cc1bf0131010e01b8003068e189415383b7074e02641d483d3050e) (ReplayFast.packedGroup 6 0xb1c18c403d86220f3418a8321001200f4009800302ee12a42518227053500f60098577095a00f2020cb0700a62d9c020804716362dac02a8b6f0baa01844f5821d0e4602b422285e300d62ad42548a63169e07fc0a98b4501c217fc24d80f31a1e2d6426791ce80d701540298b670082011c58d85e300c227ac5b58445160e02b45b785d5033a02ec7d9405580a62d9c0208cb300a62d9c020804716362dac03089eb088a0dac05d8b070bae2ad40578b4f001208743918b6100d62d140c3849b00aa3eb2035c4450bde032403986db07cd018610e824c808f2c1c0298b6700820ddc02389eb010e5044188849b14c6134c5a78b59028201ac5b7836b19662ad45b080af03ee061422680611b160304067876101f22d144028307074e121a035cb0700a62d9c020804713d61ac4188821d04dd011e0238b6a80c301040298b672822134c1b58cb3156a01845b04047960e01040238b6f06d60d7455a8b2d088a0eea023c04101c62c1c00486b1008e111455a865d06b62cb2020c0091676014c5b380790952298c1008b6b16de01ac0208b4e80f32cec1b58ab503f601ac5b58715070a1ee43b2807913d6153c27b8b4e80f3014c5b3836b156a021c5318b4f02f604a427b852916c101062e984f500823a7a035c05316ce2dac222843713d602cc5a24055889a2d62029cb6b00aa2dbc0298ab5001249a202acb0700a62ad427880550a420ab45b58053156a07f40358827269101ae3dd887306ba2cea02acb2d16d6014c55a8a19160d014e02a8b3b0012014c1b5855316dd0156583835b06d22cb45b7869d0e121764277948110d6208c02a89eb010e014c53182030335015610384432739014e2208b6a809b0a7c0e58adc809709b407d4047833a17540549426808b01f409c8161010500fe2a281f304e100f63698be8807703842d5403188824752015c68d0bf5007e4f88445171d0076004800380d600c400183c5079643f400f802b223611d489082f70d1a365401f905709060074855402b803e01ac023800300760f2c93d802a8077007c178801f00060f2c87e803b1de601ac1e2910900aa415c260865302b614ca00fc003079643f4018806b1fd6281423d8d6d22410076884845521f9000e018801f1fd6000c025801d224211ec1df90fc803b00ec779911d20ae3fac0358d790ef618941df90fd00f2281434794910039000e00f8031000600f47f580312242036c181403d8062007c17980039fd6447482b8561044200ec779910900aa0e44016806b089636f46bc814d04ae1dcc3bd877503fe049c0ae87290e821cb439380eb018602440478002803f4474018806b089600ec7798123022a0bc482b802f0ac20b9c879803d21fa0efc88480332242120496787ff0906123c248849b09461284171881f003e1e0c18e8a1f065100ce33e8e3e806300cc7f580ab223a00c402282e5077e0bdc879805322420b7c33e818b0c3a4392022c0331fd602ac018804d223a01ac08a9057008a43cc05b9121259e123c24884a309420b8c18e8155027502de2b0806b00763bcc098867d0ef21dd441d872d291a08f487282ff221100c688e803b006102ae0198feb07960bc487e90570156532c890404580660b9c7f5403380763bcc05b816121e60b9401990570796091a01fc597023500ce01d8ef3016e0584879815f02ba01ac2258dbd223a0b9482b804501be1d4488480531af205342c887730e520ec430294730192201c4058747007e00cc07740df877e09a205bc06b00763bcc01680b70ea204b408390e508c6128c52e40dba24200ec1df82e5079643cc88e867d02cd02de05b80458f861de401d8ef320ae036c6bc804481b7147487e40b78f861cfc01d8ef3005a0bcc89080b7077e0b94884833121e502de0e890fc80d7446401d8ef300d6448430d80b720ae00bc2b580db1fd6042423980df0ee61dec3bc87f30ea620ec22b812f1eae12c40ce84e70d62142c88d40df81b63fac05b905700d609d489040db85ce01ac05b80db223a448482b856b00763bcc879803d026243f43ba872d047a054206dd11900d6448405b83cb21fa11bca659056816f485c035804b079605a2025c03b223a4adc025406ba23201ac05b82f51fd611c495b90fc816f02dc17a8fea816f00ec7799057005e0ba4879812302c204ac1e5911d085e1dec3a093df02a101ae0358feb267e02ae87e85d105ee415a035d119021200ec779802d05d243cc0b0812d0e9e1cf4035911d1a9e4f7c0a890fc80d700ec1e281651de501161e5911c80770c541e690f308763fac87e83d1223a00ec8728045224219f46ae404587a243f4179803c80770f4487e803d00760b84890403ba1fa10ec7f583d1223a157c01d90f30cfa004c0ad84e10946077a01ec03d073e10ec06d403d873e036c01e8f6f01f6037c0de80aa807b0e7c06d911d007a01ac1e9403d9de60e7c87990ab1a4a21ec01e836b0376446c01b84750446448201ec045007901ae90085a100d608ac1cf80db016e044c06f810f008a525426b935282270e7c06d822b00d616849009251016f0e7c26a80370982026c0dd804502c6044c22d80b7174e490c12284ae81b7045c7f5401d89aa007401b404b8062168c1e9822921fa047c7f5804b05ee448423a846f22364464172848d022a118425f827f05fe439489085a321e6)) (q (ReplayFast.packedGroup 6 0x3d46c383e50142025c0ab8045039d003e3fc8011001e00341df857d055201342538021297a361c10a83e3002e009c21881d70eb9011e0518047071e101c81581611e45029e1f592b70a1a0f0c99f850d008e029c33983bf024a101c20d403194a6293c52685d30061029e07691d5205642647df91e501d201ea023c04722ed028e79a8f8902c23aca046c34f02fd012602e8048810312a40094035806a10e44de407d826e02e2024c5e30052063c1df8048805315e438d84a71d3608cc0144021804252f424e92ce80eb05e409240718dae02c202ccf492122103c846405789060ec2029c0a100b1011e0238407080a45fa023cf8d08063e22021c0010f3900ce842909907f63d2a014c03d002a0efc1e68043263a107c1e58029011a104c019814507de015c78540339d723a9c7568eb500663aba021d2b7007a00541df8bd3079a010c1e5805300ea01c4046804680eb3a947a68f471e5a3d44340812080e30054021805307962f4c1f78145210e023403a4053807a3d0c839840507de41d483886d707d1011e8479093211641cc00c8fd2808702340218bd30796011c11880430796005402985791571011e02e8afd13b2011c2228b04808f476c8e68473203d010e03c808d005e2f4c1df8015007a01740218049008e01c4222843704cd01c62d1808d079a2f4c01e925102d5011e2f186b1008e46bc8d3807103d9011e02e85e3007a02040c78265094e12a465580468087158401780a3012201f4021916b04ca3e0c1e7819d00ed01f62d1802f10a61dd439684ed00fa19f4074807b0371028e2b088530eea1cb4a6a84ed22d219f48d74091a9aa37f441884390b4d02362bc93430022003c2f194ab170a1b340664075a112420c00c8fd080e305d48d34061853a12ba00bc1e303b6005c266405f80120012023c353003610dc222832b142900f602e80410582017c1df803d07960024172814524a20c1400e82e705d20e2c1da835708f2094a020c01d00ba070a01cc449050a12ca003c00700e227a401c836506b22acc0538b2b00ea060c0c68b6480732c1400386b100e227a401c8a6103fe2d3459c82430f721d940208ab306be2cac34e8090808313e405481ac800f01c44f4803914c207fc5a68b6d06d62acc094804716720d8459580a7030606943af87b300c2001c020404786ce2db201cc03916720024023403980722152023c039156612a45b2807106d62db42ab89e8807301c44f480a300722cac0c184a916ca0ab46224039807202ac5b2403986c22db401c8b570146010432c8b4d042e01d459c90810646280c25c814b062e011c5af86f30b3e066404640a3969a12ac5b280ad06b2028a056cb2b169a12ac5b2807113d204f45b68367014500e624f80ad16da0d9c59c8b6500722d32056cb650aca209c3dd80ad06460cf42f38b38815b2d9403889e903f204f45958b4d1d162c8c252804107460d6450140ab86b22d34051c039167101d65a684a70082067403889e9014e07e41b38b6d0e0a13e431d807506a901c6582807116720864043801300ba012a038c071169902465b68079001203149e74071812201c41af8b2a80e301c45b284a7008202441b58b6d0c76065c04383810526080434e8079026902460cb807116ca129c02089c1156501c60388039156501c61b58b6d09c62c1201cc56f1609001e559836706c22ce459584a7169a4c345b2400580560f2c03883d10072084c1e283ad15a2273c00380050a1900e61e5809080570f2c015831b006d00ae01583d101f6000c1e5805d0c6a4a445068283007100ae9288003079618d4260929102c64a6c2a6818f09fa00ac1408252812301c49288da7098101c601b927b021d017e268805d83aa028c055814300ba1a7c0f385e30dae1c6460280710b82065429e80fd05ae0c342e7836b10fe0b14043800900be119c87a8d85067501c62f1836b0622178ca55814300ba028c05582d7033e15ec07d81e701220cb41c4405d8156178c43f81e70dae0c3404384af0146046402e850909760dac56382011e7a10d44e0807080bb02ac2f1887f000a04cc36b830d015a2c140f38087095e028c08c836b03ca29ac552805d0cde16bc0be9176815b178c0028133015621fc0f386d7061a021c25780a3023200041b586c303ca19bc24780bd0566132416290f4815711fc2f186d7061a021c0f280ab0efe0d0a055c5e3000a1b0c065404d94760132051c5e3000a028c06886f303d5002e0058fc2812702ec0124091810e277203cc09106d6024c07280ab00f213d419b84a9094e126c175407981560394254809316a2297459889e50402129c0208485015a2d342e9844500f237ec2f585ed0402042c3da88050eb223ec24d8b4702220a3c9cb848b0aba18dc1d740ad84e602ae1b280908127039404384d32822129c04984f5169a29745988273090a08042aa831104262cfa049d411010e2db424d82eb018e0cfa048c09105422ab427d8b5081230c3c04884f71696024427284f709a62d242548a5d0e36126c2538b47008250442988b3103ae48bc2259473101609cc5a687bb270d02461878ab1094e0c3c55884a9155a0104522849b155e0d9c00482cd1551023e00a83d281071114001407d865e3e7203cc43701e101ce2ae823c80d71c54049406184021f3a02ac6bd087d014e0008502808f) (q (ReplayFast.packedGroup 6 0x126ca08871b0a62076c005806d06d60082005c36b0e3614c40ed81cd001a19dc00b801b003a010c00580248037010c36c87a317fe0ac490d81b7003a006c259804c8037010c02983dd04b24adc0748039027e00c2006c36b00861c6c27e853103ae03dc00d811d0c96126c04c800c803701d4322871b09fa14c40eb80f703ce170424c806925b2118c0154017803a020402340158012005a000c01b0bc6008c0228023002a000401b402b807a01f4a5882f88047000400b401b80360dac00080218086005e00b84c080370dac000802f008613aa00cc05f00450016253802b06d6178c0098019000a0b0a00cc02b06d60d9461180830035001600c849b06d60014253802b00d6080419583870f6a1d649cb80210106316a00cc02b06d6178c00984a91546175c53840058056005c253802b06d6178c009849b000600dc260863907fe13fc0dd809b07ca3f942a68d8708be001488390ff22060064027402b86ca0dac02a400f801e002400180490055013e50d802d802e00f40164017802e004c017c0490005005e01783cb002a013c2ad92b7077e0f347a080031ed63aac2d880170121013e1e58065000500be2038002802700bc77c843b002500be01782f1002500be0278015009e417c0178057225e0efc00180e7221a099c21b8248809f1304009805100f244aa009c013009e00b601384c08027013c172801320be0f2c033912f1fe63be401688530ee61dec3ba80030e521d0439694e500c5015e1e5807e809f015c87c807f009e0f2c897404f809e3fcc0098ef902c200b41df910d27be1d0c41b80730ff244ca02bcff300263be487c816120be017c8978067085e01ec12b921f00de44340ce83bf00263be488284c1065a015a009c0130952016a02bc77b0f8a1dcc3948ff310f6184c2389125047e4b3c02b910c80ff1304022803680e301c42f140398072040c81591df08e6479a03ec03d0a4d00a6014804080ef32ac0204075894e0102034c49b00810186254805d8012016e0238002805713ac2f140118e3e00aa006c313291601a2005c00b080e002c95b805b001a1b541df83cb00920174008840523c90176005800d0daa15f4a478049080a3c8a008c0e91e0610148d8400ba56e016c99f80150afa523c75283bf07960124331800b1f3e3f0c75b94e70021002e02492b7002a0f2c331800d0daa4cfc2be948f1d4a0efc201800b002e3e6c0488eb280b7003436a80150092016c7a584031e9d016e2038049001a1b542029098804f00240218015037e009a007c00f058101660078092803f003c00f4055801e0cda029c00f00ed0146007814e809b003c129404b801e0722023c00f038501160078da68087003c05d403f801e27d201ac00f137500ce00789fa8063003c4f9402b801e279a010c00f1469006e510800f801e0084004803d0b1206fc00d4027807a00da010c079004e00ac0038589014a008400e800908822cdc5588b690e2a2c2c1b08b2880571ac401082a90056009e010801d0622009a015c087004229ac015825b000e1624052800f0646007422086b1166e2c0c080828910e900ae010801d062200ac013c02724e500ae3588589014a00840078323010e29ac0158b37156221d43dc87650cf206ac5948181030a2d7435780dc8057001c220801c80430c4407d8021062201440bd800f007a0074109929b001218d2010c31104360084007803d0096129c043808a80430c44003801d086e00841098ba7008600aa010c3110b12023c0078087094e0d0c169821b093603fc0f480d701a64c6c11240178c0e0192007c05f062203ec01882190622003c00e808f00ba119c00a80210012021c31a8a1b006e05bc00b8423013616743b780d88063003c00e83112756119a010c021001e0074013c0d708cd008610685468037005401b4017803a021c19d84411db9004611d8238801f017410d801d0622084c0258146801b003c006850d094e361c28583bf0afa004404280a100a9004600782e90afa003428684a70caa142c319838d06d900362be8011094e003c29687f9001a361c00a933f021a0f94111801a8023003c3fc8011001a15f41df85050f02005c342868b0942026401f864900420224233801c80430f8c261808c8037077416a807e802f003c2be865506be188c6c394bd0ff2003411192b7002a523c1df873307c6016c04f82cb087a0072007c00f05d200d2007c223002a017c2be948f001e006c25384ad0d1e005c05380308037011400787f90022003411192b7002a017c2be948f077e4cfca5e8d87042a0ba401983e5004e0784977801b004101160078223256e005402f857d291e0efc99f805902f23c548e991a902b20ba402340338066025404e91b11f7e1614791401b85d20efc0f181d70a621bb421880150afa523c13084a9002e006c00e403584464adc00a857d291e0efc99f80b500fa041463c82dd008a0844a0884a701ea361c8fa8097060a055c01a8053039d01162be933f002a31e4082948f00fa02d411187f90022003402f83bf0042128404c80450ce64adc06a81c300e9005e11187f90022003400a857d291e0efc99f815b008e003c0828c79002e0084250809901aa01160c986fb017d00862be94bd1b0e018200bc57d267e0054a478223008e003c16e8c79020a056c3fc800d256e0844a0884a7021a) (ReplayFast.packedGroup 3 0x1805d071a0002001c009005900060028001008e006c03c800926e900060208001000e319c008801280030d9c00180070002006c1b58009160607145524005800600142f18014800b002c02184a700020024582836b000a00f46c68012800b018400b80010032003c002800d160900660048001160a010400c8172802f000477180170002152c777401b80022be2006c5d30012004a005c0270719000e0008b0506d6010c005803d00ee00a400680710036000c22284a9094e012a001c003007606ba00dc0290be6494402c400b89520dac00584d306ce0004552801d160a007c222803f006a06a425380328017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31125 : (runProg 6 (evenMask 217) (s31125,get4 s31125 0) p31125).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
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
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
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
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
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
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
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
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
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
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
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
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h84 h86 h88 h90 h94 h100 h102 h104 h106 h108 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31125 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3716,Z7110,(R u1 Z3 1)⟩,⟨(R u15 Z764 15),Z4809,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u38 Z1937 38),Z5694,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R Z2855 u120 120),Z6486,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u100 Z174 100),Z3980,Z7255,(R u100 Z174 100)⟩,⟨Z1089,Z5004,Z1089,Z1089⟩,⟨(R Z2160 u44 44),Z5947,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R Z3094 u44 44),Z6670,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4232 u20 20) u84 84),(R Z7527 u88 88),(R (R Z405 u88 88) u104 104)⟩,⟨Z1345,(R (R (R Z5203 u20 20) u84 84) u86 86),Z1345,Z1345⟩,⟨Z2384,(R Z6116 u88 88),Z2384,Z2384⟩,⟨(R u127 Z3261 127),Z6827,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z618,Z4636,Z7685,Z618⟩,⟨Z1606,(R (R Z5345 u86 86) u106 106),Z1606,Z1606⟩,⟨(R u113 Z2577 113),Z6262,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3500,Z6972,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3761,(R Z7156 u104 104),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4858,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2002,(R Z5750 u120 120),Z2002,Z2002⟩,⟨(R u113 Z2940 113),Z6562,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4044,(R Z7293 u88 88),(R u65 Z237 65)⟩,⟨(R Z1180 u88 88),(R Z5054 u120 120),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6013,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u63 Z3140 63),Z6711,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z455,(R Z4284 u86 86),(R (R Z7551 u88 88) u104 104),Z455⟩,⟨Z1393,(R (R Z5243 u20 20) u84 84),Z1393,Z1393⟩,⟨Z2454,Z6147,Z2454,Z2454⟩,⟨(R u127 Z3297 127),Z6878,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z682,Z4694,Z7765,Z682⟩,⟨(R Z1736 u36 36),(R Z5408 u86 86),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2636 113),Z6311,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3579,Z7008,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3829,Z7190,(R u65 Z64 65)⟩,⟨Z917,(R Z4902 u120 120),Z917,Z917⟩,⟨(R u38 Z2044 38),(R (R Z5840 u106 106) u120 120),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R Z2989 u26 26),Z6599,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z300,Z4116,(R Z7399 u88 88),Z300⟩,⟨(R Z1257 u26 26),(R Z5099 u120 120),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2329,Z6050,Z2329,Z2329⟩,⟨Z3208,Z6736,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z519 15),Z4356,Z7604,(R u15 Z519 15)⟩,⟨Z1439,(R (R Z5288 u20 20) u84 84),Z1439,Z1439⟩,⟨(R u113 Z2528 113),(R Z6178 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3357,(R Z6903 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z719,Z4740,Z7812,Z719⟩,⟨(R u100 Z1847 100),Z5462,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2732 113),(R (R Z6375 u88 88) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3633,Z7033,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3868,(R Z7214 u88 88),(R u65 Z118 65)⟩,⟨Z1046,(R (R (R Z4934 u20 20) u84 84) u120 120),Z1046,Z1046⟩,⟨(R Z2131 u106 106),Z5864,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3049 127),(R Z6630 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4189 u20 20) u84 84) u86 86),Z7484,(R u79 Z346 79)⟩,⟨(R u90 Z1323 90),Z5179,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2355,Z6091,Z2355,Z2355⟩,⟨(R u63 Z3239 63),Z6763,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z579,(R Z4504 u120 120),Z7648,Z579⟩,⟨(R u94 (R u90 Z1533 90) 94),(R (R Z5305 u20 20) u84 84),(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u49 Z2545 49),Z6220,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3454,Z6943,Z3454,Z3454⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4773 u20 20) u84 84),Z7839,(R u79 Z747 79)⟩,⟨(R Z1919 u102 102),Z5628,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),(R Z6423 u104 104),(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩,⟨Z3682,Z7080,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3722,Z7116,(R u1 Z18 1)⟩,⟨(R u15 Z768 15),Z4830,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u38 Z1941 38),(R Z5729 u120 120),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2872,Z6536,Z2872,Z2872⟩⟩,⟨⟨(R Z188 u84 84),(R Z3988 u86 86),Z7271,(R Z188 u84 84)⟩,⟨(R Z1100 u30 30),Z5032,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2212 u44 44),Z5959,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3107 108),Z6692,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4240 u20 20) u84 84),(R (R Z7532 u88 88) u104 104),(R u1 Z415 1)⟩,⟨Z1369,(R (R (R Z5207 u20 20) u84 84) u86 86),Z1369,Z1369⟩,⟨(R Z2398 u102 102),Z6130,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3267 63),Z6855,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4648,Z7744,(R u15 Z632 15)⟩,⟨(R u94 Z1644 94),(R (R Z5356 u86 86) u106 106),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u49 Z2596 49),Z6272,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3528,Z6978,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z35,Z3765,Z7162,Z35⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4883 u106 106),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2022,(R (R Z5820 u106 106) u120 120),Z2022,Z2022⟩,⟨(R u113 Z2952 113),Z6567,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z261,(R (R Z4056 u20 20) u84 84),(R Z7312 u88 88),Z261⟩,⟨Z1186,(R (R Z5062 u20 20) u84 84),Z1186,Z1186⟩,⟨(R u108 (R u100 Z2286 100) 108),Z6023,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u127 Z3162 127),Z6716,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z472,(R Z4298 u86 86),(R Z7561 u88 88),Z472⟩,⟨Z1404,(R (R Z5254 u20 20) u84 84),Z1404,Z1404⟩,⟨Z2478,Z6156,Z2478,Z2478⟩,⟨Z3318,Z6882,Z3318,Z3318⟩⟩,⟨⟨(R Z694 u30 30),(R Z4710 u120 120),(R Z7778 u104 104),(R Z694 u30 30)⟩,⟨Z1782,(R (R Z5415 u86 86) u120 120),Z1782,Z1782⟩,⟨(R (R Z2671 u20 20) u36 36),Z6335,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3591,Z7013,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3842,Z7200,(R u65 Z68 65)⟩,⟨(R Z940 u20 20),Z4910,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2055 u36 36),(R Z5848 u106 106),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u90 Z2995 90),Z6607,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4126 u86 86),(R (R Z7404 u88 88) u104 104),(R u15 Z309 15)⟩,⟨(R u90 Z1264 90),Z5125,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2342,Z6063,Z2342,Z2342⟩,⟨Z3215,(R Z6741 u104 104),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z543 79),Z4424,(R Z7612 u104 104),(R u79 Z543 79)⟩,⟨Z1465,(R (R (R Z5293 u20 20) u84 84) u106 106),Z1465,Z1465⟩,⟨(R u113 Z2532 113),Z6194,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3397,(R Z6910 u104 104),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z730 15),Z4749,Z7817,(R u15 Z730 15)⟩,⟨(R u100 Z1854 100),(R Z5496 u120 120),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2743 113),(R Z6388 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3642,Z7038,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3876,Z7225,(R u65 Z129 65)⟩,⟨(R Z1070 u86 86),(R Z4939 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2141,(R Z5872 u120 120),Z2141,Z2141⟩,⟨(R u127 Z3057 127),(R Z6642 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z366,(R (R Z4194 u20 20) u84 84),(R Z7499 u88 88),Z366⟩,⟨(R u94 (R u90 Z1327 90) 94),Z5183,(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R u38 Z2359 38),Z6096,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3248 127),Z6789,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4528 u106 106),(R Z7653 u104 104),(R Z591 u44 44)⟩,⟨(R u94 Z1542 94),(R (R Z5309 u20 20) u84 84),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2549 49),Z6230,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3460,(R Z6949 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4781 u20 20) u84 84) u120 120),Z7852,(R u79 Z751 79)⟩,⟨(R u38 Z1925 38),(R Z5636 u106 106),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2806,Z6442,Z2806,Z2806⟩,⟨Z3689,(R Z7087 u88 88),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3737,Z7136,(R u65 Z22 65)⟩,⟨(R u79 Z788 79),Z4837,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z1946 38),(R Z5737 u106 106),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨Z2880,(R Z6543 u104 104),Z2880,Z2880⟩⟩,⟨⟨(R u1 Z212 1),Z4018,(R Z7276 u104 104),(R u1 Z212 1)⟩,⟨Z1153,Z5042,Z1153,Z1153⟩,⟨(R u108 Z2219 108),Z5968,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u108 Z3114 108),Z6698,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4246 u20 20) u84 84),(R (R Z7539 u88 88) u104 104),(R u65 Z437 65)⟩,⟨Z1377,(R (R Z5214 u20 20) u84 84),Z1377,Z1377⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6135,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3271 63),Z6862,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4664 u106 106) u120 120),(R Z7750 u104 104),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5371 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2610 49),Z6286,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3553,(R Z6994 u104 104),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3793,Z7171,(R u1 Z39 1)⟩,⟨Z864,Z4890,Z864,Z864⟩,⟨(R Z2028 u104 104),Z5827,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2958 113),(R Z6576 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z275,Z4072,(R Z7317 u88 88),Z275⟩,⟨Z1196,(R (R Z5069 u20 20) u84 84),Z1196,Z1196⟩,⟨Z2295,Z6031,Z2295,Z2295⟩,⟨Z3177,(R Z6724 u104 104),Z3177,Z3177⟩⟩,⟨⟨Z486,(R Z4308 u86 86),(R Z7565 u88 88),Z486⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R (R Z5261 u20 20) u84 84) u106 106),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R Z2504 u104 104),Z6163,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3325,(R Z6887 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z702,(R Z4724 u120 120),Z7792,Z702⟩,⟨(R Z1789 u36 36),(R Z5436 u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u100 Z2687 100),(R Z6350 u88 88),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3614,(R Z7019 u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z88,Z3849,(R Z7205 u88 88),Z88⟩,⟨(R Z964 u84 84),Z4919,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2104,(R Z5854 u120 120),Z2104,Z2104⟩,⟨(R u90 Z3006 90),Z6618,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u79 Z328 79),Z4148,(R Z7410 u88 88),(R u79 Z328 79)⟩,⟨Z1287,(R Z5145 u120 120),Z1287,Z1287⟩,⟨Z2347,Z6068,Z2347,Z2347⟩,⟨Z3220,Z6746,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z551 79),Z4448,Z7622,(R u79 Z551 79)⟩,⟨(R u94 Z1480 94),(R (R (R Z5297 u20 20) u84 84) u106 106),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2536 113),Z6202,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3417,Z6916,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z735 15),(R Z4761 u106 106),(R Z7822 u104 104),(R u15 Z735 15)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5507 u120 120),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u38 Z2756 38),(R Z6395 u88 88),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3649,Z7045,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z152,Z3881,Z7230,Z152⟩,⟨Z1075,(R Z4951 u86 86),Z1075,Z1075⟩,⟨Z2145,Z5891,Z2145,Z2145⟩,⟨Z3068,(R Z6648 u104 104),Z3068,Z3068⟩⟩,⟨⟨Z378,(R (R Z4206 u20 20) u84 84),(R Z7504 u88 88),Z378⟩,⟨(R u94 (R u90 Z1331 90) 94),Z5188,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R u38 Z2363 38),Z6102,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3252 127),(R Z6798 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u108 Z601 108),Z4540,Z7661,(R u108 Z601 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5314 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2569 113),Z6242,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3467,(R Z6953 u88 88),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z755 79),(R Z4788 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u38 Z1929 38),(R Z5647 u120 120),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u63 Z2815 63),Z6454,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3696,(R Z7092 u88 88),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,Z7149,(R u65 Z26 65)⟩,⟨(R u79 Z792 79),Z4853,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1977,Z5743,Z1977,Z1977⟩,⟨Z2912,Z6554,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z226 65),Z4034,Z7288,(R u65 Z226 65)⟩,⟨Z1174,Z5047,Z1174,Z1174⟩,⟨Z2241,Z5991,Z2241,Z2241⟩,⟨(R u63 Z3125 63),Z6704,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4256 u86 86),(R (R Z7546 u88 88) u104 104),(R u65 Z447 65)⟩,⟨Z1388,(R (R (R Z5219 u20 20) u84 84) u120 120),Z1388,Z1388⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6140,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3291 127),(R Z6867 u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4678,Z7756,(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5399 u86 86) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2632 113),(R Z6294 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3561,Z6999,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3813,(R Z7181 u104 104),(R u1 Z43 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4895 u120 120),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u38 Z2034 38),Z5834,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2968,Z6588,Z2968,Z2968⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4100,Z7374,(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1205 u20 20),(R Z5075 u86 86),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2318,Z6038,Z2318,Z2318⟩,⟨(R Z3199 u30 30),Z6730,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u90 Z499 90),Z4340,Z7596,(R u90 Z499 90)⟩,⟨Z1426,(R (R (R Z5265 u20 20) u84 84) u120 120),Z1426,Z1426⟩,⟨(R u49 Z2524 49),Z6168,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3341,Z6899,Z3341,Z3341⟩⟩,⟨⟨(R u94 Z714 94),(R (R Z4734 u20 20) u84 84),(R Z7801 u104 104),(R u94 Z714 94)⟩,⟨(R u100 Z1800 100),(R Z5457 u106 106),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2707 49),(R Z6364 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3618,Z7024,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3861,(R Z7209 u88 88),(R u1 Z104 1)⟩,⟨Z969,(R (R Z4924 u20 20) u84 84),Z969,Z969⟩,⟨Z2109,Z5859,Z2109,Z2109⟩,⟨(R u63 Z3024 63),Z6623,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4174,Z7459,(R u79 Z340 79)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R Z5169 u120 120),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2351,(R Z6076 u104 104),Z2351,Z2351⟩,⟨Z3224,Z6756,Z3224,Z3224⟩⟩,⟨⟨Z562,Z4464,Z7632,Z562⟩,⟨(R u94 (R u90 Z1527 90) 94),(R (R Z5301 u20 20) u84 84),(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨Z2541,Z6210,Z2541,Z2541⟩,⟨Z3434,(R Z6932 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4768 u20 20) u84 84) u86 86),(R Z7830 u104 104),(R u79 Z743 79)⟩,⟨Z1897,Z5600,Z1897,Z1897⟩,⟨(R u38 Z2773 38),Z6412,(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3665,Z7051,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3885,Z7236,(R (R Z165 u20 20) u36 36)⟩,⟨Z1082,Z4983,Z1082,Z1082⟩,⟨Z2155,Z5918,Z2155,Z2155⟩,⟨Z3082,Z6660,Z3082,Z3082⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4224 u20 20) u84 84),(R Z7510 u88 88),(R Z401 u104 104)⟩,⟨(R u90 Z1338 90),(R (R (R Z5197 u20 20) u84 84) u86 86),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2367,Z6108,Z2367,Z2367⟩,⟨(R u127 Z3257 127),(R Z6804 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4624 u106 106),(R Z7670 u104 104),(R u108 Z607 108)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5322 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2573 113),Z6254,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3493,(R Z6958 u88 88),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4796 u86 86) u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1933 38),(R Z5656 u106 106),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z2847 127),(R Z6467 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3703,Z7101,Z3703,Z3703⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3718,(R Z7111 u104 104),(R u1 Z5 1)⟩,⟨(R u15 Z765 15),(R Z4810 u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1938 38),(R Z5702 u120 120),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2866,Z6487,Z2866,Z2866⟩⟩,⟨⟨Z178,(R (R Z3982 u20 20) u84 84),Z7266,Z178⟩,⟨Z1092,Z5008,Z1092,Z1092⟩,⟨Z2189,Z5954,Z2189,Z2189⟩,⟨(R Z3096 u44 44),Z6671,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z406,(R (R Z4234 u20 20) u84 84),(R Z7528 u88 88),Z406⟩,⟨Z1356,(R (R (R Z5204 u20 20) u84 84) u86 86),Z1356,Z1356⟩,⟨Z2390,Z6118,Z2390,Z2390⟩,⟨(R u127 Z3263 127),Z6842,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4638 u120 120),Z7733,(R u15 Z621 15)⟩,⟨(R Z1629 u30 30),(R (R Z5349 u86 86) u120 120),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2593,Z6264,Z2593,Z2593⟩,⟨Z3505,Z6973,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3762,(R Z7157 u104 104),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4876 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2015,(R Z5751 u120 120),Z2015,Z2015⟩,⟨(R u113 Z2943 113),Z6563,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4048,(R Z7308 u88 88),(R u65 Z239 65)⟩,⟨Z1181,(R Z5055 u120 120),Z1181,Z1181⟩,⟨(R u108 (R u100 Z2277 100) 108),Z6015,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u127 Z3151 127),Z6712,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z459,(R (R Z4288 u86 86) u106 106),(R Z7553 u88 88),Z459⟩,⟨Z1394,(R (R (R Z5244 u20 20) u84 84) u120 120),Z1394,Z1394⟩,⟨(R Z2475 u44 44),Z6148,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3300 127),Z6879,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z689,Z4696,Z7766,Z689⟩,⟨(R u100 Z1754 100),(R (R Z5409 u86 86) u120 120),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2647,Z6312,Z2647,Z2647⟩,⟨Z3585,(R Z7009 u104 104),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,Z7192,(R u65 Z65 65)⟩,⟨Z934,Z4903,Z934,Z934⟩,⟨(R u38 Z2045 38),(R Z5843 u106 106),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R Z2990 u26 26),Z6600,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z302 15),Z4120,(R Z7401 u88 88),(R u15 Z302 15)⟩,⟨(R Z1259 u26 26),Z5116,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2330,Z6054,Z2330,Z2330⟩,⟨(R u94 Z3212 94),Z6738,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4360 u120 120),(R Z7605 u104 104),(R u15 Z530 15)⟩,⟨(R Z1445 u84 84),(R (R (R Z5289 u20 20) u84 84) u120 120),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u113 Z2529 113),(R Z6179 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3359,Z6905,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z726 15),Z4743,Z7813,(R u15 Z726 15)⟩,⟨(R u100 Z1848 100),Z5484,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2733 113),(R Z6378 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3637,Z7034,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3873,Z7219,(R u65 Z126 65)⟩,⟨Z1048,(R (R Z4935 u20 20) u84 84),Z1048,Z1048⟩,⟨(R Z2133 u106 106),Z5865,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3050 127),(R Z6631 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z353,(R (R (R Z4190 u20 20) u84 84) u86 86),Z7486,Z353⟩,⟨(R u90 Z1324 90),(R Z5180 u120 120),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u38 Z2356 38),Z6092,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3241 63),(R Z6765 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4508,Z7649,(R Z587 u44 44)⟩,⟨(R u94 Z1536 94),(R (R Z5306 u20 20) u84 84),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2546 49),Z6223,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3455,Z6944,Z3455,Z3455⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4776 u20 20) u84 84),Z7842,(R u79 Z748 79)⟩,⟨(R Z1920 u102 102),(R Z5629 u120 120),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),Z6426,(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩,⟨Z3683,(R Z7083 u88 88),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3724,(R Z7130 u104 104),(R u65 Z19 65)⟩,⟨(R u79 Z785 79),Z4834,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u38 Z1942 38),Z5730,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2875,Z6538,Z2875,Z2875⟩⟩,⟨⟨Z194,Z3992,(R Z7272 u104 104),Z194⟩,⟨Z1129,(R Z5033 u120 120),Z1129,Z1129⟩,⟨(R Z2214 u44 44),Z5962,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3109 108),Z6694,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R Z4242 u20 20) u84 84) u120 120),(R Z7535 u88 88),(R u1 Z420 1)⟩,⟨Z1370,(R (R Z5209 u20 20) u84 84),Z1370,Z1370⟩,⟨(R (R Z2399 u102 102) u106 106),Z6131,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3268 63),Z6857,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4656 u106 106),Z7745,(R u15 Z634 15)⟩,⟨(R u94 Z1645 94),(R Z5365 u86 86),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u49 Z2597 49),Z6278,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3531,Z6979,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3767,Z7168,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4885 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2024 u104 104),Z5823,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2953 113),Z6571,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4058 u86 86),(R (R Z7313 u88 88) u104 104),(R u38 Z262 38)⟩,⟨Z1190,(R (R Z5065 u20 20) u84 84),Z1190,Z1190⟩,⟨(R u108 Z2287 108),Z6026,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u127 Z3163 127),(R Z6717 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4300 u86 86),(R Z7562 u88 88),(R Z480 u26 26)⟩,⟨Z1413,(R (R (R Z5255 u20 20) u84 84) u120 120),Z1413,Z1413⟩,⟨(R Z2479 u44 44),Z6158,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3319,Z6883,Z3319,Z3319⟩⟩,⟨⟨(R Z695 u30 30),(R Z4712 u120 120),(R Z7779 u104 104),(R Z695 u30 30)⟩,⟨(R Z1786 u36 36),(R (R Z5416 u86 86) u120 120),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6336,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3595,Z7014,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3843,Z7201,(R u65 Z69 65)⟩,⟨(R Z941 u20 20),Z4915,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2083,(R Z5849 u106 106),Z2083,Z2083⟩,⟨(R u90 Z2998 90),Z6608,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4128 u86 86),(R Z7405 u88 88),(R u15 Z314 15)⟩,⟨(R u90 Z1265 90),Z5132,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2343,Z6064,Z2343,Z2343⟩,⟨Z3217,Z6742,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z544 79),Z4428,(R Z7614 u104 104),(R u79 Z544 79)⟩,⟨(R Z1468 u30 30),(R (R (R Z5294 u20 20) u84 84) u106 106),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2533 113),Z6195,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3399,Z6913,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z731 15),Z4750,(R Z7819 u104 104),(R u15 Z731 15)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5499,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u113 Z2744 113),(R Z6390 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3644,(R Z7039 u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3878,Z7226,(R u65 Z130 65)⟩,⟨(R Z1071 u86 86),(R Z4941 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2142,Z5879,Z2142,Z2142⟩,⟨(R u127 Z3061 127),(R Z6643 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z369,(R (R Z4196 u20 20) u84 84),(R Z7500 u88 88),Z369⟩,⟨(R u90 Z1328 90),(R Z5184 u120 120),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2360,Z6098,Z2360,Z2360⟩,⟨(R u127 Z3249 127),Z6791,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z593,Z4530,Z7654,Z593⟩,⟨(R u94 (R u90 Z1545 90) 94),(R (R (R Z5310 u20 20) u84 84) u120 120),(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u49 Z2550 49),Z6231,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3462,(R Z6950 u88 88),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4782 u20 20) u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1926 38),Z5638,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u63 Z2808 63),Z6443,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3690,(R (R Z7088 u88 88) u104 104),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3738,(R Z7138 u104 104),(R u65 Z23 65)⟩,⟨(R u79 Z789 79),Z4847,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u38 Z1948 38),Z5738,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2881,(R Z6544 u104 104),Z2881,Z2881⟩⟩,⟨⟨(R u1 Z213 1),(R Z4024 u106 106),(R Z7277 u104 104),(R u1 Z213 1)⟩,⟨Z1167,(R Z5044 u120 120),Z1167,Z1167⟩,⟨(R u108 Z2223 108),(R Z5974 u88 88),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3116 108),Z6699,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4248 u20 20) u84 84),(R Z7542 u88 88),(R u65 Z440 65)⟩,⟨Z1381,(R (R (R Z5215 u20 20) u84 84) u106 106),Z1381,Z1381⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6136,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3272 63),(R Z6863 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4668 u106 106),(R Z7751 u104 104),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5372 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2621 113),Z6288,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3555,Z6995,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3794,Z7172,(R u1 Z40 1)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z4891 u120 120),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z2029,Z5828,Z2029,Z2029⟩,⟨Z2961,Z6579,Z2961,Z2961⟩⟩,⟨⟨Z284,Z4080,(R Z7318 u88 88),Z284⟩,⟨Z1197,(R (R (R Z5070 u20 20) u84 84) u120 120),Z1197,Z1197⟩,⟨Z2300,Z6032,Z2300,Z2300⟩,⟨Z3182,Z6727,Z3182,Z3182⟩⟩,⟨⟨(R u90 Z488 90),(R Z4310 u86 86),(R Z7566 u88 88),(R u90 Z488 90)⟩,⟨(R u90 Z1421 90),(R (R Z5262 u20 20) u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u49 Z2509 49),Z6164,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3328,Z6895,Z3328,Z3328⟩⟩,⟨⟨(R u94 Z705 94),(R Z4728 u120 120),(R Z7797 u104 104),(R u94 Z705 94)⟩,⟨(R u100 Z1796 100),Z5441,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R Z2695 u84 84) u120 120),(R Z6354 u88 88),(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,⟨Z3615,(R Z7020 u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3854,(R Z7206 u88 88),(R u1 Z91 1)⟩,⟨(R Z965 u84 84),Z4920,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2105,Z5855,Z2105,Z2105⟩,⟨(R u90 Z3009 90),Z6619,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z331 79),Z4160,(R Z7427 u104 104),(R u79 Z331 79)⟩,⟨(R u94 (R u90 Z1315 90) 94),Z5146,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2348,Z6071,Z2348,Z2348⟩,⟨(R u94 Z3221 94),Z6747,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u79 Z555 79),Z4452,Z7629,(R u79 Z555 79)⟩,⟨(R u94 Z1481 94),(R (R Z5298 u20 20) u84 84),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2537 113),Z6203,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3418,Z6917,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z737 15),Z4762,(R Z7827 u104 104),(R u15 Z737 15)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5587,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u38 Z2767 38),(R Z6398 u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3651,(R Z7046 u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3882,(R Z7231 u104 104),(R Z162 u20 20)⟩,⟨Z1077,Z4953,Z1077,Z1077⟩,⟨Z2146,Z5903,Z2146,Z2146⟩,⟨Z3071,(R Z6651 u104 104),Z3071,Z3071⟩⟩,⟨⟨Z380,(R (R Z4208 u20 20) u84 84),(R (R Z7505 u88 88) u104 104),Z380⟩,⟨(R u94 (R u90 Z1332 90) 94),(R (R (R Z5193 u20 20) u84 84) u86 86),(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨Z2364,Z6103,Z2364,Z2364⟩,⟨(R u127 Z3253 127),(R (R Z6799 u88 88) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z602,(R Z4544 u120 120),Z7665,Z602⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5316 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2570 113),Z6244,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3488,(R Z6955 u88 88),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z757 79),(R Z4791 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1930 38),Z5648,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u63 Z2824 63),Z6456,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3697,(R Z7093 u88 88),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3758,Z7151,(R u65 Z27 65)⟩,⟨(R u79 Z793 79),Z4855,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1978,(R Z5744 u120 120),Z1978,Z1978⟩,⟨(R u49 Z2920 49),Z6555,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4036,Z7289,(R u65 Z227 65)⟩,⟨(R Z1176 u88 88),(R Z5048 u120 120),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z5995,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u63 Z3127 63),Z6706,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4264 u86 86),(R (R Z7548 u88 88) u104 104),(R u65 Z449 65)⟩,⟨Z1389,(R (R Z5220 u20 20) u84 84),Z1389,Z1389⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6143 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3293 127),(R Z6868 u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z669,Z4680,Z7757,Z669⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5400 u86 86) u106 106) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2633 113),Z6298,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3572,Z7005,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,Z7186,(R u1 Z44 1)⟩,⟨(R Z889 u26 26),(R Z4898 u120 120),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2038,(R Z5835 u120 120),Z2038,Z2038⟩,⟨Z2977,Z6591,Z2977,Z2977⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4106,(R Z7380 u104 104),(R (R Z297 u86 86) u102 102)⟩,⟨Z1235,(R Z5077 u86 86),Z1235,Z1235⟩,⟨Z2319,Z6040,Z2319,Z2319⟩,⟨(R Z3200 u30 30),Z6731,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4344 u106 106),Z7597,(R Z507 u106 106)⟩,⟨Z1427,(R (R Z5266 u20 20) u84 84),Z1427,Z1427⟩,⟨(R u113 Z2525 113),Z6170,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3351,Z6900,Z3351,Z3351⟩⟩,⟨⟨Z715,(R Z4735 u86 86),Z7804,Z715⟩,⟨Z1808,Z5458,Z1808,Z1808⟩,⟨(R u49 Z2719 49),(R Z6370 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3619,Z7026,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3863,(R Z7211 u88 88),(R u65 Z115 65)⟩,⟨Z1023,(R (R Z4926 u20 20) u84 84),Z1023,Z1023⟩,⟨Z2121,(R Z5861 u120 120),Z2121,Z2121⟩,⟨(R u63 Z3025 63),Z6624,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4176,Z7466,(R u79 Z341 79)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z5173 u106 106),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2352,Z6079,Z2352,Z2352⟩,⟨(R u63 Z3232 63),(R Z6757 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z565,Z4468,Z7644,Z565⟩,⟨(R u94 Z1529 94),(R (R Z5302 u20 20) u84 84),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2542 49),Z6211,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3437,Z6933,Z3437,Z3437⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4769 u20 20) u84 84),(R Z7831 u104 104),(R u79 Z744 79)⟩,⟨Z1911,(R Z5601 u106 106),Z1911,Z1911⟩,⟨Z2775,Z6416,Z2775,Z2775⟩,⟨Z3666,Z7052,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3886,(R Z7250 u104 104),(R (R Z166 u20 20) u36 36)⟩,⟨Z1083,Z4987,Z1083,Z1083⟩,⟨Z2156,Z5923,Z2156,Z2156⟩,⟨Z3084,Z6663,Z3084,Z3084⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R (R Z4225 u20 20) u84 84) u106 106),(R Z7523 u88 88),(R (R Z402 u88 88) u104 104)⟩,⟨Z1341,(R (R (R Z5200 u20 20) u84 84) u86 86),Z1341,Z1341⟩,⟨(R u38 Z2368 38),Z6110,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3258 127),(R Z6805 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z608,Z4628,(R Z7671 u104 104),Z608⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5324 u86 86) u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2574 113),Z6256,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3495,Z6968,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z761 15),(R Z4797 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z1934 38),(R Z5660 u120 120),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z2849 127),Z6470,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3704,Z7106,Z3704,Z3704⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3719,Z7114,(R u1 Z6 1)⟩,⟨(R u15 Z766 15),Z4826,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z1939 38),Z5703,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2870,Z6490,Z2870,Z2870⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z3984 u20 20) u84 84),Z7268,(R u100 Z180 100)⟩,⟨Z1095,(R Z5009 u120 120),Z1095,Z1095⟩,⟨Z2204,Z5955,Z2204,Z2204⟩,⟨(R u108 Z3100 108),Z6690,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4236 u20 20) u84 84),(R Z7529 u88 88),(R u1 Z411 1)⟩,⟨Z1364,(R (R (R (R Z5205 u20 20) u84 84) u86 86) u120 120),Z1364,Z1364⟩,⟨(R (R Z2395 u102 102) u106 106),Z6120,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3265 63),Z6847,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4640 u120 120),(R Z7741 u104 104),(R u15 Z622 15)⟩,⟨(R Z1630 u30 30),(R Z5350 u86 86),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2594,(R Z6266 u104 104),Z2594,Z2594⟩,⟨Z3517,Z6974,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,Z7159,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4879,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2016,(R Z5817 u106 106),Z2016,Z2016⟩,⟨(R u113 Z2946 113),Z6564,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z247,Z4052,(R Z7310 u88 88),Z247⟩,⟨Z1184,(R (R (R Z5057 u20 20) u84 84) u86 86),Z1184,Z1184⟩,⟨(R u108 Z2278 108),Z6016,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3152 127),Z6713,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z460,(R Z4292 u86 86),(R Z7555 u88 88),Z460⟩,⟨Z1400,(R (R Z5245 u20 20) u84 84),Z1400,Z1400⟩,⟨(R Z2476 u44 44),Z6154,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R Z3316 u120 120),Z6880,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4700 u120 120),Z7768,(R Z692 u30 30)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5412 u86 86) u120 120),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2668 u36 36),(R Z6323 u104 104),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3587,Z7010,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3831,(R Z7195 u104 104),(R u65 Z66 65)⟩,⟨(R Z938 u20 20),(R (R Z4904 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u38 Z2046 38),(R Z5846 u106 106),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R Z2991 u26 26),(R Z6603 u104 104),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4122 u20 20) u84 84),(R Z7402 u88 88),(R u15 Z305 15)⟩,⟨(R Z1260 u26 26),Z5121,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2338,Z6056,Z2338,Z2338⟩,⟨(R u94 Z3213 94),Z6739,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u15 Z531 15),Z4364,Z7609,(R u15 Z531 15)⟩,⟨Z1447,(R (R Z5290 u20 20) u84 84),Z1447,Z1447⟩,⟨(R u113 Z2530 113),Z6182,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3392,Z6907,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z727 15),Z4747,Z7814,(R u15 Z727 15)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5490 u106 106),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u113 Z2738 113),(R Z6386 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3639,Z7035,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3874,(R Z7220 u104 104),(R u65 Z127 65)⟩,⟨Z1063,(R (R Z4936 u20 20) u84 84),Z1063,Z1063⟩,⟨(R Z2134 u106 106),(R Z5869 u120 120),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3051 127),(R Z6639 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z356,(R (R (R Z4191 u20 20) u84 84) u86 86),(R (R Z7494 u88 88) u104 104),Z356⟩,⟨(R u94 (R u90 Z1325 90) 94),Z5181,(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R u38 Z2357 38),Z6093,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3242 63),(R Z6779 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4524,Z7650,(R Z588 u44 44)⟩,⟨(R u94 (R u90 Z1538 90) 94),(R (R (R Z5307 u20 20) u84 84) u120 120),(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u49 Z2547 49),Z6226,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3456,(R Z6946 u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z4777 u20 20) u84 84) u106 106),Z7849,(R u79 Z749 79)⟩,⟨(R Z1922 u102 102),Z5630,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6434,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3684,(R Z7085 u88 88),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,Z7131,(R u65 Z20 65)⟩,⟨(R u79 Z786 79),(R Z4835 u120 120),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1943 38),(R (R Z5735 u106 106) u120 120),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2876,Z6539,Z2876,Z2876⟩⟩,⟨⟨(R u1 Z200 1),Z4000,(R Z7274 u104 104),(R u1 Z200 1)⟩,⟨Z1130,Z5034,Z1130,Z1130⟩,⟨(R u108 Z2217 108),Z5963,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3111 108),Z6695,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4243 u20 20) u84 84) u120 120),(R Z7537 u88 88),(R u1 Z426 1)⟩,⟨Z1375,(R (R Z5210 u20 20) u84 84),Z1375,Z1375⟩,⟨(R (R Z2400 u102 102) u106 106),Z6132,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3269 63),Z6860,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4658 u106 106),Z7746,(R u79 Z645 79)⟩,⟨(R Z1657 u88 88),(R (R Z5366 u86 86) u106 106),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2598 49),Z6280,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3536,Z6980,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3773,Z7169,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4886 u106 106) u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2025 u104 104),Z5824,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2955 113),Z6572,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u38 Z263 38),(R Z4060 u86 86),(R Z7314 u88 88),(R u38 Z263 38)⟩,⟨Z1191,(R (R (R Z5066 u20 20) u84 84) u106 106),Z1191,Z1191⟩,⟨(R u108 (R u100 Z2288 100) 108),Z6027,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u127 Z3164 127),Z6719,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4302 u86 86) u120 120),(R Z7563 u88 88),(R Z483 u26 26)⟩,⟨(R (R Z1415 u20 20) u26 26),(R (R Z5256 u20 20) u84 84),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u108 Z2492 108),Z6159,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3320,Z6884,Z3320,Z3320⟩⟩,⟨⟨(R Z696 u30 30),Z4716,(R Z7780 u104 104),(R Z696 u30 30)⟩,⟨(R Z1787 u36 36),(R Z5417 u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6344,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3596,(R Z7016 u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3847,(R Z7202 u88 88),(R u65 Z70 65)⟩,⟨Z960,Z4917,Z960,Z960⟩,⟨Z2084,(R (R Z5851 u106 106) u120 120),Z2084,Z2084⟩,⟨Z3002,Z6615,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z317 15),Z4132,(R Z7408 u88 88),(R u15 Z317 15)⟩,⟨(R u90 Z1268 90),Z5142,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2344,Z6066,Z2344,Z2344⟩,⟨(R u94 Z3218 94),Z6744,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u79 Z545 79),Z4440,(R Z7615 u104 104),(R u79 Z545 79)⟩,⟨(R Z1471 u30 30),(R (R (R (R Z5295 u20 20) u84 84) u106 106) u120 120),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2534 113),Z6199,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3412,Z6914,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4751 u20 20) u84 84),(R Z7820 u104 104),(R u15 Z732 15)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5503 u120 120),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u113 Z2745 113),(R Z6391 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3645,Z7041,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z141,Z3879,Z7228,Z141⟩,⟨(R Z1072 u86 86),(R (R Z4949 u86 86) u120 120),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2143,Z5887,Z2143,Z2143⟩,⟨(R u127 Z3062 127),(R Z6644 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z372,(R (R Z4202 u20 20) u84 84),(R Z7502 u88 88),Z372⟩,⟨(R u90 Z1329 90),Z5186,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2361,Z6099,Z2361,Z2361⟩,⟨(R u127 Z3250 127),(R Z6794 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u108 Z595 108),Z4532,Z7659,(R u108 Z595 108)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R (R (R Z5311 u20 20) u84 84) u120 120),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u49 Z2551 49),Z6234,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3464,(R Z6951 u88 88),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4783 u20 20) u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1927 38),Z5642,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u63 Z2811 63),Z6444,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3691,(R Z7089 u88 88),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3739,Z7144,(R u65 Z24 65)⟩,⟨(R u79 Z790 79),Z4851,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u38 Z1949 38),(R Z5740 u120 120),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨Z2883,Z6547,Z2883,Z2883⟩⟩,⟨⟨(R u65 Z221 65),Z4028,Z7279,(R u65 Z221 65)⟩,⟨Z1168,Z5045,Z1168,Z1168⟩,⟨(R u108 Z2224 108),(R Z5975 u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3117 108),Z6700,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4250 u20 20) u84 84),(R Z7543 u88 88),(R u65 Z441 65)⟩,⟨Z1383,(R (R Z5216 u20 20) u84 84),Z1383,Z1383⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6138,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3273 63),(R Z6865 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4672 u106 106),(R Z7752 u104 104),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5394 u86 86) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2622 113),Z6290,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3559,Z6997,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3799,(R Z7174 u88 88),(R u1 Z41 1)⟩,⟨(R (R Z886 u20 20) u26 26),Z4893,(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨(R u38 Z2032 38),(R Z5832 u120 120),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2965,Z6580,Z2965,Z2965⟩⟩,⟨⟨(R Z294 u86 86),Z4092,Z7331,(R Z294 u86 86)⟩,⟨Z1198,(R (R Z5071 u20 20) u84 84),Z1198,Z1198⟩,⟨Z2312,Z6034,Z2312,Z2312⟩,⟨Z3194,Z6728,Z3194,Z3194⟩⟩,⟨⟨Z496,Z4320,Z7577,Z496⟩,⟨(R u90 Z1423 90),(R (R Z5263 u20 20) u84 84),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u49 Z2511 49),Z6166,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3333,Z6897,Z3333,Z3333⟩⟩,⟨⟨(R u94 Z711 94),Z4732,(R Z7799 u104 104),(R u94 Z711 94)⟩,⟨(R u100 Z1797 100),(R Z5447 u106 106),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2700,(R Z6362 u88 88),Z2700,Z2700⟩,⟨Z3616,(R Z7021 u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3858,(R Z7207 u88 88),(R u1 Z92 1)⟩,⟨(R Z966 u84 84),(R (R (R Z4921 u20 20) u84 84) u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2107,Z5856,Z2107,Z2107⟩,⟨(R Z3012 u106 106),Z6620,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4164 u106 106),Z7432,(R u79 Z334 79)⟩,⟨(R u90 Z1317 90),Z5166,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2349,Z6072,Z2349,Z2349⟩,⟨(R u94 Z3222 94),Z6749,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u79 Z556 79),Z4456,Z7630,(R u79 Z556 79)⟩,⟨(R u94 Z1482 94),(R (R Z5299 u20 20) u84 84),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2538 113),(R Z6206 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3420,Z6929,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z741 15),(R Z4765 u120 120),(R Z7828 u104 104),(R u15 Z741 15)⟩,⟨Z1871,(R Z5591 u106 106),Z1871,Z1871⟩,⟨Z2768,Z6410,Z2768,Z2768⟩,⟨Z3661,Z7047,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3883,Z7234,(R Z163 u36 36)⟩,⟨Z1079,Z4955,Z1079,Z1079⟩,⟨Z2153,Z5907,Z2153,Z2153⟩,⟨Z3073,Z6658,Z3073,Z3073⟩⟩,⟨⟨Z390,(R (R Z4210 u20 20) u84 84),(R Z7508 u88 88),Z390⟩,⟨(R u94 (R u90 Z1333 90) 94),(R (R (R Z5195 u20 20) u84 84) u86 86),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u38 Z2365 38),Z6104,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3254 127),(R Z6802 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u108 Z604 108),Z4548,(R Z7667 u104 104),(R u108 Z604 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5319 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2571 113),Z6246,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3489,(R Z6956 u88 88),Z3489,Z3489⟩⟩,⟨⟨Z758,(R (R Z4792 u86 86) u106 106),Z758,Z758⟩,⟨(R u38 Z1931 38),(R Z5650 u120 120),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u63 Z2826 63),Z6460,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3699,(R Z7094 u88 88),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3759,(R Z7154 u104 104),(R u65 Z28 65)⟩,⟨(R u79 Z794 79),(R Z4856 u120 120),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1990,(R Z5747 u120 120),Z1990,Z1990⟩,⟨(R u49 Z2921 49),Z6556,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4038 u120 120),Z7290,(R u65 Z232 65)⟩,⟨(R Z1177 u88 88),(R Z5051 u120 120),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2274 108),Z5996,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3128 63),Z6707,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4271 u86 86),(R (R Z7549 u88 88) u104 104),(R u65 Z450 65)⟩,⟨Z1390,(R (R Z5221 u20 20) u84 84),Z1390,Z1390⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6144 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3294 127),Z6870,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z671,(R Z4684 u120 120),Z7758,Z671⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5402 u86 86) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2634 113),Z6302,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3575,Z7006,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3826,(R Z7188 u88 88),(R u1 Z45 1)⟩,⟨(R u90 Z910 90),Z4899,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z2039,(R Z5838 u106 106),Z2039,Z2039⟩,⟨Z2986,Z6595,Z2986,Z2986⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4108,(R Z7381 u104 104),(R (R Z298 u86 86) u102 102)⟩,⟨Z1247,(R (R Z5081 u86 86) u106 106),Z1247,Z1247⟩,⟨Z2326,(R Z6046 u88 88),Z2326,Z2326⟩,⟨(R Z3201 u30 30),Z6733,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z512,Z4348,(R Z7598 u104 104),Z512⟩,⟨(R u90 Z1432 90),(R (R Z5267 u20 20) u84 84),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u113 Z2526 113),Z6172,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3352,Z6901,Z3352,Z3352⟩⟩,⟨⟨(R u94 Z716 94),Z4738,Z7805,(R u94 Z716 94)⟩,⟨Z1817,Z5460,Z1817,Z1817⟩,⟨(R u113 Z2727 113),(R (R Z6373 u88 88) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3620,Z7031,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3864,(R Z7212 u88 88),(R u65 Z116 65)⟩,⟨Z1025,(R (R (R Z4930 u20 20) u84 84) u106 106),Z1025,Z1025⟩,⟨Z2122,Z5862,Z2122,Z2122⟩,⟨(R u63 Z3037 63),Z6626,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4180 u120 120),(R Z7471 u104 104),(R u79 Z343 79)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R Z5177 u106 106),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u38 Z2353 38),Z6087,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3235 63),Z6760,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z567,Z4472,(R Z7645 u104 104),Z567⟩,⟨(R u94 Z1530 94),(R (R Z5303 u20 20) u84 84),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2543 49),Z6218,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3451,Z6934,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4771 u20 20) u84 84),(R Z7832 u104 104),(R u79 Z745 79)⟩,⟨Z1912,Z5604,Z1912,Z1912⟩,⟨(R (R Z2800 u102 102) u120 120),Z6418,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3672,(R Z7054 u88 88),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R (R Z3907 u20 20) u84 84),Z7251,(R (R Z167 u20 20) u36 36)⟩,⟨Z1086,(R Z4988 u120 120),Z1086,Z1086⟩,⟨(R Z2158 u44 44),Z5931,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3086,Z6667,Z3086,Z3086⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R (R Z4228 u20 20) u84 84) u106 106),(R (R Z7524 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1343,(R (R (R (R Z5201 u20 20) u84 84) u86 86) u106 106),Z1343,Z1343⟩,⟨Z2377,(R Z6114 u88 88),Z2377,Z2377⟩,⟨(R u127 Z3259 127),(R Z6811 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u108 Z611 108),Z4632,Z7677,(R u108 Z611 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5340 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2575 113),Z6258,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3496,Z6969,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z762 15),Z4802,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1935 38),Z5661,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u127 Z2850 127),Z6478,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3706,Z7108,Z3706,Z3706⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3721,Z7115,(R u1 Z9 1)⟩,⟨(R u15 Z767 15),Z4827,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1940 38),Z5728,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2871,Z6535,Z2871,Z2871⟩⟩,⟨⟨(R u100 Z185 100),(R Z3986 u86 86),Z7269,(R u100 Z185 100)⟩,⟨(R Z1097 u30 30),Z5030,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2211 u44 44),Z5957,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u108 Z3105 108),Z6691,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4238 u20 20) u84 84),(R Z7530 u88 88),(R u1 Z414 1)⟩,⟨Z1366,(R (R (R Z5206 u20 20) u84 84) u86 86),Z1366,Z1366⟩,⟨(R (R Z2396 u102 102) u106 106),Z6122,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3266 63),Z6852,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4644,Z7742,(R u15 Z630 15)⟩,⟨Z1631,(R Z5352 u86 86),Z1631,Z1631⟩,⟨(R u49 Z2595 49),Z6270,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3527,(R Z6975 u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3764,Z7161,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4881,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2019,(R Z5819 u106 106),Z2019,Z2019⟩,⟨(R u113 Z2947 113),Z6566,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u38 Z251 38),(R (R Z4054 u20 20) u84 84),(R Z7311 u88 88),(R u38 Z251 38)⟩,⟨Z1185,(R (R Z5058 u20 20) u84 84),Z1185,Z1185⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6019,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u127 Z3153 127),Z6714,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z463,(R Z4296 u86 86),(R Z7556 u88 88),Z463⟩,⟨Z1401,(R (R Z5247 u20 20) u84 84),Z1401,Z1401⟩,⟨(R Z2477 u44 44),Z6155,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3317,Z6881,Z3317,Z3317⟩⟩,⟨⟨Z693,Z4704,(R Z7776 u104 104),Z693⟩,⟨Z1765,(R Z5414 u86 86),Z1765,Z1765⟩,⟨(R (R Z2670 u20 20) u36 36),Z6334,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3589,Z7012,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3832,Z7199,(R u65 Z67 65)⟩,⟨(R Z939 u20 20),Z4908,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2050,(R (R Z5847 u106 106) u120 120),Z2050,Z2050⟩,⟨Z2992,(R Z6604 u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4124 u20 20) u84 84),(R Z7403 u88 88),(R u15 Z308 15)⟩,⟨(R u90 Z1262 90),(R Z5124 u120 120),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2340,Z6062,Z2340,Z2340⟩,⟨Z3214,Z6740,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z539 79),Z4368,Z7611,(R u79 Z539 79)⟩,⟨Z1464,(R (R (R Z5292 u20 20) u84 84) u106 106),Z1464,Z1464⟩,⟨(R u113 Z2531 113),Z6186,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3395,Z6908,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z728 15),(R Z4748 u120 120),Z7816,(R u15 Z728 15)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R Z5491 u106 106) u120 120),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u113 Z2739 113),(R Z6387 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3641,Z7036,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3875,Z7223,(R u65 Z128 65)⟩,⟨Z1064,(R Z4937 u86 86),Z1064,Z1064⟩,⟨Z2135,(R Z5870 u120 120),Z2135,Z2135⟩,⟨(R u127 Z3056 127),(R Z6640 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z365,(R (R (R Z4192 u20 20) u84 84) u86 86),(R Z7498 u88 88),Z365⟩,⟨(R u94 (R u90 Z1326 90) 94),Z5182,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2358,Z6095,Z2358,Z2358⟩,⟨(R u63 Z3247 63),Z6785,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4527 u106 106),Z7651,(R Z590 u44 44)⟩,⟨(R u94 (R u90 Z1539 90) 94),(R (R Z5308 u20 20) u84 84),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u49 Z2548 49),Z6227,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3458,(R Z6947 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4780 u20 20) u84 84),Z7851,(R u79 Z750 79)⟩,⟨Z1923,(R Z5634 u106 106),Z1923,Z1923⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),Z6436,(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩,⟨Z3686,(R Z7086 u88 88),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,Z7133,(R u65 Z21 65)⟩,⟨(R u79 Z787 79),Z4836,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u38 Z1944 38),(R Z5736 u106 106),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2878,Z6540,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z201 1),Z4008,(R Z7275 u104 104),(R u1 Z201 1)⟩,⟨Z1141,(R Z5038 u106 106),Z1141,Z1141⟩,⟨(R u108 Z2218 108),Z5966,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3113 108),Z6696,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4244 u20 20) u84 84) u120 120),(R Z7538 u88 88),(R u65 Z434 65)⟩,⟨Z1376,(R (R Z5211 u20 20) u84 84),Z1376,Z1376⟩,⟨Z2401,Z6134,Z2401,Z2401⟩,⟨(R u63 Z3270 63),Z6861,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4660 u106 106),(R Z7748 u104 104),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5370 u86 86) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2607 49),Z6282,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3547,Z6993,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3774,Z7170,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4889,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2027 u104 104),Z5826,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2956 113),(R Z6575 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u38 Z267 38),Z4064,(R Z7316 u88 88),(R u38 Z267 38)⟩,⟨Z1192,(R (R Z5067 u20 20) u84 84),Z1192,Z1192⟩,⟨(R u108 (R Z2291 u106 106) 108),Z6030,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R u127 Z3166 127),Z6722,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4306 u86 86),(R Z7564 u88 88),(R Z484 u26 26)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z5260 u20 20) u84 84),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u108 Z2493 108),Z6162,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3324,Z6886,Z3324,Z3324⟩⟩,⟨⟨(R Z697 u30 30),Z4720,(R Z7781 u104 104),(R Z697 u30 30)⟩,⟨(R Z1788 u36 36),Z5432,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2681 100),Z6346,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3613,(R Z7018 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3848,(R Z7203 u88 88),(R u65 Z71 65)⟩,⟨Z961,(R Z4918 u120 120),Z961,Z961⟩,⟨Z2087,Z5853,Z2087,Z2087⟩,⟨(R u90 Z3004 90),Z6616,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u15 Z320 15),Z4140,(R Z7409 u88 88),(R u15 Z320 15)⟩,⟨Z1273,Z5144,Z1273,Z1273⟩,⟨Z2345,Z6067,Z2345,Z2345⟩,⟨(R u94 Z3219 94),Z6745,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4444 u106 106),(R Z7617 u104 104),(R u79 Z550 79)⟩,⟨(R u94 Z1478 94),(R (R (R Z5296 u20 20) u84 84) u106 106),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2535 113),Z6200,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3413,Z6915,Z3413,Z3413⟩⟩,⟨⟨(R u15 Z734 15),Z4755,(R Z7821 u104 104),(R u15 Z734 15)⟩,⟨(R u100 Z1860 100),(R Z5506 u120 120),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2753,(R Z6394 u88 88),Z2753,Z2753⟩,⟨Z3647,Z7043,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z146,Z3880,Z7229,Z146⟩,⟨(R Z1074 u86 86),(R Z4950 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2144,Z5890,Z2144,Z2144⟩,⟨(R u127 Z3063 127),(R Z6647 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z377,(R (R Z4204 u20 20) u84 84),(R Z7503 u88 88),Z377⟩,⟨(R u90 Z1330 90),(R Z5187 u120 120),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u38 Z2362 38),Z6100,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3251 127),(R Z6796 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z599,Z4536,(R Z7660 u104 104),Z599⟩,⟨Z1553,(R (R Z5312 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u113 Z2568 113),(R Z6238 u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3465,(R (R Z6952 u88 88) u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z754 79),(R Z4784 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1928 38),Z5643,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u63 Z2814 63),Z6446,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3694,(R Z7091 u88 88),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3741,Z7146,(R u65 Z25 65)⟩,⟨(R u79 Z791 79),(R Z4852 u106 106),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u38 Z1950 38),Z5742,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨Z2884,Z6548,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z225 65),Z4032,Z7282,(R u65 Z225 65)⟩,⟨Z1171,Z5046,Z1171,Z1171⟩,⟨Z2229,Z5982,Z2229,Z2229⟩,⟨Z3119,Z6703,Z3119,Z3119⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4252 u20 20) u84 84),(R Z7544 u88 88),(R u65 Z446 65)⟩,⟨Z1387,(R (R Z5218 u20 20) u84 84),Z1387,Z1387⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6139,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3274 63),(R Z6866 u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4676,Z7755,(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5398 u86 86) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2624 113),Z6292,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3560,Z6998,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3800,Z7176,(R u1 Z42 1)⟩,⟨(R Z887 u20 20),Z4894,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u38 Z2033 38),Z5833,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2966,Z6587,Z2966,Z2966⟩⟩,⟨⟨(R Z295 u102 102),Z4098,Z7341,(R Z295 u102 102)⟩,⟨Z1202,(R (R Z5072 u20 20) u84 84),Z1202,Z1202⟩,⟨Z2317,Z6035,Z2317,Z2317⟩,⟨Z3198,Z6729,Z3198,Z3198⟩⟩,⟨⟨(R u90 Z497 90),Z4328,(R Z7590 u104 104),(R u90 Z497 90)⟩,⟨(R u90 Z1424 90),(R (R Z5264 u20 20) u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u49 Z2515 49),Z6167,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3335,Z6898,Z3335,Z3335⟩⟩,⟨⟨Z712,Z4733,(R Z7800 u104 104),Z712⟩,⟨(R u100 Z1798 100),Z5456,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2706 49),(R Z6363 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3617,Z7023,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3860,(R (R Z7208 u88 88) u104 104),(R u1 Z101 1)⟩,⟨(R Z967 u84 84),(R (R Z4922 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2108,(R Z5857 u120 120),Z2108,Z2108⟩,⟨(R u63 Z3023 63),Z6622,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4172,Z7451,(R u79 Z335 79)⟩,⟨(R u90 Z1318 90),Z5168,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u38 Z2350 38),(R Z6075 u104 104),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u94 Z3223 94),(R Z6750 u88 88),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4460 u120 120),Z7631,(R u79 Z557 79)⟩,⟨Z1499,(R (R (R Z5300 u20 20) u84 84) u120 120),Z1499,Z1499⟩,⟨(R u113 Z2540 113),(R Z6207 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3432,Z6930,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z742 79),Z4766,(R Z7829 u104 104),(R u79 Z742 79)⟩,⟨(R u38 Z1873 38),(R Z5595 u120 120),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u38 Z2769 38),Z6411,(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3663,Z7049,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3884,Z7235,(R (R Z164 u20 20) u36 36)⟩,⟨Z1080,Z4964,Z1080,Z1080⟩,⟨Z2154,Z5915,Z2154,Z2154⟩,⟨Z3075,Z6659,Z3075,Z3075⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4212 u20 20) u84 84),(R Z7509 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1334 90),(R (R (R Z5196 u20 20) u84 84) u86 86),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u38 Z2366 38),Z6106,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3256 127),(R Z6803 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u108 Z606 108),Z4552,(R Z7669 u104 104),(R u108 Z606 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5320 u86 86) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2572 113),Z6248,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3491,(R Z6957 u88 88),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z759 15),(R Z4795 u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1932 38),(R Z5651 u120 120),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u127 Z2846 127),(R Z6466 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3701,(R Z7100 u104 104),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3760,(R Z7155 u104 104),(R u65 Z29 65)⟩,⟨Z811,Z4857,Z811,Z811⟩,⟨Z2001,Z5748,Z2001,Z2001⟩,⟨(R u49 Z2932 49),Z6559,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4040 u120 120),Z7292,(R u65 Z233 65)⟩,⟨(R Z1179 u88 88),Z5052,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2275 108),(R Z6003 u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u63 Z3137 63),Z6710,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4272 u86 86),(R (R Z7550 u88 88) u104 104),(R u65 Z452 65)⟩,⟨Z1392,(R (R Z5236 u20 20) u84 84),Z1392,Z1392⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6146,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3296 127),Z6873,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z676,Z4688,Z7764,Z676⟩,⟨Z1712,(R (R Z5405 u86 86) u120 120),Z1712,Z1712⟩,⟨(R u113 Z2635 113),Z6310,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3578,Z7007,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3827,Z7189,(R u65 Z62 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4901 u120 120),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z2040,(R Z5839 u106 106),Z2040,Z2040⟩,⟨(R Z2987 u26 26),Z6596,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4112 u120 120),(R Z7398 u88 88),(R (R Z299 u86 86) u102 102)⟩,⟨Z1248,Z5094,Z1248,Z1248⟩,⟨Z2328,(R Z6048 u88 88),Z2328,Z2328⟩,⟨(R Z3203 u30 30),(R Z6734 u88 88),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u15 Z518 15),Z4352,Z7601,(R u15 Z518 15)⟩,⟨(R u90 Z1433 90),(R (R (R Z5285 u20 20) u84 84) u106 106),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u113 Z2527 113),Z6174,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3355,Z6902,Z3355,Z3355⟩⟩,⟨⟨(R u94 Z717 94),Z4739,Z7807,(R u94 Z717 94)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5461 u120 120),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u113 Z2731 113),(R (R Z6374 u88 88) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3632,Z7032,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3866,(R Z7213 u88 88),(R u65 Z117 65)⟩,⟨Z1037,(R (R Z4933 u20 20) u84 84),Z1037,Z1037⟩,⟨(R Z2130 u106 106),(R Z5863 u120 120),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3045 127),Z6627,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4184,(R Z7472 u104 104),(R u79 Z344 79)⟩,⟨(R u90 Z1322 90),Z5178,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2354,Z6088,Z2354,Z2354⟩,⟨(R u63 Z3238 63),Z6762,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z576,(R Z4488 u106 106),Z7646,Z576⟩,⟨(R u94 (R u90 Z1532 90) 94),(R (R (R Z5304 u20 20) u84 84) u120 120),(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u49 Z2544 49),Z6219,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3452,(R Z6939 u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4772 u20 20) u84 84),Z7838,(R u79 Z746 79)⟩,⟨(R Z1918 u102 102),(R Z5605 u120 120),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2801 u86 86) u120 120),(R Z6422 u104 104),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,⟨Z3680,(R Z7068 u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z172,Z3976,Z7253,Z172⟩,⟨Z1088,Z4991,Z1088,Z1088⟩,⟨(R Z2159 u44 44),Z5943,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3093,Z6668,Z3093,Z3093⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4230 u20 20) u84 84),(R Z7525 u88 88),(R (R Z404 u88 88) u104 104)⟩,⟨Z1344,(R (R (R Z5202 u20 20) u84 84) u86 86),Z1344,Z1344⟩,⟨Z2378,(R Z6115 u88 88),Z2378,Z2378⟩,⟨(R u127 Z3260 127),Z6817,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z612,Z4634,Z7683,Z612⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5341 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2576 113),Z6260,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3498,Z6970,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z763 15),Z4807,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1936 38),Z5683,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u127 Z2852 127),Z6482,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3710,Z7109,Z3710,Z3710⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31125 ok31125)
