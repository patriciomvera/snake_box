import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s29880 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260741) (lf 57349) (lf 57349)) (node (lf 720662262378037388) (lf 8855401004873196158992) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12027736550504854511682) (lf 8265123235300205346880) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 111225898279995991999184976) (lf 1062924286098276360) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 92918464454791) (lf 3539313) (lf 92918464454791) (lf 92918464454791)) (node (lf 127005338443943) (lf 138548666662936) (lf 127005338443943) (lf 127005338443943)) (node (lf 133605092909203) (lf 1004393985764278284) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528440393833) (lf 1098959680724140052) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 9346855575561) (lf 10469531676) (lf 9346855575561) (lf 9346855575561)) (node (lf 12282388627) (lf 864786797241565230) (lf 12282388627) (lf 12282388627)) (node (lf 794719) (lf 1004396186532397094) (lf 794719) (lf 794719)) (node (lf 974959) (lf 801731997163995174) (lf 974959) (lf 974959))) (node (node (lf 5838921751) (lf 1135030262339436640) (lf 5838921751) (lf 5838921751)) (node (lf 136901614182553) (lf 119858445107246) (lf 136901614182553) (lf 136901614182553)) (node (lf 16577781927) (lf 1004411581708681284) (lf 16577781927) (lf 16577781927)) (node (lf 3375385) (lf 882806686598266936) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1597575) (lf 3178833) (lf 1597575) (lf 1597575)) (node (lf 1564827) (lf 9297861658262689251352) (lf 1564827) (lf 1564827)) (node (lf 1663051) (lf 136353804124246) (lf 1663051) (lf 1663051)) (node (lf 16846332147) (lf 882782497342259212) (lf 16846332147) (lf 16846332147))) (node (node (lf 1812045835) (lf 3359103) (lf 1812045835) (lf 1812045835)) (node (lf 101166412513416) (lf 837761900137103388) (lf 101166412513416) (lf 101166412513416)) (node (lf 1098999269451923604) (lf 1004400583371014164) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 140754200477880) (lf 4026925092) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 87970662170764) (lf 878307492130979886) (lf 87970662170764) (lf 87970662170764)) (node (lf 16376070292) (lf 1080966176425508922) (lf 16376070292) (lf 16376070292)) (node (lf 843877) (lf 1004418176765280294) (lf 843877) (lf 843877)) (node (lf 1958079) (lf 882798992432857130) (lf 1958079) (lf 1958079))) (node (node (lf 3825410069) (lf 85771570872336) (lf 3825410069) (lf 3825410069)) (node (lf 1126004372998078634) (lf 102266795671606) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7181262891) (lf 1004413780866187334) (lf 7181262891) (lf 7181262891)) (node (lf 3326245) (lf 1062950674377605176) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9463472261) (lf 3359067) (lf 9463472261) (lf 9463472261)) (node (lf 4362346513) (lf 95667712540696) (lf 4362346513) (lf 4362346513)) (node (lf 100949364644899552838074382) (lf 8265123242996786741326) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16712114419) (lf 81367887282196) (lf 16712114419) (lf 16712114419))) (node (node (lf 15944059559947) (lf 1008913528579162128) (lf 15944059559947) (lf 15944059559947)) (node (lf 1933482) (lf 9297942725255005323292) (lf 1933482) (lf 1933482)) (node (lf 1794139) (lf 4228251684) (lf 1794139) (lf 1794139)) (node (lf 16846250203) (lf 990893079265738788) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161240211) (lf 927843788759089210) (lf 14161240211) (lf 14161240211)) (node (lf 100617327796375) (lf 16912810108) (lf 100617327796375) (lf 100617327796375)) (node (lf 1892515) (lf 6375833648) (lf 1892515) (lf 1892515)) (node (lf 17249050817) (lf 5369200688) (lf 17249050817) (lf 17249050817))) (node (node (lf 1269787) (lf 95667175669776) (lf 1269787) (lf 1269787)) (node (lf 1564855) (lf 9298276005921082507318) (lf 1564855) (lf 1564855)) (node (lf 1639378441399517284) (lf 1099000918181838922) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3326257) (lf 909834883848290372) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13355786375) (lf 3342691) (lf 13355786375) (lf 13355786375)) (node (lf 352291) (lf 8855274908481676066840) (lf 352291) (lf 352291)) (node (lf 1513271052884099088) (lf 1004384089891045384) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 8121147479) (lf 891794094777925652) (lf 8121147479) (lf 8121147479))) (node (node (lf 3154255887) (lf 878307490654584856) (lf 3154255887) (lf 3154255887)) (node (lf 1071961176664260750) (lf 119857237147676) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53332555816989) (lf 115461539381284) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852565098911132447113276) (lf 111057654333476) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10537312403) (lf 1135012667535679552) (lf 10537312403) (lf 10537312403)) (node (lf 12416639129) (lf 7084369475098456277038) (lf 12416639129) (lf 12416639129)) (node (lf 7852564549) (lf 891810589130145842) (lf 7852564549) (lf 7852564549)) (node (lf 3211529) (lf 115454224498736) (lf 3211529) (lf 3211529))) (node (node (lf 15944730714125) (lf 7600923328666862616592) (lf 15944730714125) (lf 15944730714125)) (node (lf 614467) (lf 9298167921729048674362) (lf 614467) (lf 614467)) (node (lf 16175194287) (lf 134148204068959) (lf 16175194287) (lf 16175194287)) (lf 3391803)))) (node (node (node (node (lf 548869) (lf 3211591) (lf 548869) (lf 548869)) (node (lf 990878240020267148) (lf 9150593946049359642640) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15503843527) (lf 9150666030031676768320) (lf 15503843527) (lf 15503843527)) (node (lf 140753663541484) (lf 828737102253850632) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11342520455) (lf 3277173) (lf 11342520455) (lf 11342520455)) (node (lf 127005875364007) (lf 8855401009271242670104) (lf 127005875364007) (lf 127005875364007)) (node (lf 14832787605) (lf 891789698409218060) (lf 14832787605) (lf 14832787605)) (node (lf 8121147449) (lf 882796790993436708) (lf 8121147449) (lf 8121147449))) (node (node (lf 44531361882121) (lf 1116982328255512604) (lf 44531361882121) (lf 44531361882121)) (node (lf 16308920467) (lf 1080959579355742254) (lf 16308920467) (lf 16308920467)) (node (lf 1843423) (lf 1004400584578973734) (lf 1843423) (lf 1843423)) (node (lf 2105591) (lf 882796793409601574) (lf 2105591) (lf 2105591))) (node (node (lf 14429659287) (lf 756688309945827344) (lf 14429659287) (lf 14429659287)) (node (lf 67624059232307) (lf 138550143057966) (lf 67624059232307) (lf 67624059232307)) (node (lf 66528037642341) (lf 945863686705791044) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490077) (lf 1098979471933276216) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335443) (lf 3342673) (lf 1335443) (lf 1335443)) (node (lf 1826967) (lf 864783497632940056) (lf 1826967) (lf 1826967)) (node (lf 129207314800843) (lf 136354072559706) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846315699) (lf 828739301008605196) (lf 16846315699) (lf 16846315699))) (node (node (lf 5033517067) (lf 3506559) (lf 5033517067) (lf 5033517067)) (node (lf 10994736874783047434250) (lf 981877088213221404) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1108007568553951430) (lf 1004411578487455764) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389615723) (lf 5369102372) (lf 8389615723) (lf 8389615723))) (node (node (lf 1543675923) (lf 1008901984982138926) (lf 1543675923) (lf 1543675923)) (node (lf 65424767508519) (lf 927847087629516864) (lf 65424767508519) (lf 65424767508519)) (node (lf 942183) (lf 91266445205542) (lf 942183) (lf 942183)) (node (lf 8658067569) (lf 97861903990832) (lf 8658067569) (lf 8658067569))) (node (node (lf 101715094462613) (lf 783718703803252752) (lf 101715094462613) (lf 101715094462613)) (node (lf 35738222026781) (lf 8265006136212335362102) (lf 35738222026781) (lf 35738222026781)) (node (lf 15906726059) (lf 990900776048754758) (lf 15906726059) (lf 15906726059)) (node (lf 3309863) (lf 107759119401020) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221601413) (lf 3244381) (lf 13221601413) (lf 13221601413)) (node (lf 10805813393) (lf 8855220865286147522584) (lf 10805813393) (lf 10805813393)) (node (lf 131405532684431) (lf 9150566962934502342742) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104933028069) (lf 765693304540315668) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1206980094371930122) (lf 1134996725959720976) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1433647) (lf 7084387479601361141788) (lf 1433647) (lf 1433647)) (node (lf 121510733439179) (lf 122607492284452) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727732084845) (lf 5369200676) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 15944596496403) (lf 1116994973108994106) (lf 15944596496403) (lf 15944596496403)) (node (lf 9076653869361651925142) (lf 1080981569588297814) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990851) (lf 5369225264) (lf 1990851) (lf 1990851)) (node (lf 17248952545) (lf 129749620326448) (lf 17248952545) (lf 17248952545))) (node (node (lf 6107127827) (lf 7084369458605781860368) (lf 6107127827) (lf 6107127827)) (node (lf 70922862534705) (lf 8855301948771138011194) (lf 70922862534705) (lf 70922862534705)) (node (lf 16175177957) (lf 6980100176) (lf 16175177957) (lf 16175177957)) (node (lf 3277107) (lf 1062957271447371844) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13355901063) (lf 3260777) (lf 13355901063) (lf 13355901063)) (node (lf 1466531) (lf 7600923333064909127704) (lf 1466531) (lf 1466531)) (node (lf 50033618214931) (lf 1004411577682149384) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986667575) (lf 990873288056471572) (lf 7986667575) (lf 7986667575))) (node (node (lf 5301985295) (lf 13087473688) (lf 5301985295) (lf 5301985295)) (node (lf 62126769446959) (lf 138548935098396) (lf 62126769446959) (lf 62126769446959)) (node (lf 15101305051) (lf 120952655151140) (lf 15101305051) (lf 15101305051)) (node (lf 141304224653533) (lf 129749620490276) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10537345173) (lf 16107462768) (lf 10537345173) (lf 10537345173)) (node (lf 101717107875993) (lf 102266258800686) (lf 101717107875993) (lf 101717107875993)) (node (lf 15906676933) (lf 1099000916571226162) (lf 15906676933) (lf 15906676933)) (node (lf 3244301) (lf 134148203872304) (lf 3244301) (lf 3244301))) (node (node (lf 51129237020685) (lf 9150449830861283524624) (lf 51129237020685) (lf 51129237020685)) (node (lf 1663171) (lf 117660629778496) (lf 1663171) (lf 1663171)) (node (lf 16040911023) (lf 666607514862911496) (lf 16040911023) (lf 16040911023)) (lf 3277117)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162443) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 86441664369572614215221262) (lf 6420169582758764707864) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15503777927) (lf 119860592590926) (lf 15503777927) (lf 15503777927)) (node (lf 17181843694) (lf 990866690986868744) (lf 17181843694) (lf 17181843694))) (node (node (lf 10268778629) (lf 3449251) (lf 10268778629) (lf 10268778629)) (node (lf 8486285992611741450374) (lf 9298140881439586730008) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16443482309) (lf 122604942589964) (lf 16443482309) (lf 16443482309)) (node (lf 8658034793) (lf 93461709930532) (lf 8658034793) (lf 8658034793))) (node (node (lf 82209907356971112272592904) (lf 107215269986368) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12416606357) (lf 864791195288076342) (lf 12416606357) (lf 12416606357)) (node (lf 1843297) (lf 122606687060006) (lf 1843297) (lf 1843297)) (node (lf 2056439) (lf 882798990016774186) (lf 2056439) (lf 2056439))) (node (node (lf 14429642887) (lf 7084234350616960499728) (lf 14429642887) (lf 14429642887)) (node (lf 67623924949035) (lf 8855401021365870575662) (lf 67623924949035) (lf 67623924949035)) (node (lf 1621361843598311524) (lf 107759119401023) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3440927) (lf 8117450199120411656248) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483101701) (lf 3277139) (lf 2483101701) (lf 2483101701)) (node (lf 1318945) (lf 981877087944785944) (lf 1318945) (lf 1318945)) (node (lf 981897982089117834) (lf 138553498501216) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13724936103172250681444) (lf 1062926485121531916) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13624254603) (lf 734172510832263184) (lf 13624254603) (lf 13624254603)) (node (lf 15772016811) (lf 1134999475544096796) (lf 15772016811) (lf 15772016811)) (node (lf 9076798001593970114710) (lf 1004423673115541524) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255332411) (lf 134148203610148) (lf 8255332411) (lf 8255332411))) (node (node (lf 5570453523) (lf 12215148598) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407855654) (lf 1116998271979421760) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 106994141370981130044981282) (lf 1098983323579875366) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034785) (lf 882806686598234160) (lf 8658034785) (lf 8658034785))) (node (node (lf 101715094446217) (lf 963862688898400272) (lf 101715094446217) (lf 101715094446217)) (node (lf 1423172670715281436) (lf 123157516910646) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 15772246187) (lf 1062958370959122502) (lf 15772246187) (lf 15772246187)) (node (lf 3309867) (lf 111056043720764) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1006706695) (lf 3440993) (lf 1006706695) (lf 1006706695)) (node (lf 12953329817) (lf 7084369463003828371480) (lf 12953329817) (lf 12953329817)) (node (lf 1071978770998018190) (lf 9298276023513268551766) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16712114405) (lf 882786895388868628) (lf 16712114405) (lf 16712114405))) (node (node (lf 10537246859) (lf 783709901133471768) (lf 10537246859) (lf 10537246859)) (node (lf 25841409253391) (lf 9150422815860589019164) (lf 25841409253391) (lf 25841409253391)) (node (lf 120410684874907) (lf 107764957872164) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329366109) (lf 909834881834975268) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1243008891927830546) (lf 12885450816) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 35737953558553) (lf 1135026964140097626) (lf 35737953558553) (lf 35737953558553)) (node (lf 1876069) (lf 120959097602096) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 107757508788272) (lf 3162371) (lf 3162371))) (node (node (lf 12550643867) (lf 9150404794865009737744) (lf 12550643867) (lf 12550643867)) (node (lf 96718788228421268019740704) (lf 117660227125306) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1957999) (lf 1004423677276291154) (lf 1957999) (lf 1957999)) (node (lf 3408183) (lf 1098986069003403332) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13745036271623) (lf 3195245) (lf 13745036271623) (lf 13745036271623)) (node (lf 1315106069256880132) (lf 9150449835259330035736) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12470512453668770955282) (lf 74773770788872) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712130743) (lf 882786897804951572) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892722831) (lf 1080953530968047640) (lf 13892722831) (lf 13892722831)) (node (lf 1369155863667154990) (lf 8265105201110486532124) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 14832853149) (lf 14966128676) (lf 14832853149) (lf 14832853149)) (node (lf 1153060609606975708) (lf 129749620686884) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10537312389) (lf 1080977171206242382) (lf 10537312389) (lf 10537312389)) (node (lf 12953526425) (lf 105564793733166) (lf 12953526425) (lf 12953526425)) (node (lf 7449944167) (lf 1004410481391730744) (lf 7449944167) (lf 7449944167)) (node (lf 3375377) (lf 129749620686896) (lf 3375377) (lf 3375377))) (node (node (lf 85837127537679366701088780) (lf 119856431841296) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 178125514752004) (lf 136352327729216) (lf 178125514752004) (lf 178125514752004)) (node (lf 62129856946281) (lf 8707529810309797806088) (lf 62129856946281) (lf 62129856946281)) (lf 3440961)))) (node (node (node (node (lf 1335429) (lf 3359055) (lf 1335429) (lf 1335429)) (node (lf 1564833) (lf 8043483061248158040088) (lf 1564833) (lf 1564833)) (node (lf 13289160840) (lf 138552290541646) (lf 13289160840) (lf 13289160840)) (node (lf 7852679251) (lf 666609713886167052) (lf 7852679251) (lf 7852679251))) (node (node (lf 11342651529) (lf 3375485) (lf 11342651529) (lf 11342651529)) (node (lf 101166412513416) (lf 9150666008041444212760) (lf 101166412513416) (lf 101166412513416)) (node (lf 134155184259268) (lf 1004393986301149204) (lf 134155184259268) (lf 134155184259268)) (node (lf 140754200477940) (lf 93465468026916) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 88520417976457) (lf 117659019796566) (lf 88520417976457) (lf 88520417976457)) (node (lf 12349489300) (lf 1116992774421282870) (lf 12349489300) (lf 12349489300)) (node (lf 123709958095008) (lf 1004413778718703654) (lf 123709958095008) (lf 123709958095008)) (node (lf 2023663) (lf 828755793951522858) (lf 2023663) (lf 2023663))) (node (node (lf 13745439023113) (lf 8855121781696298680336) (lf 13745439023113) (lf 13745439023113)) (node (lf 94905178124558541550600218) (lf 9298167915131978907694) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8255283307) (lf 1062957277017636932) (lf 8255283307) (lf 8255283307)) (node (lf 3195173) (lf 909828285167910968) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630618117) (lf 3211609) (lf 4630618117) (lf 4630618117)) (node (lf 6509830173) (lf 1134999475275661336) (lf 6509830173) (lf 6509830173)) (node (lf 1695823) (lf 8265105228598277226574) (lf 1695823) (lf 1695823)) (node (lf 1675407238955417700) (lf 882782499758440460) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 13624369291) (lf 878307490117713936) (lf 13624369291) (lf 13624369291)) (node (lf 129204361715851) (lf 7600842270470639566876) (lf 129204361715851) (lf 129204361715851)) (node (lf 8120967193) (lf 1099000914557960212) (lf 8120967193) (lf 8120967193)) (node (lf 16980599003) (lf 101159096746020) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161191059) (lf 1116992774085738550) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957911) (lf 14631108698) (lf 101717107957911) (lf 101717107957911)) (node (lf 1876131) (lf 122606955855914) (lf 1876131) (lf 1876131)) (node (lf 8657838145) (lf 1062950674377408560) (lf 8657838145) (lf 8657838145))) (node (node (lf 828750302635278484) (lf 1134999474738790416) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 516151) (lf 9150566945342316298294) (lf 516151) (lf 516151)) (node (lf 68727060930661) (lf 122609103142986) (lf 68727060930661) (lf 68727060930661)) (node (lf 3506479) (lf 134148203872316) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4765048839) (lf 3539297) (lf 4765048839) (lf 4765048839)) (node (lf 15101075617) (lf 9150404799263056248856) (lf 15101075617) (lf 15101075617)) (node (lf 62127843434513) (lf 9298276025712291807322) (lf 62127843434513) (lf 62127843434513)) (node (lf 2072821) (lf 1062930883168043028) (lf 2072821) (lf 2072821))) (node (node (lf 702640716170477700) (lf 837759151089598488) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 96218744414351) (lf 8855301932278463594524) (lf 96218744414351) (lf 96218744414351)) (node (lf 9224371956933029609626) (lf 111063492804644) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658419804) (lf 107759119400996) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 86321931657363) (lf 1080969474624847936) (lf 86321931657363) (lf 86321931657363)) (node (lf 1405158271937331224) (lf 1117024660258488432) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 7047258149) (lf 134148203995184) (lf 7047258149) (lf 7047258149)) (node (lf 3227907) (lf 1098986069003108400) (lf 3227907) (lf 3227907))) (node (node (lf 12550627467) (lf 7896044212248988041232) (lf 12550627467) (lf 12550627467)) (node (lf 140750441922720) (lf 138550948364346) (lf 140750441922720) (lf 140750441922720)) (node (lf 7449731119) (lf 1099000918718709842) (lf 7449731119) (lf 7449731119)) (node (lf 3522871) (lf 1099008059235991632) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1188963496369373188) (lf 3375473) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 10847144907794593103878) (lf 119856968712216) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16309248211) (lf 1004384090159480844) (lf 16309248211) (lf 16309248211)) (node (lf 16577781943) (lf 945837291111841812) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892706439) (lf 837759151358033948) (lf 13892706439) (lf 13892706439)) (node (lf 63225878437907) (lf 9298167905236374257692) (lf 63225878437907) (lf 63225878437907)) (node (lf 139103322218653) (lf 134153237332004) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056891) (lf 91263492030502) (lf 1056891) (lf 1056891))) (node (node (lf 3691192343) (lf 1117012567442522202) (lf 3691192343) (lf 3691192343)) (node (lf 16711622809) (lf 9150449847353957941294) (lf 16711622809) (lf 16711622809)) (node (lf 6912794663) (lf 1099000916973879352) (lf 6912794663) (lf 6912794663)) (node (lf 3178773) (lf 882803388868755506) (lf 3178773) (lf 3178773))) (node (node (lf 121506572230797) (lf 138548129792016) (lf 121506572230797) (lf 121506572230797)) (node (lf 1876165) (lf 9298086860234290741312) (lf 1876165) (lf 1876165)) (node (lf 62129722695761) (lf 74770817613832) (lf 62129722695761) (lf 62129722695761)) (lf 3547567))))) (node (node (node (node (node (lf 90117) (lf 3293509) (lf 90117) (lf 90117)) (node (lf 8117288054694580748428) (lf 9150548910053085855760) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12027736546106338197510) (lf 8855446067257749012544) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 111225898279995991999184944) (lf 7453286321284087955464) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 9731907719) (lf 3178869) (lf 9731907719) (lf 9731907719)) (node (lf 100616656707719) (lf 7896134288639582126104) (lf 100616656707719) (lf 100616656707719)) (node (lf 8929206034056095482002) (lf 105012756086796) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147509) (lf 1062930883168501780) (lf 8121147509) (lf 8121147509))) (node (node (lf 26939175854093) (lf 927831143905607708) (lf 26939175854093) (lf 26939175854093)) (node (lf 16308953267) (lf 11678318638) (lf 16308953267) (lf 16308953267)) (node (lf 778331) (lf 105014500917286) (lf 778331) (lf 778331)) (node (lf 974943) (lf 828753594928267302) (lf 974943) (lf 974943))) (node (node (lf 10268893331) (lf 1117024659922944112) (lf 10268893331) (lf 10268893331)) (node (lf 9150449853405433495704) (lf 123156980039726) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 15503777959) (lf 909834889686761540) (lf 15503777959) (lf 15503777959)) (node (lf 3424537) (lf 891813885987225656) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1204363) (lf 3211601) (lf 1204363) (lf 1204363)) (node (lf 1826971) (lf 783718704340123672) (lf 1826971) (lf 1826971)) (node (lf 58829979639883) (lf 138552827412566) (lf 58829979639883) (lf 58829979639883)) (node (lf 16443662547) (lf 76971182948364) (lf 16443662547) (lf 16443662547))) (node (node (lf 2885787659) (lf 3383707) (lf 2885787659) (lf 2885787659)) (node (lf 12349415560) (lf 864783497901375516) (lf 12349415560) (lf 12349415560)) (node (lf 134155184144532) (lf 122605479100436) (lf 134155184144532) (lf 134155184144532)) (node (lf 140754200461496) (lf 107756703318052) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 87970662170760) (lf 11677319203) (lf 87970662170760) (lf 87970662170760)) (node (lf 1499191) (lf 1116994973444538426) (lf 1499191) (lf 1499191)) (node (lf 876645) (lf 990896932522786854) (lf 876645) (lf 876645)) (node (lf 9445859000902036996286) (lf 8707746001783609655338) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 3825410057) (lf 7895909104260166680592) (lf 3825410057) (lf 3825410057)) (node (lf 1126004372998078618) (lf 8855274924974350483510) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16040960235) (lf 122608834707526) (lf 16040960235) (lf 16040960235)) (node (lf 3162407) (lf 1098979471933440056) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000343173) (lf 3391835) (lf 10000343173) (lf 10000343173)) (node (lf 6509830161) (lf 7600842268271616311320) (lf 6509830161) (lf 6509830161)) (node (lf 131405532717255) (lf 9150566958536455831630) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980549875) (lf 81369229459476) (lf 16980549875) (lf 16980549875))) (node (node (lf 15944059559941) (lf 1080953530431176720) (lf 15944059559941) (lf 15944059559941)) (node (lf 15839084684) (lf 7084369465202851627036) (lf 15839084684) (lf 15839084684)) (node (lf 51133398278219) (lf 12818186276) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250171) (lf 101162049536036) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161436819) (lf 981886984287633466) (lf 14161436819) (lf 14161436819)) (node (lf 135801968418983) (lf 1008919577503727694) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990891) (lf 107764957872176) (lf 1990891) (lf 1990891)) (node (lf 17249018097) (lf 115454224334896) (lf 17249018097) (lf 17249018097))) (node (node (lf 3959660571) (lf 7895990169053459496976) (lf 3959660571) (lf 3959660571)) (node (lf 1564847) (lf 105565599039546) (lf 1564847) (lf 1564847)) (node (lf 1639378441600868452) (lf 122609640030288) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3162419) (lf 945863679390908484) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208351879) (lf 3178857) (lf 11208351879) (lf 11208351879)) (node (lf 417827) (lf 9150422813661565763608) (lf 417827) (lf 417827)) (node (lf 1513271053890756624) (lf 1004393985495842824) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 8121147447) (lf 909808493555843092) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301739535) (lf 10200834072) (lf 5301739535) (lf 5301739535)) (node (lf 1071961176664227982) (lf 123155772080156) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 68725718605853) (lf 115455096930340) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792886373586534460) (lf 115454224498724) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1220755) (lf 14362632278) (lf 1220755) (lf 1220755)) (node (lf 16711622839) (lf 8264961095818015064110) (lf 16711622839) (lf 16711622839)) (node (lf 7852564517) (lf 1004411580500721714) (lf 7852564517) (lf 7852564517)) (node (lf 3227913) (lf 120952453726256) (lf 3227913) (lf 3227913))) (node (node (lf 33537051025429) (lf 7896071233846752313360) (lf 33537051025429) (lf 33537051025429)) (node (lf 680003) (lf 9298239979323086733370) (lf 680003) (lf 680003)) (node (lf 16040943823) (lf 134155384815720) (lf 16040943823) (lf 16040943823)) (lf 3440955)))) (node (node (node (node (lf 90119) (lf 3227975) (lf 90119) (lf 90119)) (node (lf 990879889489035404) (lf 9298167898639304491024) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13893165191) (lf 9298239982621621616704) (lf 13893165191) (lf 13893165191)) (node (lf 140753663541484) (lf 7231952413996934955016) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 84122371432581) (lf 3309941) (lf 84122371432581) (lf 84122371432581)) (node (lf 127005875298439) (lf 9150548914451132366872) (lf 127005875298439) (lf 127005875298439)) (node (lf 16443400389) (lf 1004411577950584844) (lf 16443400389) (lf 16443400389)) (node (lf 8121131113) (lf 91264834125860) (lf 8121131113) (lf 8121131113))) (node (node (lf 44533509398541) (lf 1134996726765027356) (lf 44533509398541) (lf 44533509398541)) (node (lf 133602945163411) (lf 1116988376374771758) (lf 133602945163411) (lf 133602945163411)) (node (lf 1827035) (lf 860288695038050342) (lf 1827035) (lf 1827035)) (node (lf 2105583) (lf 8707745999584586399782) (lf 2105583) (lf 2105583))) (node (node (lf 12282159251) (lf 6420151563962208682000) (lf 12282159251) (lf 12282159251)) (node (lf 33539064422427) (lf 8265069182209072152622) (lf 33539064422427) (lf 33539064422427)) (node (lf 13282196226605860044900) (lf 1004418178778546244) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522845) (lf 7453367412465659838520) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7158066364012550996100) (lf 3162451) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1564815) (lf 11275534360) (lf 1564815) (lf 1564815)) (node (lf 120410416439435) (lf 138553095848026) (lf 120410416439435) (lf 120410416439435)) (node (lf 16309182643) (lf 76969840869388) (lf 16309182643) (lf 16309182643))) (node (node (lf 9597722763) (lf 3539327) (lf 9597722763) (lf 9597722763)) (node (lf 10994736881380117200906) (lf 1008898685977493532) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 999917328870719638) (lf 1004413777510744084) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389615707) (lf 115454224236580) (lf 8389615707) (lf 8389615707))) (node (node (lf 1812111379) (lf 1008913530592428078) (lf 1812111379) (lf 1812111379)) (node (lf 30239992635415) (lf 963875884648546368) (lf 30239992635415) (lf 30239992635415)) (node (lf 843843) (lf 122606687420454) (lf 843843) (lf 843843)) (node (lf 8658067553) (lf 97863514603568) (lf 8658067553) (lf 8658067553))) (node (node (lf 101715094462601) (lf 837761899331797008) (lf 101715094462601) (lf 101715094462601)) (node (lf 68723839311931) (lf 8855301946572114755638) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040943819) (lf 1004423676470984774) (lf 16040943819) (lf 16040943819)) (node (lf 3162411) (lf 1062957271447273532) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 13221666949) (lf 13221666949)) (node (lf 12953329821) (lf 9150368770466037219352) (lf 12953329821) (lf 12953329821)) (node (lf 1071978770998051014) (lf 8855446079352376918102) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16980582645) (lf 765693305882492948) (lf 16980582645) (lf 16980582645))) (node (node (lf 1206980094170578948) (lf 1135014318145765392) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 26941189349415) (lf 102265050841116) (lf 26941189349415) (lf 26941189349415)) (node (lf 138003542139083) (lf 105015708942372) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727732084829) (lf 6979813412) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 15944596496389) (lf 1135009371618508858) (lf 15944596496389) (lf 15944596496389)) (node (lf 9076653869361651826838) (lf 1117010366607327318) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990819) (lf 12818448432) (lf 1990819) (lf 1990819)) (node (lf 17248952513) (lf 134148203708464) (lf 17248952513) (lf 17248952513))) (node (node (lf 6107389979) (lf 100065222246416) (lf 6107389979) (lf 6107389979)) (node (lf 96718788228421268288241712) (lf 9150449853951027707962) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16980517101) (lf 14966128720) (lf 16980517101) (lf 16980517101)) (node (lf 3309875) (lf 945863680867319876) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13356032135) (lf 3309929) (lf 13356032135) (lf 13356032135)) (node (lf 160531180961796) (lf 7896071238244798824472) (lf 160531180961796) (lf 160531180961796)) (node (lf 12470512453668972421186) (lf 945830694914506760) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712130803) (lf 81370840268820) (lf 16712130803) (lf 16712130803))) (node (node (lf 9731956875) (lf 963859940656201752) (lf 9731956875) (lf 9731956875)) (node (lf 62125695688721) (lf 7896134290838605381660) (lf 62125695688721) (lf 62125695688721)) (node (lf 139103322218715) (lf 122610311200804) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104664527069) (lf 134148203872292) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10268876933) (lf 16643981379) (lf 10268876933) (lf 10268876933)) (node (lf 136901614297257) (lf 8264979110216524578862) (lf 136901614297257) (lf 136901614297257)) (node (lf 16443547845) (lf 882806686598291512) (lf 16443547845) (lf 16443547845)) (node (lf 3260685) (lf 1062964968028782640) (lf 3260685) (lf 3260685))) (node (node (lf 51131384569877) (lf 9298023783451228373008) (lf 51131384569877) (lf 51131384569877)) (node (lf 1728707) (lf 119859653066816) (lf 1728707) (lf 1728707)) (node (lf 16040714415) (lf 666607515668217864) (lf 16040714415) (lf 16040714415)) (lf 3350935)))) (node (node (node (node (lf 1106053) (lf 3195211) (lf 1106053) (lf 1106053)) (node (lf 1319067) (lf 6862891440528599253016) (lf 1319067) (lf 1319067)) (node (lf 8486466157489704943750) (lf 123159127523406) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 17181843692) (lf 8707854069482969071624) (lf 17181843692) (lf 17181843692))) (node (node (lf 11342520453) (lf 3539321) (lf 11342520453) (lf 11342520453)) (node (lf 8486322021408760414342) (lf 8855446045267516456984) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14832672917) (lf 105013292859412) (lf 14832672917) (lf 14832672917)) (node (lf 8121032761) (lf 828755793682972708) (lf 8121032761) (lf 8121032761))) (node (node (lf 82209907429036952849072140) (lf 1376291) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16443187379) (lf 12215189558) (lf 16443187379) (lf 16443187379)) (node (lf 6510321745) (lf 882810541465698342) (lf 6510321745) (lf 6510321745)) (node (lf 2056431) (lf 93463857463338) (lf 2056431) (lf 2056431))) (node (node (lf 14429905047) (lf 83572547584016) (lf 14429905047) (lf 14429905047)) (node (lf 94902964506261946789871642) (lf 9150548926545760272430) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1621361844068098150) (lf 107764958167108) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3490079) (lf 882806689014251576) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630585349) (lf 3293523) (lf 4630585349) (lf 4630585349)) (node (lf 2214830105) (lf 1008898685709058072) (lf 2214830105) (lf 2214830105)) (node (lf 1053955576127045770) (lf 136355548954736) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13724936103172250681444) (lf 828739302619283468) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11476787339) (lf 92369916657680) (lf 11476787339) (lf 11476787339)) (node (lf 12550758539) (lf 6862972507520915324956) (lf 12550758539) (lf 12550758539)) (node (lf 8120967255) (lf 81370840555540) (lf 8120967255) (lf 8120967255)) (node (lf 8255135803) (lf 882803388063301668) (lf 8255135803) (lf 8255135803))) (node (node (lf 10134659219) (lf 927841589735833654) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 1135012670488936512) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1892581) (lf 1099000915765919782) (lf 1892581) (lf 1892581)) (node (lf 8658034753) (lf 101160438923312) (lf 8658034753) (lf 8658034753))) (node (node (lf 101715631349897) (lf 1008898685172187152) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564735) (lf 131953610063926) (lf 1564735) (lf 1564735)) (node (lf 9224444023324234301610) (lf 1062972120894373958) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3326251) (lf 120952453726268) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1543577607) (lf 3473761) (lf 1543577607) (lf 1543577607)) (node (lf 15100813465) (lf 100065759117336) (lf 15100813465) (lf 15100813465)) (node (lf 8781650092016033906830) (lf 8855446081551400173658) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2040053) (lf 81369229557780) (lf 2040053) (lf 2040053))) (node (node (lf 9731940485) (lf 783709902542848024) (lf 9731940485) (lf 9731940485)) (node (lf 61026049810471) (lf 105563585773596) (lf 61026049810471) (lf 61026049810471)) (node (lf 9224371956933029675210) (lf 107758515421220) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329366077) (lf 107757508788260) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1243006692703223812) (lf 13087801408) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 66524816023607) (lf 1080987067146436704) (lf 66524816023607) (lf 66524816023607)) (node (lf 7315726437) (lf 122610311200816) (lf 7315726437) (lf 7315726437)) (node (lf 3187075) (lf 945863679390810160) (lf 3187075) (lf 3187075))) (node (node (lf 14698127515) (lf 9297978747454954586128) (lf 14698127515) (lf 14698127515)) (node (lf 106115624272032) (lf 123157785346106) (lf 106115624272032) (lf 106115624272032)) (node (lf 7584211023) (lf 115455701016658) (lf 7584211023) (lf 7584211023)) (node (lf 3424567) (lf 9003074065242245660740) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13745036271621) (lf 3244397) (lf 13745036271621) (lf 13745036271621)) (node (lf 1368103) (lf 9298023787849274884120) (lf 1368103) (lf 1368103)) (node (lf 14698602707) (lf 122604674154504) (lf 14698602707) (lf 14698602707)) (node (lf 16577880279) (lf 8707745989688981749780) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745222795) (lf 1116982327987077144) (lf 11745222795) (lf 11745222795)) (node (lf 1369155862660497424) (lf 8265123215508996046876) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 139103053766813) (lf 129755190755364) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153060609606910172) (lf 134148204068900) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1286293) (lf 1135020366734786638) (lf 1286293) (lf 1286293)) (node (lf 16711688377) (lf 7600923345159537033262) (lf 16711688377) (lf 16711688377)) (node (lf 7986815079) (lf 1004411580903374904) (lf 7986815079) (lf 7986815079)) (node (lf 3457297) (lf 134148204068912) (lf 3457297) (lf 3457297))) (node (node (lf 85837127663781805736280084) (lf 123154966773776) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1459221259480481796) (lf 138551351017536) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 62129856946257) (lf 74770012209160) (lf 62129856946257) (lf 62129856946257)) (lf 3473729)))) (node (node (node (node (lf 1597573) (lf 3457359) (lf 1597573) (lf 1597573)) (node (lf 1826977) (lf 8264843990133075312664) (lf 1826977) (lf 1826977)) (node (lf 13289160840) (lf 119861129461846) (lf 13289160840) (lf 13289160840)) (node (lf 7852679219) (lf 666609716033650700) (lf 7852679219) (lf 7852679219))) (node (node (lf 6198790635083801870468) (lf 3391869) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12349415590) (lf 9298275989428408090648) (lf 12349415590) (lf 12349415590)) (node (lf 120960373522580) (lf 1004396185324437524) (lf 120960373522580) (lf 120960373522580)) (node (lf 1153058410315284664) (lf 1062942977795899428) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 720655664502898824) (lf 123156577935456) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16376070322) (lf 864793394311331898) (lf 16376070322) (lf 16376070322)) (node (lf 1153045214564941984) (lf 105014501179430) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2023647) (lf 7231952432688632627242) (lf 2023647) (lf 2023647))) (node (node (lf 1677910037) (lf 9150269686876188377104) (lf 1677910037) (lf 1677910037)) (node (lf 102816351084699) (lf 9150666020136072118318) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315742795) (lf 1098986074036666436) (lf 7315742795) (lf 7315742795)) (node (lf 3227941) (lf 945857082321141816) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483200005) (lf 3227993) (lf 2483200005) (lf 2483200005)) (node (lf 2214797329) (lf 6715398552731947221016) (lf 2214797329) (lf 2214797329)) (node (lf 44535523139655) (lf 8855401038958056620110) (lf 44535523139655) (lf 44535523139655)) (node (lf 1675407239156768868) (lf 8707745985290935238668) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 13624500363) (lf 10939924496) (lf 13624500363) (lf 13624500363)) (node (lf 8633913991695749628042) (lf 8264925057125391384604) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 189124053827670) (lf 105014500835364) (lf 189124053827670) (lf 189124053827670)) (node (lf 16980598971) (lf 882806686598234148) (lf 16980598971) (lf 16980598971))) (node (node (lf 12013723795) (lf 1135007172595253302) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669491) (lf 15033761888) (lf 135802102669491) (lf 135802102669491)) (node (lf 1925351) (lf 105015306240048) (lf 1925351) (lf 1925351)) (node (lf 17249050873) (lf 1098979471933243440) (lf 17249050873) (lf 17249050873))) (node (node (lf 828746454143238280) (lf 6715398548333900709904) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516143) (lf 9150593966940080570422) (lf 516143) (lf 516143)) (node (lf 13429788193594314408036) (lf 1004418179181199434) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3178801) (lf 129749620686908) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9597689991) (lf 3162467) (lf 9597689991) (lf 9597689991)) (node (lf 8265006124671490523280) (lf 9297978751853001097240) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 62128917192721) (lf 9150666047623862812768) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007269) (lf 801722102901522452) (lf 2007269) (lf 2007269))) (node (node (lf 1171471) (lf 864774695634100248) (lf 1171471) (lf 1171471)) (node (lf 131403384971431) (lf 9150449837458353291292) (lf 131403384971431) (lf 131403384971431)) (node (lf 9224371956382669815962) (lf 122609103093796) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658419772) (lf 1062957271447273508) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10268876947) (lf 1080971125838446656) (lf 10268876947) (lf 10268876947)) (node (lf 1405189058732695606) (lf 1135039058768003184) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 7852630117) (lf 134155384815664) (lf 7852630117) (lf 7852630117)) (node (lf 3285391) (lf 108857020432432) (lf 3285391) (lf 3285391))) (node (node (lf 14698111115) (lf 8264979093723850162192) (lf 14698111115) (lf 14698111115)) (node (lf 1153027620231119008) (lf 9298086856935755857978) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16175194347) (lf 122610311299164) (lf 16175194347) (lf 16175194347)) (node (lf 3211577) (lf 1099008059235991656) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1188963496839159814) (lf 3457393) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 10847144912192639614982) (lf 123155503644696) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14698569875) (lf 105012755988492) (lf 14698569875) (lf 14698569875)) (node (lf 16577650871) (lf 990873288056635412) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892968591) (lf 864780749122306076) (lf 13892968591) (lf 13892968591)) (node (lf 11289920813158002606098) (lf 9298239962830412316700) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16980353181) (lf 134148203995172) (lf 16980353181) (lf 16980353181)) (node (lf 1056863) (lf 882796790993518630) (lf 1056863) (lf 1056863))) (node (node (lf 5838675991) (lf 1135026963804553306) (lf 5838675991) (lf 5838675991)) (node (lf 106115288604825) (lf 9298023799943902789678) (lf 106115288604825) (lf 106115288604825)) (node (lf 16040911047) (lf 107764957872188) (lf 16040911047) (lf 16040911047)) (node (lf 3277077) (lf 882803390479368242) (lf 3277077) (lf 3277077))) (node (node (lf 88521223348365) (lf 8265069165716397735952) (lf 88521223348365) (lf 88521223348365)) (node (lf 1613957) (lf 8265105220901695832128) (lf 1613957) (lf 1613957)) (node (lf 62129722695729) (lf 882780298319101960) (lf 62129722695729) (lf 62129722695729)) (lf 3178821))))) (node (node (node (node (node (lf 155653) (lf 3342661) (lf 155653) (lf 155653)) (node (lf 990879889489084564) (lf 9298122862643030704144) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12027736550504384708614) (lf 9150593972437638709312) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 111225898279995991998988336) (lf 8117369107938839773192) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 92919001325703) (lf 3195253) (lf 92919001325703) (lf 92919001325703)) (node (lf 127005875314855) (lf 8265069170114444247064) (lf 127005875314855) (lf 127005875314855)) (node (lf 14832787653) (lf 882810539720867852) (lf 14832787653) (lf 14832787653)) (node (lf 66528440393785) (lf 91262686642212) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 44531361898509) (lf 981874339434151964) (lf 44531361898509) (lf 44531361898509)) (node (lf 12550824083) (lf 963865989043896366) (lf 12550824083) (lf 12550824083)) (node (lf 778327) (lf 122606686961702) (lf 778327) (lf 778327)) (node (lf 115457138689183988937637950) (lf 7231952430489609371686) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10268893319) (lf 1135043456478969976) (lf 10268893319) (lf 10268893319)) (node (lf 1531963) (lf 131953073193006) (lf 1531963) (lf 1531963)) (node (lf 1108016365720617126) (lf 1004413780731969604) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3490073) (lf 101160438956088) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335435) (lf 3244369) (lf 1335435) (lf 1335435)) (node (lf 1237135) (lf 819747501359153176) (lf 1237135) (lf 1237135)) (node (lf 12175328513094792527882) (lf 123159932829786) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16443662515) (lf 76972793561100) (lf 16443662515) (lf 16443662515))) (node (node (lf 5033271307) (lf 3408255) (lf 5033271307) (lf 5033271307)) (node (lf 1400875) (lf 11275567132) (lf 1400875) (lf 1400875)) (node (lf 1761367) (lf 882810540257738772) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 108856349163556) (lf 2056315) (lf 2056315))) (node (node (lf 87970662154376) (lf 11678277678) (lf 87970662154376) (lf 87970662154376)) (node (lf 31339772796967) (lf 1135009371954053178) (lf 31339772796967) (lf 31339772796967)) (node (lf 942181) (lf 1004423674323501094) (lf 942181) (lf 942181)) (node (lf 2105473) (lf 97860561813552) (lf 2105473) (lf 2105473))) (node (node (lf 84626873552489231146975240) (lf 8264843985735028801552) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1126004372998013082) (lf 9150422830154240180278) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16846266603) (lf 945864779774967878) (lf 16846266603) (lf 16846266603)) (node (lf 3211559) (lf 1062950674377801784) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221568645) (lf 3473755) (lf 13221568645) (lf 13221568645)) (node (lf 6510092321) (lf 7895990173451506008088) (lf 6510092321) (lf 6510092321)) (node (lf 113813078204559) (lf 9150593980134220103758) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980549875) (lf 81370840072212) (lf 16980549875) (lf 16980549875))) (node (node (lf 9887580933094851559428) (lf 1080971122617221136) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 15839084684) (lf 100066027552796) (lf 15839084684) (lf 15839084684)) (node (lf 104576584825608357357961242) (lf 14965669924) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846119099) (lf 1062950674377408548) (lf 16846119099) (lf 16846119099))) (node (node (lf 7748434236364146507923) (lf 1008908582051905594) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 1080977171541786702) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1925315) (lf 107758515421232) (lf 1925315) (lf 1925315)) (node (lf 17249018081) (lf 120952453562416) (lf 17249018081) (lf 17249018081))) (node (node (lf 6107144219) (lf 8264925050528321617936) (lf 6107144219) (lf 6107144219)) (node (lf 1581121) (lf 7600923351756606799930) (lf 1581121) (lf 1581121)) (node (lf 16175177963) (lf 120959097602128) (lf 16175177963) (lf 16175177963)) (node (lf 3195187) (lf 990899676335702084) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13355835527) (lf 3211625) (lf 13355835527) (lf 13355835527)) (node (lf 1368227) (lf 9297996766251510611992) (lf 1368227) (lf 1368227)) (node (lf 1728595) (lf 860288693024784392) (lf 1728595) (lf 1728595)) (node (lf 7986896951) (lf 81369229656084) (lf 7986896951) (lf 7986896951))) (node (node (lf 3154239499) (lf 10939990040) (lf 3154239499) (lf 3154239499)) (node (lf 8781505959233624260750) (lf 131951865233436) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 68725987057693) (lf 122609640030244) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067245805) (lf 120952453726244) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 86321931657349) (lf 14631067738) (lf 86321931657349) (lf 86321931657349)) (node (lf 106115288719529) (lf 8855256906177794457646) (lf 106115288719529) (lf 106115288719529)) (node (lf 6778560549) (lf 1004423675128807474) (lf 6778560549) (lf 6778560549)) (node (lf 3293449) (lf 6979977264) (lf 3293449) (lf 3293449))) (node (node (lf 33537319477269) (lf 8043645186436697161744) (lf 33537319477269) (lf 33537319477269)) (node (lf 1614019) (lf 9298276008120105762874) (lf 1614019) (lf 1614019)) (node (lf 16040943791) (lf 630578718649188360) (lf 16040943791) (lf 16040943791)) (lf 3506491)))) (node (node (node (node (lf 155655) (lf 3260743) (lf 155655) (lf 155655)) (node (lf 778273) (lf 9150666003643397701648) (lf 778273) (lf 778273)) (node (lf 15503909063) (lf 9298276011418640646208) (lf 15503909063) (lf 15503909063)) (node (lf 16175186156) (lf 74772159889416) (lf 16175186156) (lf 16175186156))) (node (node (lf 92918464454789) (lf 3342709) (lf 92918464454789) (lf 92918464454789)) (node (lf 6715398561535624495238) (lf 8265123213309972791320) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14161584277) (lf 945832893937762316) (lf 14161584277) (lf 14161584277)) (node (lf 66528306077753) (lf 91266444738596) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 44533509398537) (lf 95668787241006) (lf 44533509398537) (lf 44533509398537)) (node (lf 133603213598867) (lf 1135002774884286510) (lf 133603213598867) (lf 133603213598867)) (node (lf 1827031) (lf 1004403883113906214) (lf 1827031) (lf 1827031)) (node (lf 2105567) (lf 9002893904764476096550) (lf 2105567) (lf 2105567))) (node (node (lf 14429642899) (lf 6715299469142098378768) (lf 14429642899) (lf 14429642899)) (node (lf 67624059232299) (lf 9298086850338686091310) (lf 67624059232299) (lf 67624059232299)) (node (lf 13282196226605860044900) (lf 990899682979577924) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359007) (lf 882806687403638840) (lf 3359007) (lf 3359007)))) (node (node (node (lf 872488965) (lf 3195219) (lf 872488965) (lf 872488965)) (node (lf 1826959) (lf 927833892416241688) (lf 1826959) (lf 1826959)) (node (lf 129206509461643) (lf 131956428636256) (lf 129206509461643) (lf 129206509461643)) (node (lf 9224480056519836713138) (lf 882782497342357516) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10403029131) (lf 734170311808974864) (lf 10403029131) (lf 10403029131)) (node (lf 12550791339) (lf 1080956280015552540) (lf 12550791339) (lf 12550791339)) (node (lf 1108007568553951382) (lf 122605479264276) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389615675) (lf 6979715108) (lf 8389615675) (lf 8389615675))) (node (node (lf 3422724115) (lf 1080971124630487086) (lf 3422724115) (lf 3422724115)) (node (lf 65424633258023) (lf 1008911880922333248) (lf 65424633258023) (lf 65424633258023)) (node (lf 843811) (lf 1062954526560845862) (lf 843811) (lf 843811)) (node (lf 8658067521) (lf 1062947375842476080) (lf 8658067521) (lf 8658067521))) (node (node (lf 88520954912905) (lf 864783497096069136) (lf 88520954912905) (lf 88520954912905)) (node (lf 68723570860061) (lf 9298023804341949300790) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040943787) (lf 108858631249990) (lf 16040943787) (lf 16040943787)) (node (lf 3244331) (lf 1098986069003108412) (lf 3244331) (lf 3244331)))) (node (node (node (lf 882786900221427845) (lf 3375457) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 15100813469) (lf 9297942723055982067736) (lf 15100813469) (lf 15100813469)) (node (lf 999912930287337614) (lf 9298167937122211463254) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16980582645) (lf 828743699055116308) (lf 16980582645) (lf 16980582645))) (node (node (lf 1206980094371930116) (lf 734172511369134104) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 26941189349391) (lf 8264979100320919928860) (lf 26941189349391) (lf 26941189349391)) (node (lf 121510733373595) (lf 122607894986788) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727732019293) (lf 129749620326436) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10182728842672787832836) (lf 12885426211) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9076653868811560468630) (lf 1135024765116842070) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1597603) (lf 6375997488) (lf 1597603) (lf 1597603)) (node (lf 17248821441) (lf 891820483057057840) (lf 17248821441) (lf 17248821441))) (node (node (lf 10537361555) (lf 8264961079325340647440) (lf 10537361555) (lf 10537361555)) (node (lf 96718788228421268288241696) (lf 9298023806540972556346) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16980484325) (lf 134155384815696) (lf 16980484325) (lf 16980484325)) (node (lf 3326259) (lf 990899677141106756) (lf 3326259) (lf 3326259)))) (node (node (node (lf 7305658333200028598407) (lf 3342697) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 160535408844834) (lf 8265006119719660945432) (lf 160535408844834) (lf 160535408844834)) (node (lf 12470404365078690807826) (lf 990866691188293640) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16712130791) (lf 1062930883168141332) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731956871) (lf 963877532842246168) (lf 9731956871) (lf 9731956871)) (node (lf 62126769446929) (lf 9150512887853136592924) (lf 62126769446929) (lf 62126769446929)) (node (lf 123709890977949) (lf 12818645028) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445872513900345131228) (lf 115455700910116) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10268876933) (lf 981897979403911246) (lf 10268876933) (lf 10268876933)) (node (lf 136901614297241) (lf 8855274920576303972398) (lf 136901614297241) (lf 136901614297241)) (node (lf 134156258156740) (lf 882810542673657912) (lf 134156258156740) (lf 134156258156740)) (node (lf 3293453) (lf 1062970465587003440) (lf 3293453) (lf 3293453))) (node (node (lf 51131384569869) (lf 113259361976336) (lf 51131384569869) (lf 51131384569869)) (node (lf 1613893) (lf 123158187999296) (lf 1613893) (lf 1613893)) (node (lf 8855513644349823500462) (lf 7453151213295266594824) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3375425)))) (node (node (node (node (lf 1138821) (lf 3244363) (lf 1138821) (lf 1138821)) (node (lf 1319063) (lf 7084252369413516525592) (lf 1319063) (lf 1319063)) (node (lf 13356277897) (lf 131955220676686) (lf 13356277897) (lf 13356277897)) (node (lf 1990771) (lf 1062924286098735112) (lf 1990771) (lf 1990771))) (node (node (lf 10268844169) (lf 3187075) (lf 10268844169) (lf 10268844169)) (node (lf 8486322024707295297670) (lf 9150593950447406153752) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16443482261) (lf 122605478903828) (lf 16443482261) (lf 16443482261)) (node (lf 113643749955258445950943288) (lf 882798990016725028) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 82209907429036952849072136) (lf 1376419) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16443138197) (lf 1008906383364194358) (lf 16443138197) (lf 16443138197)) (node (lf 106390194929471084095471648) (lf 1004410480183771174) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056415) (lf 801734196187250730) (lf 2056415) (lf 2056415))) (node (node (lf 7896026202252887867526) (lf 7895891089861657165840) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 94905178124558541550665770) (lf 8855446057362144362542) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1621361844068098148) (lf 107759119622212) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3522847) (lf 8707746009480191049784) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409392645) (lf 3342675) (lf 1409392645) (lf 1409392645)) (node (lf 2214830097) (lf 1080956279747117080) (lf 2214830097) (lf 2214830097)) (node (lf 1053962173196812426) (lf 138554572243056) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1675407239156768882) (lf 8117396131735627300876) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 13624270987) (lf 878297594512916496) (lf 13624270987) (lf 13624270987)) (node (lf 15772115115) (lf 7084333436405832597532) (lf 15772115115) (lf 15772115115)) (node (lf 6510272537) (lf 122605479460884) (lf 6510272537) (lf 6510272537)) (node (lf 16980599027) (lf 97861903990820) (lf 16980599027) (lf 16980599027))) (node (node (lf 10403094675) (lf 1008906383028650038) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407757334) (lf 13825802318) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1925349) (lf 882810541734133802) (lf 1925349) (lf 1925349)) (node (lf 8657969249) (lf 945857082320945200) (lf 8657969249) (lf 8657969249))) (node (node (lf 6789122479188201341064) (lf 1080956279210246160) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 532543) (lf 136351656640566) (lf 532543) (lf 532543)) (node (lf 1941613) (lf 1098987168514957382) (lf 1941613) (lf 1941613)) (node (lf 3359023) (lf 6979977276) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2617319431) (lf 3490145) (lf 2617319431) (lf 2617319431)) (node (lf 12953329809) (lf 8264961083723387158552) (lf 12953329809) (lf 12953329809)) (node (lf 62128917192783) (lf 9150593986731289870426) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980549861) (lf 990873288056373268) (lf 16980549861) (lf 16980549861))) (node (node (lf 10537279629) (lf 878297595049787416) (lf 10537279629) (lf 10537279629)) (node (lf 91277957943850287122169870) (lf 7600923335263932383260) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8191345281055680184474) (lf 122608700391460) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329235005) (lf 945863679390810148) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1243008891726479364) (lf 1008911880586788928) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 66524279136281) (lf 1117015864165466208) (lf 66524279136281) (lf 66524279136281)) (node (lf 7852597349) (lf 12818645040) (lf 7852597349) (lf 7852597349)) (node (lf 3195139) (lf 107759119401008) (lf 3195139) (lf 3195139))) (node (node (lf 12550627475) (lf 7084387473004291375120) (lf 12550627475) (lf 12550627475)) (node (lf 140750441922744) (lf 131953878499386) (lf 140750441922744) (lf 140750441922744)) (node (lf 7584210991) (lf 122609640210514) (lf 7584210991) (lf 7584210991)) (node (lf 3473719) (lf 9003074066341757288518) (lf 3473719) (lf 3473719)))) (node (node (node (lf 9739988966106397196292) (lf 3342701) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 30239724199943) (lf 113259898847256) (lf 30239724199943) (lf 30239724199943)) (node (lf 16309215443) (lf 1062924286098661384) (lf 16309215443) (lf 16309215443)) (node (lf 16577880247) (lf 8707754996888236507156) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892706443) (lf 1134996726496591896) (lf 13892706443) (lf 13892706443)) (node (lf 1369155863667154960) (lf 9150566931048665137180) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 16980386013) (lf 129749620613156) (lf 16980386013) (lf 16980386013)) (node (lf 1139548161054703836) (lf 1099008059235991588) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1220741) (lf 1008923975214694486) (lf 1220741) (lf 1220741)) (node (lf 12416524441) (lf 7896071250339426730030) (lf 12416524441) (lf 12416524441)) (node (lf 7047274567) (lf 105015709335608) (lf 7047274567) (lf 7047274567)) (node (lf 3490065) (lf 1099008059235991600) (lf 3490065) (lf 3490065))) (node (node (lf 85837127663781805736280076) (lf 131951059927056) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1459221259480481796) (lf 7896134310629814681664) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 62129856716849) (lf 828737101985251336) (lf 62129856716849) (lf 62129856716849)) (lf 3506497)))) (node (node (node (node (lf 1138823) (lf 3490127) (lf 1138823) (lf 1138823)) (node (lf 1269911) (lf 8855139800492854706200) (lf 1269911) (lf 1269911)) (node (lf 1622152) (lf 123159664394326) (lf 1622152) (lf 1622152)) (node (lf 7718199347) (lf 76969035464716) (lf 7718199347) (lf 7718199347))) (node (node (lf 1138699) (lf 3416479) (lf 1138699) (lf 1138699)) (node (lf 11342758024) (lf 783718704608559132) (lf 11342758024) (lf 11342758024)) (node (lf 134155184259220) (lf 105013292957716) (lf 134155184259220) (lf 134155184259220)) (node (lf 1153058410315284664) (lf 97859890708516) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 720655664502898824) (lf 131952670957680) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 134152768077972) (lf 12483625018) (lf 134152768077972) (lf 134152768077972)) (node (lf 1153045214564941984) (lf 122606687223846) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2023615) (lf 93463857561642) (lf 2023615) (lf 2023615))) (node (node (lf 2214797333) (lf 6862891436130552741904) (lf 2214797333) (lf 2214797333)) (node (lf 138001260109995) (lf 9298239972726016966702) (lf 138001260109995) (lf 138001260109995)) (node (lf 7315742763) (lf 1098986069003329604) (lf 7315742763) (lf 7315742763)) (node (lf 3260709) (lf 990893079265935416) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630683653) (lf 3277145) (lf 4630683653) (lf 4630683653)) (node (lf 4362346521) (lf 6862972505321892069400) (lf 4362346521) (lf 4362346521)) (node (lf 100949364644900102929465358) (lf 9150548944137946316878) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104933028083) (lf 990868890010124300) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7453250302387237781643) (lf 927831143100301328) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15906201741) (lf 8855220867485170778140) (lf 15906201741) (lf 15906201741)) (node (lf 189122443132952) (lf 122606686879780) (lf 189122443132952) (lf 189122443132952)) (node (lf 16846315739) (lf 909828284765110308) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161207443) (lf 864793393975787578) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 16107503728) (lf 101717107859607) (lf 101717107859607)) (node (lf 1990887) (lf 105015708942384) (lf 1990887) (lf 1990887)) (node (lf 17249050865) (lf 107756703416368) (lf 17249050865) (lf 17249050865))) (node (node (lf 828750302635278472) (lf 6862972500923845558288) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1581247) (lf 9150666024534118629430) (lf 1581247) (lf 1581247)) (node (lf 1639371844329750628) (lf 1004423676739420234) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3211569) (lf 134148204068924) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10134560903) (lf 3195235) (lf 10134560903) (lf 10134560903)) (node (lf 303139) (lf 7084387477402337886232) (lf 303139) (lf 303139)) (node (lf 1513271053890756686) (lf 9298240000213807661152) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2023543) (lf 7231952420594004721684) (lf 2023543) (lf 2023543))) (node (node (lf 1140973579) (lf 864780748853870616) (lf 1140973579) (lf 1140973579)) (node (lf 855780147877691534) (lf 113260167282716) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1810525) (lf 12818448420) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658288700) (lf 1098986069003108388) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10268876947) (lf 1116998271643877440) (lf 10268876947) (lf 10268876947)) (node (lf 12953526455) (lf 1135043456814514296) (lf 12953526455) (lf 12953526455)) (node (lf 7315693637) (lf 882810542271004722) (lf 7315693637) (lf 7315693637)) (node (lf 3293443) (lf 1062958370958917680) (lf 3293443) (lf 3293443))) (node (node (lf 14698373275) (lf 9297996761853464100880) (lf 14698373275) (lf 14698373275)) (node (lf 565315) (lf 8265105217603160948794) (lf 565315) (lf 565315)) (node (lf 16175194343) (lf 1099000919389798492) (lf 16175194343) (lf 16175194343)) (lf 3277113))) (node (node (node (lf 1188963496839159812) (lf 3482023) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 100617059377319) (lf 131951596797976) (lf 100617059377319) (lf 100617059377319)) (node (lf 16309182611) (lf 122604942032908) (lf 16309182611) (lf 16309182611)) (node (lf 9150697582724241866934) (lf 81370840432660) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7600842263877932630150) (lf 10469269532) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11289920815357025861650) (lf 9298275991627431346204) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1135030266232520860) (lf 134155384815652) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1007735) (lf 91264834207782) (lf 1007735) (lf 1007735))) (node (node (lf 3691175955) (lf 1080987066810892384) (lf 3691175955) (lf 3691175955)) (node (lf 136902151184553) (lf 113261375242286) (lf 136902151184553) (lf 136902151184553)) (node (lf 16040911015) (lf 122608700391484) (lf 16040911015) (lf 16040911015)) (node (lf 3293461) (lf 945853783786258482) (lf 3293461) (lf 3293461))) (node (node (lf 121506840682637) (lf 8855364976076177129488) (lf 121506840682637) (lf 121506840682637)) (node (lf 1630279) (lf 8855401031261475225664) (lf 1630279) (lf 1630279)) (node (lf 62129722499121) (lf 74772159791112) (lf 62129722499121) (lf 62129722499121)) (lf 3195205))))) (node (node (node (node (node (lf 286725) (lf 3162439) (lf 286725) (lf 286725)) (node (lf 990879889489084556) (lf 8855446040869469945872) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14430101703) (lf 9298167925027583557696) (lf 14430101703) (lf 14430101703)) (node (lf 111225898279995991730552880) (lf 8707664918298619166728) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10268778631) (lf 3228021) (lf 10268778631) (lf 10268778631)) (node (lf 100617059360903) (lf 9150512885654113337368) (lf 100617059360903) (lf 100617059360903)) (node (lf 16443482323) (lf 1004410478438940684) (lf 16443482323) (lf 16443482323)) (node (lf 8121147497) (lf 828753594659684388) (lf 8121147497) (lf 8121147497))) (node (node (lf 26939175837705) (lf 1008895937198424092) (lf 26939175837705) (lf 26939175837705)) (node (lf 16308986035) (lf 1008901985317683246) (lf 16308986035) (lf 16308986035)) (node (lf 778319) (lf 860285396503117862) (lf 778319) (lf 778319)) (node (lf 2105595) (lf 882796791798988838) (lf 2105595) (lf 2105595))) (node (node (lf 12282175639) (lf 5756068777307456864272) (lf 12282175639) (lf 12282175639)) (node (lf 33539064487979) (lf 136351119769646) (lf 33539064487979) (lf 33539064487979)) (node (lf 66528037642343) (lf 107764957970500) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391773) (lf 101162049568824) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597579) (lf 3293521) (lf 1597579) (lf 1597579)) (node (lf 1564823) (lf 837761899868667928) (lf 1564823) (lf 1564823)) (node (lf 12175328519691862294538) (lf 131956025983066) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577880243) (lf 1062926485121433612) (lf 16577880243) (lf 16577880243))) (node (node (lf 2885902347) (lf 3473791) (lf 2885902347) (lf 2885902347)) (node (lf 10994520702000933650442) (lf 963862689703706652) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5839151175) (lf 1004410478975811604) (lf 5839151175) (lf 5839151175)) (node (lf 8389615731) (lf 111055640854564) (lf 8389615731) (lf 8389615731))) (node (node (lf 1204243) (lf 13087653934) (lf 1204243) (lf 1204243)) (node (lf 31339772698647) (lf 12886278208) (lf 31339772698647) (lf 31339772698647)) (node (lf 876647) (lf 105014501376038) (lf 876647) (lf 876647)) (node (lf 8658067577) (lf 882803388063301680) (lf 8658067577) (lf 8658067577))) (node (node (lf 84122774184073) (lf 8855139796094808195088) (lf 84122774184073) (lf 84122774184073)) (node (lf 9224227823600260169882) (lf 105565330604086) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15906726091) (lf 1004418178912763974) (lf 15906726091) (lf 15906726091)) (node (lf 3227943) (lf 107757508788284) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000375941) (lf 3490139) (lf 10000375941) (lf 10000375941)) (node (lf 10805813401) (lf 8264925054926368129048) (lf 10805813401) (lf 10805813401)) (node (lf 131405532717199) (lf 8265123247394833252438) (lf 131405532717199) (lf 131405532717199)) (node (lf 2007283) (lf 7231871355800711905300) (lf 2007283) (lf 2007283))) (node (node (lf 1206973497100812292) (lf 1116982327450206224) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1933452) (lf 8855256896282189807644) (lf 1933452) (lf 1933452)) (node (lf 104576584825608357357895706) (lf 105015306240036) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2072701) (lf 1098979471933243428) (lf 2072701) (lf 2072701))) (node (node (lf 1220629) (lf 1080966176089964602) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 1008923975550238806) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1925283) (lf 122608834625584) (lf 1925283) (lf 1925283)) (node (lf 17249018049) (lf 6979813424) (lf 17249018049) (lf 17249018049))) (node (node (lf 3959644179) (lf 9150368766067990708240) (lf 3959644179) (lf 3959644179)) (node (lf 35738222010417) (lf 8265006138411358617658) (lf 35738222010417) (lf 35738222010417)) (node (lf 16980484331) (lf 122610311200848) (lf 16980484331) (lf 16980484331)) (node (lf 3227955) (lf 107759119499332) (lf 3227955) (lf 3227955)))) (node (node (node (lf 11208417415) (lf 3228009) (lf 11208417415) (lf 11208417415)) (node (lf 1400995) (lf 105563317338136) (lf 1400995) (lf 1400995)) (node (lf 63228026216531) (lf 828737104602660872) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986798647) (lf 945837291111677972) (lf 7986798647) (lf 7986798647))) (node (node (lf 3154239495) (lf 10201096216) (lf 3154239495) (lf 3154239495)) (node (lf 35737416622097) (lf 136349911810076) (lf 35737416622097) (lf 35737416622097)) (node (lf 1567320846489067610) (lf 120959097602084) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 139105067180253) (lf 6979977252) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10537345173) (lf 15033720928) (lf 10537345173) (lf 10537345173)) (node (lf 136902151184567) (lf 7084387489496965791790) (lf 136902151184567) (lf 136902151184567)) (node (lf 16443613413) (lf 122607492726834) (lf 16443613413) (lf 16443613413)) (node (lf 3195149) (lf 129749620490288) (lf 3195149) (lf 3195149))) (node (node (lf 33537050976269) (lf 8265006115321614434320) (lf 33537050976269) (lf 33537050976269)) (node (lf 1630403) (lf 113262583201856) (lf 1630403) (lf 1630403)) (node (lf 16040911055) (lf 8117197971152999383048) (lf 16040911055) (lf 16040911055)) (lf 3522875)))) (node (node (node (node (lf 155659) (lf 3293511) (lf 155659) (lf 155659)) (node (lf 221199) (lf 756690509505986584) (lf 221199) (lf 221199)) (node (lf 14430036103) (lf 117661569302606) (lf 14430036103) (lf 14430036103)) (node (lf 140753663541484) (lf 1062924286098374664) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9731907717) (lf 3252619) (lf 9731907717) (lf 9731907717)) (node (lf 8486322024707362447522) (lf 9150566928849641881624) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 16443400341) (lf 1004418175020449804) (lf 16443400341) (lf 16443400341)) (node (lf 8121131065) (lf 1062940778772611108) (lf 8121131065) (lf 8121131065))) (node (node (lf 82208726765350394861289480) (lf 105564391891008) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 8929061901273685835922) (lf 837769597523804214) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1827023) (lf 105014501015590) (lf 1827023) (lf 1827023)) (node (lf 2105535) (lf 93462515286058) (lf 2105535) (lf 2105535))) (node (node (lf 12282159239) (lf 6862873421732043227152) (lf 12282159239) (lf 12282159239)) (node (lf 32439015923739) (lf 8265105211006091182126) (lf 32439015923739) (lf 32439015923739)) (node (lf 1621357445551800420) (lf 1004423676336767044) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3408159) (lf 7748515317645549535288) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1409359877) (lf 3227987) (lf 1409359877) (lf 1409359877)) (node (lf 8191210140627507527822) (lf 963862689435271192) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1053962173398212802) (lf 136354475212896) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 2007157) (lf 990868890009862156) (lf 2007157) (lf 2007157))) (node (node (lf 11476770955) (lf 878285499884830736) (lf 11476770955) (lf 11476770955)) (node (lf 11745452171) (lf 1116985077034582044) (lf 11745452171) (lf 11745452171)) (node (lf 1108007568553853078) (lf 1004418175557320724) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8255332443) (lf 129749620228132) (lf 8255332443) (lf 8255332443))) (node (node (lf 5570207763) (lf 1116988376039227438) (lf 5570207763) (lf 5570207763)) (node (lf 93694038668630720082395158) (lf 1080969474960392256) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 942187) (lf 1062972118746890278) (lf 942187) (lf 942187)) (node (lf 8658034801) (lf 101159096746032) (lf 8658034801) (lf 8658034801))) (node (node (lf 101715631349909) (lf 11275468816) (lf 101715631349909) (lf 101715631349909)) (node (lf 68723839311901) (lf 117659958689846) (lf 68723839311901) (lf 68723839311901)) (node (lf 16846250187) (lf 122608834904134) (lf 16846250187) (lf 16846250187)) (node (lf 3260715) (lf 108857020432444) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1105927) (lf 3408225) (lf 1105927) (lf 1105927)) (node (lf 10805780625) (lf 6863008534118911098904) (lf 10805780625) (lf 10805780625)) (node (lf 1071978770998050958) (lf 9150666042126304673878) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16712114405) (lf 81367887380500) (lf 16712114405) (lf 16712114405))) (node (node (lf 9731940491) (lf 92369916723224) (lf 9731940491) (lf 9731940491)) (node (lf 61026184060967) (lf 8855274910680699322396) (lf 61026184060967) (lf 61026184060967)) (node (lf 138003407855819) (lf 12818284580) (lf 138003407855819) (lf 138003407855819)) (node (lf 70926889558109) (lf 134148203708452) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10182728842672787832836) (lf 12886237248) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1515577) (lf 1008926174573494362) (lf 1515577) (lf 1515577)) (node (lf 8929278100447367282850) (lf 115461539381296) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9482761497348356702400) (lf 909834881834975280) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 10537361547) (lf 8855256889685120040976) (lf 10537361547) (lf 10537361547)) (node (lf 96718788228421268288176160) (lf 113262180548666) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1135039063399416036) (lf 990907373118521426) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3359031) (lf 1062957271447568452) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122313) (lf 3178861) (lf 1122313) (lf 1122313)) (node (lf 1315106069256880132) (lf 8855301930079440338968) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12470512451469747699730) (lf 1004423672310235144) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712130775) (lf 882786896194338836) (lf 16712130775) (lf 16712130775))) (node (node (lf 11745239183) (lf 1008895936929988632) (lf 11745239183) (lf 11745239183)) (node (lf 1369129474381430800) (lf 8043744272225569259548) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 16980353243) (lf 6980100132) (lf 16980353243) (lf 16980353243)) (node (lf 1153060609606975724) (lf 120953259130916) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1253525) (lf 1008919577168183374) (lf 1253525) (lf 1253525)) (node (lf 12953526441) (lf 9297996778346138517550) (lf 12953526441) (lf 12953526441)) (node (lf 1892455) (lf 882806688410271800) (lf 1892455) (lf 1892455)) (node (lf 3326221) (lf 1098999263142838320) (lf 3326221) (lf 3326221))) (node (node (lf 85835946946058649289785356) (lf 117657408552976) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 178127595151426) (lf 131954281152576) (lf 178127595151426) (lf 178127595151426)) (node (lf 1974385) (lf 8117233999950018412552) (lf 1974385) (lf 1974385)) (lf 3408193)))) (node (node (node (node (lf 1204357) (lf 3342667) (lf 1204357) (lf 1204357)) (node (lf 1319055) (lf 85772107743256) (lf 1319055) (lf 1319055)) (node (lf 1622212) (lf 136353267253326) (lf 1622212) (lf 1622212)) (node (lf 7986913395) (lf 9003074032256896827400) (lf 7986913395) (lf 7986913395))) (node (node (lf 11342585993) (lf 3219847) (lf 11342585993) (lf 11342585993)) (node (lf 101716168335497) (lf 9298167903037351002136) (lf 101716168335497) (lf 101716168335497)) (node (lf 16443285653) (lf 860278798225293332) (lf 16443285653) (lf 16443285653)) (node (lf 141303956283577) (lf 93463857414180) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 79724190736521) (lf 1376323) (lf 79724190736521) (lf 79724190736521)) (node (lf 16443187349) (lf 1080963977402253366) (lf 16443187349) (lf 16443187349)) (node (lf 140752589668572) (lf 1004411579695415334) (lf 140752589668572) (lf 140752589668572)) (node (lf 2056383) (lf 7231925411090868355114) (lf 2056383) (lf 2056383))) (node (node (lf 1253401) (lf 8264825971336519286800) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665754) (lf 9150593962542034059310) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925227) (lf 122608700686404) (lf 1925227) (lf 1925227)) (node (lf 3178789) (lf 9002893914660080746552) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483134469) (lf 3178841) (lf 2483134469) (lf 2483134469)) (node (lf 4362346525) (lf 1116985076766146584) (lf 4362346525) (lf 4362346525)) (node (lf 8634058124478159274122) (lf 138555109113976) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1675405039932162148) (lf 76971183144972) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 11476885643) (lf 864780748316999696) (lf 11476885643) (lf 11476885643)) (node (lf 102816082649227) (lf 95667980976156) (lf 102816082649227) (lf 102816082649227)) (node (lf 8120885273) (lf 1062972117538930708) (lf 8120885273) (lf 8120885273)) (node (lf 16980599019) (lf 97863514603556) (lf 16980599019) (lf 16980599019))) (node (node (lf 12013707411) (lf 1080963977066709046) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 14362673238) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990885) (lf 1004411579963850794) (lf 1990885) (lf 1990885)) (node (lf 8657969217) (lf 101162049536048) (lf 8657969217) (lf 8657969217))) (node (node (lf 720660063086346376) (lf 1116985076229275664) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 516155) (lf 138550679928886) (lf 516155) (lf 516155)) (node (lf 68727060930667) (lf 1099000917913403462) (lf 68727060930667) (lf 68727060930667)) (node (lf 3440943) (lf 129749620490300) (lf 3440943) (lf 3440943)))) (node (node (node (lf 4764803079) (lf 3514795) (lf 4764803079) (lf 4764803079)) (node (lf 15100813457) (lf 8855256894083166552088) (lf 15100813457) (lf 15100813457)) (node (lf 53331750412305) (lf 9298167939321234718810) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980549861) (lf 81370840170516) (lf 16980549861) (lf 16980549861))) (node (node (lf 10537246853) (lf 819744752580083736) (lf 10537246853) (lf 10537246853)) (node (lf 91277957943850287122137102) (lf 8265006121918684200988) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 9224371956933029675162) (lf 122608834625572) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68726792364093) (lf 990899676335603748) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1243008891927830532) (lf 1008913531800387648) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 66524816023577) (lf 1135030262674980960) (lf 66524816023577) (lf 66524816023577)) (node (lf 7047258181) (lf 134153237332016) (lf 7047258181) (lf 7047258181)) (node (lf 3219847) (lf 1062957271447273520) (lf 3219847) (lf 3219847))) (node (node (lf 14698111123) (lf 102264245534736) (lf 14698111123) (lf 14698111123)) (node (lf 1153027620231119008) (lf 136351925076026) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7449927727) (lf 1098993770618060882) (lf 7449927727) (lf 7449927727)) (node (lf 3506487) (lf 134148204068944) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1188959098322862084) (lf 3285391) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 56628540203047) (lf 117657945423896) (lf 56628540203047) (lf 56628540203047)) (node (lf 14430134419) (lf 1098953083654496264) (lf 14430134419) (lf 14430134419)) (node (lf 16577781975) (lf 909808493958610964) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745222791) (lf 819744752848519196) (lf 11745222791) (lf 11745222791)) (node (lf 1466419) (lf 8855446047466539712540) (lf 1466419) (lf 1466419)) (node (lf 15101304989) (lf 129757338239012) (lf 15101304989) (lf 15101304989)) (node (lf 1153060609204256988) (lf 828753594659766310) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1237015) (lf 1117010366271782998) (lf 1237015) (lf 1237015)) (node (lf 16711622825) (lf 8265006131814288850990) (lf 16711622825) (lf 16711622825)) (node (lf 7047274535) (lf 101162049855544) (lf 7047274535) (lf 7047274535)) (node (lf 3522833) (lf 7231952437086679138354) (lf 3522833) (lf 3522833))) (node (node (lf 86322065875085) (lf 136349106503696) (lf 86322065875085) (lf 86322065875085)) (node (lf 1459221259480481796) (lf 8265069192104676802624) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 70926084186217) (lf 828737101985349640) (lf 70926084186217) (lf 70926084186217)) (lf 3522881)))) (node (node (node (node (lf 1204359) (lf 3539279) (lf 1204359) (lf 1204359)) (node (lf 1269903) (lf 9150287705672744402968) (lf 1269903) (lf 1269903)) (node (lf 1605768) (lf 131955757547606) (lf 1605768) (lf 1605768)) (node (lf 16577896691) (lf 828739301008506892) (lf 16577896691) (lf 16577896691))) (node (node (lf 1006739467) (lf 3539325) (lf 1006739467) (lf 1006739467)) (node (lf 101166412513416) (lf 819747501627588636) (lf 101166412513416) (lf 101166412513416)) (node (lf 134154513055892) (lf 122605479002132) (lf 134154513055892) (lf 134154513055892)) (node (lf 136905708437688) (lf 101158828245028) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 79724123619464) (lf 136350717468792) (lf 79724123619464) (lf 79724123619464)) (node (lf 16376021140) (lf 1008908582387449914) (lf 16376021140) (lf 16376021140)) (node (lf 140752589668512) (lf 945860936248999974) (lf 140752589668512) (lf 140752589668512)) (node (lf 1958111) (lf 882798990822244394) (lf 1958111) (lf 1958111))) (node (node (lf 1677893641) (lf 7084252365015470014480) (lf 1677893641) (lf 1677893641)) (node (lf 855786745484361882) (lf 7084387493895012302902) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8255266859) (lf 1099000917779185732) (lf 8255266859) (lf 8255266859)) (node (lf 3309861) (lf 101162049732664) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630814725) (lf 3342681) (lf 4630814725) (lf 4630814725)) (node (lf 6509830169) (lf 7084333434206809341976) (lf 6509830169) (lf 6509830169)) (node (lf 100949364644900102929432590) (lf 9298122896727891165262) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16712114419) (lf 81367081975828) (lf 16712114419) (lf 16712114419))) (node (node (lf 1155085) (lf 1008895936393117712) (lf 1155085) (lf 1155085)) (node (lf 1392780) (lf 9150368772665060474908) (lf 1392780) (lf 1392780)) (node (lf 189124053827608) (lf 105014769303588) (lf 189124053827608) (lf 189124053827608)) (node (lf 16846315707) (lf 101160438923300) (lf 16846315707) (lf 16846315707))) (node (node (lf 12013756563) (lf 12483584058) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669479) (lf 16644374648) (lf 135802102669479) (lf 135802102669479)) (node (lf 1892547) (lf 12818284592) (lf 1892547) (lf 1892547)) (node (lf 17249050849) (lf 108856349261872) (lf 17249050849) (lf 17249050849))) (node (node (lf 828750302635262088) (lf 7084333429808762830864) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1564859) (lf 9298239977124063477814) (lf 1564859) (lf 1564859)) (node (lf 1639378441600868458) (lf 122609103339594) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3244337) (lf 909834882237677636) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11208302727) (lf 3228003) (lf 11208302727) (lf 11208302727)) (node (lf 319523) (lf 102264782405656) (lf 319523) (lf 319523)) (node (lf 1513262256791076880) (lf 105014501302310) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 8121147507) (lf 882786895388966932) (lf 8121147507) (lf 8121147507))) (node (node (lf 1140973575) (lf 864774695835664408) (lf 1140973575) (lf 1140973575)) (node (lf 1071961176664260774) (lf 117658213859356) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 68725987057755) (lf 14965932068) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672121417788) (lf 111056043720740) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10537312403) (lf 1135012670153392192) (lf 10537312403) (lf 10537312403)) (node (lf 12416639145) (lf 6863008546213539004462) (lf 12416639145) (lf 12416639145)) (node (lf 7315693605) (lf 1004410480989077554) (lf 7315693605) (lf 7315693605)) (node (lf 3178761) (lf 111056043720752) (lf 3178761) (lf 3178761))) (node (node (lf 1286173) (lf 105562780467216) (lf 1286173) (lf 1286173)) (node (lf 581699) (lf 8855419042361449857082) (lf 581699) (lf 581699)) (node (lf 16175194319) (lf 129757338239080) (lf 16175194319) (lf 16175194319)) (lf 3359035))) (node (node (node (lf 84122371432583) (lf 3506545) (lf 84122371432583) (lf 84122371432583)) (node (lf 96218610196615) (lf 136349643374616) (lf 96218610196615) (lf 96218610196615)) (node (lf 120410953375891) (lf 860278797688422412) (lf 120410953375891) (lf 120410953375891)) (node (lf 2039929) (lf 1062930883168305172) (lf 2039929) (lf 2039929))) (node (node (lf 1187857) (lf 10940022812) (lf 1187857) (lf 1187857)) (node (lf 12550856883) (lf 819750800967778350) (lf 12550856883) (lf 12550856883)) (node (lf 1826911) (lf 860280998456541222) (lf 1826911) (lf 1826911)) (node (lf 1007711) (lf 1062940778772693030) (lf 1007711) (lf 1007711))) (node (node (lf 3691175943) (lf 1117015863829921888) (lf 3691175943) (lf 3691175943)) (node (lf 136902151184537) (lf 117659421818926) (lf 136902151184537) (lf 136902151184537)) (node (lf 16577781959) (lf 122608834625596) (lf 16577781959) (lf 16577781959)) (node (lf 3326229) (lf 1062947375842918450) (lf 3326229) (lf 3326229))) (node (node (lf 121506572181645) (lf 8265105194513416765456) (lf 121506572181645) (lf 121506572181645)) (node (lf 56630687948871) (lf 9150548936441364922432) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454063665) (lf 990866690986606600) (lf 62129454063665) (lf 62129454063665)) (lf 3227973))))))
set_option maxRecDepth 524288 in
private def p29880 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe821cfc3bf073d0a4e1328292851f0994147429584ca0a52241c3eb09050a36132828c8963143425844af8a1a12ba256c50d09590d161e0834486930f041a4495b81e6256a187c269061d0aee13382ba88270f9c209443387d210ca21ac3e9086912a628684a88957143425543d5877a0f521e9c3bd07a5136e28584da89af142c26b44d58a16135226cc50b09b1146628485188a2f142428b451d8a121472852c3e721910db61b690c48a9b153485250e7849641da80cc50d203120461e08810a1cb178430850e38246018c1484891910618da3c1c8910f050b8614682930afa0b823c7c78f0421438609c81332102418286fc15521bb217c1fa47d391221f4a86dc063045d43661278122a1af18dc86ac3f51006222a869c12d2161434612883d8a19f1df444550cd80c6431c14850cb80be01ac20d50c980d6160c20946b584d21aec35a830ea18f03dc079802a87eb0f741fa40218a7e008414850c5878219c40c383488a3713d428d4e559caa3d140f38e2ea1870f0c077900ea183062485550bf838607ca3c5c7f90f1542f635d83a0a17717742ed854ea1730f040c38344944b42e45148353144942e61ab8355162142de02f90b58086026a859c1250ff542c61ee803d02a6217c1fa4b19963228da857c1cf01a20802856c73d0b961bba855c50d0cee103425750a984a606e2853c3e90b62153a852c53f00420a4a1d1c3bf074506d6109821d03691ece2ce80a30a620aa443087eb0f652c6659883511631428e00f809aa143017c149509f8b0215f4391509d855a0e8217dc26305f5426e12381b496f30bac5bc509997e22b9c1d48bd687af1d041eb50978aea015c2c88079200b21ac3b2c84b0ec91ed680287b4a12b038416b43a5877e0e92849c3bf0d760e92848c24901aa0482171c3c305c5423e1de824b07a5423616f908b8bd217942a7508984c2028c155451f8e92147a843c55707e93936726819f1bed421638887070d41420e39486dca1030624256507f842608740db507d84c202a415548039096200a83dc12f0076406c7f2d01502a51df6425877c90bf20143bfc7eb0efd1eb62c18fe484170ef43a6820a8ee7116c12187350a0217541dd80e1070a213442988a310fa1e343da88a10ee621ec16a82d7022604543028607054a15dc02a80a3005a16742a982ab0f621eb4425888f0eba217c3d380110a6209ec0be866504221c140e086a507490b562ea83bb05d6038416a507981de048283bc74107b141d639683cca0e7140439a845b0a2941c612a83d88def035406886f700c600aa1f9c3dd0aba0fca837c55b0da61702836c7ab0f2d3c5e78d83371e2d41ae0928778a0d30f9c287850d0825412e12b904a837f1d340df47c381520aa2092c8950f85047e0928217023d06fe28482590a3d06ee0dd8215037d419e0a1848286670ee4199407580660fcc03a90658ec21ff2831c03307e541861f3806501f6104a82fc3371fc941760158feb06160d2282dc0b10861416622d845513d9415e3f6905591461ed2829c219045604720f8c5010a2a07c4828c84f0f0f22743c3504f831206f240cd00510311ade35b86b50a9d413612a904b81de048a148c2650521412605884329fcb09947f243db877a0f6a823c20f0225411635c84f30de5410e0e284c6a017143c07d900aa08302c421a444f87ce0b8c227806b082540fe35e847909ad40f6077811ea0771fd442ac85710a940e628484f70a35082e12c83da84130824109820aa06f15e402c8404a06b093c0de503384de40c603b902f8f321d8644b8760a05b1784307502b84ae1d3430946a388ca126234fc6a30e121a7a814c8730f35409e368863884e3097401b8270a04b16742de5023848e06e2810c7ff10e7223c439501f8da618e2408c67b03260d220d6c811112a1fea0d3c1ad034e08ba1fbc561007a0fda80ec12f02a9406e2b18270a03319ec0c984aca02f055480ac79d0ef721dc3bd5013842e085417187190695403e2f082e28c27142428f45c387d2403a2dfc5c30a4616fa306c60d0e16184a808c59b0b81403e2d880bb0865403636183a0a007153c2f686210e4504ce09a8133045d1e8e80187a2a01717ac2275009878617ac1714fff87860b827efc50f0bd6114a37bc1f703f6034411781331fbd1bd637a87070ded3f7e13280d9005607dc0fd8fde801300240018ffea00f143c227480f9096203a802c8a310f1201e44a88108ea71d4c4034007800e00042bb8278a007225443147ab912a1eaa409c809102520c600380030b3a0aa23adc75b1061400600480010aea100a432c5910eaf1d5c43246318b2214a431847c98eb61f22404c75710113ffe2cd84249ffb1a2c2c84ffb8e52181a3d2c8970f490b761e182dc9ff322543d14ff78f8e3fd644787ac9fe715dc2c84ff190a63fbe43e87729fdb06340c8802a9fd7063c0c5802a9fd306140c1802a87b30ef41ec4fe781c20b9c08a4fe580d60a4a7d2c7df114622621e7c3b5079d0206040808d0055256e387870b055e0b82496c5ff0bfa3e92490ca7f185e12d461048c5842e087c103426f84ba09ba45ac8b512b622e41758920916b22d449682e7118926f617482ed13793f8e7f185fd0bf23d1a7f1cf490bfe3eea45ac2e905da22d27f0c0631fbf019c11749c785d20bb44e343f187ba0fc27eec2450799) (ReplayFast.packedGroup 6 0x20243b351b7838e0e5a878c0fb21e146d6063876f100946ce3ab87fc918b08244628207236604728adc24d22b546ce0218083039d46061df9180a363010c866802aa35f433404d51ad843e048a8d5c2570a3d46a63d6841ca20b091488251a781d604828d2c1dd0745468e12b873f0c2546862058450a33f101c20b519d879e07d48cdc7890fe946668a883f48eef174c0718776a32f085c30951958e7a172c8165193a2ca0ab41ec8213042e45828c8c7132269463e3a59070a2171cfc885518d855a424a8aec1c322b9073e0e681cf0055462e0c484aea2bb0eb48ae507784aa41da8c4c8790c09461e0e89092a30b07340b08204a30719cc39151818d7e0e8c313c6270e4545fe125917d8e960f628bdc59122f31d5c3cc51778e160b8a8bac6c3074945ce07085d50eed45c61569135043e424a8b7c1c3075207d28b6c3af0e5a0f3a8b5c23522ce175e1d685d6a2d303841738112a2cf13943958400a2cb0ab4383870b074a458e10f91348ee70bac3b95161a26a1c4c1d2515f838645763568398a2b71d2428e51598e9618428abc3cf0dbe059644487ee82b305940ac802aa2ab09f41a58225201d454e06585910eae1d9a88bc0db041e445a875c73521d641ca8a8c7a11009453e82a8770811b0234069811ea29b3fac1a5514b812e047a8a4c6c509b5451e1398334a28b09441bd83daa28717242a7514181a6033c01545d78d5a070c1db84e50e5608e4280884d109e1f7c3c3888907320e5c0f981f50dbe1b7481380a30b3a186c09685bd10de1eac092879505520bec33385d710b544fe22d82ed220944f60c38348a203174c880513b808e036289cc3cf221e044a89bc0ed024544ce2ea82e9226544d61568ffea267444c4408604a2631b7c3c5c78b113d44be0e586b3073144b67f481b6a2570a941615129842e08940db5127830e0d2a892c4090a9d448e02f8290a24343ac2005047a08e07d288fc1d309b110f62e9843ca23b071427184c78d56131a88dc40708a2446638c84aea22f0e641528ffea22b08e42005113846e444639b83cea21f1dd43fa510d81de3ffa885c4f921ed442639c83cea20f03bc87951058e720f3c81dd03b0801440e0c381b8a203038c21e50ff90f6181a440c7f7110143f61298612a1f7095c28e50f984ae184a87bc24d0a3943d607782ad21e717847ff50f18bd63ffa877c6ab098918062e98600a1db08940de50eb8dbe222442750e99d62186475550e184960f6a866c05b00ba08ba864c21110b91dde08986050eee220284ec5df08a1425600e809aa11b158486b50878bbe182283dc407095d225e3558896a0eb038c08a50639d461584758505d807a435a821c5e105bd1f9e3f38858a0670a941cc50278dba156c36f4773877e1dca80fc3c321c11bde02386f6889f0f0c22747b384c21eca80dc3c120b918c62aa863085c309941705013878642320f8c23903e101d61ee80749fcf00c48194fdd84ca433258cc55b204d28962b1901e8a37142428d48ab8066421a454c3bb2129229e1e1909c914b289458c48a3876a41d244ec25d20f5226e1ee90628f8716843e148978a06410a44ac2192025223e01d901a90fb158c13748578cda1a62425c55904dd09ae12e826a87a30ed41e842ab84c20aaa154c261055114561208fe68803140428a43df87be1002202c3df08090cd61dc833484f7097c13d427984be09e216bc3bb05ad10961f0842486630ee4198432f87720cba1cac3b7072909b612e826c854f098415342fd84c60bf2423c3b51fb90f361da83cc87970ed41e547f9807a0fc21f7c3dd07dd11be1f1846e88070f7c201446b87c611aa236c3e308d9131e28184c6887b141c21e47918ff21e423fbc7f90fed1f9e3fc87e68fb31fe43ec47778ff21dda108c85704211e2642b8788903b215c40e47eb90ae211a3bac8570ee91e1642b87848f831fac3e047a18fd61e823b7c7eb0edd1f363f587cc8023212c00848279096209a3b6c84b0ed920ce425883290f721f443d481b90fa206a444c89d1135210e44e88428fc322743f0485b9146216a3aec8a30eb9210645188408fbf228c3ef47cf91461f3a43bc877111120f643b883c8fd321dc3f447dd90ee1f72424c88f109120964478824902b223c40a47bf911e1efa3b4c88f0ed120e644b88389047225c41147db912e1f6a3dec8970f791e5644a87948ea322543a8482b912a20aa382c8a70e092286455870490c32294382485d91521c1242dc8a10e0914c642e85308f2b216c298479390c214c2108c79304211e463ca82108f1b1e44108475d8f1a0842008c75d00211d663ac80108eab1d5400847518ea200421c9c3b707250e5e1db839687330edc1cc44c58a061312220c507088110fe283843e884f0f84213447187c611c285ec3bf2179147e284851e87af0ef41eb50a184ca4282840c50d2101429e13390a6a0bf160c82f5073848641ca83ec5a120f941e612a9078a0b70fa482d50678c56419a820c3e920810fde1ee83f6a18b157c1385039849a40e2824c3e9209140de1ef9036a07f142c81f500f8786403a806c3bf20190b7e1e182de85cb0f0c17244538a1e114a269c50b09a510de1f4843688630fa4218442f87d210ba226c50f0899112e287844a88a3143c228434787820d1a1a5c3c106950d361e0834c874f0efc1d343a1877e)) (q (ReplayFast.packedGroup 6 0x30721d8c1a102a503960728d0e83cb1a2c31b40e59976349c2ac8633007609bc3cf876d028e0efc10c822107860ef40728d0703ca31fc10081e715920e1c67f83b10b520aec04e80ca87630b1c0f2c0e51a0e32ec69385590c6600ec137879b10e60efc1e181e5070e33fc15e80af057634b468185972511079631980e51a0e07946988cbb1a4e156401d826f0f3a1fa43cb812525460bf41d8861d03d6347c2438d2281cb079469883bf077a0c4c4b08cbb1a4e1564319803b04de1e7c3be92a302aa07946988cbb1a4e1564319803b04de1e7c1d680e483cb32ec69385590c6600ec137879d10ee1e7c3be879710564a8c0a38c5f077e0ecc1e083c3077a18bc94c8321063e0d3c17b929f1a3e407423781e703c6079431c8a2518fe0eb46968b9f16ce0af48f98cff059a340a319cd27192e244418b8d310d1632ec6938559249609b43ce88770f3e1db464b891106ee0c5c69892990622341c68783bf07860ef45e58633070e0eb43698cff1a5a16a415e92a6a497325c48883171a624a641888d071a1e32ec6938559077e0f0c1de924b04da4a3458d879f0f3a0e1c3b6887719fe18cc2d482bd075a4a9e15d8c7f013a00dc065524b862e1a2c69849119a4e342c3498910979b0f041e183bd16c20d5451f491192220efc1de896185362c6a488cbcd062a341c65d8d270ab209b468787990eae1c8438783bd070e33fc13389610c9a1904328829b1222340c9258b2f0b1a182c2e2856f0a9d492e2f785fb249634b24b0c3bd12c12f366938d0b0e1e1c741de8d310d361a344b0c29b1661039e0f58d0e81cb1df465d803b254605540a9823304ba317c1df83b307820f0c1de86530cb230344b08bcd175a2dec91181c302f21f5c10880e701ca0042952c3ad17854a6630d92991a0d4a8e097812d1a3e4a7c68352a1896e11ba94fc3bf07824a760a1862b061d4a6e2d385cea5330efc1e086150c320c3c0a18d1ea25702fc89552978d1e18da943c26b250e031a94ac003000a0aac7fb82fca5271b1c2e7529198120d545d5528d9a5a343c38b870f077a4a34698528f82a6433c31b528d8dde1b4c599528b8aa64a262fd85bca113167484452878ed21e6a942d00708254a0e01d928182a64054425527f8b7a149c2c6527d8aea015c20241bd813206f293dc03b24f3054c93bd01504dd49d6387871d0d4149ce30e813108dd49c6137863724df21dc3ce526d8e1e1c7434c526b87820f0c934c05f051947962ea91e4a4cf0edc356885aa4cb1f3c3f652638e6e09041769138a4c31fdc450525f807e45461f7915104dd4976133826505bd496e24084b08c531d0c30546278c52189a92cc6ad0dbd0c76311831ca38700ac86391c2a4af00ec13552559ffe0b8c15882810a9d494e28e92518e1212ba927c613249b085c803524b8b52173a924c189036d491e38487190c15491612883d2a48701e4817d02f04dd49060ee86c509ad48fe39d923d8c961a7291dc7450d3948ae07580ed0055489627b874521ed022e045807f0055443e88783d0872f070c3568396a3bf19e41a651c58cd2060419a515f86fa477a2a6c25501de15349158ffe98a313940fa454d84aa48c483c907701de099c15280af244e48b41398c5101aa034c8c981bf07b20f4c384837106ba15343d68c2f22be2a5c8e28fed2449457e5718bd3176229ec1d6915f244648e63e987e2a38b471454b52378e1248ba8e2c4af2449314691b823903be48d41b882552462314483c82a5017e41dc8c992111502471452f5237a46a0dc412a923118a241e406a8a16a46b09541e952338aca0fd2918c37323bf1d1c1ed4c518972314483c82a5017e03548c98ae723be08fc5eb91c583860eb48e25131875a44c28e2d1c522bd314612a8c5106ba0f4a917cfeb00560c041a4522d85c648ae38583d8a09b0c141d14c51a0f2489c077825507b21c2c171904d077a1c34020854d04ce02bc02f802b027a1eb43a3870920ee12e425a84a918a148a67f684aea44f09541b783d2a44b12dc626522386aa05e4910c6630669487e0c9822ea43b0edc35685d310b5486e0c984b0a433137c5105217839a080290ac4b9124104f60a0813d045d484e5908b5b22be2ab2908ca8109ca285a907c163005505ee0bc817b175d2f7e35686ab17bd48361b7870b07b5482e2718426a41307441005207849a13dc28c51a181f2177c8d0520583a20e92901c455182d48062f580fb08a147fe20a829ca3fb105415151fb812e048a884c245221147e68fc85cb0c1947e688591f701aa452a8fbc9f7185e116c61951f584820b5439b90550fda0f428e2d1c503e9462642d9188a08f08d43ba8789208d46360e8918c8eef1cd41218776a3e7060433482110fae0cca8f8c0f7050e0b8a0aec15d02da00aa8f7c473095947b602a827aa3a317ac8e851eb85ba08941a651e98e9a1472875c6ad21d5479e35586dea3cb0bac30251e3a38a07ca8f0cc2f23bf139457351dd83160d128edc81b10a547660c984aea3af1f6445051218e5644828ead0c705c5474e2e89116a3a303ec17151cf83a208128e6c1d7045d472e383870b09b2472610f9006a38f1e2c0fa51c58f121f92898c1c30d5a44c40fa51c3855e3ffa8e0c3b70fbe1d741cb817705ee0d228dfc21f09b146f613e82df05ba1c648ddc225069546e623990188ecf) (ReplayFast.packedGroup 6 0x220c31c86d30daa33cc673907d19b2325c26084c908e233823bccccf198e051c18f883503be00f409681550ef21dec092880116de32fc1c382fd0a4a0fd23e6c2fd0f9a1e4a41ac12d199e03941df83c316de32fc1c388350c3a338466182cb19da2aca41acccf025a2dbc65f8387007a0bf43e587cd0efa20d40aa8ce119db07ac2438ce696df4bf49818cf30b2e157497f4835999e201441a847116de33b41f98cf299db13043758c9719ce130c66c4b6f81ca0efc1e183bd07e633cc97e8cbf19860e1c1658b6f15660ebc5b34cdda1aa18e25e6cac5174e0ea45d047b1998e03941928c7b0e2e08843d885250aba15846798cf9179a33746768c93091e338424a813119ce135c17d8c970f96336441984c308e133b6096803d02a641ac17d4cdda5fa32fc0728325077e0f041de835719ba2e7a5e6d2fd197e2f3466ec387199d2f361df83c10ca62e923d8ccc70f62324c0728325179a04c46708cdd091e33e41a7870f04320f0438e848919ce147434e868f0a262eea5e6cc9301ca0c945e68ced19f12f360728325179933b62478ce10c3a0bec85983ee979b186c17d812511064a5a3d8c147069e0c62073c0e719da334463d87b119f20c541898c931996333c6eb8bcd197e437c66180e5077e0f0c1de82cb078e2d9c55a83ad0cb22dea86fcc93007a077c86f52ff807a0efc1de83f5100a1ffc3bf887302aa1704950c3af25492f3601e83bf077a4bf49818cf31986165c1e383f5100a1ffc3bf887302aa4a942e047b181ce4a7c6768c7b19a21ec496d8c93077e0f04187812719c218645e68637007a4a8440083f4a54300f43bd875b20df4a840a94bcd807a43523d8d29f19c218642a19303197e41bc6798bcd0f6218e4441882b08e213048208cd90152168497f47b18a864c0c65f83090a9203941df83c319860b2c66786d519ce1ec40548cd9192e4c3c1d583af09e22aca987c3bf07860ef45b383ad09e22ad23d8c0e505960f74134825f077e0f0c1de87b116ce0eb455a81ff01a2035c649802b007a055402793078ea21de23d8c0e505960f1c1d583af19960a9c18887b119261df401e8154a5d30efc1e183bd16e20eac5b44bcda0de33cc94f800f25d2324c1888ccb199e150c9818cbf19c218649838637179a330a983c88d0f82220c0239303197e039438b822125fe168466c80b1192e135c0ff80d901fe4c1c66152ff8f564c0c65f80e525fe0aa2837c543260632fc2ce929f19c2186466788878da618e4443887320dd4bfe1658cc299db039c668855719d9039e97f85650ac6366c18983151ada329401d8dd701ce495a986c01700460362810c3f5204216f2985c19f24f1375e0938dd6a6130eb45cf52ffa4be4bfc6c9530785960f1c1774bcd81ca0f1c165816f17994c1616582f0a6070efc1e192d0a6031a3431b52ffa5fe466601f919910954bfe13687990eae03942bb858f1a8617fc6c352fd877e0f0c2d492d0a5f7130c2135029a05216f297cc57525ef17e42c752f58bfe163a979c38725294bc62ba858e93fb184409085ff021627f2409c813084928fe17582ed147d4bbe1df83c325cd4bb6311854ea5d7150c15d4dd7825e0efc1e0929f061e18946eb52e9825a04bc663929f19c1419601983f520ca01da973c2c7057e16a415d52e58f560aaa971d2e30ab2155c66852e39b26159467652e18fa61e3296fc53b0b9d4b7619092db063516363ab858ca5b70efc1e092d9826e0c3a3dac2eb23ca1ed445452d78b4e412296ac6590b9d4b4e02b8078a5a302bc15d52cf8146031a960d2c104d94b36960826ea59714ec14a52c9877e0f0c963c5b101760aea962c79704d94b068bc858ea57f1e8494640e581ca0f041e192c1051a4afc925c09924954afe07283c107864b04146871d1a06089c257870f04324afc33f861325874abc60e921514ed4afe38e8d03044e12bc3878219257e0a5c350861312414b06072805f257f340c20e52bda55e29dc95dc4b918394ae608589f4a56f0bb41758b70a56b29fc955d2ab17694ace0cf8d1aa563277c4e082e913e94abe2528921096612dc53d52ad89862b82955c35106aa2fc2689c5551a254aa60968152a54f101423792a38eb6203294cc55922f745ec425528d8062212a940c4b518a9492e113821923e705bc0db519b8ab2164463fcc7f10d934c625b84b913fd280e501899b096a2822693c70f07821c741de8d269a5b141c0748210931b26341a989909a4f0e0c691c6530d31347e0cf80789a3704b49404d138c360792008c0110f3d340e1e083c31977160c0358294992f169c82040e581ca325c65d8d13092e1c3c10c8d030a3a346c69182270e3a05bc24684ad0a26307453d84b71a1f1a644904d0b803a036265dcd071975340e65d8d031a26341e2b2925e9a0703942498c9699ff16f443a8c7f8f4209b262fc7970f3e1e6c403876d10e6109406384590b792b268cd81f2944b068c03c49618ab2497a488c57507bd1fa6375831a81cf1e7c3be83b081cb4a8c3f4879d10ee32ec01d879f0efa055448880e501ce34c2072c0e5253218e41d78d0e81cf32ec01d92a301ce348c3f4879f0efa054c0aa8797024a03940d08d0b0626343c68383a905fa18742438d1e922332ec2ac8d2681cf4a8c65d803b0fd21e7c3be80e702a91fa692b8cba8c671e7c13743b38a26))) (q (q (ReplayFast.packedGroup 6 0x3e03a80090a12143400740758012065c38685090a1a1c6c687400f896e4aea004d3391b7e0fb42cd80091b2e01d46ed814f1baa130c0b681f11bc61864238800f000a109c0d683f283e3053c6ea80751bb64ce46df84c30012365c1f6816d110e359c1ff8315196905b62cd882f0eb62054400842700060fca0a7c3ed0012365c286850b07d6419c6b3933d196a00f40968ce707e501d603a8dd50912119c65a4075a67236fc1fb80a91a72099c0528c91013a002c1f680091b2e15740a781f107fe32d40b4816d094e36bc1f3815d00c231cc03a80d887ff0fdc007800319ce0ffa1fbc3ff0ff6201c1f693391b7e166c213933d196a119c1fb8dd488cf00246cb803d07fe20143bf850d0a160fac83392a91acd0fde1fb8dca884b018483443ff87da00246cb855d07dd0fde1f680091b2e15740f8846908ce0fdc63983ff0ff60fba1ffc3ed0012365c2ae93391b7e166c1f0850d0a1e201c212843b1b5e42940308d2b20d2097c2b7879487ef0fb40048d970aba4ce46df859b07c21434287803311361fec4038425087636bc8528d2b04be01543a84009801237541fb8de307da16d499c8dbf03e21c5438685090e36142c34c83ff0926376c37684c30da231642598c5687ff2bd4004c3ed07ee378c2ad83e5267236fc2cd83e1029e07c4114850d0436142c833848d1ace32d4131861b025a12146ed81b716321054441888b1b5e201c3ca877d07fe00240a943f787ee122c6ea43f7829e07c4114821b094e36bc20a8497036d0fb60a781f10452086c1fb83ed1432365a1f6c3ed07ee377c0a781f10452143410d850b267a32d40db803d26760fac8338d67025a4cfa99dc5670e3e1c346ea849b094e1bac6d7806120d214ec30885ce87ef053c0b78de307ee376c99d8d970ac214342858cb526860fac83390d31acd4d0e1fb8ddb093e4cee249848515eb4cec6ea43f7a67236fc0a782290a12086c28783f71b2e2bd40db84151b9636bc9a0c5130876304a57acaf507ef13740a783ed02de365c6f1850d0a1632d4250803d07ee0fac83388051ace1dfc9544a198916125c50c8dd4a67f054c3bd880107e14cf60b7814ea677053c0f882290436286650c81b695eb365c99c8dbf03e212346ea84c30e1a142438d850b0d32309428584b318512bce284850b15e612cc57a4ce799ce201299cc50b0a1e4ce482d8c9080eb03fc03a5339950e4c6c99ac0bf05894cce386871b0d4118ce3b68632950f142c28780bb0b6210da50cc4a7082a36ba304c77b10021fe20a7c6090d8e28640f885090a1613f40ef9333092212542438d97196a375401e87f9025e053a542c5090a1e2a12304ca871b961c7c38685090c124cd453d933788aa29f299ac50f14e92a1e5408a190dd64cd2542ca8509662a1a99ac1f126671c34284871b0d324aba998c5d301c64322994c2ed265149de0b286da829b00ec2b1927702994cbe286850b26394cb638a870d152319643784a1f8436088c2858a8f09c24c9450f4a198e1a286454887150de14cae1a4834b06060a142a74a919bb614245488a7b152f137c5404a918a1629e250ccddb0a12142c995865914322a5c54684e515212a5e27084e3152d4cae10d8223264b05cc102414f90be053a991c8390ff907c60f8871f0e1a18424ffc50d13de143428789ff08ae303a4ffc5090a1a30720f8c5090a1a143c99581f11b96416461c845913fd07c60f8850b0a1a306a0f8c5090a1a3074995850d0a1e07c422a8c0e83e34c8c114821b012a06dc991932b0e6a143499281f109c205a456f41f1817e051c2868ddb03fe2b7c0e281f0a64b4c94991532b8a1a307a992c22d04364c92994c7370ba6090422c9327a1fe0f423acc7690eb14c9604a811ca1ff43fc3f953238a1a29da990c1650db940be817807ca63f04e4241531d87d6419a645c32305f5320664590a519014c6e285850f085f169c21753198d8a07741d25317875e0eb452e51578e5a1aac8ab53158b361574810437f84a20dfc1ed521984ca0a6a50cca192432286a989c7430d4146ce8d9858ea6231a4c2c84a039a62280a987c55503c941be3be883320dd4c0e02c8278a52717bc94952fb814a4bea62fc0a50b36317a3b5c77b0ed54bfe34584baa03b079c80e52fd83ce405e80b826ea5c71a2c2c5529784ba223a919c53b0521486e2d88434a33b154c97c90dfa2f209ba859c0a5018d41ae0e984da9fe7166c6ebc5f90b7934b6052859b084933e63ce887703c933ce19b829299db15d42c84ce78efe054a32bc6570ddd338633d921a99bb104c030841e99b30acc0ec839e992704c417e8c9304dd1ebe01d8387025a0aac3d787ab0f921e5c17e852504dd1e9e13c82f30f7e1e9a663c03f246532fe3bc8d070ef2039c65292571af63574652812d00761e5c3cf879910561df43ab815502a607ac6c6831f025a03942438d890c3a11bc25b92e31fe6364a649c1250f2d31ee01182ba96df45b43ae87ec912708dc8ce48878262187423848359a5a217213bc0e504be0efc1e1827704ea1e4c3a88597013a0aea3e3c00f05f91ec63fb88928ef3039c6688c7b0f62333c6658cc70ef2324c18b8cf90ac2186c3e38cbf25fa4c0c6798597110d1f1e665831719f2186c2b08ccf0f8e00140988ce119ba1b542448ce68f8f0e1c30d82fd0f961f1c09288331fea) (ReplayFast.packedGroup 6 0x14842bb857507e21a8c4908c97080621f468b8d0920d2013c0308c6300624a343cb879f10060af468080a90ea204c4690848d07ea0ffa43ec0090a1a143c85282bd0aea358c2858c97080614a42938d37015235fc1c382ab252a1eac3cb887c924314342878c8091230a5c85047cd9ff21d7a3d2c311040d0fc6286850f07e107c6103811d0012142c24787a519ca31f464b8497092a336c66a8ceb0aae07c41f747c9845a0b8a3d2c7a5040e0c5c99947a591221f341038009092e156424783ff1b16345418b8d71062a357c30e8131064a0bec3e287c90f4a1e7413d800104dd221e02a92428f9b081c24788910f9a125c6c547cd8a1e14348528891110e081c08e87cd092e35c424b8d810a16325c6c28009092a363c261850d0a161a4c2538c48912325840044887862e081e08e800918f232541038cb7110e1564448925f194d22462858c97195612444908cb0910f32e4443850b023a31e41038cb7192e32ac1f08009192a156412e8423195a22442988757193e25e62ac92f49123142c08e8c79040e32dc64b8cab0b420af464d4207823a31e4285850f1122325412e8207001215646568979084632e444383e10a621d5c2fc92e29243122c4908cae840f25e410344378a16143c058843692f3166c2ce8cab150e326a103c009192a25e4657848b194e15641f787ff10e6081a4bccc95023a31e40048961194e1244658816d1956248626185090a1630942898cac9123416c65548878a1a142c30c861b195e4c7465047cd892e321a3b7c1310c3a1f3238ac0551fcd06b6402876f259d047608e931b023a2a1c99a411d835a047438a8009092a124c01b8559110e0fd440287a104e1221e01b855907fe367c345917a8e2b06b408e87150072224238ac1ad023a124c4438cd5198a00242aa8cdb014a0fd438a8cde80eb10ec03a489189263352443c11d035a221c24a8d5a910f06b408e8887092a3702443c887092612546cf4887814a00242ab84951b9a0fd438ac10b236916ee2c687fc8ab715dc02a827887e315dc2ba83dd997a429466b411d99560474656843b195a02fc004871f045a1c3410d850f13fa327a08ec0bf045a08a4284821b19520f74653841518c206dc656811d0212264c4ff84b513e50f760048cab0072155c0d6842307ea1ff43ab83f10d8e0f7465b86eb1ffa32e21eec7ff10e6155c2cd83dd0b750fc60d680bf0a12086c111850b040213f21eec5fb193d06b605f821b044606b41ee8cb104060fc2211c50d0a1e15dc2ba8c99214a32a21f8ccb900121c34284871b0d321a2c2118ae709c230ba1eec1ad07e20f74386871b0d3205a6284850d08462484617816909c22b9a211c50b18510f761f881ad07ba108c24680090d1614242858dd909863094286850b0966306a211c0091b82156c34584228ab71c3438d8698884714246dc8513185d100e286850f0aee15d468c90a51b410ffe286850f0aee15d41fbcd15214a36021eec3f1035a0024386871b0d320f746c28d9f0d160fdc1ff8d150806345411485090a1a1c6c2858c4918aa25e424c84b520ce2a3c6af834d03622ee41928d70880715dc12f868b0aaa0f842618d8b08ce156c30a840287ff367c345855507c21434285850f214a36042ba83ff0986362c1f5906708ce357c2ad861504c6100e3ca889087ff08a4284850d0e36142c6248c5512f2126425a906708ce2a3c29e81b101320d2485043f78012143428783f71a2a429420d43f79b3e1a2c2aa85770b2221a443b83f709310f7638d81ad0e1a1a641f8800907ba1a2c38a83fe87bb00241ee85770aea1a8a1eec0090072155c1fa87fb100e3704201875307ba1c6c38686990e3e143428583ff0d2635e424c813908ce14f444383eb20ce152c1fe8d6904c61e542118d332196106c02182972386448a211c3fd0a12142c81b8075096612dc2118a8d0362106a443c50d0a1e33746db47158aae14a42bb85750d4600e486b46a38a1a143c69990a51b6d0ffe01c855707ba143428583ff1b820fd43fd8807080612641f590671ad2098c3ca8c290ab71424286850f0846311461e84e1096a2bb40b48a8488cf1434285931e88071434285852f0c2a4bec98f8dd887ff00e42ab83f5100221dc24c855707ef143428581390906185431b43f1835a0024286850b1b7a3774052855507e20fdc6c783ff1ba20fac8338d650c361a2c86b43ff9b7a06b405280091bba0fc435183f7801237742aa870d0e3612346e886990d160fb41f085090a1a142c28783f7094e36ac85284151a4a31bc12f80550b22218c43587510eca11a4940807887ef143461043f187da00040028039005a363c637848d082a37446d58619094e4a9a1f6c50d0a1e15dc2ba8d25214a36aa0d6c009035a32c465580a5192a00dc138879f0eda032c0f68ca284e315641384207a512327a0d6c48f092e00240d68cd519d6339466d855700720fd40f8c4c30ff620ac4438315199106b60048497091e02fc286821b0446142c10381ad1b1636146c78d7d098607b4577865315e506b601b855922a105b6285850f20b5003e284850b0dd613f2004c0091b2e003c40287a119e200fc0048d97029f1594137400f8012365c0a783f08013003c2458dd50012125c65a819f18e610546d784a70922376c284850d0766372a0a7c03f19e101d602c85790805)) (q (ReplayFast.packedGroup 6 0x115c59d4a198ac20fd24fec4c9086925fe2a585491fda00ac20784ae918b092446249218cf64762476c24b07b12236278888c8667198c19948eb855a4c62455c0af01563ffa447c40123b610fa446c47303a6135a445c24d0a31220e38c87130c5a42ea032c065045d21f6141834a888303a42ec84408f270d8c1bb828e8edf04b41f142798aee09e2351c8eb11da153a296c237048208f44c3452b8cfe4af2261c977096a25fa233c5e30a9d10de07184590ba610fa212c25923d1108e39d869887ef142c8e6437f8e8e0dfa1f8c25702410f76329869e87670de40dc4203846e45ba0b6c35306a22a52027c3f10916080c02784911ba1013e101804f02da0fc42538491045a086c6e3812113fd080e027816d07e21424286821b044613741d984a7092e080c1ee8c1d0a1a142c2708c1a87bb143456f43b389ba05b41f8848b0436088c647811d028e080c0f4850907ba370a0b6c3f10916013c284850f02da12441fb83b31b764d046e143b3891612441fb816d0a1a142c25383b31b72130c60d43b38a1214341d943f782da37446de84a70a1a143c6e3843b181d0fc602783fd082d0f8e01d901687bb144c57141f184ba223c83687c2809f013c286850f07b9013e027852d0062156413781f10d4615640b487990eae3ff20f8c3f10f260f8c027852d006207c4103849707ee22ac1ffc8050f42212a0f8c04f0a5a07c4018855926150fc6027852d0062143428583eb20ce0fc41ff86a3091e4acc10343ff809e14b4286850b07d6419c1f8928d0f3a21dc30d855903c90fde286850f07ed07c6097812d03e21e4c31583f084c740543d2404f809e368c0278cd7009e351c2ff81690ab24b020f8c50d0a16049c09784830f25013e287850d214a32f4287850d214a105468a804f040e155c01e83f50ffa1d5c68e816912f23412027c50f0a1a429468e84151a2a098c027853b028e04740f88921197a34bc21b803f0bf24c5468c4263809e14fc286850f0d4615541ff8263214a105468a868b13fa32f21ffc50d0a16186430d879320ce0fc2131ccd704ba345c02f86a30aaa013c2a0853f0a7a14ec0b483ff0846047410389210086119c21b87931b420f8c3ca85a11a6e02bc015813704c60fc2211ccd70d4600ec2aa8cf904dd0ffe431855502d23ff2027c42519ae013c1f8855904ba4cbc3c983e3084a05a443e8d3707fe24840b68da10b421dbc10383150d4618643ca92c487ff013c1f883ff0a5615649978793023a00dc211487d809e0fc42ac84251a2e017c132876f023a081c4908043026e02bc01583e524be36023b7c04f07e24cbc3c983ff0a5600ec2ac842384de1e7c3be83b1825e0ec2027c4251a2e017c38f822d04521c6c17b804f06920a547ff84230d4621f40a3831884c7098c3b7487d99ae15641318169023a081c490848f0f2618743b7ca871b420f8413687970f2a166c15e8db2884718bc18d404f884a345c14b912319ae013c01d81691b46351c201c55921be25e2027c1690e3e08b408e892119ae15646a38fff1b46013c54389791b66368443388731fe50ffe2128a1887e31434287887c87db49bc13741698aea15dc21186a302d20ffc44683f082d305a42ba857708461a8c345871b0e1a1a64201820702de124c1f6440382d215d42bb84230d461a2c38d870d0d32100c2b781470ede220c24283ed8a122a5450f83ec910708a410d81b706ea0d8420a90a11a2d1dbe0b485750aee108c351868b0a4214a431b888b0efa1e4c1f8812f0f4905a621184030aea15dc2b7888302d2051c0cf876f093e14b420a8a199a2e0a5c02f8cf282d315dc2ba871b0e1a108c34c86a30d16081c1f8888d07fe124c0b483ec911b1a2c290852913f9220e2ba857708461a8c34585210a52143428583eb20ce1dbc10383f1091a28623b7c5750aee108c351868b0a4214a431b8883024a100c2b7819f0a5a1dbc1ff84151a2e358c448812d19151dbe34585210a524172211c4030aea15dc29085290ade1434285876f0f260fac833848f0916188c21183ff090600f4093801f07ea42c483487fb033e345c6348d63024a22323d2c03b02a51dbe3b78465080615d42bb85210ade08a4111831706260fc42118145007604bc3d29278911b322c44847a580760f9438f822d033e14b420a80451a2e35fc132829700be448c97e802b124202bc7ff476f87fe25841f844038aee15d454287930a561e941f88207023a2484290852923320ffc0b68403092e1a8c3b78883111a20ac3d0826f000a11c4261849307d92a163d283f1040e15dc2ba852b0d261484294848f091a1a8c50cc3ff13fb00fc86b487d9ac6429468447a58452086c0a381b90aea15dc29581a10e361c3435086930a1214349578a8a8f2714342878d21214a369a3b7c5210a524c02296c50d0a1e31a48528c628a5714342878d73214a3432027c50b192e013c3d281f1057a002435185550a1a143c29590a519ae36846b18d3704ba0f8430d85a10a621d5c6a389791b4514ae00486a30a5615541038cbd1a32345c6848d0104ba0f8483485a10a7a119c690876f070e3442295c5550a1a143c29690a500be335c6d08d631a6e31a412e83e10c361684295452d8aaa32f468c8d171a12340412e83e100c2186c2d08c630a574afc3c9404f8f4a07c4103811d0012142c2b7852d0a56) (ReplayFast.packedGroup 6 0xa74699826520771c6481884ad217612044bf4d33853a177c81d4cff95ae2f1c1d68c0695970eac5654bdb87522f6a62dd1e1186d313e54985a3255e17b48f48257227a496c38c907b171d312e389870b09de2a42197c179065d2a4e3858d33023e44f438590f90c1a496c38c8b8f206242ac25784ad080e103c2f6854708ee4502544ccff18962a245494c4b897212dc6254b8fa512313c5c792c1151312cc5444c4fa512316c62792cea5134a245c792c1096629ac1748a44971f12e425b8b8ea513316c96784b525114cce2bd84129f6f3edc2fd8fb4a63f0ba45c3531b88f6136a29fc3e90a7e4c2e078844ca5231c4c1d192f894af295c1a98a6e977b2ef4948530380ce4992980c47709594bf638982c1209a4be297dc245047208fc50a487d90fa48ba97cc5ad0575046e10a811aa5ef03b40c7806ca59f4b3c54c52a98a664aa297ac29d05460d7c93252e38b5a0b025e4cc0b15b20eb45e452cf94e20ba452552c585d22902960ca9314da0ba452352bf8c8a42b295ec87d0a9148a68189228a57709a42a7830b228144f610a913ca56729b41198ad6a3f718948fd528997260ba45ff4b8fa5122e3a92dc37524b54abe2be829ca55314d42f652a789c630922a2c0e9111d14fe29f8544a4cb1c84389871f0e16499294ac5ab0865316e62d8c0505d22e5a944cc4b05d22fea940c7210e3e49e605680ab045d35f66be89aea4cb427c14a525ba1b2089481a51ad842646b292ac21d069148561f583e5093147ee80e849e88fb11f40a24cd787d6335a8fac21f074d44e610a91389f4b3e9492c51eb82ee0d328f4c0f123f5478e25b8b8ea3b71ab43558bc722a230028ecc05d0329475e2839266a39b188c09c831ea38f0c5c0a24c9f860e327a8e1c4b3165546d6322862ca34b099c132826923d5338638c8193234a33841f3908b04ca09a41a651a58bca17a438c83eb203a422c132834ca2f7337420b517386e6082a8b7c81d0fe945b61b8820aa2d3099414c4fa186c23e828b3c2150959454618391a4a27f0d241a3818f052144f61128122a2730894090513388ea12b22a2c5450bd9446617f83a2a1c7025c15050df84ca09a41a350d78e261c2c37750cba4ce1ab41d688990db942861cb83ad0386478a836c4071bb1119e2f38466a0cf0c1c1d14fc19c7241247e0505d812e412a82dc7130e3211d4323862ca077429420e503187d60f9c254502f83260d3480c901d84d20fac315854ea037085488c501786de0f6a7fec36f07a93fce1b0913c9fe30c0c1a44fa1860644f26f1c6b3039613126efc26704ca326a6eec2f70c59376e23a90809bb311d42544dd78a9e11d480c4dd584a6147a6e5c3751b8302641514dbf81fa08ba6dec239133d36ee8d58b549b73025408f4db796ae12e45ae478b8f1607ca3c7c7e10f1d0e5635683949b67159c34c4daf89722cfa6d3c4b9170d368689190e29b2f22248f344f389e6447a3acc7590195361625c89929b0311942584d7f83260d326bec511143d35e613e829a9a1f08fc11d89b2969712d45a547a98f52343a6b9c3b90cd2475c8e24d7189722d4a6b4c21309ad2ef61ab83511779359e13e8d6586be0a6a6b1cb531ab712e451a433382f20cca3aac7610ea9351e25c8a28908f1ce481d88469a73159c0664d378fa60cd2699c36f194134be1fc865b0ad934ae018902e9a4b101c2f64d219fd60d2468ec13f045d346e364885a9947328c1374d1980624a3402b90309a2f064c1a54d1586de082a43ac36f054521be26c89e4906316742de886f10ea1eac3d0883104dd328e65187969a233fc40884d0f8af24c0a686c2150c25210e11b83af114518ce42187ee800700dc31980029a1307148e391e68caf1c4c38586569a0b070c3568cb49a03429483082dc99ff316c54c8c4f896a313a67cc4ad214933ce04a88a499e31c2c38c8cf0925b24b47d085fb1f3d33c6328869a99cf019c1494cdb946a2d6425b8b4899af11dc0154cc980d60a42657c067195d1abe07986ae8f471e8c2c74cab8e6608f46554cbd8bf63f2265cccb90bfe17f47414cb99cfe17ec73e4cb78e161c643504cb58cc605e4864480f80be01741a647a98f52203c81b4caf867a0a4a656ccaf0bfa32b2657cef10bfe3ba2656c5fb1dcd32ae9119265079932a63a984048d5f02bc16e44278d5e109a651c7ab0f85046e112811a994309541ed40cd8e161c6434c40c984fa0d2a001c0cd0006032264fc1d10745326e07782dc993309240914c9384920802648c5272515323e2bb858f10c621ac7fc8803000e0fd2645d1b307e9321e175858e8def099437b444fa0c2113a640c55f19fd31e630e8c9298e749748e14c69a1164952631c51124293186175917298b3090489c45498a92406a4bfc67312fd315e2aa930098ab154c97b4c5180720fd2624c5531bad311601d8d1a8f6b17543da477788b21dda5e7c23918a12ee639b9132963300ec1374af5806a4072579c55325f12bbe2a98ff295db0bb48fa4a95848245a2547c243227d21f60c7887c951b19cc92d4397875a0e5a545c23722d92a1e11c916692bf094c82747c384c21f0a423c739108d252e3a090d0927b084c10f8120921724f44af894b0752242a4afc3ab075e23e249ec93d12be0eb447d401b8032006c85d489b8aae226a542c9d717a6115c5e74a1f966a)))) (q (q (q (ReplayFast.packedGroup 6 0xbdc82d8a048baf1c4c1d489dd060e0e8c109851e85431c2c7fe82a10bae2e5415085d7133a270c2ef9343011a009c4ab871917da08ec89883b506ae0b9c55d8b6b17160ebc0e186ad0a0e228c3fa87ed042205e45b1835f2381175e046802713864d0c15089570bbe17bc39892fb138a24ac2eb82e714d2285452e88df11b6115c8b545d7942223444698a3d148613942eb84570801271625c934292af177c2ee85db0e262d9416382bf0b92099c5d5834f12ae1e9c4608a3f0a9e198c8a88307074607045ca899d07721c4c2e8823b02f24d3c5bb8c0117ee476c2818834933b301c1738b9892af1cc497d92e30972484420088590fee23865fe8a6685434d0c4e185df011a174438c88e10542279c4cb89c5141626944ed89fb0a5a0d5c4ce895703861ab428380e911460d7c62742a185424d0a470d3431386009c04682c70b9236144cb88e1060e416c6984b6586be2dea526c1730411292629b88b490df45743ef889924b21374271886e933f26744cf83ad13a9281e7d2915c939f13d437849c3811a273c0df898b1332009c16389c3037e12dc503933f1491270e01382c7011a273c0df898b13324cfc25b89c3149322d49548569233d273e046870b1ffa28ea4ddc645063d02165b289ba804f372c385802720720212495ca4d05ce29ca042c70b004e23b4042808d125629b45bc8996925324a445f492b811a009c06b80d1010a1c2c47688c112560d7c981492b811a0214385802711da23045048a490bbe034406b87130ba2499449582bd0b9617249028bab069e255c04489290056057c4e7492992aa0b9c49449cfa17600ac4e6c64706120c7a4abc7a713ce27ec50589cd13b608f428386630756499c3f68a929257499404680850e16009c47688c11492177404480d101ae436c4e782130a724bf401548c1918224ac1738956a4cb0a74932934780d610723d3c7330f4d44c607180e1171528fe5d482e716c5282651f8a089347010406c40278e163ff404689a3149202149a688af2682342c97a804101b2009c95f93470e1608ec9a8860d26a6145c2da80bf09ba2b4c5f98bc30e4e44c29a9c70b0a2e0b9c2da80bf156e137439982e704762e248988b68a6a32fb49a7c2e717054d369a289a3811a268c52485cb058202bc9a392f893b327940e2899e93474d34524808d2682342c9a392f5008203643068027267242ec4d189f6933b0eac1d7899c934716d405f851f04620854385851709ba27e439389a3130e44c44c749a3896e137438c89f90e4e44cc4ec913113454d36042808d13e54d1e685871325ea010406c80af015a0e9286dd30306be1c8438f82c104ce4be40e892fd0056433414e92af21b54cfe389870b09ea2a428a2c35f1aca0a142a78fa3860645127cfc23d0466267a524ca491f3d2e765ba82e7173929263858ffd14913e7e7cf870b1ff93e7e04692b09b833e7c3458fa2916b168c2e740858e163ff445a8dc101094b8e22b8b7d05ce2f9a45ac375010b02149a384b9115f29041738a66810b02149a3808d0e3222d490c933905460a6c5d5809900824b8c06892bd217612e445752e38bba176c288825b01b24a0401383410a9e4516323831a916b0dd445a503b831240ea45ad347054302346c24085a69a4864046870b25c6451445a933f01ae03441238fe9054202140ac81b88543035c90c80d11fd21c8438f82a0a67f4b8c0468099267d4d361ba92e38e163ff4971534b8b464d262e6854ea607486438c887d17570a8c14d805f24c92d965d582ed16c94b8e04693470972262a150d2e321360a8400f86f6a1b71c8438f930321b60a529a3c70b1ffa4d0e9a19345970e0b9c5f84d119a2210029a1c08d13ed4afe38992bf0b96195c85d52e381a2056484d5003880e24825d5d00317554b469a182c0a4ab29249584ad995b2456e1758ab496f71c4c38c82ff24aa0e8a5bacc0b05d62dea4e7c713139d28ee4cc898b0972271a4f4c45b17dd273e9718b74937727244dd89ce93a30b9c51d498d93a226341ab8355139127464f4899b06a22742801c2eb16c13026395888e980713dc8ad4bfd85ce09045498a11075e2932470c8bf118242ea46ac8e105ce23525cdc8c305d222da5c8c7210e261c7c385871905821bbc133864508ce16b48014b6585ce2d924ddc2e913752dd6160826725a2327c2a74a49a56e2fbc1738b849403277c17489c093c7281c4e1c9e31385271e4e38a00940f281c17582e717f9271e4e382ed1491281e5ba82ed172128069a38a0693c7278c1748a00972b29b45bcc2e7148d28fe5cb82e71809283653882e71495271e60182e7172926664cc89c718120b9c5cd49c7938e2de24ccd3451419262e4cc8a3f13220ba44c54a4985d62dda4ccca6f13320b9c5245347938a0ba44f35345938e27a2836c71920da119a5c9c4b51725478e25c91e29407065c5015343815e03629a0c019004a0362036c40b00d94cfe97a8d0b8026342a99ec15f04014a2608b928922814cee0679138a67317243064a4f94ba0d4c52747a78e4e301a046c0970119016602c87a6a59f159c2e752c18c8a0c0c18d52898e421c7c09d8d1ca4b70acc05e51e984ae03c409051e18e6e0f32699c0b725f1313e8e087ec925f260c4ae82e9125d2a4e39983cc8a7f0f9c29f408d8e1641c45498c4f0b92047c046913d019e) (ReplayFast.packedGroup 6 0x341c7a845ed952201b404a89d10e32282c2f683829193377c07785e900da023c041899d1192275615782be8bdb1c6450586eb0b9a01b438590f9012a168c2f685eb0bce14fc5ca84170926121418f89d504d24d2a5cac407258517b638c8a0b0e1643e403680950bda2aee49092c28bdb10542f649d5860627522f6c57b07ce020c5ca85ed0a960c0c55d4a918e161c4c5484b958af6337467085ec9723017c52e4b8b8e261c642588b7b843a135a5bcc1d907492dde2b0803d21aa18ea440c88116792dd611b895696e70ea45e94b15962a0e0a5b5c57d051d2d2e15683a494c30ea453046038c0627724edc9db18092d0e58783a9153d28fe51f8b2c962f28d451482e914452bfe5888aff05d22c5a517cb43146e12cc5174b4389722d2a4abc95713b92c7e25a8b489487290c5974b1586260d32589ca2b164e0d445894af9967e2c9c1a98b1291032cec22a8b348c07220430149d3a222255e44089d280db01b408f43d784aa0f5a036c06d0b96255c95f8a6384ce0b02036c65921ae196403687130e160c843788a0d8926107a42bc5611de501b615e80cf01a6168c389870b227a107c1f286590de2124c18f8269141a326c57c8857119217b4076806c941b274420f86590e261c2c3788493063e1c6489e8485095a312c87c82bd235a424c1a790770ba209cc2be8a63066e417c1278a0d167a2d945a18b4f165a2d1c58f8b150a0e1cdc3598d7296cb2cdc25a8a2a9233233c48c84b512352d8e189929105812d865158b3f06ae2c9a590c12f216100862be82c105b600845c84afd9a0e37ea57cc7130e161bbc15e8c9b0a7e1bc406780d320ee274420f849306420c7c1348af90706093c8964af984d20c0c180934b228215ec97b4ad186420cdc18f4acd8ac63dd255dc5eb2116416c9994a9b8aba155c7784a698ab2157c2b28fce94c7048c0778da094bb15f41484a55a0c6158c2b28f5894a3173432b46398c3218e2521cb2107522ab251fcb5305d22c1a51ec143063d286e389870b0dde195c32290ba94232cb455583a9163d28362f190412615282e326842294131c2c38c923c913700f484643ff81464a1a019ce0f1f763b347d5803307fe226a4e8c70b13a21c4c4f0c6590ddd1ebe05487ae925724ac4f049fb86ae29ea379c7130e161bca4f5c6571721279639b90ff2225278697d92b29173091411e88ee82db05b445c835714a927563898719236927464e889d5012e40f24eec73707a1276e5fd84b714d927661a9835714a527564e88ddf0bd2034c06782bd193609fc464809712ad274e39b860493a3172c4e8495d92ba12e446e49d18b46025c95785ed25ea102c20e49c98f1207ba301c7370c0527162bb92989387220488843998dfa0e624dfc35f21be4caa4cec7210e3e450408c928902660c7a4abc3e707ca10624a9c2af019e0b0a495d2fb047a08dc50d492992520eac1d78acc92532f841d48af8924f050c24f48e1855a48123c5c6ad03861e2a46fc2ad060e42f246dc6ab038a138c262478b8f161b7a46ac2ad0581234e07780971931232e16d829891931c4c38c802b26961914184831f027218b23f3ca870fce4572460d1ef09f922e60b68bba916f298c1a88ba48af3075c98d40598af20162457c4011133480c61947a78f4e0eac1d78ad08f4f2bf41d48be48f1f2a6c1a88bc08d0b15ec69245ad8e421c7c2d682bb1a6602cc11742a1973a0bb45ba408d84e60a6a013cdcb0e160a8481c870b054223b434288af0d0a270c45c85c90b961c2c15088ed0bbe17742ed8027011a08ec44c878f141223048988929133a153c38588ed17ee141c3d3871323b6327c15f8bc70b8622dc1af8fa2916f2ddc1dd87130ba22ea465a81cb180211e483548998d0a0b9c5c1878f8d0a1c2c15088ed09724d12342c08d132602342ebc9f7097227ca150c0270542270c2e582c685431e3c2eb82a11386177c2ee85db004e1c2c2e887191ffa4ce44958a0d0e4e232428380e311be08d430685b511aa232c45b9317076e1ab40e188db06be437c8e0854f1132234c7f886db0d0a05dc86448db92561c9c2e888da919721bc46548df942a0b9c50848db97560d3c46992670cc6274452848d38fda2382464ca4305ce29a245bca5d05ce28f23c7c5d7011a264a2ebc70b1ffa175c3c78ad305ce2ada3c7c08d1342175e2eb93430542270c01388b7119221bc4a9802713860a849a185d7267222dc464878e917318344e1478f8e4e08cc2ef85db0ba2232c8a2878f077603845f38507178634145d3478f919608cc2ef8b6716e62d8445c83b70386141c07181790f1d2326119835705ce0ebc45187ed124e24943ef933911730afc15288cb22ba2da245bcbf305ce2e22437c267057d175e9a182a11386009c04693390bae1c9c46488d3117222dc2ef8713058e0afc2da82a50b86232c4ea8d3310dd234e046802713864d0c99c85d7119208cc1ab88a30fda1f7c15f82a522ba275c01382bf04ce270c99c82a1119623461f383e5082d232e2ee85db0e261c2c2a783070746084c30948c98e4e08cc2ef85dd0bb61c4c2e8899f075e2d9445b89bf13c222e44e4854f077603a4283915113b227943558cb48baf270c99c934304660a842ee85db011a23244f588cb0a9e175c468835f0606204425b8a0491a327ac1ab8a930fe21f4c4e98333096e)) (q (ReplayFast.packedGroup 6 0x113438991be89ab134c26a871323911b060ee91488d7b1af4360854e907f177c803483ba63e30ca41bc0f108a1209605c843488bf012405880d8826b208409a85f90aaa141c280868b08ba208c413887110d649fa09acc4718ea117c410813509ba12144b290e1082a20fc6364135904204d46778415008a0f9428385030d16438441b88390ea6212444289111912344c6b08269028618ac4128cd312d92096233844b08a202c4273c0f9005504d61f28cef10421a2c8708837105611ac412849d191a2124025883b1a8a25dc20584070812139c2a786bd207e134c09a80b9005525de4b6904909a61354388821d0959209641090e1106e1d4c488868b07ca33bc246882519ea3222412c3e500921074412883b08f611e4239896d0816119c63b802a92db141c2828501187a2c2461c483b8a0e140c64b8c410a2e1c2c3a28fe118852096283850309ce101c239896c89cf14142808975161225da22fcc4718ea117c1f28821082a139c41d8825090a259686d88498ea620ac488846b1b4920964128da8907733bc28385030a0a140426e849d107625946088c1b184a41b47d285189077141c282850108f211cc4b18c1d181e14642338fa489cf33bc20a88210926123467488491a8a139c2358da5104b244467d90e088bf311c63a8cef1042141c2808ce30926123467488491a8a139c2358c6b0212438422f8825107535162d285a709a533a66a28dce99c7311c63a841d104236d463690e1107f20dc41f882b0f4211ac6718485251a33a2671d28d19c531b663690e1090a20dc6f08c6a9b6b0f9467784dd19eb141c28185050a02127467a8963183a303c60d8517081211e48e58db18b4e153a67ac5070a06101c669c473182131d662388210a0a140434584bb106e1d4c4888db119a6105463a4cd390421414280868b097620fc3d0928d19e9311e6698c469a8b11ac416883921c1334e41085551b69311e410855519a635142ff90ac9883141c28185050a02311c2038c40a1c3141428092fea1b71414280883725fd33be1fc8ceea1ab13b444550ad84da1e643ab868b0b2933be6778cd30aa2365428385011a8a17fc22e90ad04d941063478f9e9bc320ac2354cef904233bc2a88db58a0a140434583ef264612ea6cec061082d33be6838cee88d7140c282861908d513360209041088a02c4266822f023203626acc0b1005512f6057802a88db1414280819f097a11b4415883699f720f44064c77815602c4803482190423562414c407166d20866f0882118ee20a43d0928d19f520866f08d5910421d4c86a8d9d122210546da49118a0e14144884d599ab23782236c5030a0a04bc2364d598a0e140422e85ff1ab1435e09c802a9093141c28185050a0230946088c1b0a32101c10a84aa905f1d2428b44e78a0e140c280882d105e208c424845d2526139a86acd0719f542b6412879a814f1eac05382ab038e1d42837c61d05f541ae3a083d4a0c713941d78a8e908f0914423505f878219c4391504d8b8a450a7f8c0bb24353f8692685189f77094c28c4fa5842e11427d1cfe105293e8633b84ae9f3f158c9384f7381ee0a4a310c233046a264a30fc6210c3e1c8a707c66d0cd6153a6fdc5c72691376e1bb82a29bb31d1c1b990e09b43174c22c86049a2f090468b4d858cf6462c4f58361141135ce12b874d07b534ce27a85169a6319bc34c4d25880e41ec11284509a2f443c08a4d0585da277267fc7490c21338631e842280fb19bc257407b80fa000403d4b098e8a145a4d4c9a9161226d41738b2e99bb15fc39149a999ba0bb417489a899bb2c0417589ac9993497401590c700be0b8a64fcb31136e0bb45ac4c9384ca0b9262ec241079d314e8878112989f0c8418c8625061d312e22c92629817085c10f80d519264cf40b8922a980f13ec37a4c018e0e1c4434c4aad9fc63d02027c04f0011055e12981518e8a184a002c157000a0542008c01104d526ae556873705da26e44d5899f24b12ab65998bf716361ca492c4a9d953a2ab41748aa297fb2fdc550c3ab15412fee0f481ed1c9d2fe62b485ce87af0f9c1eb4bc581764b1c826802a95ab2b545e283ad17f12fde5518b33075a2c6a57dc3ab15f524a64948cfe97cb1cd43958c0a97c3314c62e84e315ed2f1e5ab84e315552f0658582e916612de61598b789537159454d4bbb84763e7a5d5c67322652e963a08ffc972319d47f8433386aa0cca5b1c6731bb1146e129851a962b1d1487c46b98cea3e82279c6b909e52a363398dda941319ec68b49eb8b0633224e8c18d151923ce097906e919300f498a46a385d22c0a1ebc57b0a9d0086389870b00422782036c5ed1865008632c870b21f21c4c37880210642124c18d82690b9627440368a090b4602541eb841707ce15ec464934b0d0a4b044528b8f0caf3a7c6838f308bdb30b425c8a7c8a7f1a3c3498f728043274403680210bc22e448c787130e3202542e590ad05820b1c3268b15015e08745b144c38a7e130c479453f8a7e23bc25b89748a7f12e425986a2804317b401085eb0a7e179c2f589ea804301b404180950bda1bcc4e887130e161c6483b865700421bbc3268b150706064c9998491082d2e665cc8aa4973b2fbc5ea83a915c92e6658e83a9164d237e46f908a972b06ac11745eda0ee17b2548cb55168e12dc519499d9d52) (ReplayFast.packedGroup 6 0x86411381b696bf08741d148938e5a0714271889295eb038c6254af18cea0c0c1a64ac38e8e0df41ea4ac186e60f5255ac74b07a92ace35f906695071d2c650497780aa155c8324975a4720cd24b6c37312cb193434f436786ce258e33886a091d323a4472802a9223156413646a3964e1a8c59e4857a06212b41178139245521262b285591f2520e62ab8856905b0e0c18c48218a8e14e42e747e984ce324a3a8d0190f59170649089eb14110bbe1e187490bc21c8a153c3c103163474338834884bf0c041a240e7813206ea062c2a701ce35746a1825f104234d40628d99077e1c8438783c31b26182c2fd8b6d070e35ea153c25f018a4cd212fccd11a86097c64283c3077e4b1c6c180c51b32166c13b85fb1b2509de2af90292189097e0628d9907860efc9638d830b3602fc6bd8cd1197e097c6a180c51b32157c136879b10e60efc1de8c810b820ba436b8d8d03fe4a94569425f99a235ec0628d990abe09b43cd887307860efc9638d830b364ba42e040c59af6350c1df83c3054e20842d482bd057632141778cd1006e208413587970f3e1e843be876d0fd23574062825f03da363409283c3077e4b1c6c183e1062e12246cd8d890ac6186c098827720dd097e668803707860efc41092c71b06029406540c587860efc41092c71b0602941f080e504be08641e083bd194a42bc0f3812d018a1d44173827515851fa61df83c1253a0c446c48af519490bbe1df83c31a860a9c41085a90576008c15e8c850782313c6a180e519a200dc6bd8d6d04d61e7c3b683c7077e0f0c41092c71b0602941e083bd105a03140f68d8d05de3574192930901ca0f041de82f7064a1fa45d6482d905a350a177c31525b6366c30a9040854f350c6688d7b077e0f0c1de82a71a6a4b1c2d482bd1b060aec64280a5006e0bbc41c8d6d078e21245b342ef806e0efc10c83c3077a329485781e704d62ad455983ab05de2b0417685cb157920e61888d5d190a00dc6a1826b0f2e3fe4092891110720c5c30d8d9a922300dc424c26b105a0bbe3cd87bf0f3e1db417783a9018920e607282fd001a09e46c942a781ca33441df83c107860a9415f80bf01ce32fc6ae838716be0c946b683171b36158c30d826d0f2e1eac09287c7054d20b60858d86904303941658d348f630d84893476b9bf61bba37dc59d0b811b065fd8e1903d638aa202c40519d51a563b58152880b00242ac84051b8e17fc6a944059a0e363c0b4858f10c621b43a987a104de4a34000803b18de32c420a848d1b56374425384048c7f116460943ed8ac60fb431c44ed8ad24a6a0ebc1d70289074e0e9824d09da081227fc64f0c7e153a236c3c30bd21c8a223d0bb0c210fa66059090841b1464109848b09fd04d609a83e9187104d6223820d08da084c129869509fe11cc09a469589d2111a236c44709d21462106c3e90a0e111c86a8adc826b111c34a81bf07d204d431786ff0a0e083437d850517ea30fc54183af09d2145c4b6874906ae11b461d46958e7e13ac28b44ff89ae1c1c28b41db83b631aa273c0411ab1133e12381b689931af41f284d8888f311c1f4c3e9088a244426483e90e9a1cfc3a48505088e133c60f8be9184613a409a862f0dfe083437d85051f76222c53b8adf06ae0ebc236c46d24ee2a4a267c44707d21d142828c208993111c60d446d826a18bc381820d0df617e42fe846c888f11141f443eb84ae14621e7c165079d0fa61f584cf07d204d21f5c4c912ca133c1f5840710910fae26784e7043e111c1f5871108e6135a273c4cf080e11442398b8a89ab1af42a7842909b1134692b803b025a3f92267c9110993145c26484e9183513263098215042e446a1f4c48707d112ee10c86128963077436283a288f319bc83d446d87a21ec434a43eb8456089427f8723080e12c4267844a87d3101c62143e587d2159c6d84135826a25dc1f28977026a0fac235c70909d247bc10a8518888b1c2c3848d2487d7141c2828c0f07d604d44bb8cef0a0a13a490a85170a32472c1098217085240fc228896322490fae09a89770e160f962748516826b04d4623897719de141428083e507d60f9c203840b081225d435e8499093e111426e84ef09e2051c6268af108d610ac0ba920e88d714142808975041a1b048038bdd0e32119c6ee90a087d70f9462385010a0a12ea1f2c135188e25dc67784ff0a0a14041f583e5083211cc4ba847b08f2119c2258451085613442648217045646c425143e5988e14142808407183904d6623897719de141428083e5026a11ac203840b12ea11ec23c83fb0056119c21580f5200d11ae1f285050a0211cc4ba847b08f20fec24284671092114421584e6826b311c677813512ee2084235846c8977310c60e446d87ca1414280841d18e2374c23684070816102465989750d7a124c02584d509ae10ac635446b8a0e14142808415240236b46e9846b105a202441c83df206e12ec2b78d290d1e448c14b8d7698d7075c0154c478a02141c6094445843e111426d4c43895612a4112871908a131060a8866f22cd30e62838c3892ef25dc60dc5030a0a306a61ec73f1a6525de283896512ee101c61cc503182125de283850312ee184c384870b187212ba4bbc5070a06085410b84af0e3225da61cc22512ef114460849658a02140c61249118a0a140460e48498896))) (q (q (ReplayFast.packedGroup 6 0x15bc14d80b11156332406c852302be0c62058c6110e120a6c2c192190c1a01841f38cbb10fa02c405590070826148c40847cb8f8e1eec306801b033a0494030809b0f96430c15e8d071d0e3a4c1658a230fbb12e458347cb87ce09944f587ad0bc2439445592368f8f1eec0ce81250a5601843e5809b227218341f387c704ca160c4f587ad0bc244345c885a90a9e159c68386908f9718340ce812524320a6c2c185c526720f9c2a78d070c8e1a423e3cd071c3e3b0c74387c580721f0e2ab87bd8aee322a3ddc01b0126118a235c9b309722622231cb3b063b12e451542598e7a184204ec40d2585006e33f8061013a18348d5851f0e92085430887190b461774512856f0b9212b404d901d00860c7400d409d8a5604940ce846b0f76341c76180610082137428c81190136486410b85170e7e1c2c384888b037e14441f3855707de1fec3fe87ff100e1d5c41188730b1e149c75f84630536027443e8cbb0b7a3ffc15e8ec4813b027405888ab1d7a096490582a08f7714ac092819d037e1eec9038d070d223b0c2ab83ef06b23b143758ae517de30d41d78eb88f77341c76046919d861a2c763446b837e481c61e8ae514fa2fbc61a8233096e1ccc60f869109ba138c28b846b184d1a4661e8c35037e2fbc42187ef11121fd43f58789075e1a442748c27038a479c44b88c903e51a4628c8e351f3a095c95c419d833a341c092463f8c460f92304c15f01b115be2f080268a47160c1f3904d06060c246398cba87630b1c1c5c0af05810676349819c86b31ff43ff82fb8eae21cc648858e833b067434782fb062a3bca17dce45024a06841908ecb05f61824777419d833a3ada17dc1eb10be1fe20cececb06360c6402183c70a5619fc03083e7033a09942c1848f1dda0bec1918cbb0cb6191c0b1854f211600ac86382b91ffd0bee30e813120de1f2c3e288330fb611bc25b8358833b0f1c14d8e8d064a067450483472172336c166c7090e3218420cec63f1621049620a819d1db2067420a8fa9082a06747c9868f1fa23f1c29582cd1ef60c64092848f1f950bc62e582c0824b0f1c30e813107160bd40858e3907621e5c09282fb064a0bc478443b184d609b42918a6925e60af4790438b826218743dd87bd024a1e6417e826b04da0e1c01b8a691e420af471c42cd878e10543478fd11f8e01841f38269062a39c401d81a124ae1e7c3ce879b0efa1f743df83b106b20bd47e582f10216050c7848e39260a010425e8f20833b14ac20a86931f1a1a4434586871f2e1f1c18a8f811d76397401d925708061e7c3cd85270a5221cc4798f8f033a159c6248f94833b495c3cd88730f2e1eac20a8f8d0076100c2b788490c4a09a41f3854f177e067478d907d204a3e2c2d38f94833b10547c686250076100c2b792570f3621cc13483e70a9e2efc2bb8f050f3e1df43cb87ab0ae2212417b8d6b1ade0e1494e8ba31e2e0e341c5885d204a3e541f28f8b0f860b345638005033a08425dfd0a70b523e2c5778f94974707ac2438f90958f066c09487a48f8f1a4c20a8ebb10922b1c2c182651eee1a2c7cb8f8d07ce3e0413687970f361e643d5812510e61d5c4bc85270a521f1c78d8c491f2a159c2d486470a9d1f1e1c387c705552b1e20a86931f1a3c142bb8ebb10922a1663f89788c7f41ac1ea83d3211e1c1c3a58213158e0e8c5d183ad177d10b6216900685e30c8c1a98cbb05920bc2295c4150a5618fc7e386931f1918fe295863f0d2628064b08ebe8c7f14ac6838ee68a5710542ff852b1d86341c7c9452b882a17fc5428ed90d1e3f446238fcd0a2610542ff868f1fa219fc1f38a011676026404b852b13e6101c31f4a018bfe17f45008fce988f121c24a8fcb1ce200ec1d8901524ad28060df85670bde19647dd85191042173c5b0821704ae150c5004a858d1e17fc2f7867f07ce311c6838ef30ace312c77786591042173c2a18a85037e3eec28c8b61042e095c500cc69256e2802542c68f1de6159c2e785a50b52144c33f8c311d9631343a7924507a6423c295821304aa2b8c20383a5075a2a12626cecb07aa0f1c5f64c4b9a0e182624384951dda391401e86090761311e6838cac90bf217c00245378a8614dc32285ce987f0d749224c3b82ba06e261ccb1502ae026a57bc51f0e9208542238611175628962ef93328b331d1433786a0879303bc171432981e220fa193c66f0959061e0c38ce6859f4374002427b8cf635fa13bc2b12025027e862879b0f7e1e7c3b687971ff2157c01b810b0bfa000c06382f305ea09dc005809f01420b3c11b83c90a4e166413d8327065243223a8c577262116be02a8a24886b1d448524431886a10c491944cb8b5e132c21a44319fe243c4218436989823fc20dec253030e0da40de4ad982f24b84199437b86f649124abc35105d2255a55ec1c3075a07d24dcc4e31a11269e4dc82ed1665096657b89a7157a09641738ad89063157c16585fd1061307624882049837125c0624bcf8596156a528c50d2305274e313830e91bf14dc2e747b385da11644e9466794a2237a332c7df09ca1ab40e1915d075a499c92c9027179e199433387b293fb128c4fe849e98171864097928e97f709241024bf5977a2a6258dc04321ad26b61dc81790f21227e4d5889f0fee478459989ad163643ac5964bdd94f62e2e99b8a7496db) (ReplayFast.packedGroup 6 0x634286813d1062184a327c04f0a46000c04b9207261a0b1a2d9c04f06ee025c027860d0b660dbc4c545b3894a12dc4cc81bf15110d960278523000618342a485b3012e0d941b5864993c6266425b898a8b67013c29180030a92183451a8b4906c612dc5ac454984f6050c80c4523852e27aa227c2170e163ffa027c4151066013c306801b18650a9e4a9802a830f170c16f4125914a24b466d40b580c20f9c01584e70a45013e0c3812510561a7c049804f004602d42c183e70c8219442a782b1058102d61f38648809f0b1c0c380930d3e0494139804f196e4214415806107ce00ac63980d1197602d43a2905e830f217c0c34193931228a41768a34830f04944f58cb700c2061c04d910d0d3e09cc02787ad0ce2160c41583e7032600ac2a48feb0c9e21a4853844e830f1a7c0928cb70f5a27ac2c1806107ce02440c3836d0c4a31cc09b8143037210d410b900710d643c2092c0610536000c00b8c390b66089410b83e71056000c01180170536049403088691876183404d80ef147e0a9c25e45b380060a6c65b81250c1a0b8c51f89a9012a2c5c25a84bd08ee16ca415c2650052000a2d9c18d064d0ae606c82c6854f12d458b419380c20f9c00a8023000631cc4f540b5996e421434f812507ce026404b92190536096c1398d030b06013c27f82a7085a429405a81931ffe16cc65d80b9243d064e68180b70572064c11740b5816602d42d942a78536160c34f921907ce13fc0928099012e024c20a806100561a7c3258273009e340c12d8cb7210a20ac09982a7027a32ec24d8fff0b6217b2415c22510564294434c66f260120ae306840701f620aa324ccbb0ce221f2216c0f5085918f65348a9b1db6154c76c43678c7a19242a74193832632ea092c061024a0a6c2c1906910d21a7c8af8747042e0d9c3508cbb0e3219bc335844f1ffe21ae32890a690d3049404c81bf082a20cc306806c906732b41edca6924be0aa615485ff19790aa67e385fd1f9d0496092806107ce0aa40018017004600a404d82511fd2056c0dc42a98f5a0aa43a3836685531eb409281bf0c1a018415487090cf60f6c128809b10662a22154c0610f5a04941548015187e026a154c1250552217e02082c69067010c048883312590aa6030858320d21eb44f5826507ce026c0158feb04a2407c0dc4125837e0ef41f3808f012e095465087090e161c343a382a904ca27ac3d680ef20f244344558d2102490aa604b80950c1a000c154892d08e206342568139106732e40d0801b146d0aa604b82a91ae22d62418c709095920ae4e38829931612d44f14827a3a2170a401c2e320121c6484093328b7f3f8c7db4513962a12d451f44bd96922c141748b2a88e328bc548446181360dc44d4444196160bac4db436996760d666d78a2a85f7063425642f583aa0e8a154c097012a28d2057c415015e3b4c74583ef0aee46ca057c003082a02bc1f78edb1d1215dc2c7886310d6219c3d58ff9104e21cc1548e9505ea3b5c289845d08722bbc2e18ed085eb163c433887310d221dc431882b082a049c17d813905e90bee20a812705f63b7424f8d1302863aca17dc415090e0bd676a928b15de14bc768836908e102be3fe87570b1e15dc1ac8e8e8007000c057855705ea17fc17d835907dd0bee00182f50bfe02bc2ab82fb1d1e15dc2c7886b1006314471381251d360b2c64742fb8006258405742f5800602bc2ab82f523323ba217ac5570bf6258474585770b1e218c43587ab1ff2200c1548e97024a314471142718afe19bc20940af800610540578f0b1f9215dc17a8f23024a38ec76d897922f209c217ac003082a02bc78585771f920b2c76d8a6912f2001e431886d1ff21e84003826e824b099c03083e7008212f2057c0af000617ec2a98415024a15dc2c7886b10ce209c43982fb04ce3b4c17a8aef1da10bee00185fb015e04942a985770b1e218c3d58ff90552105474a42a98596167413c800b05510bd620a8ed300c20f9c2738e21204a042c74a84610872170a092c4151d1102be00185fb0aa602bc04f826e815f000c2fd8553082a00ec13687990eae16542c781250aee391c34583171e19027e3cd82fb0f31000e20a83fd105229a4057925f1f8e3c246c88d951f9e38e408585fd013e00dc86280030f3e1e6c62f88270f7e21cc23082f305ea16fc220916f108502be20a882900c20f9c02080af0056099c41840af815e20c64198fc71e123f3c4188f20906729a492f48298c1a105403083e71db232b47788a9b07de1ffc43985bd204a20cc2cd8e99011e20a477048339dce01841f385bd204a166c74c8ee104ce02ec273802b1c4a024c08589b49053099c05d802a900f0dc492247cb87ce0b7c87882dd04ee1c649998481218d1f1e3a184468f771c241a645ed8af213f2295c56121a509de2a18276833b0f9c2068dd683070f9c2068a8d0a9d02c610b82e2803714ac092819d0036024404a809900c202c44da8183248a26a20c1c1830e1617ac5a285ed21fa2d4a2f6c4571a0e3afa0c1c3e718e6056c0c190a903722d4c10b84b305c62d243d68301102102c6092819d0036025404c80b11a0e3b0a058cdd5140226bc59d8a1f096620a200dc0b1003614ac2f6448187ce10340c684808a4702ac8034481895a12042a740b18f7619fc306806107ce1f1c3e580972432)) (q (ReplayFast.packedGroup 6 0xc9a012c5a30b4a1c8a00dc0b1167a006c01291ab012a247c48d84b9119d006e01291ab003644e404a800307ce11c4206836c804b2cfc03080250032000c05780b101222cf41fe85cb0b9208b405a8b3b0486095417380e11a8e45648bf85d10bbe35f425c8a3924223024516425587ce12e42388a23081a403c8268225175508b61f38af6816b01841f3898909722bdc4d9402581622cf4030809b00062cfc0128dd5136622cc05a84b31361009600180610136009411685e124ba02d42598b36845b000c030822d144a456412a82e723850f9659382e7160509562598b04845b245405ac5c50b92060a012cdd51675006e59f80af045a000c15e904304aa010403083e707ca456405a801b039e02b406c401b815e09541168003057a410c1f29159016a1184308870f0e1a0184020809b07ce009423e801b24f111f606c8159040900960578003057a410c8ac80b50c221c3c38685c50b920184020809b082a0f9c2918409004a03640ff802b1fd241348fd847c816b243c45982e7121900960208023004a02d2291c0610082026c235801b8356006a235d2791b7d1186030804104aa118404d43e5845a000c2e480610082095404d8a2507ca11860d9801a87cb0624390871f24f2245481d422d815e02c4001825500c2010404d83e516a626d420a82bd045a201c4d4422d923a0f9c8e886af05ba0b7c3e58b450056085c11687190af6154422b901f08c10f960df82531352184c15e856c84ab02c4057800300c20f9c04a8119022e095423585230a92247451a8b53228206fc87c870f10620f922a4d1ab1675148e6dd8b5888d711ac59f4255857a326a058c523016209540478095037e01841f383d90e1215245aa8a33123616cc8a080cf0afe12dc7f68b468b67246c5198b5507ce44e4090922b0aff12dc9808b468a932cfc058846b812a0c72058c0b10882148c0df8807054f0a9c23582eb0fb90a9e51182eb131102c629180af000602c43a091d100c20f9c2e685c71296026c2bf83d90032010c10b82e30e3215ec999934b095a4074311831e8163148c057806101620d7415340b18a92103429180af000601841f39193100e026c00c804100860afc2d4857f0b6612b4384871901620f622d9d29d063e159c976457f842a0894916456d8e160b7a2a4c0af23a217bc0018061082614de29992de8a4710bc057852323a2000c03083e7012a023c6ef8c9b01de0abc15e82e3005644e438c9333095a152409c81431059148e2f780af00c20f9c4d48bc1012a023c58b8523096e12f42a4827b04d248ac8a0812104ae12e451f45238bde26a404a8bc10706006a218c90f05da22ca217cb2705da26ba1f9d1d100c20f9c0478ddf193603bc15782e300561c64240933287cb12dc25e43db87ce15042bf834b267645321bec34706964aec89c42b9881a19ec81742a7a3a22824999841305c615fc8dd40af854e1eb4132806107ce02bc048836105720d0c917436d97564132057c0af13d6178430887490e860da2057c0af216e1eb44f5858304ca000c1f3836d05b22b442b3853704f10db605780610136010415f4365855a0afa15cc2a70f5a02bc132806107ce02441b08c3f06da006c91782cd193d0a9e03085830f5a27ac057826500060f9c00a80f301361ae41b082790036159c34f8c3f04ca1ae48268c9e84f3422c2a785a91ffd02be030826500060f9c047809713d603bc057893d227209e40158c73055e1c642f580bd214a47bc2174279812e27ac0579139127a09942c187ad0006013c20a802304f210d480582a702c627f2153c3e50cea18948e3834884f3000c04b89eb04f2402c030802304ca0f9c58d85830c7e28f213cc14300c2008c13283e71636000c04b89eb0f5a013c852867b0902159c18f40af812e1eb44f5826500c20f9c8a0818b015d013e2d185a92219000e03083e710560d94001808f054e0d9400180ef012e0254027882b082a01842a6827923a2326c171933305621c642a48481070619442b64279809e160c0018097195e0d9416380af80c2160c834802301de025c1e1811907ee04f42188007a01610d2001c37d009e001c0d880610086026c14b800302be013c00381b100c2010c04d82970006008c15c409f9792027c56783af17c5027e1d48afa800f013c3068007052e2cf2003c00706ca0b2420a863d23a2027c057863d1de2391476c803d07e64c5440287ff1dc21f0443982f30b7a042c2cb90491c49027e8e882c924be027c7388fcf007609bc3cd87bf10e60bcc2de810b0b2e166c7e0409fa4be0f6c04f826f000200ec72385770f4609e21edcf0b0a4639ca0c3d1d1252a061a003c04f082a0f6c14b8833000d118623085b324be3f1a2d9d25f1e0e39bc291c57700764b32230ce431d163b4c773803d0f79001e1b282c9082a18f4230925f1e0e3f1c2bb80070b1d118620a863d015e3b9a1edc4151066183459e436586ca0df6656841507b50d9602785230006005c306806106ca026404a846086cb013c2918003002e1834030836506fa026c2d98b53037e2c541c145b38c1a0df451a8b1f009e148c306837d06ca000c0c685b310d20e0a2d9cd5b06e62d621bec04f0c1a025c2d9898b037e0df403645b3809e0dbc30680970b66013c291800313c6193c42f89c690d7057c18f485f831a12e443489989063) (ReplayFast.packedGroup 6 0x246445187ef03a6222448686da83a709a413386a50d561ab41d088f911b2252446e894303a612e44a2490d90de233c4868919848208f445680d511992436134862f063e233c486817311ed243645187f10f0609a4317831f028e09940b988cd02f20694037829c91bb05cc47c48cf8e5a099c16085b510de02fc134823710861fd43f787891112233c36d862f063e051c0f781c103860e7c49f48cf84d2099c35286ad074224fa461c375063122e6196826904ca099c78a8f2505963c0244ec8b912aa08fc46e465d8cba47aa3f4c94f058b1be416245418b6a1ef2162c54104d20c640b98ab5058915061b7891489f316d499a42c58a72151c13385cf26820b12261c26906e6194c18d445591ea12e44c243a78a9609a429c854704ca150413d83a706c20d8c26143a784d2099413d854b0a72151c2a090b905fa130a03ec18900f90cb649283a7065a377c22a87e908ae233c461432d924a0cb46ef88ba865b0cb4492826504ce497416e870b042e13e41ec890e89f324941d3832d09f21dde90c837506ee257227cd25d04ce099416e821724190cb61d382430a02249444e826504ce13e448682ed123244243bb925d05ba1c642e880db234a0cb44994919924a13e448682ed04d2099c79483871e252436467896889f324941d384f904d20994133925d20860b7438991f5128d1fa644e826504ce410c4b844f985da13e23bbc7f5103a1dd41769075086e01bc1fe841c89f3227413387e9128221bc16080bf0b6a1dda1d3c4f9124a22744b7891b119e25f42e9850704d209941338ddf24ba0b7445f84550e321c2c38980db043e085c8d283a7126a2514196901712a90cb61dc826904ca099c176873704823ca47898efd071e0cae1c8832b065a4322467c26504ce410a464c0e31a2d115627c8925113a232422a88be919313e4492889d08b611644b748bd817e316222ac4551179227e27291048fd309a4133839f0742087c38987e88adb09042b6489d81f617ac3f444f9924a377c1328267208649743ed870b21ee13e444cc82114c5225e271851283a309a413381d090db0354437486984ce0bc242fc2670df24d0415f4847866648e41cb47dd84ca3be237cc26720ee463c41082c08dc707743ee40ed84d2099c85e407f91a2093c076807f011645048d340ed91a2047c86c80ed22811b8637186f90dc1199e468866687d323441f44835913230ba418c9b7136212cc4d9464b8c961c44211482d86de423a415c5650aae3ab2401cf611ed2394c44e8ea887971cb499083ca8d831b0472a41e99c6e3ecc0f48e648fff08e411b823513cd1f7613482670d8a0e9a3edd34110dd1f2e39b93268f930ddc3e0c09705451ef622d8c608f671d0c34c47a38a2a453c454435b86b61f6c3cc47558e261bc235cc3b5038a2dba354c67106951a9e35486a70a611abe38886f08d2f008430746518a0e15fa327c75500f118fe1ab823d1a0918f601083c88a371cfc28d461d8ade182a1cac2a505ee0e522dec357108516ce1d690be8aff176441a456d8ba61eca098c61d0261152639b82e90c0d15162ac8c788a472b2462e41f3846e07140f945138d561cb436e44bd8ce248ea17ec671068d04c6098838705fa3fdc83e41d183a20e7a23ec0310abe40a4137446d804244321a2c2ff068e0d143888b5e88c3196437a4431867e0a4a217c74b1ff90fce10e821504090f9e0c484aa87cb03ec7ef43db848e059c10243b38f5a47421bec42f16790db637486e70e4509562b3827884930eb4503422d8ca21a7a0c9c74b21a105061f289ae81630bfc1a640af83b2496a00dc4e50472448200cc7450d41000e001801b00321d0c308891506f9006600d80030162006405789a9012a2c542e685c714160f9c33789191c1d02be058896d0035006600d80b10e7602bc001806107ce4744138842319c2159c372814106fe41dc1ec809b042e086c00c846d04f1050600180b10036018405791d104e2108c372856719c21cec1f381411bbe03bc1be82e282830ecc6fd908b0f9211b2058c01b015e08b4124836d0162269c5ad40b1815e08b400d824906da0ecc00180610162064c048814123a209c416f82550f950ece218891c828302bc00d824906da08b40588193012201841f38267055e3fa4015814102b60eca0a0c3c300c2200c17181410e3e32dc0d9822e8767085c1d940b180c2006c057824923a209c4116836d000610540cb809b002e0064020804306fa0b7c171821f042e08045dd821702a20ab415285b51a461c94058869f069e0f6c1f983af17f90fce1e687ed0fde1f7c44492131356137425143db965e2cb45518bf709ca227a058c225055a16a42b3869701620d2c830853d061e0c621bec7190e16168c34c85670c820f5a1b6c00301de013c1718d3907e509563858db2849308b400d80031352025458b82490b461a1428984bc849308b44d4808f00c20f9c12a824901aa424449e80eb267a21bc0154255845a006c4d48b15147e09543958095162e08fc1fe8a9d09ca0db45978b010baa144c5958407165211542a2436d815e26a404a8b17011e006c001806107ce0db41a783510d3e2bfc2b38671069628241ed837d21be3fac216841286db0ebc4d48b15147e139442384b5097a101c4404255961a2d6c1748b32845b006c05ac747158102c61f3840d25da))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37343d28da28a1f305c4fb8457185d1426386850f0e3e142430888810e1a086c38d891d0d32246a3d2cdc30d16129c610466b8436367c335800902d21dee2aa868b0453219431b421b84461014114821b125e1dec24a81b88ef724bc0cb8223080a121c48c8d8b123a06c466a8ca7025e00ec3d2877b124924be284850d0ca64b0a492c79d1096002248fc7990eae4bc248ec91d123e142428692c2923f08a410d91f2923b1c3438d8d22910f088c2028ce509123252442c031110d219643288849237025c04c85090a1e2f748fb84b713fd246611184910809205e4cb89950966266a3bfc77f102d243e253890b254649ca486c4df15510b3e01e82ce9217129c81b4909806e3e7a483c0530c9d142e01d92988447137410d8223265a4c942854905952e29e2285c5090a16240e47d8c31184a138c57148fb91f22ba426f8ae091f313842728c2a91ef3fe45e7466b8c32186c6c5932f1abd18a6336866b0e32225c31444eb89d643ea47ad31714260eac50a48f1802a007405b809b03662e52477c041235d23764f589208d0f4c6418746078fe621ec39485d508b6418c8f286870c0d0f2e35584e307952366121811291af1cd430348c589c62312366c745249d1a1e2dc82eb0baa090c07087350a020eec3fa87ed10aa1dd482a8401022a044c16a82d70d9a00b4051857710b61a1c8a940698e6206da032c06900c9234639a911483bb07743629118836b091c0da8200919f03e401548cd86c2440a463c0d701a21b82462c1c521de18cc421425d8ac6315c937826c80030004006815280230974008459589d2147410a91ee8b2716542908592918700bc68f48bf8af633723e3c8d10f8d22ee4688bc484f3234413c425591a209521b3c8d106cd22e64688dfa916723448ea427791a209da458c8d1163513fe46884fe8993234426444e791a2139a3b5c8d10ed5135646884d48d7b234435e41db91a2076a223c8d1088d22b64688cc8839f23440e7489d91a2383a44cc8d12299225e468904c9127234450d488391a226fa43ec8d120d921be468887c88cf2344233486d91a2220a434c8d11189022e468808a90bf2344639483991a248aa3f4c8d118d11f76468922e82b323440ac415d91a205723edc8d121151ef646891408f1723447ee477791a242ea37bc8d10ded1ade46886b68e7323447f5473191a23fa2370c8d11fd90206468808080572344015454f91a2153a0b2c3af1086059437040bd927a02f237cc03b0c363e7a371c743210d0bf6134826506c60bf236dc26904ca0d8485c465d8e2618422f1c3af112d15262ea85488a970ebc449414f807e053a194c54b065115fe2b288388a83090468242ef8a120bba12fc18b04bd130e39c8be4885b178c2164135826a35321ffc1351b910e9e46882c9065a431a1cfc3b919690e461d6878a871f090c688432b806e0ffa194c67525790b4e0cb8c6285a3073499e42c586a232aa0e9d0f11a0107461cf8541058a074487381d3065a0b4417382eb12b10b465cd832c83a7099c16085b5057e22ec16281d103a6090c12084c283a709941d38ef904ce3c3c45c8d41017e0b140e881d305a21cd439b84c285a30b140e889590e7219720e9c32d05a2074c1c882d3071e0e9c16281d107760cac2bf8959126e0ca432ed10b12f915fe16281d1065a1ef48858966874f0e9c2a0c86d058914e60789006874f074443482c503a2439c1d344c3a21625521d3c2c503a20cb4164910b0986271c4d483a70a72262c25c892e8a730744134864d06ee0c6a261c4c3058a0744885853912aa1ddc4874539858a0744885826904ce42f419682650a72486414e83a7069e0ddc1af806f113a27743f887f50fa61dd42a0857f0cba251445f88ef15da0e1c199465d865a12e4456845b0a2915fe16281d1065a47e428a88c68a83235c49c84b9126914e616281d122161cdc1968267123622cc122886f058202fc2a044c3858a0744885891d12fa074413484c30cb20c6a261c3a711e20ddc25c898288ab19bc50543a7858a09a40b388c2858b1f6c0e891a310be253c16288ff0752074a162c3a71262074c16287db01fe253c37c88ba858b0b143ee832d05d20e7c4b442f1a212415c16b42c5858a115429c88b9065a0b44169850103a20eec133838f06560bc42614539848a090c11c88fb0df222c2261c7390e621cd44ac84c3130511561d382c504d2099c0e890bd065a0eec1328945120e24d40e188b90fb60b0437c839f0b6a25544be8bb9046e1cdc2ea82e9026a3be4168832a873f21a40e843298a020cb41dd826904ca1ce488487f50fda084432e885a858b074416290770fb50b160e981d104ce0b042e5894f058a0ea447f42c5865a099c78782e912d1074e134826703a242f449f41d18fd2245490c834f04ce0b0443782c5065a0eec134835f06ea0ddc0e984550e5a0ebc48c81d11216233448488f70dc60e841cf81790cc6325c48286a50382140c2bf8329120507464378267058211541d581d1113223644a484b91806251222ac93b11ea261411e81790e66198c29c8455240e260229cc2c5065a0eec134826712161b8c1d0839f192e25ec35281c10a0615fc4b98329a6820ca441041d390de074c22a89810db614e487c93408a73099c16085390a8e1d242e746db980622620e9c267058216d4437872d119e) (ReplayFast.packedGroup 6 0x225c04e85c90b8a260489c834b0b062aec02c43399d7e341c7c6409d80b20d8c04e40b181624b9a04ec059066e0ce42e482690b8a260457888970eee02742c2432980b20d7c02c860d0b8a17244b880d3019e0ca40e8889713020a1444c49718c1a016490c8d65050a225c89c8b9090df437c44c424f89b61214437405980b2093c3e048f786ae0d4c52d416d82da25c234bc6292625016602c85cb0d2d0c360e8830d07491f9e2389229095a103c66b413f827e07823e2c9bf1681022e53d8a5f15021f9c50b40598c1a016404587c5057a197456747c58c1a0af432e81d107420e9409f80830f79022e08f80590f8a093c54188f7114a074415f82b301160c140ad831891ef093c47b47c58c1a24f402c82cd03a2172487a9269049e17bc55988970eee161400184150f8923de0e882c70b8a24ca02cc60d00b22c1406980cf01aa2bfc1278a8301fe0af40e89107154223dc4528731206923de75c8f871e323cbc5488e09251a32ec3cb88f71e05016658280d515fe093c54185ef01fe183415e910724d22a846798f191e063cbc02c80031f052bee4da87c495432bec5504b07a4524b0a582caff1b720da2580c1d107d12bfe127893695f72fdc1d783a916492a865588aa115452bde0ea87bc959f46b41d24acd860e0e82563d05b0eed228e396927711450c3615a830d07452b067728d071f89093e3068ac7049e0af48838ac1083a32ec14e4ac98dc212b2563c11f1583025c12745db816e0aea127c5db036f093c04a913d03a206dc03f448197862b4c1d68bf2805300a42404aa9875a2d9a2edc5db231e0e0a2edc1d10bb50b2e337923e80b30b2c02c4997932e07924a0c29712812a7675a8ee31dbe3a5c0988ec88c47188c0a24a9b913a108a372c89d14361b940f24121a27204841a680eb04d20c040154a979d42341c79e45db8e86176c30845dd846e0f420b8c15f02e200aa2edc5db0bba25e210dc0e50435237646e827a8ddf121437743279a62122c1934a919f06382475c8d191f0d1ce61e087390056078409f834c93a706540f04271882e09c401289d2904b076c4124945863e4824187422384462512546c2ff1fe528d60c68a3494db153c4cac677132929a659f8a2b096e2cda3e2ce291e6e3cc43e28ef68ddf0c043fe436783a20d9c3774a0f941e28e4514854b1461204e5578a9f06a62a8a2d0c7390e620e0a0dbc15b036d0bc62ec82f080eb1684054843b102601d2531c67106c61a82510c8f51441142e2bb850a94af3a8492f8f3c8e7b0d9c06646978e7a1a5a01ec03d1c7d29461668348948f157c5664a3fa56a215c4ec8a6690af215c9554a3d8342068c6f44a3588ee12aa4e8c97f09022742517c083226d28b652391e3172d288e38e8227095d287e0b1802a9437227434c4a13827a120a503c89d0f65280e2ed8978832b00740ca465d8e0e1972500c8fb17c127fe47d8b8292ab00744aa49e781ee05740db49d389fe1a624dfcaa50fce2c724dbc7ad082d26d60018416936736dc51c49ab828a00aa4d3c5a50d7e153a4aac01312a9265e52886770a9d16062c08c0c932b10342c247cd8f9a01e24c4c9f71326277c16289ca92e32ea44b88c04930b0f0c30f9060930712e45f6485790ae0d545d349818cf219d42a748179406205a4bec6bd03b613624bdc2c9065a17a42f2897989fe03324b9c5a90a9d0656011819492e30d54536496f843208ac09140fd816603f24b3c9670d261a3c7de496d848e08024b4c3d307aa085c8bb49679f121a2c7c3495d92ba38da4b0c9590e2248fa4aec10b020e38322c0cbad06aa29ca218c5810861224e0e8873d1126182a1a1c581052908be13980e5045e0d0c012854e92b3193439d86ee92ab007c4564953843e085c102494ba3862cc24a4c1fd03f207824a3c509045e0c7a4a2c19503c1250e3238320861b0c342a749419272107249fc1b30356078249dc337197524e61af8cba926f1d0c65b8610926b086c14a4933a6261a7c2b3889c92630c14015492f839e0782492c1370055247636886d71e95246e1df83050a1a00aa48cc7312045098e131925691e3076c26b48ef8276065245fcbbd14ae2fd231cd26f0c71221e37084aa90df1af426c4695806a1a5485948658a32145c10a925090af0d441ab8bb48ffb062c0a247f98e8640b215bc15b02d60e9a0ecc2b703b245823d2c06700c60782391cd071d991c7e35d86f084ab191c12a471b816e0782386c3770d3d1bde1af886e80cb157c13640098012019234ec009235d189e00488ee8c3f002445f458f801223c2235c00908d50096004802486db00241b645618012215a2aec00913a5133600484cc8a1b002493c45098012187a202c0091f45069e00481a6845f0024313413d801204f2114c0092301088e00490cc8437002484f420780121bda099c00902650796004872283c300241174169913a1a7208ec5550451003e09581e102a90026284811d0b1e1434284821b001215742b08c95044610140ff8223080a33dc0078cfc8013086c004850907de1ff43ab880110ee221c0b482072622333418b8cfd0c3207922c7c50d18f9142628487f9043514263fe87570a1a142410d800902d2155c2c785ff198919ae01c908c8a1b341c10d45098436341c66f421b923a088c202870d0a1a1c6c10d866b082a121400486990a12)) (q (ReplayFast.packedGroup 6 0x203c82c89f508ae3052501cb35167a11644d74927826e249a2d6c44d0896480410b82250b5927f65b28b3a93df264c53e845b14f5013e29d804f224511068388382854f0a9c22041e79f6638f40f38e7a8d231a446838f930d163e5a4b1c7190709255e44e923e927b061c37242a7854e358a047c5cd011d0ece1d992009213171c4c0802106d922ce4f5841687370e6c975830e85130ac414448ad8ce2189a41cc74512c520966ce809a901f27cc609845918591be67298ea91ed21be479446ef901e2b92372cff109624b1a335cb87170612e4520403980720b1a2ebc45106e71c64389862d08cd0cae01d919c84e3289c1d58a38817b0f243514039817a194c01c40438a72220201cc0390d3e02f201cc0bd016209c401c80bd065602c41b986a30162011406683850ad207440278042870b1b6c41c88ad13510cae4da803881d7008445a4039817a02c41388038811f1cec3724039807202f42b480b103a20afc2d48043913a282c2e74039817a0334021808f010603fc1b1867f082e1eb401c85d706560c442d483c9113202f41b9866b04ce0aec458838501d519ae54b826707d20acc5cc45d786c616ee18f849f0b4f099c0a1929d0ac30acc01542718c9a24da075c27101d50cae1958e1d1d6219ac751432b9a0e38b44848f588087074405e80430c9a171c2e68a9a808702c429b804284e3341c874404381620afc02185a917f2105a021c0bd057e02c436d8061082a026c02181d10b5213fc06692ef06561d1413885a70d990cae19d899c835b3bf47ad8f29121e3d8201cc0391c5a3a8c1958f10807320ac6838e1d1d2200e40d68c508aa312e457145458a7e3cdc3458f3a89073ac46838f58888311045ac43f188ce114205ec0bd037e0da219dcb3d135e116c59d43298bae264a0b2c04f221a00842e74121a3e2217a075ce2d1d4600dc2a240758652341c7a68f4f1df63d4403a8f10817b059405e8045082a245459f8a2b06d212dc87c83f1166e1c240759228817b02f409088a5082e000c32b42898512153a090cb6102ca02f432b800312420484961416582ca011404d805b00ba02f4058833b114a0df459e8b3f145626bc79984b708b22cdc88d8b348677011404d805f141229a20b2c0bd01622d841be86568243095c04190f90e120fc4077808f082e27ac09040bd86d20e0c1e080b103a205948d180bd057e010c2d485cf0a6615a48f4825721f21c2449e91390ac245ea05ec0b1234624dc0e8833b0ad2011427685cf010624f41f585a90dde02f219dc25715a20c7c19d8303060220944908061011e04820b2c1d106d20e0c1a780b10db60df441c89571166010c85b83110b76168413d8af10e121c4438c9039115a273c15f85a9130215442b48a570b6a4b9c44c81dd0906126426e89bf0d162c9c5a08165154926fe61b8bf1075e2b9a4b8cae5186a0ebc5f748b381620da44ab88b30ad230f446fc8df0b9d255e49b873f0dd6145a49bd2cf11bf16a415f48b381620e0c45983689177150c46f48b386fa0c7c54b82ff240e2e6244ccf551a0e3ab2437c92114d121a64c989f7096e27ba41cc01721452096251849f09d2120a407cc3517de231461345bba16e203a2a2cea31e4e15147a943f58aae16ec1fa4687893e0c7c0a18687090519e60e8886f0cea19e444b924690230bfc1d0480f8db6010c04d886f0622203a333c2150401181e17686068a0708dc281427983a209e2130c23d04c1003e01a800e81db03b433347e9a4ba22ca13bc53504ed1f760e887e88d7f1afc56641d981e6076238fc7410e3d13ae39f84ea8f8f116488047c58126022435cc1d10055086e139821a8a4708d4291465187761942281c5030d71169e2d389fc8f670ee456c42618baa255a053c261014d1e8e17387a285730ae4490464183a221a2313d0df0fb9177e6be8b3a816318340e885c901621d0c3e386110a7a280a257c1fd095d02c602c86db0162010404d805d01b2074416692070fcd12be0fc8626852717240e888970eee1612058c60d0b9217140e880b10f8e227432087b2816318342e480590db602c415f917d04261d2c0e89159088e178455992f881630a4c30685c90b8a07441c189810162004c0228417095e289467f92c2895f18342e485c503a20672058c38300b21b6c0e8809b0b42016c02f900f016110d65c48ab7075a2da2149c05905261054022809b00ba0b34257893714d10a4e55a89370c1a17242e285ef16c2177c20b8afb00c227ac2c18293214a1f1421a45df926e177c67f8611088a4b0a3e2c8110512407236dc0152129188e015830d83aa0c322d8c5b1104a22ea2c7c247215e2462194cea51d4e3a1475480751d210a2e059858e813b1f1459d407f8c4a188a02cd1ab00b201fc3a18a6280ff016404e807f03a20a2c2e285c912e10a2e41c809d813a01fc19480590c1a0af4883828a813b027408f44d989b6121426c409d813a22642e485c500b201fc36d897193023fca44cc09d1073016403f92471fe5027603f832900b20274145c8dd258502f601588390179027603f80591bbe441c86185e105120abc306808f127a44e4166865d14a2225c45691cd0c5a0c5c3fe407f8c1a01fc02c82690b9217144c0830106061ef444b8777051610442c2407f80b20274134830100fd027613485c5013a24cc13480590606) (ReplayFast.packedGroup 6 0x10443de420784e603941034939927227aa57dc24702b201a2575c2c921e2115c96b8ec91e3a38347da8fb1006215646514a5d97060ba461640f9889a112c07c8a5c95b722e435b862c95ab13ec1044a39843e085c10049e792f608961d38ffe81e70b7410b822501e6279a519cbe7075e2b72099c5d30baa2b5409983af1719114e7658d071f510a364f5828d16d6018c2294a31919e114a4a2ce6f1a0e390a42ec5d510b90b46168894489bf28e451884df1465233e07a88ce95b349bc31a47558e161d52357c7090d5d2b3e53984ac95232a6c54e8d0715212b360628d07199d24261e085cd12112b1e29b929b14c92aee5018aa5164e2dd459e4ab98afe158c2ac8fd095373b246838fa6940b3b3c6838fac93e33044613845913e11a76389869c933f267c5024a919e3e3de47df81311f852a0e1bc803894e71c4438c871d132d0b9690087ad05c929ae1b0803890232fb45b98ae28e8f1b0c408446b83fa07e423541b58e8e06d2532c6bd09b5298e30c811c8c231c3c308495d92ba042c0868de494b738ac7a081091bf11d1e06b80d10e62426a38dc0b30e3508a611487468b1b1e642ac858c86ab0d545cf414180b2050252bcf4b1e921b447a24a5183a22b1a49ec0bb127927ee5f689fb185d2436272890c94932fc45f68a3d8972299a514cb7912620e82148cd0b0521289e32186550a9d0bee187929d05f5288627a8460943f096c509c50d01b109c61388a289417267c4fc49bb8bc204824dac2b5074925e618d92d90641081e0af820692c717848f8896282c3011c45580d902c2217a4b1c6270046217a494c48d095123d649487a7097204623d3c8f5144229cc1d48a6482331e9c08c48b394fa264c22c8a7490df05cc19048259a0e3e0240cc21721d91de657e8df285cb17ac07d82e48e8f45d42a74739947a3932003c007083918ee94e849c8c6b18ec29286348df3368440c84368b8305d450f428f8b820a344f5828f03223e8236dc467089519e62ae8a49061d128627e8a130941046608c8bcb075a3032333c64d0b4330044ac44af97b22fcc1d48ae888832f545f783ab18690fde5f68bd3075630c21c2c5590aee4b3210ec9df08b22f9a0fdcbe914ce12dc5f841f78d16142a0b2cc17181e12dc53a413d95aa1e9c09e8a21096e2baa09ec3af17b504ce2ea85d31571023e2e3808e824b1f6c1b641198f4e2b6a08bc303137502f62f5933281374b3c012c74f0049020e53584b314e1017610e866680b7115c6a5404f83b6136a01cc039009e016c08c9231009e016c02e808300b2194c06680bc8107013c1ee803900b6045c08c8083009e026c18b81d124da0fda04dc09b082a013c02d8b150072045c08c80830cfe194c066883724da016409281330f79049613481248267016409f812591021be204dc04f07ba016c01c81170232020c05f809b03a21ef409980b1818a341c3bc409b80b6013c0418039022e04643298d27093e04f448a87bc80eb17e472c405b8072010404d805b009e1d1c4768d0a80b700e4020809b00c2013c20b805b0db6010406c849724da07da02dc0b10072010404d8061009e016c36d805d0cfe03649128653019a0e1422884571eca3bf4754850b1ca5017601c804100be026c08c811724d609943de813f0266013c329831e800f001c4f5404f8072017408c804f07a601d402781bf0072017420a8041024a033c220870903a22c1a092c35d009f00e402e81170232020c03a8415008204940e8804f0f7a07ec0b2805907861a8a0b2c0390232045c0b24289878204fc8ee41fb80b20744067838312421ce4384871921f20f245c7404f80ba020c02780390232045c93584ae809f00e403a841500ba045c09281d101061ef408c926b070604cc09f8921009e01640e8838303f60fac248831e83f72e3c1fc82c1063e191c14441258072017408b8119010604940fd84af83a21ef40b2c13302c9049603a841510de0e0a027c0590ad2013c96a8ad080bb00e4020809b1a1601d402e81bf0072010436d81d1082a23b43848b0680bb00e4020809b00b6017c36d81d100ea105402e8979245202c44d482dd057a168433c812480bb00e4020809b1a1601d42d080b103f600e4020809b00ba1054257888b1576229479991f70a8a122c25592c28b4300e4020809b1a1601d41c18039082a24841e084af11164b0a03ac825010601d445985a1246a22944da8039022e046469e813303a21ef2459c0750072209408b8119010607442d08383077a0fda2d0c07503a200e441281170232020c1e083f782661ef203ac9b500e9059609f831880eb209403a81652469075609f802a82cb209403a83bd0072045c08c808300820d7406781bf0882074438487bd027a2b24961413f827604fa03ac039104a020c03a8165114a195a0b2c1d10f7a03ae180831880eb209401c80cf01aa045c08c808300b201041c183c103a216843de81e1027a075480c80751732258a03ac383078200e44128119022e020c0e887bd027a40641808041019e16841fb8059057a325c18f856701d6059429c88b323be104c03a49639e823f8c407469d932a1ada0fdc3c1114a34f20fbc04103ee07ec34e46798072010404d805f00ba1b6c1a5867912c5209601c8041104925e601c80410e320b341c2480f94fa307c25b8c328b5716ac2f3897888af))) (q (q (ReplayFast.packedGroup 6 0x7b60f692ac817b09fc05e434386860224013841506ea0ddc24984a30c92219451d452b8d5e161456d434386ea0d7c1bb80270096074414e84c9091a14ac3248887095200741a1452b84fe128a264c29d133e01ac251c027092607442b480bd02c21d5445a44a183a222ec94d86db08ad11266838cc287ff2ae42bf8edd0aaa3b621f7c37715050e1e4678450866716a42758c7b061d02160e880f5261a28c2014c2bf005202ec09b87c4805324f415f4027882e107c04a841f010a1c2c01390fd0132000c01484070d3900a620f80270122021438590fd036606ac0d881d10e4201840149333089207840e781db0b461c8445d92cf094109860ed8a64804f107c01c8093052e074404285a30e32018401492cf004e1a1411880231592050c458831e8463024c3e282af16bd02f64ea85c0804f0d3c2da8029010a1744385841f0072168c96780cd00c202f401392c30906203c0df90390c26145c27481fb0462137430189dd0e6e1a2c3f78c37137e365c6144085883e025404240af8e122b3a042c41f015e021404881b3035606c403080290626074496785a9057e02fc65f850d005603640e783db0267121c0a240af810a074420f8099000606c404881b30356065c03083610f5a295459583331a0e3ac471f8ead0d16226c2958b212162185474e8eab024e0c3c2d3891b057d021620f803906ee0212054ca2d102e0bac5444085883e00e41b7835f052e00a41a78093010a0c4c18b89370c8e0af416f8567259e4a6c2cb80af16522a5c099882b1a0e0fbc7538e9d0ff602a41c392e482673a8c7a78e510f5e3c9a057d2cf201a159c94d8537017e07442da898b13320a8439384b9138e481c06c8c77015a02bc264849b08ca1bbc0998a33160904ce5608261153607ac4a240af97760a84317848709d22a444f88a331372228c5694085883e00e414b80af057a0b7c049836f06be074403080290b6a22ec099831f05ee127c25189270d0e4a7426e87c5080e28a406886a5010a2a5c59583331a0e3ab4758868b137d0cce7aa8f591d4607dc72840859316266404283330772198c3e887d50fb2222443d82a10e4e1b6436f868b07fe22844b885f50c0104ce01c829705be0dbc1a783110b76034463b8cd90af62a5c4ce8119013e1e9c0998bbb0906087434586028af715ec4cc45bb812618243e240af815e107c01c835f012601842dd82be89d70acc18287c4815f107c0148039052e024c275806102e60afc188893d06de02bc2418a97137e1a2c44c40af86de07444c58999096e278c20385c101fa02bc2bdca33140a1a2c22944eb82c61fa21ebc5eb03a20f5a273c5b10d764b1a1ebc7130bce0f5a266c8cf09ce11321ebc2bf16d211342d6830d119d00a6014841681eb074498684e6812f47a429c84eb192d00a620f802915060ddc014c41f012a30f40144095812e025401c40298b9a171c0e880f507ae15ec3908719083e01842668039035606cc0488029250203644e881cf14de45ea014c41f0b9a171c07a84cd0072024415f81d107ae15ec390871300c20a2c014862325f113362e685c703a20f5c2bd841f00c20a5c04980990c3e0af452284cc8c3f0afc01484cd8d0a4b0a014c719017a0abc014897e81eb074426680f51aaa352c8fb84570d1610246ab8645117103d60e8841f00c221ac01c81b1035606cc04880f50a1a03640e784fb040903d620f886b00720244266861f00c207442e680f50d3921ae20f84cd0c3e01840498099144e21ac34ec4571339187e14b8a6b136d133620f8003052e1a7439f800300c2171c2e680932216184c28b81d1042a085c10c84cd14c22dca266c0610b8e173430f80f5099a401a34ec41f0006025c04c8093052e171c2e68b67057a2dcc16f869d077a28ea5b9c57b148a009a34ec2bd083e000c04b81d101320a5c2e385cd05be2dcc34e874114752dce5d28b8e90d7107c04b81d10126102463b88b90f8a21ac06c4b67883e000c04b81d10132024c14b80610b8e173415f8a6101ea289c22b83bd07862d9a530c719004e0f5c15789d10179289e0e885c70b9a03d430f92c3132a289c24c84751171187e37386e9132e187c8bd40f5857e10248e886b716d2401c07a88cf061a4b9a52ec73f21f5296e52e8bec84c32b145698a1715ca098455b4a4b8a0e48724cfc93905390a9e49c829d1352201c153413d8f4e027c08c813d096e11644cf4a33813e4adc505460192e2180451945218a4232a43af4a4585be2d7c0e98719005128765308a1c816302fc0584a2d945a296c5228a4a94b728b48f18b9292bb257452d4b6fa58e16b24dec9bd05c52dae0f581ed1c352da60e892c70176188a435c645061221aa5b3ca3b133929be22481e0904f209c9634a6194c229ba5b2c50726612d7e1d382dc96b70b6c42f4b559cca392c72d8e77026239e25a2c27f00552cce5ae8b5509ca2aba597c5c3057d2cae7428d071df52ca67888d071d211a7634e8996964b3d8c71e81071c21291625984b914892c7e06880d700d12aee4d48abb167a175458149bd856e44a2451c23d11462f7c35689bc85430a844fc42918a6e0a4258dd01b0c2503b60769170962f0af408f4b0d8b82251a585c2db1271075613980e504ce0b6413f82af03a92c1e25c8bdc960b17fc2294aff81ae00aa57dc0d101ae2bea57ec3011172) (ReplayFast.packedGroup 6 0xcf60478009064205d46e5831b227602c450f833d06870d0414d433d815a0af484980b1011e287c004831b032a088c94e86730952101c22b8a3f06710c364c0888285430abc5a2408f837e023c0048320811f30f40478009061a027c18d82ff1542259c59f409f801222ec29b81d104ba25e42b485cf134e16a45bc809e84bb0c6c12e82ff1542259c64f8a9684bb04dc452830f0cae26a40ec82ad013f44ec15f408f987a22ec29b833d011207442e08009063604dc14d833f1af20bfc047896713323d1c54b8ea11e5e3d2c246825d0c323d0a047ca0b0232027c2a282ed05d60a84554808e867f0c3c0ec8294867b002415143339416027c08c8333086a0bac32b43338f4e0d5c240430d837e0024185c16f06410ae615c892112762372170c009037e03cc170800906ba1c7c31d831e85c3009c24285c7004e15a4004874103a20f6410a8acf00120dc41b7847081e705cc0794279a54e30c2098c40d095103ce01385690012124c212804b077a0c2c15e8d0b01b2117c055836f06e20d7418884a300720b8409885cf085a107422b82a701e504c62498425091a07442b485c70d5e1d543a08adb07b209e410a8457159e04c40548f40826302a4098430b804e15a40048493084a12340e88371057e16a42e7874107b2085456792c285bf30d422c8c18843b08745f742db9d021a2c73e42798812112a130c62b0286049211fc9f917e60bb461a41f191563ffc4a980d8828b0744685826109f9023e176915a80130744004926d019a023c29b80270ad20ddc1b181170f26173c2d484ed180205141f78343057e012418f81f1093a4a749028d0b145107c60668485083a07c46208151244a085c6859284828b00241bb837c822f173c29b88bb04ee3dcc13c40259f6a1a2c7dc4009804e15a40048045004a06cc0d581170a3643f490385cf0e1e16a450982be822f0d0c18f802506c2009c2b48009008a021c0d981ab028a10540cb81d1022e08fc15f891b253a200c24e8457094213ec98684cc847f0c7c0e882bd0b52169c2e78803093a115c37383b307ae16c42254117828a0df2079cf291eca3bf47b4861b0aee1dea004c025047e05141a181d1004e15a45b6912920fe107408b82bd01e626a40f8851b04a613b445a8537249200249424117883a41fc0e882bf12da16a42e781830a360cec08b851b135203b4418895d1422290c176894a851b2aac55784b3154d08fe0128361028a09cc0728343063e08fc02f889124d210c42be853722e20db431d423f86c246a210fc7ad07ca0a320a2c375004903e680589eb01f104964678467200d045e7298f691bfa3aa477e8563033e2212012c0270686049408b8383028a009490383fb004e15a42e785a90b6a0d3c15f80d9085a2aea012c383078215a4012867b258505161fd85690b9e16a429b88b507820b7c7ff8337067e0cf410f82170f1600940a284850a3107de434880f03f615b40b24117822e04941c18343187a2b440f8c33b0315045e0138125070607441a189a90ad20fec5688117063e1f6c18087e8824b0d7c092418b9ca63da47548f6503ee3bf2092c18b024a0d0c0e880270ad20a740228415011207c427685cf11761b6c2d285a9047e0c7c514929d061e127409d930d240e11ac2508a3b1a9508fe013856903e2237a10dc21b090a219210dc4a909561c2468641f1804e062c14e8089082a011409283430ad230f418f81f1057a28ec10d853d044613ec8c3863a8447036498680ad061e1ad41d2421b987a171c0e888b9203a0c245b1849d23b2133427d805b143d07c661e85c70112074456a82bf04b613ac27383330576176c2d6830916c602cc22b8b8f1a96088a0c5c35f0315009601285ce83170a5c0928cbb083904961a181d1004e15a41e181f104fa0a7413b82310b9e26040c5834d02860c2c092849c83e3009c2b481d103e20a7413b84150462173c51a858483e3009c2b482c906860744140821b047e0af402490f125ae0fdc22b8f131ca63da475481f11ebd08fe15f81d10686009c2b4827f05020f0c2d482af05b60c7c2e7854f203a08fc586421b84fe0a04013856903a2086c186804907ef0fdc45a88ab240e03621fbc73f0d6e273a186c1d1004e15a41e182bf0b520abc16d85cf0a9e1cfc586423f8dd212720f4cb6b03d1086e13f8281052e09cc013856906860d3c1fd831f05ee086c15e8aeb21e215ec45a85cf10be3ffc2d2930d061a085c8c284dd08820fdc261823f097222bc42887d3065e2ed2220c4410c02264a2bdc2bd15d60c7c0e880ed11720c2401580d10af6204425c90988af715ec50e860185da292210dc27f0686074410d825b0beb0c7c0ea82be8437009c10482bf0b522fe437386e90435179e6ff81091c5d168e1768ad28b2f160c20e421b84e6039449a821b0ed60b6c4a3434382e605bc013848d0b2e074406683431a4e023c025831102c619fc2b485cf0a6e16a480689e713521e4c5508f471df23d0c7a5857714c5165e1a18027091a0e0c80c8a688b0b30f4961452b84fe2d6a264c27f10bd04c680384571e523d7c7b081311e250d0e1a1831106ea0ddc01384c9082a0a5c044849303a215a424681730b82336429585cf085a06b422b8865027a3cfc77c8f43121e3c92295c7550a551326264841c8aff3d1c3458f4a8af7263c4c883a9130d)) (q (ReplayFast.packedGroup 6 0x2ac5068320815710b4026851f042e1d2481c8dd5037e17142e4800903a20e0c05582bf21e6342c15c8cff144a1072055c5c9037e37541c1851f042a1d2467f8447083a2c2c578404d809a0a8c0268321063604dc21685c9001207440558307112e1ddc08b82bd008e0b8405e4117857e0ab405ec28f02de11c2055c32102de0c840a38ab50b6a05cc4958aa112ce26cc5578b3316622c8c3968390809b10b40e880ab077e02f402682bd0d7e4c6444b90c1022e06bc02381a902ce284a08bc1d1063e07e408b404d817a02ac21681d102de0afc159831f20fe44a4183839d12da225c8608117033a104420484310099067620d909d0861045e27e931d093902f6055842d03a202f414e8117057a1afc2cb8896822f02f4055836503d902f6055842d0012074405e85c90b8a067205ec1d1070645f410982151566225c85592c2815710b40558361017a05bc2e481d1063e41fc08b81f9848e2c7a08bd29d03a24c34187853d093a127c27e845f14c902f6055836106ea05bc83f8b6d225225b4216831f253a127424f84fd23520afc413900f09b24b9c383871300461572055c42d08660a741af80bd057a045c023820701b202ac87981ed933e107208bc42d053a074418f929d022e035c068831f04e6039424e81fd03f21e94015841d0612160c44b4117863e4a7421685c9261a0c3c20f853d0092117c0a2849c817b10cc1b7842d0b8a17240e882bf03da05cc12d829d04e603941af80bd133e02cc20d8117125107b615f843306be10b418f929d0882017451c81ed08691106219836f053a096c20f841d133e0fec2fa4435853a3fc441f82cd19f21072219c009085a10cc1c185c50b9207440cec471033a2482219d17d042a1d2c2e285c903a24b0c8558acf08ea225a147c28f132907861a081e08173135c47884d30172468421940b38576176c05989d28863170c26c410b964a042c2f3442d809600260e880090b92171450340098d3e02d400440fd85b203f20f6c4f11499079e0f681e7102508a645a82290cf1102e44e86a0880b10241f843ff883a0494209400d8eca003403c43f78aee466a07acd0b01e909e647c827887db0d8c45641318cee04c21f2c6c3136909de0e8827687b30d7c53543d784d22492133c26712e50f563958664849f1af412743a784d2246a117c269045d09560e8825486cf1cec1b3439b8db6113418488ce86bb11d4536435b934e4812026c31f009a24c2168c40b070d0a861ea844f07a50a0e1ea83d30e16493205dc16302ea0afc96480bb0b821f1414c82a105060e6c3d241e99ec607ac7a041e783d2079a085c10d0216379a0f6cf851c663e647ce81ed1f3509be14b841e849727a44ef40f384fa2822025c1d1009609bc00480f306e20dbc1ae824b215e0b4415e80d7063e06fc47690e70e121c1c45d9205061e04ec3f342d184de03cc025800904960d7416890e711750bfe29e8675227d0b861d387db1ffd09be437804a82ab2a745aa803b24ae1e7c3be8155025e04b47be426d848e06d48578223812224620cac0910243021c01541178e1229ca047c417083e018485a404b824222ec02581d1011e009c079835d0ad20c7c2e785a50b520afc9868d0b009228a4187408f822e023c025880702420f4c1ea82150e121c1c0ca82bf0b52173c2b48039083d065619088bb03a2342c15e8291008e28a41a589788243012c170906a822f023c02581d10242009c170835d0ad2045a090d19307aa41ac190831b0e1622ec09b897902ea0482047c04b06de023a0b0c99d158223ec4ff8a0104f20bac4d2408f80960f5438481d1064241ac1bd81750636088c37b83d3042a35e417f85370e161c9410b83c5011e065415f85a9258e173c2b4900702c1065629b81950ad231dc0b0d17b08ae23040b08c5b158106561a582730a6e16d42e7826d054615148fb899d091a1054254819484db0c8c151842d08ae0584137833906b609b2137c48d082a09ba136c3ff22f609b44608c5b1dc909be25480a884bb433c31a416182c23702025c00900960c820b0c68f0d263f5a025c08f009605bc0b0848d20324b0a0b0c3d702c200241ec8161009605bc004831b06060974025800906360c0c09b81d102ea09ba1ebc16102de2d82137c5cd0fb6048204fc583082d012e0b0800907ae05bc02589a900723a7c79d8df70cae027c2b18031091a1b1c13786391e69012e0b7808f001205840e883e50ad2124c08b804b063604dc0e886af0eaa0e9c3f48fff10be0abc03387e687cb0f5c0b080090cae1a4464f43d99352195a1ebc16102de22921b6c8251d710d0e1218dbc815f2b2437080ae867b342c4778a1e82c3023c0b0833c867f14dc94d897c867b002445d92dd06420c6c09b8dcb04b605d41118343143e0a8c15f871b0f89088e45d8137061e088c15184eb057d088e45d81370a6e342c89d833f053505860b0833c832b28b454487b5102d05862e680090642124c35785c706360db40478009064205bc12d84930eaa123402586c7063604dc35a86f10e1e058415f8a3f032a28ec74f8f3b1c523cd401b83ec832b07543f4416182de096c0258d0b22760af450f8161044602b40ca853d16c610148ff433d8b9a171c004831b03a20cf44c0836d8686220a19ec33d057e023c00483211b960c6c09b8a3f0cae0a8c3e282af1475) (ReplayFast.packedGroup 6 0x13c9038d0b261a06fc05f8cbf00960c640268dcb0b9e22d432981d108320a6405c870900c235e48b282fb03a5018614a87472032027a027c0090ace191c014853704ce0afc05f8cbf00960c642e785a52536194c0e8804f09360184847911f06b6026c98e867b253901860258319009e126c0a180090ace191c014853704ce0afc05f8cbf009a4a6c45a81d11a16018404981f104c20cfc22b816080c300242b38647005214dc13382bf1a16013494d88b50ca6012c0e88419053202e43a782830542115c852829523720582027c0090ace191c014853704ce0afc05f8cbf00960c640268dcb0ca6074426e8487009e1d3c04d806101a2035c0fe841f00de1f14180813f0cfa036c443840708ae2a6c4ce894506720f1c45f81a102da2634538872f071d018615f80290012159c94d88b50a6e012c0e8930d1a16051405c809305310136004804d092e05bc047404d801200a42b386470a6e099c15f85cf0b4a4a6c45a804b03a20184245849107f601347dd92070a32145c01c930d1a16085438484ad07fd013600485670c8e00a429b8267057e012c32988b52536173c2d2806107f612440f8848b1a8a0c640e8804d211e09b44d480390e720cec26f8f62809b14dc13382bf0b9e169494d81d1261a342c1488903024a28a422b830f009a3d8c5048c3f0151018618c82bf03a2107c20b8039008201841368a29261a049418782251b0a45ea04fc649013e2a5a05cc22f0aba08a48b18294813f1ce43d3404fa11e0f4c27e8213158d012e0048313062e00a401384ed0ace16d40e8848b09220fec32986470a6e22d42e78267201a0afc0f8804b06ea0dbc4a091ff0db6013c903821b0c9206b4042c13d03ed013e2e78d450942055451d82791ec5012e014802707f6002418b85670c8e14dc1338491116a0afc0f8865309160c4c276804b0072448c20a8fbb100e12844d481ac8097001c20e804b037e3eec28c8517070608543dd404b86760a9c5aa81e902a900a60258009005207442e28933092220bc2458647112e04c40278dcb2585013e0e880090c8e159c3bb804b005217144998491105e0fec2458497156a013c0dd826d082a021c166865d0172240c04f82bd010a28a4026409f8632240c0e882bf1fe20e6c04f8a8d009902ce3498118813f177c0f3404f801200a424581d10c8e225c098804b0b8a24cc248882f08e100a6014804b03a2002414d8647013e225a014c04b03a217144998009083e00e404380911baa2ad4323816f112e09b4166865d082e160c20480030f6200a402782bd261a0c6405e830e809f1b0440980b28053074424384fd0052013a059c5df1e6502ae0e789aa8097012c004856703a20ddc1ba8647112e1ddc67f80ab132a4b0a055c2970b2d012e004831700120c4c0e8804b0072024404381b3035602ac0e790af07b604cc01540ab8cba012c01c81ab0366021c04881931baa0f6400483130b8a159c0e88647088e1c3c50982bf051600ac17a81d10072021c048802b057e0aec1d980290bda15e4481804d9542177c7d9404b8012159c0e8804d0e92012a026c04d03be002418985c503a2191c20e8897081200a42ef841f0922122c52682bd02a901360048313009a12c427e89030cba0e8415e810b001207443298647083a225c2068830809b013405583790cba1714004856703a2191c20e907f2252107c44b8183080a124424580290bbe136c5508fb304f20a32055c00903a2194c3238897083a1034238404d8012159c0e8874b0097191c2234029a0922cba004c0090052172c0254029885a013408b8089012600a4190831b07ae02ac32e8b788157045c2168029053609cc0728321009a022455a85c50b920744166865d02e602ac28f874905de0854186893481570c6c05d83210112024c1eb81370132096c05580b281774a74142901c8167096c13980e503a2013c27e8499082a0e6c25480b3057e0cf41a08a1e816709cc07282af01fa02dc0f080b28157074407a80ba8053013408b8089085a17240e880ab062204e40148cd90b8104e6188882f19fe12244364029815605cc0558311022e0dbc026829707b2024c04c8089085a17142e4800903a2096c014814d091a04e44588231033a02cc528835c81674764059850d057d067647a8acc829b053420a82cd0cba18b4149414d893213f40ed865d09b500a607a80288157045c0268093011210b40e8831f029a13ac055414d822e0c7c17b836f009a0a5c1ec8099085a002494e814d0e92147c67f9039059a08542b784ad033a3d1c2bf8ef907ee3a820cec1190f4e12dc5d78adf17a2211c611414d809a0f6408b831f253a02642168009029a105416684a92585053602683d9063e049e94e849e822f013401c830b009a00e4043809103a206cc0d881ab063e045c1d383050ac20afa08bc04d07b200e40d8831f253a06cc0438091085a37540cb8009022e0f0c2f0885f027e049c18480fb033a077c2ef814c83530904887810e829b2cfc16d814d04c63baa0a6c2db0d160534773419d80720f0c0d581b10366284c15f82d90339045e1ec803903620c7c94e81b303a249a408b90af00560c240cec49f082a0b34149411783a2197424e84fd03b6136c07a85b1057d02f601c8087012202ae32e8a28809b10b402680ab054633fc20e85e1133d02ae216804d105e)))) (q (q (q (ReplayFast.packedGroup 6 0x254010811e859b06bc004402180121964010412b81de1f72007c12b260e003a15ec2bd0e6e1cb461a42bd97de1ca45f942bba07e1352099c5f908762bbc099887085731d4480285ae826715d4404875710460f7c2c584b308b904960848fe680cf1d2430e406384e60394685806300ce252203bca570266049202dc0b100ee016c11582190245016e0888173056a0f0c1de807713521c8489d8c7700b5044638784ba80ef0ae4387821900ee026420a861314464b0a03bc2190e1e184c15a80770e2e0884246849302e6135c4b787170e4208ac387845f200e002422b86ed02210ae603b926c856b1c8430842ab82aa183a153c3171a790a4e0f089a880ef05bc03b429181ca0efc1e083bd1a7634fc1928b43162101de1498291062e35d466580e518ca34f403b8c1a85230a4418b927503390a4e01c8291862e0234072428fa5960aea146c55915090a2e35882f9236d0a1629d8533001201642e7428381de048a136c74921c908160e88afa839b091c0e8896d242e065483f4121848e0744102820920fe02b40e680410241099e1338df51d863aec4bb8e8684cf21246838e0b0e2a3c12010c02120ee001c3aa86af03a202540db913d027e0af48868423083a0e0c4f58af115fa0d32010c0950546259461e81b706d1001e133802109de025420f811f090a325c151800684cf025409f826c80431ba413382830b9a07442e3840b00410a0e133826d8b9a171c83b81d10dd206dc50d89090705099e04a813f21c5008619080210dd2074437384f5036e12242e385cd08e22b3c1138996806f00dc4e2426586060bfa131d191114d096e30c863681d307c404b825b075203a4533425b812e297c074cdcb1731025e1318009012e2e641bb909901d2096c51084ae84c7025c5cc83772132096c25784b92346204204bc25b095e19640f880970752099c12d84af0dea1374131909917860d5c13289d711262e742a087f510aa41cc5108bd284cf0994004426384b612bc0e882630b9a171c4ab426384b6258425741f183e226840db8a1704c62b7c12d84af234612d4408426384b612bc131845515cd098e0f889a1036e285c12d84af0972468c57142618e6e0ed41a9866324c215020f8c25b095e2e640f88261187a2b8a0f8c0ff06ee07c2130d099173212e46e58a16812f096c25780971442098c0cb8a48812f0024131909904b612bc2e58b9d0e5e2b4c5e181c3036e0084533823304ca09841af8bcd012e03a625c8810812f06dc533809717ce03a482e8b7081d3141c0bc86630ca203a41c487b284c30984132c7c1173109860db826304b612bc0e8838312122974130826384b612bc0e8826312b217342e3889d247e0ddc593426384b6192c2574261836e292212dd2a115962b4a12ac297007100160f58004829f33b493e84b725a5043608682f280ef15dc0a787990eae1e5c7fc85650ab6321c38a4057894e015c7f3852100ed08be2ac891f163108a604a8008844b028c7fa876910e6422406583ad0df5006e35683ad003501760e888c700b9087e1d887c483f313ec0fc8460841f083c00480d5043e124c320421f841e002406a8ad4841f196460341f983a20fa400441f780120b1a0f8c00912c1043e120810e83db0a6c01c4105841e04140fa41b38bf240820d8c1b1036507a602c80a883cf0cd413991d083c3002430541db89ba2c220d9c407088a465c22841b1880e1c2c58d41af836e452c01c811e824706dc01c812283572c1c41a419d877a0f0445241838b3a0aaa0bac2e91386152205cc17515562d5c5a38473017105d60ba84e509c22d342398b5082eb2a9c5588473121905b627484730b2a14743888d6882c300c4921415580b200220a6c58d04d504fe08f813f008e033c14e8163005610720a2c83b17e104fe18f829d12820a7408f826900b203bc13f87bd06121f74697813d8ad2009a09cc70721f104ce36a891d1ee904967b686d31edd04667f882c0822f16fc556406b9fe2087a015c26500d600aa088c9031b89042e5238eaf0aa63ab207ec5f11a3502f67ab80bb9a0e3aba05cc4e309ca2d3a059c2b5058102a6004860c813f008c23b8ac8813709f48e8408f930a0b8a043c1b100710216009801f05a101a62968a148053021c034400980521964004406185020a6a027ca6714fa0bb44c9404d84760442025c739145500a600486470ca6012c014856703a214dc45a929b0b9e099c0268dcb009e123c24b8495062a05d40b9816315224034112812508ae06fc28c851706660854384836d069228fa027c04d1b9600242b38647005214dc13382bf0b9e169494d88b50ca6012c2da81d1009e122c24883fb03e201840df92070a32145c9868d0b042a1c240928a29095a02143248f651e8202cc79940618012159c32380290a6e099c15f804f092222d41fd81f10b9e122c6a2804b063201346e585a52536194c03080d1054602243e2829b06020a52030c1d1261a342c48181251452115c1878f63203202a2027c04d1b9600242b38647005214dc13385cf253622d4329804b009e06fc9038061090e1464109821722ea0954803833315362a5c1b6821d13160d5c4cc40618012159c32380290a6e099c15f804f240e342c986804b063201342e785a5253607440308093024a28a4187901922f5018600485670c8e00a429b8267057e) (ReplayFast.packedGroup 6 0x9fc14082a7055e05c419083190c4a196c2a740118282057400181411ace0044124804f012e0f740018249011a262202dc0031ace0502008c003028235e4124804f00220f7442b404d974e0bb45d9401180222ecc124804f17de000c0a0800911aa025c1ee8c33011a0b12008c2ab0492013c11d800302820bb45d3801100de041c14c82730012376c46a8bf1012e2f0c91181c30fae067c4e440118492013c0bc83b905da2544155823b009a37d4633805b0fae1e1400881a503c6382202dc003053209cc124804f05da488c6ed8bf0802308ec3c28211034a037406f814b02920042026c249009e05e41dc8951055608ec0a0805b034a051c0a5814903b2025c5e181c3009a0a9415789a30206079c3f187e50fa6070410841e783860e4c17b83188207040c06e80df0022387a0e0c1410a0e1c0c0f38be6809b070c11d814121e208745f3850701c61d743b8804d017e0afa02dc249009e05e41dc82ab047605043c087830f9e1f7c0e0805b03b30ab40ec82b480b705e41dc8141012e2f0c0e1805b0f1a036c88b82e30dfa451a02dc1410a0e1bfc02d8be683831c4c2f58be70a0e038c3c681c103862d2c5e142db901e0bb443442b593460cca155cae50b462682153c0090581082612684f7215e461457f8208850b0a8c001424980060a8c04c800284332f4c571915d1861064e01b8247125d057600488d4813b13243f4405ba06643c2001c00300b606dc403837c80b7027433f805b06d102d625b8a1680b7016c001814104160df412b828280b7000c05a81b700b60df205ac09d0cfe0da4001805b00720504825837c80b702740df805b1675000e0aa80030e96064a001c219016a05042f0809d0cfe1c2459d846302ba12cc59b918b00061eb41538819201d05760a085e123e21c240e88361050a092400a815d03750a9e00187ad06110a164b18140849305042f091f10072024410c89bb0e12008c313421980b200240c9d02d028102d602c81410e92086204ecb3f032602d458a80b504b22d040db8039028203bc64c8aa51676139402c8b3d0e52443489a82a5163a02742fe824884b325ec0a040b5816a05043a182198bc207820c9c19304b2064c59f8219016b02d41be421982824434168866683272cfc0a085e50bd2074439e4141828208640c9842f028206fc59d4193828208640c98285052702d41ac4285828210bc10cc141043202d440381bf00d9086610c8141016a201c0df866a8433086417589af028206fc1bd8ac3065108ae6d38b82843308ac0a08219036e28ac59d80b51b5d08ae0df81408433489c0a0c1e924aa06dc10c814104432924110814183d2495404a8141044f0fac20f8491027e0a8a110c1e914b649540db8219028a12e4962806c8433050411081410432253c179421984320b9c0a081d106ee089c34b92b0844f1f240a041698e760ddc17c864d0b8e17340b4421982820864110c7c924a905060a086a284330cb417941f586ee1662099c60d08ad015e0e8858e800f39ac7328e4100ae37ac9468057000e39b46f58e410bf21e643ab8c550a4e11f202bc1f51cbe105473280071cda398457980071cda17e4720855f10ce21cc02b90251c91015e43187530aea39040038e6d1c9e100c09990010872170c73140078432002411085691c9e074407f805905a202540038485092237ac08f91ad050a4a6c45a8e6714ca035488684fd1c8240ac02b86a3027e47f4730422183a239a410c85690012016404a91ad17f6008414284ed049e0fac48142199cbe07d66838e4080af00c402b41b98ca621ba0cec2ad1ffe0b7413f871306ca2bdc1d2412d85da2a2a091c4e30d56071411b87f50f121fac0f981f5098e1314097869482230eec42e40e58762268c16340c59eca15d47ad40b18abe15647b8409f85d6038446c405b86e20c7201bc0c5013e00dc07282730e421c3c1e183bd022202c4155829d012a271c02d8a3a818b0394139829b016101a616d8bbb00d102c615a8037045608641e183bd024626a204fc1b7006e1c8438783c3077a492c149405b8162089c38783c3077a0c9c1c08828806f016c6ab80b1198635542ac8037193a031469e83131a7604b469f83e303d612446a8405b9aaa330c01b8c9d0ac600ec425879d013e21dc6a78d13253e34ea01bc05b006e355a02dc0c5054d00de661805b1aaa00dc64140c59aaa0d3c05880e504e6089c1df821904420ef419280c5053634fc60e8aa10c9a06e40ce40c5818a34ec94f8d4f01ca15dc6ab868d14c50c9602d8291835e07da062c34f24ea031407282f7069e09cc14d819d02ce0a42062c0e5064a32741a782270e1e08641e0871d0d4206e434981a114b100de072868b006d02c60588449018902c60588339012a00241e187210e1e0ef430592548673039413983c3077a414c15a829d13510cce00482c286371cdc2ee430d919e1132185c97522b90c264de83828267154c09943039a6e1eda16bc5d505ad0c061b186a8801b00ec94b927b001a1e7a12dc7a1252d027e3ce88770f3e00ec30c88f304b5001e3758006802f005c04f4245848a144449581b706850bfe28083d484d309a41cd42fb80821332170c1d105c10be61bb896085eb19b435042f38c520ddc98942ef87721c9c331870485b708cc11a823713210b4604a8b16827b04f42e740218012)) (q (ReplayFast.packedGroup 6 0x164440400380c2025c0018011009a2fc2008c011002a037402c800900c2025c00a824914ce004406e867f0006019c4c140158006050400a85350a8604ac0464015812e018400a80230022000c0a081d1009e04f40138bed058e035c04e801f02be0822027c67f0006025c030815500ce2fb4013c3751479008e030809704b22fc404b80610282000c00885e101ba2c044ef801517e61c4c4708bc30d5a0edc2f58be70a0e0af45f785d10592016c5d3866305de228440d87d906ea10dc0279223096e1ea200ac0610022025c0018141221646341078bed178614041db919501ba2fbc01388d30e6a277c1258243002a1c642e8870b0e2617a42f585e50de641141b38be709ba2fac5f880e3096641cc44781cb17d2213442c83fd0f2221040bb8d811bc5005604b814100064654030801122162fb406e88d30496083c0138bef00b62e9c00a806d05f22fc200ac01500460272036c061012e00448858bed0282000c46989df04860744036827f058e12e416080d714ce0b64398819280db198c03080970022442c5f68735028246345e183b70a0207448e8818705c62f9c27980db01ee174c5f581cb0d66216c1cf884d14ce10040ac84dd12a501860a080031ace050400880ed0e0e23844ad806d0e921c242f08081050a2554030824903a205c419083190c4a037c18740ed8282439403640df802e4b0a040c003028201b42f0805900c200441ba81e10e920204961406d80c205040088b0100da0b6c040c00903a205cc160805d05622eac8558d2f0a9d01b6001801106ea0372030c003009b0ddc00880030282018406e401181de03b403680df0022016404b804d057a05040798103076e041c11981c301022e9c5db8bb502f62ebc35685bd0a0a19843fa87ed0422499c3ef91d2810303b404b801100b2013406f806d01e6040c0838233057a000c0a0809b04fa0f242e8814b0fbe1f843f6815d17e20f341a78895010105761db815d17e62f9c5f486ad0a0e1984430415d86ae2a4a0a5c0110282000c13e83c90e32326c1528103012e016402680df00da03b4079810703860e4c17b835f068d041e15e800302822b945698ae9158a2b9c56f823d01360d5c54985050cc22b7490e87ec820703cc076801100060504081827d19360ab45eb84b717a1040e0368011000605040818ba081e701b40088003028203cc08180030282052c5d040f3833a025c07680f300da037c0088059009a0af40018141020e2b4c11e83cd158a1fb413e827b0fbe0e5464d4107833a025c07680f300da0044083815c833b01b402680030282052c5db415d80da025c001814102962e9a083c0030282210c3f687df22ba0a9464d827d176a12e482e8bb081e7000c0a0834f01e6215a076c06d0022016404b804d057a06dc0018141142e29f45338a5315020ed404d827d020e29d464d8a7f0a0e174c15282ad14be1ab48ae87df0fc21fb443088430cc20d3c0798a7680db025c00881b700da285c0a4804d1502299c02c80df057a000c0a0810314be03b43e48a7e81db01640db8a7d0646198c4ec80ed0fda4782076c7df036e05048ae82a521e2443453a85d123ad01b6008809700da03b4077c0110f92000a036c0030022037c3e4806c81bf004404b80030282040c074406d86a208f40088059012e013415e8141079a1fb43ef806d19360a9415680df0006050425c905d0431037e5738c3722ba2f5a036c351002205e402c8097009a0af411e83cd0fe21f4c3f788890fea1e243f68273058a0cbc19a8ae7186e0bdc380896b028203bc00182c904c62f5c17f905d185d013600881b7012e000c0a081d1020603a4026846d0c7a06bc15282d104e609fc05f87bd05f201b450b8ad3058a2b9a036c1b7064628fc02c80df14fa299c53f8a5f0292478433181c30fe21fd43f6806d0fa61e243ef817703020cc40f7912f14ee0bdc0a38a7908fe075a06fc1b7064628fc02c823302f203b416280df17ae070c03640ed800605045f884b920ba2fb206fd1e101bd01b63f887ed0fa61f7c1cc8334809b025c0a080030022040c07481b708da18f40d782d104fa02fc17c8a3f17422b145d38bb5046e2a4c3fa8789040600ce26e84608023025c02680a9000600441ba804f06ee00cc03682ed13ee12e40108a2113e501b6001801106ea0ddc61e806c8067025c0268141015203b40748bef00420b1c1d889a301b2012422985fb006501360ae80a9012e0af411f82ab0022000c0a0837506ee013c02689cb13ee277c2de83af058a1fb413991d1053a07640ce404d812e02a4001801106ea013c034837702ba0aac0a081d1009a06945f7897101be09cc4078277053a024c11880091a5e008c23b80ae834b025c001801106ea013c0bc83b906ee0af411f834f02820bb45f88663001223545e181c30d5a2d945f390f123a20a94139830a833b272c4eb89f713ea27b43318a4a82bb02a4008835f0005052e1af80f280c300dc0e886290ff21d0c2f0869b0a12018444b4149846a08dc53381b713bd041e001814106d609f4338889522aa02040084097828215340a0800306de025a081c0ef03a2067206fcbb3058a30ca040c0ef03a246f413e8289055e0f2404088ca81bb2c04008c0110006050404bc82d1ffa256c15189a303ed00460a08011011b0ac415340118282000c00881d10536) (ReplayFast.packedGroup 6 0x45c7648fb91f6a009401d814d0a523e7a041c3dd082a01f4114809501f6031409b80990c1a04cc10d8082826f01f407d80c512ce124404a818908ae3eec01c40fb8452183408b8c3280fb08a408b860d012a105403e809901f6074402283f9026e2d645a48193033b481c072419389662d4a07dd20102ae1b8c1bf89a90676001203ec04503a2105407d8193042e08a403e80950072022407281cf12a6307427882c1019a3fc42254193889a16ac22840fb80fa001c0e88045082a0fe409b9201012a08a40c981bf01f619240028f471e923a841958f3e83270744022841507f24b0c09bcc4310fa11dc1c3407d882a07440228163092e0fe424688cf0bae0fc409b809502e60c1c07a807d066504de225830d026e0dca0c5c00300090626114860c82bf3cbc3498f46825f032c16340f78376074411140c59f0a1a4c7da400581ee3d944ce80051ed203147298ea90ab2122c7b0812f24f503de07b80c51ca6065c0cf815e830f212c28587970ea640dc25b8c44823b1a4c94c40f781ee03147298dfd033e00147b4899d09163d840978f6525063aa207bc0c51ca600147b4899d09163d840978f65082a047475482970ab203dc799411d800a3da44ce848b1ec23d6c25380c51ca604bc7b28efd035a242c40687530eb6218c23785250ea20c4c79940f7834249ea002c0c51ca63aa40028f51198e096c4024005818a00143178320800b001407b8dfc800b0314002862f052e062a002cea90ac60314729803b1e8203dc6fe80391eca065c3458c0b000a3d842428f6281ef03147298ea91eca067c00640c59eca0314349868b1e660c5c7b440c5933a061c2498f630b6a3aa47b285591a92125c7b4848d1ec203dc30c928d023a37f420a80c481ef1e743cc88770eae18c42c985910d9e1b2c07b41879eca061c7b4868b1ece3aa47a086d315b201920c3c497133903de2b8857301ed061612287ff15ad05ee180818f04be046e3de811a82ef000c32b417194ce29f44c98af514e905be0018a6715020f2c53c416d94ce2a044628a7882cb025420f401f89d2007a0afc0391bf9001600286d504b9057619b87fc82b330d422d8c30829737c40f58e1281f71d2484340d98012016404a90f92346095c384870b083a107c1f584ed17f214e429d8547012a047c5178049019e104c2428ac880af000c0748f44809f015c02740cb8092032606c80b580120e2a054c003002e08744f8854b05be27e2041c80f02ca1164434408181062a24176881680fb48045b74073875e227a02bca4f06ae0d52027c8b71795005e039801715be02d4027801715be01cc259814a809f005c56f807315ca12dc2598a1715c6146c574916d15a63eec26e84e900ae1aac570401780e6005c571804f00fa12e450b404f809e285c0ae825106e2413a027c0730aa2005e064804f002e02a2027c00315a6005c03e852d00e61ccc50b835707a21fcc43d87f5103a26840d88add01c6129447e890115ca013c04085d31b4210f49948437011a166c2c3858907fa49f405289211016202456288150a62109c0814017836e285c0398551036e285c02c8ae500e619fc87c91a30e9a2ba400b8ad281032684572873700062b7402788c880e72b9c0398377154901ce1ee8ae680af1cbc1e28073142e06dc03e89a100122b7c330808115c641cc547885501d2015c46a8ab68103000c0398a17036e268412083c500fa2b7c33083b50e5e094c06589dd0fda00fc2e885d50ba62adc56e80fb200e3eec0b78dcb09d2233404040cb86a62a940de8ac480e719fc2a8801795ce0d5c394815f02b208f400189dd0fea20743ba85ef11fe12940d88add002e2684027843701c61f1c08988c9014a01cc93e87670195057e1ab88ff096e2b7c0d88add2652268400bc09521f2095c517811f0e12005c3de40c98192082a0acc4b715bd03261b78aa480fb057456980c915ce07a403e40c995a606dc4d0800303120564571815f069e0d4c5528ac5141219ec0649003151a09cc55b8add03e20384178415f8e6606dc4d0824100060f443fa881d083a0ff420381e915ba10dc572415982b2257c0aec099154905661ba8aa480fb2b940ab8189036e268403e83fd15c6056423c8adc82b3116c12087370006038c2e984370df2223c40f87f70a8231741a786d705962ba20a5cdd515c500362aa800c82831a2c01d929725321e742948877261d04f614383ec826b067c268411191aa26a2041c9db010612d425c8bfe80af015c088410780ae0bba081c05704c103f602b80fc81ef015c8c440f380ae26b2077c057073d03b602b90ca81bf015c93340dd80ae084206bc0570eb9027602b8790812f015c382408f80ae228201fc05710b500f601f803d1d4500fe01f803b1ca1019e852808e804f009c01c401f82da1c24383801e80af000c09a4029860622a200ec7130996401a009c013003a00a2026c24702ce019c857916d024202440e68057069e025c1238167215e019c04881d10e62013405f809901b601bc81c8725000606a45934097836e059c0338099135d02361208c5281033fc4172406d82ce019e267818520fe091c102820080c30ba416b90570635016e14e89390545013e4d08add08b22b9201bc037127d013601b8948804f00dc0d34023806e079200fd1ef08e62dea00ac4e504722a1c8288abc8023))) (q (q (ReplayFast.packedGroup 6 0xb0a02fc1c301b900ae04a91ad227a033c069841d053a00ac02f858300fe05740958294821f0ddc1ee410589822f1c48684e11561040e7578f751ee2050472c40fd9c02067c72c405f80be4d1a063c009043d002e00580c681f7000c03d40f7869e006a07ac45920e903c62f986c9011d039604a80e480f7116c002404d809a01ea04dc09b058d0026021800881bf3bd406f8d071fa5037e20a8fd51fb63f642ba828d1ee9010e021816481b30dac41c40c9803e2cda057c12d0c664472054c6710ca60d8c91d40a782ce06d204fc04d17d9026e0b980470191004e0e880128117116c04f408784660522007c0a1001d02162ab81b280d717dc07e4033846a0412010d0f100d6474200dc24702ce42bc07b4015802a28aa00cc09501e2446c0c681910235005600a8a67003229ec0108a8103d229f4053801720c6264c0019211075e441404a8b8b01e2376c89e80a8802b00549138a2a802b006453d8021150207a453e88e311ce264c4f78015232629043b98a8720e6005c6ec8032802b00640f489ef14f600845408a5f010a005c045801b002a0a9427c4085a11e0dbc5154033810e4b0a00cc085069e082c00180211502029c00b8a6715161fbc44487ed20aa0ebc07d899301ea02141a781e914fa1ca400c80af0c5e020c36e8a790d5a00ca00cc00300422a04053801714ce2a2c3f788890fea20743ba83af01f618844c980f5010a07a453e872911c6239c00c8a75116605c42e9856d20ea10dc4f280c30b724b4c2ba90970ec21a3435386dc8033029c00b80211502299c1d780fb132603d4042834f03d229f4472809b0d3e006465b862f0cda1b3404184ff085229e204dc1b114ee000c0108a81014e005c5338a8b0fda415407d8993010a0d3c0f48a7d0e5229fc51f8661013629042ea88a901be036207ac1db0006008454080a7002e13742128a6715161fb42718a79003e29dc04281e914fa1ca453f8b61147e19840ee8a5f01be174c2ea8a7501362902042c0a7002e008454080850cfe2c544c980f5021e29e42718102821f02142748b088207000c0108a8114ce2a2c3f788890fea1e241d781e914fa1ca453c816d02de1aac2a581f3204e030c605403394be07a453e931911d600ca07ad173010b29fc053801700422a044728003037e299c54587f50fd603ec07a8a750206145c28c87070e16084c10b8085200e11442108409223a29e426b842b057611ec1fc88e9083e024c5154103814e005c0df80fb01ea29d40d88a771326000c0108a8114ce2a2c3fa87eb0f120ebc0a484dd09d229e40b6854b038a131c8ab81f308d2030c696877f02a503ee053801700422a040df8a67075e000c54580ff07d6048c2748a7881eb10e45338021150207a453e88e311ce000c4c988b301c6174c39483b5151623249948b75011a1fd43f685890b0e16dc061881d087e4b4c3af87610f2a1a9c32f803e814f28ac03dc07b105a299a03dc07b1602264a03dc02103d203fc0048a8114fa000c16382c1017e0a9403d83ab14be235452080e105aa2bb43dc834f0eea0a8c037810e80f707a4004811714f9008651580b5187a0082019c2a505aa2902010c07b03d227bc53d899303f203ec5338a7d004200cc07488d5014e2902019c033151d01ee472816901f6239403d8a3f035e033c06986f70e121c4401089e080f703fc07a80030042025479c8df700f61d843cc80651d3d03d661e81e911ca29ec0c589ef17ba02d404a8a7f027e12cc321865501ea29da07dc1e9000641dc0df89ef000903d62038056816b193401085a0810f239426e890508e604c404383f90cb61262043c905010e4842053c5d514ce09041da8a7f0e66000c0538323016a15240ba87cb10f20d3c3449055007e0b54454838d01b309cc1a28a5e814f17540708a6704820ed453f873311c6239c0018a3f14a615045768d17011a040c3fa87ed0146167c0169055115209d403c864f0ebe05f405380dc816b175407087330d26161c2a08d17011a1fb40169055115201543e691ec8153446c961402587ba010c00180050c1a03d401280a923ee151424b80e7067502a6012800307ba3eec06c84910a8a026459f402581ea036420a81d100861834001800507ba07b402f80fb004a02a42a28c3313ee116460b82fb240e4c32054c1bf017e12449038517041a30f405a870b089602a2012c05f03a2001422b82fb004a4c3207dc043058d03d604a80d987ba000c02584970a8a03161518b3e809706ec00182a30095015e2338836808715a4001800502aa015c004802101b222d4276804280af05542b4800905a2025416691ad0042035406c88210a6e173c276801722ea093c13c84fd244e015a05ac09501e902ce04a80b5134502be5b084bd1625020e12082ed0105021e35e888c81071cb41e7851280fb0ddc00c402580fa0354012407d8922125c09083f30372122c03e84150956481c961407d8922125c0908049091606e403e856b211e07440fc82a30e7209c406880d5001202cc8e780af049a11c203ecf2f01060a8c6fc806d034606e40af8a36804b07e4004869f0a8a0c840ff820700ee0a6c5ae4007812a009424b800700fa08a420a80e5022e481c0998ec91f6a08bc7d740258452020c0128095018a021c1d885ba818b08a4163402580fa08a404a860d004a067422b4025800e) (ReplayFast.packedGroup 6 0x21ec3fb88a90a2a152430280b707a100a61768a8b0fee0ebc39b83b509c6455c014808280fb160447b878e80f302640f680430112002403c807d010e0ec4063813d01d501f60498099001220cc1108081082a0fe451a8b630a560b8203cc04301320094004800b000a105c44c85f90d2601f4203813a80d7010c00480030a7e002c085802500d6341c7ac8f5502823942035c03d1c7e33047568eb11d46068444d8a1916ee0b3c29785290c2e2004368808507ea20f403580dd097d0136026818a805700ac7fe404d85523d542ff804c80e71fb43ef87f50eea145454a8079177100ae38480fe803725945a08157011e006c039802b154501ce00180a100e6008a050c157165a00ae0ab801b0006023c0158b3a810307a4040409f83d2044204ec1e90291025e0f48138811f07a4098408783d222fa03ec1e9151101de0f4810480d307a40a2406783d22a6202fc1e91709011e248801983d2001400c8067026d006600c805f000a00940248009008e032c033831f07f213c408c81e9201609a420a899f0261019e90380ca803307a400280cb03f2481c00c405f801201da026c5f90015010602680490082107a026c00903f2057201dc24d239d002e0058e0101763d5c01d84151eb900ee7b8857500763dd4345919b1d5d00ee05d804d1ead002e01d8e311d5e02c47b8928d0f3e1db40058004809b125c017403b808e00be026803b1d5e3dc472c8e01005e212c3cf877d0eca000600088c2809b03f401dce591ee202f420a8f5d0aea00ec79c804d1d5d00ee01d8313020500ee72c805f1d5e00ec12a8eff1ee202f420a8f5d030e3cb202fc0bd013210540818f5d000a017c2458f6b07ce129c0f48b3d01aa116c5a3405f89223eea026c03b0239011e0b98033808e0572016c52b139a1f72015c073002d00a634180f08047007459340218152008200ec01d0052372c0fd401d81be1d1400e837705e9007605a80df003a2dc40f48bef0baa00a45f480d9174e19a45f982bd0e1a037c0a88213244a005c3a2851709ba18bc0768bc307ca04aa00ec0df04da2fbc0148be901b22e9c334818107721d14015802d07fa074c83082af05620ab45e180330fae00745f380670ba610dc326881b17e60af404b401d81be03645d3874500522fa428b85eb23a200741398023238a046c1a7822c80672f0c06f87450056000c3c4851721fa13740029225002e01a4074803300bd00b620b8377004900a601480df2032119449083fd03622f9c01680170056007c61e8beb17e6236c422881b086e023a016d20701bd00a606f8511129a25440158003174e2c9c0a68b7101c2021c0ef809f221609340268bf3047605e40d8851f17ce04fc15e85d900fa2fc451f8663005209d400f815917d61dc43558113022a03bc050802d024a1d62043c087011f07a45f7408781be17bc04381b1027d021e0438c3d01bd021e00b8b2701be07d4043407d8cde2c9c03e80de810f037c5f8809d174e198c2f782bd17e605345b885d50772037c3558107011e3fbc0438154813b007c5f540878056038c1dc894d12a2000c04381c501ea044c04e80f3005a03040bf80a2829b037c136814d027e062a0acc0df003e2fac5f78ba7077248948858bf117e60af433186ab007e174c0aac1b117cd05360d880df97da037c0c54125838e07245e18beb0d8a2232007c199001e035a051c17d0c9d01e62ce80a3005a01e4327875f0ec61eac3ca82250516060a06fc1e9029900d606f8e16801f00d4007401982b2006202cc125048a01640aa4075997201d472b41658bf2001204bc6ad012d03360ae82c680cf1a6460080cd0cde019a03ac0750009057e16c87dc80b3090402c412f83a20652055c1d101550046008812e82bb004496840818022020204dc01101350556008818481970044065411180220442053c1d1014d054e0e8820880d3004403440638022018a0a6c011049505260088648827f004410e413d83a2170209dc0110a1d04e60088a02826f004422b413383a2221a098c011067504ae0e884fe824b00443ff41238022117a08fc1d1039d046e0e8889c822f00444c641058022262a07fc1d10ded03e60088d0e81ab00444d840d3802226ba05fc01113810256008899a80b300444d2402b8022277a00cc9f90023025408f80d5012a004400c81af027e00ac20f401980b202fc0c581b71102245400c89fc817f06fc05f8059167a025411340cf833e005205fc095023e034c00480bf01d2045a05fc095023e095c89e91ad145e0e9c09c83a280af04145a8890d169d004691a8011008700940bb4011812a02fc3e4801100ae0bf4067817b008603e422189eb207a22ac069813c80af1f240db8b128087015c678883680231f2402180110315033e1328b91042a0a0a05fc0950086033c8b481b7017e27ea067c1b716c102fe0db80150316016416980190355010e3e0804304ae0a0c4f580ce8087010c8718b151ae606dc45290f90e12437c08d4043835e03546b98059012a0a7c59e8043017e468c0db80ff07d613a41338a0f09261ce208dc095068e0d2c0c7813b0235017e1db805e800f048400380090e463eaa084c1e9167900ae24b856b091600aa005c0310212002c0924121800637e206ec84d11a1033e04a841c816f154c01682b88087010c49640ad8bf21f0a03fc0ad016e)) (q (ReplayFast.packedGroup 6 0xc0008005000600240058025001e00cc0b280868007000c00c8005069e00246e5803702b6009434980c5004e01fc0974019800a002400b80190003003c0198001010d0066004800b000a0d3c00b8013004a007c0188d2f001e00cc0358117010e013c32386590bee17e40d086930052007403e8a7101b60b0c1d588bc802f000c0028dcb004a1a4c59f40138536003a002c003002e0054004800b004a010400f801900720224049825500260a441d8801b004200f405680048037006c06540198082033c00c404180860dd400480030016009400285f9021100760af801c807f0b24147403b8542007201bc2b7003900d64b4801c8067359c00e403191aa0072017c2c900ed00b616480688003000465640298fba0072012c0011d59008e16c801c80430004751401f800238fa00cc0011be5005e0008e9e80270004742401180023912006c37706f2003a003c36f06e2003a000c0090002003c003816b02ce0332003c001003e000c000800f06e2008c1bc83610016157c0cb8109069e0034009809b05820c7c32c82a501a6150457687f10fda00743e988d500da2a840908885076a000459f81611a56014402982412442035c58781c3153d000600b8013083e002404d8009001a004c00080111c2a381c6f8855912221e7443b80190922001c0a5876e8023157c0008013053a002400682910042048401480251c0a37bc06581df0edd0006004800d002200047bf81351d0500060048011006209ac3cc87570f3e1d943be87970ea615640a7802d033e0002016c02f006209ac3cd87bf002639d402d82c91cfe01d408640118022000c016402980520b02016c00d1cae04d4795401185220124009829d06ea0ddc1b78009001a0c7c010856b00220b041d8848b0196254c016805b02660272014c31f0ad6012409186e512a600b2008c03104d61e643ab801100090096032879b10e6003400986d7202237b470181eb0edd00862488493063d00660068013006a38546898e06802317e462a8527190100360068011100e003a008c00d002621d2006c0110042003414880030031008618a8313003d00460068013053a0a8c004833705220044160831300320124188837506ee12740a1929d019614ac01d822080230b041d880490022018c0fe802103aa0a3a010c30501090036012800f00420024188836106e20c4c006809f024d0096009829d04de0a8a006c0131a0e1de42418e511eaa00340cb800e8043008400b8013014e003a010c021001200cc1484021802e007e00981bb001d005e151801380260056004809a8027005400b837507de065c1ec80130766025c0c54017802a003c00b804501120a4405980d10006006e00c80470626122c1f980aa802f003c00a80090006341c0268d07052e00f444c83851df5005601280170416010c00a825301ce233400d8af8802b010c00180151a0e06847284017802e026402e40178012005c84780e4802f0f7403c800f8042007c0078dd9002d00861ac80211675007e014801f00422d5c149800e803f005401080f9001e04240478b3b01a6244c48b8a87011a022c00f8b1c804306fc007c00f006e489401f400f80522d040848023007e01040698037002e003c04b900b08422c240578058801f008c00a823d0006034c02a8017122e244c08491110fea1e243f68041076a015c823802100e2040400781f30b662ce44758b1c8043008c00a823d007e000c069810922221fd43ba803701ea2cd458484e90041015e01f81db006d0156011805500522d02020c02900822d040118055875e005a020c0291682005c01f8037003a034c0848023002a08f400191110fea1e2407087450a2e13742748b3903e6066c281403f81a600fc01b84f7006e222c01fc029168200540118037167e005c084863f0fe621ec17687370082025c59a85d3015200fc59c84b70191010601b81b114d100fe3f788890fda0ed4355803f0bc500de084807b167500a60208290803f1dcc00e4013803e0074001802901ee091c0b3800900460424036801300de0244021811f006e036c069873715da44ac0d440298006002400f800b167e008c00e805701a6028c12081090052005c4898917075e0152014c2410212017c014801680bf3eec02cc4e91671015e02f8003003e2cfc00e8b3b01a612cc02c810900461cdc22d8083010241cc26e8057017249045508c5d0c0e2d0202ac0e10e6e05d462e86930aa6161c57680611a2e0154039405f987a0176047818a803f201c00a401d960602c468a801f003a2c0a00fc01f0176005200fc01f00ba30f45c4405d817a08aa00fc0bd032e02dc5c1823d00be1cdc1da80bf05da007c02e812d075e138c0e280af0a961fd43f6852307c2029406187750182248c05084b701ea02d202ec0bd00ba481c55f405d802e05cc02e80d4803f2e0400f80c101ab12dc5bf40c1970e02f60878b02816f02dc5c340bb9b962c0a05bc4b9002902d65bf81b116f902c602f80bf01f62e0a054c5d31ff5028e61e8b4080f7034c01182ed00f5028608080d7033204a4483408d950e213c4448787109a1f7c27286ad075a0e5c2d9908305ee051c317831e80bb017412684f702a6103c929408ba3262c7201fc681007d021615986b881071cd42ea80e1011602343ba869310fe235a040c5d5109a214c42c90551fde) (q (ReplayFast.packedGroup 2 0xfa003c003009500160018001007600d401188070012250c6978029001d000e0038001800200341ee4001800a0d3c00b8001001e0a8c0b180c6800300140008017069e003c00482a300de000c017802d03421a4c0084003869e004c139800b004a007c34981a114e2019c04a85d50bf21e8a000c0050012) (ReplayFast.packedGroup 0 0x5400080030012001492280130582001c01c808901260c641d8802b09d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29880 : (runProg 6 (evenMask 217) (s29880,get4 s29880 0) p29880).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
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
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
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
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h44 h82 h86 h88 h90 h94 h100 h102 h104 h106 h108 h116
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29880 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3637,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z718 u94 94),Z4891,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1786 u36 36),Z5743,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2880,(R Z6804 u88 88),Z2880,Z2880⟩⟩,⟨⟨Z173,Z3832,Z173,Z173⟩,⟨Z950,(R (R Z5028 u38 38) u102 102),Z950,Z950⟩,⟨Z2125,Z6040,Z2125,Z2125⟩,⟨Z3073,(R Z7157 u104 104),Z3073,Z3073⟩⟩,⟨⟨Z354,(R (R Z4155 u38 38) u102 102),Z354,Z354⟩,⟨(R u90 Z1264 90),(R Z5211 u20 20),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6236,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3241 63),(R Z7321 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4718,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1440,(R (R Z5476 u38 38) u102 102),Z1440,Z1440⟩,⟨(R u113 Z2635 113),Z6536,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3432,(R Z7633 u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3689,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z749 79),Z4920,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1871,(R (R Z5805 u38 38) u102 102),Z1871,Z1871⟩,⟨(R u113 Z2943 113),(R Z6907 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3880,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z5061 u20 20),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u106 Z2187 106),Z6120,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R (R Z3122 u108 108) u116 116),(R (R (R Z7204 u82 82) u88 88) u94 94),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4328,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),(R Z5255 u20 20),(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨(R u49 Z2509 49),Z6272,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3261 127),(R Z7450 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4759 u38 38) u102 102),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R Z1495 u94 94),(R (R Z5589 u38 38) u102 102),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2719 49),Z6572,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3496,(R Z7671 u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3733,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u15 Z766 15),(R (R Z4957 u38 38) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2003,Z5828,Z2003,Z2003⟩,⟨(R u90 Z2995 90),(R (R Z7042 u82 82) u94 94),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z249,Z4036,Z249,Z249⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),Z5101,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94)⟩,⟨Z2295,(R (R Z6177 u82 82) u88 88),Z2295,Z2295⟩,⟨(R u127 Z3164 127),(R Z7234 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4482,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1381,(R (R (R Z5284 u20 20) u38 38) u102 102),Z1381,Z1381⟩,⟨(R u113 Z2533 113),(R (R Z6359 u88 88) u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3294 127),(R (R (R Z7515 u88 88) u94 94) u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z618,(R (R Z4804 u38 38) u102 102),Z618,Z618⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5652,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6628,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3551,(R Z7745 u116 116),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3774,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4999,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5960,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u63 Z3024 63),(R Z7119 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4080,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1179 u88 88),(R (R Z5160 u38 38) u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2352,(R Z6210 u82 82),Z2352,Z2352⟩,⟨Z3202,(R (R Z7269 u82 82) u116 116),Z3202,Z3202⟩⟩,⟨⟨(R u106 Z492 106),Z4551,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u90 Z1423 90),Z5432,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u49 Z2549 49),Z6415,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3352,(R (R Z7546 u88 88) u104 104),Z3352,Z3352⟩⟩,⟨⟨Z676,Z4851,Z676,Z676⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5704,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2841 127),(R Z6707 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3644,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z722 u94 94),Z4899,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u100 Z1797 100),Z5750,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6818 u94 94),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u100 Z177 100),Z3847,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z961,Z5044,Z961,Z961⟩,⟨(R u106 Z2169 106),Z6067,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u44 Z3081 44),(R Z7178 u82 82),(R u44 Z3081 44),(R u44 Z3081 44)⟩⟩,⟨⟨Z366,Z4182,Z366,Z366⟩,⟨(R u90 Z1271 90),(R Z5219 u20 20),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6244,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3249 127),(R Z7359 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4734 u20 20),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1454,(R (R Z5480 u38 38) u102 102),Z1454,Z1454⟩,⟨Z2658,Z6546,Z2658,Z2658⟩,⟨Z3456,(R Z7642 u94 94),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3696,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u79 Z753 79),(R Z4926 u20 20),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1911,(R (R Z5809 u38 38) u102 102),Z1911,Z1911⟩,⟨(R u113 Z2956 113),(R Z6947 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3885,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1046 u22 22),(R Z5068 u20 20),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2236 u108 108),Z6136,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3126 63),(R (R (R Z7208 u82 82) u88 88) u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4354,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1350,(R Z5260 u20 20),Z1350,Z1350⟩,⟨(R u49 Z2515 49),(R Z6283 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3266 63),(R (R Z7494 u88 88) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z594,(R Z4769 u20 20),Z594,Z594⟩,⟨Z1503,Z5604,Z1503,Z1503⟩,⟨(R u113 Z2733 113),Z6587,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3505,(R (R Z7694 u94 94) u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3745,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u79 Z786 79),Z4963,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2022,Z5855,Z2022,Z2022⟩,⟨Z3002,(R Z7071 u94 94),Z3002,Z3002⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4046,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1129,Z5127,Z1129,Z1129⟩,⟨Z2326,(R Z6184 u82 82),Z2326,Z2326⟩,⟨Z3182,(R (R (R Z7241 u82 82) u94 94) u104 104),Z3182,Z3182⟩⟩,⟨⟨Z460,Z4506,Z460,Z460⟩,⟨Z1390,(R Z5300 u20 20),Z1390,Z1390⟩,⟨(R u113 Z2537 113),(R (R Z6373 u88 88) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3298 127),(R (R Z7520 u88 88) u94 94),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4827,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1624,Z5660,Z1624,Z1624⟩,⟨(R u86 Z2792 86),(R (R Z6643 u104 104) u116 116),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3559,(R Z7752 u104 104),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3797,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5004,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2096,Z5996,Z2096,Z2096⟩,⟨(R u63 Z3037 63),(R Z7124 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4088 u38 38) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1191,(R (R Z5164 u38 38) u102 102),Z1191,Z1191⟩,⟨(R u106 Z2375 106),(R Z6219 u82 82),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3217,(R (R Z7276 u82 82) u104 104),Z3217,Z3217⟩⟩,⟨⟨(R u106 Z498 106),(R (R Z4610 u38 38) u102 102),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1428,(R (R Z5445 u38 38) u102 102),Z1428,Z1428⟩,⟨(R u113 Z2573 113),Z6448,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3375,(R (R Z7551 u88 88) u104 104),Z3375,Z3375⟩⟩,⟨⟨Z689,Z4857,Z689,Z689⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5719 u38 38) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2850 127),(R Z6734 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3661,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z741 15),Z4906,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 Z1801 100),(R (R Z5791 u38 38) u102 102),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z6865 u104 104),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u100 Z182 100),Z3861,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z966,Z5050,Z966,Z966⟩,⟨(R u106 Z2179 106),(R Z6092 u116 116),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u44 Z3088 44),(R (R Z7188 u82 82) u88 88),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨Z375,(R Z4212 u20 20),Z375,Z375⟩,⟨(R u90 Z1317 90),(R Z5236 u20 20),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2454,(R Z6252 u94 94),Z2454,Z2454⟩,⟨(R u127 Z3253 127),(R Z7401 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4740,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1465,Z5496,Z1465,Z1465⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6557 u116 116),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3463,Z7648,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3703,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z758,(R Z4932 u20 20),Z758,Z758⟩,⟨(R Z1919 u102 102),(R (R Z5813 u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2986 u42 42),(R Z6957 u88 88),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z227 65),Z3978,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u86 Z1053 86),(R Z5072 u20 20),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2241,Z6156,Z2241,Z2241⟩,⟨(R u63 Z3137 63),(R (R Z7214 u82 82) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4434 u38 38) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1363,(R Z5266 u20 20),Z1363,Z1363⟩,⟨(R u49 Z2524 49),Z6290,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3270 63),(R Z7502 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z605,(R Z4778 u20 20),Z605,Z605⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R Z5621 u38 38) u102 102),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u113 Z2745 113),Z6595,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3524,(R (R Z7705 u94 94) u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3760,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u79 Z790 79),Z4980,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z2028 u104 104),Z5862,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u90 Z3006 90),(R Z7085 u88 88),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u86 Z281 86),Z4061,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1141,Z5136,Z1141,Z1141⟩,⟨Z2339,(R Z6194 u82 82),Z2339,Z2339⟩,⟨Z3194,(R Z7249 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R (R Z4519 u38 38) u102 102),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨Z1400,(R Z5306 u20 20),Z1400,Z1400⟩,⟨Z2541,(R Z6386 u88 88),Z2541,Z2541⟩,⟨Z3317,(R (R Z7524 u88 88) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z647 79),Z4836,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1631,(R (R Z5674 u38 38) u102 102),Z1631,Z1631⟩,⟨Z2806,Z6660,Z2806,Z2806⟩,⟨Z3574,(R Z7767 u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z146,Z3811,Z146,Z146⟩,⟨(R (R Z889 u22 22) u26 26),Z5010,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z2108 u42 42),(R Z6019 u116 116),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3051 127),(R Z7134 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4110,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1204 u20 20) u22 22),Z5179,(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨(R u106 Z2381 106),(R (R Z6224 u82 82) u116 116),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R Z3226 u94 94),(R (R Z7290 u82 82) u116 116),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u90 Z502 90),Z4638,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1432 90),(R (R Z5455 u38 38) u102 102),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u49 Z2595 49),Z6456,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3392,(R (R Z7564 u88 88) u116 116),Z3392,Z3392⟩⟩,⟨⟨Z693,(R (R Z4871 u38 38) u102 102),Z693,Z693⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z5723 u38 38) u102 102),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z2860,Z6746,Z2860,Z2860⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3680,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z745 79),Z4916,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R Z5795 u38 38) u102 102),(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u49 Z2920 49),(R Z6887 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u100 Z187 100),Z3873,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5054,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R (R u106 Z2183 106) u108 108),Z6108,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R Z7199 u82 82) u116 116),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z390,(R Z4230 u20 20),Z390,Z390⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),(R Z5245 u20 20),(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨(R (R Z2502 u104 104) u108 108),Z6264,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3257 127),(R Z7423 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z567,Z4748,Z567,Z567⟩,⟨Z1471,Z5505,Z1471,Z1471⟩,⟨(R u49 Z2705 49),Z6562,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3489,(R Z7660 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3726,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u15 Z762 15),(R Z4936 u20 20),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1977,Z5824,Z1977,Z1977⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z6998 u116 116),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z238 65),Z4008,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1065,Z5094,Z1065,Z1065⟩,⟨(R u44 Z2261 44),Z6168,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3153 127),(R (R Z7227 u82 82) u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4462,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1370,(R (R (R Z5280 u20 20) u38 38) u102 102),Z1370,Z1370⟩,⟨(R u113 Z2529 113),(R Z6340 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3274 63),(R Z7510 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4783 u20 20),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5645,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2764,(R Z6604 u104 104),Z2764,Z2764⟩,⟨Z3542,(R (R Z7717 u94 94) u104 104),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3764,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u79 Z794 79),Z4989,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2040,Z5868,Z2040,Z2040⟩,⟨(R u106 (R u90 Z3010 90) 106),(R Z7093 u88 88),(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩⟩,⟨⟨(R Z295 u102 102),Z4074,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1167,Z5145,Z1167,Z1167⟩,⟨Z2345,(R Z6202 u82 82),Z2345,Z2345⟩,⟨Z3198,(R (R Z7254 u82 82) u116 116),Z3198,Z3198⟩⟩,⟨⟨Z486,Z4542,Z486,Z486⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z5310 u20 20),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u49 Z2545 49),(R Z6399 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3321,(R Z7530 u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z658 79),Z4843,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1656 u88 88) u94 94),(R (R Z5679 u38 38) u102 102),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u63 Z2826 63),Z6672,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3579,(R Z7832 u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3826,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z940 u20 20),(R (R Z5024 u38 38) u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u106 Z2115 106),Z6032,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3062 127),(R Z7152 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4142,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1254,Z5189,Z1254,Z1254⟩,⟨Z2390,(R Z6230 u82 82),Z2390,Z2390⟩,⟨(R u63 Z3232 63),(R (R Z7309 u88 88) u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4704,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1436 90),Z5462,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u49 Z2610 49),Z6492,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3412,(R Z7590 u104 104),Z3412,Z3412⟩⟩,⟨⟨Z706,(R (R Z4875 u38 38) u102 102),Z706,Z706⟩,⟨(R u106 (R u100 Z1752 100) 106),Z5731,(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨Z2871,(R (R Z6795 u88 88) u94 94),Z2871,Z2871⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3639,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z719,Z4892,Z719,Z719⟩,⟨(R Z1788 u36 36),Z5747,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2881,Z6810,Z2881,Z2881⟩⟩,⟨⟨(R u100 Z174 100),Z3842,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z951,Z5030,Z951,Z951⟩,⟨Z2135,(R Z6046 u88 88),Z2135,Z2135⟩,⟨(R u44 Z3074 44),(R Z7170 u116 116),(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨Z356,Z4158,Z356,Z356⟩,⟨(R u90 Z1265 90),(R (R (R Z5213 u20 20) u38 38) u102 102),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6238 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3242 63),(R Z7332 u94 94),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4722,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1445,(R (R Z5477 u38 38) u102 102),Z1445,Z1445⟩,⟨(R u113 Z2636 113),Z6538,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3434,(R Z7634 u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3690,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z750 79),(R Z4922 u20 20),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1885,(R (R Z5806 u38 38) u102 102),Z1885,Z1885⟩,⟨(R u113 Z2946 113),(R (R Z6910 u82 82) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3881,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R Z5062 u20 20),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨(R (R u106 Z2188 106) u108 108),(R Z6128 u94 94),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R Z7205 u82 82) u88 88),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4333 u38 38) u102 102),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1341,(R Z5256 u20 20),Z1341,Z1341⟩,⟨(R u49 Z2510 49),Z6278,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3263 127),Z7451,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u44 Z585 44),Z4762,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z1496 u94 94),Z5595,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2727 113),(R Z6576 u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3498,(R Z7672 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3735,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u15 Z767 15),Z4958,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2015,Z5830,Z2015,Z2015⟩,⟨(R u106 Z2997 106),(R (R Z7046 u82 82) u104 104),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z258,Z4038,Z258,Z258⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z5116,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2300,(R (R Z6178 u82 82) u88 88),Z2300,Z2300⟩,⟨(R u127 Z3165 127),(R (R Z7235 u82 82) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4494,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1382,(R Z5288 u20 20),Z1382,Z1382⟩,⟨(R u113 Z2534 113),(R Z6362 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3295 127),(R (R Z7516 u88 88) u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4807,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5654 u38 38) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6632 u104 104),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3553,(R Z7748 u104 104),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3793,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5000,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z2056 u36 36) u38 38),Z5968,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u63 Z3025 63),(R Z7120 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4085 u38 38) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1180 u88 88),(R (R Z5161 u38 38) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2358,(R Z6211 u82 82),Z2358,Z2358⟩,⟨Z3203,(R (R Z7272 u82 82) u104 104),Z3203,Z3203⟩⟩,⟨⟨(R u106 (R u90 Z495 90) 106),(R (R Z4598 u38 38) u102 102),(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨(R u90 Z1424 90),Z5439,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u49 Z2550 49),Z6416,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3353,(R (R Z7548 u88 88) u104 104),Z3353,Z3353⟩⟩,⟨⟨Z677,Z4853,Z677,Z677⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5706,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2846 127),(R Z6708 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3645,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z723 u94 94),Z4900,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u100 Z1798 100),Z5751,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R (R Z2907 u88 88) u116 116),Z6819,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨Z178,Z3848,Z178,Z178⟩,⟨Z963,Z5045,Z963,Z963⟩,⟨(R u106 Z2170 106),Z6068,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u44 Z3085 44),(R (R Z7181 u82 82) u104 104),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z369,Z4186,Z369,Z369⟩,⟨Z1277,(R Z5220 u20 20),Z1277,Z1277⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6246,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3250 127),Z7360,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4736,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1455,Z5484,Z1455,Z1455⟩,⟨(R Z2668 u36 36),Z6548,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3458,Z7644,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3697,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u79 Z754 79),(R (R (R Z4928 u20 20) u38 38) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1912,(R (R Z5810 u38 38) u102 102),Z1912,Z1912⟩,⟨(R u113 Z2958 113),(R (R Z6948 u88 88) u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3886,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1048 u22 22),(R Z5069 u20 20),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2237 u108 108),Z6140,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3127 63),(R (R Z7209 u82 82) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4356,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1355,(R Z5262 u20 20),Z1355,Z1355⟩,⟨(R u49 Z2516 49),(R Z6284 u116 116),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3267 63),(R (R Z7498 u88 88) u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z599,(R Z4772 u20 20),Z599,Z599⟩,⟨Z1504,Z5605,Z1504,Z1504⟩,⟨(R u113 Z2738 113),Z6588,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3517,(R Z7695 u94 94),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u79 Z787 79),Z4964,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z2024 u104 104),Z5857,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u106 Z3003 106),(R Z7075 u104 104),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4048,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1130,(R (R Z5129 u38 38) u102 102),Z1130,Z1130⟩,⟨Z2329,(R Z6186 u82 82),Z2329,Z2329⟩,⟨Z3183,(R (R (R Z7245 u82 82) u94 94) u116 116),Z3183,Z3183⟩⟩,⟨⟨Z470,Z4510,Z470,Z470⟩,⟨Z1392,(R Z5301 u20 20),Z1392,Z1392⟩,⟨(R u113 Z2538 113),(R (R Z6374 u88 88) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3299 127),(R (R Z7521 u88 88) u94 94),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4829 u38 38) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1628,Z5661,Z1628,Z1628⟩,⟨(R u86 Z2794 86),(R (R Z6644 u104 104) u116 116),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3560,(R Z7756 u116 116),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3799,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z5006,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R Z2104 u42 42),Z6007,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3045 127),(R (R Z7125 u94 94) u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4098,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1192,Z5166,Z1192,Z1192⟩,⟨Z2377,(R Z6220 u82 82),Z2377,Z2377⟩,⟨Z3220,(R (R Z7277 u82 82) u104 104),Z3220,Z3220⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z4615 u38 38) u102 102),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1429,Z5450,Z1429,Z1429⟩,⟨(R u113 Z2575 113),Z6453,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3376,(R Z7555 u88 88),Z3376,Z3376⟩⟩,⟨⟨Z690,Z4858,Z690,Z690⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5720 u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2852 127),(R Z6737 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3663,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z742 79),Z4909,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1817,(R (R Z5792 u38 38) u102 102),Z1817,Z1817⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),Z6879,(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u100 Z183 100),Z3864,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z967,Z5051,Z967,Z967⟩,⟨(R u106 Z2180 106),(R Z6102 u82 82),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u44 Z3091 44),(R Z7190 u82 82),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z377,(R (R (R Z4217 u20 20) u38 38) u102 102),Z377,Z377⟩,⟨(R u90 Z1318 90),(R (R (R Z5238 u20 20) u38 38) u102 102),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u44 Z2465 44),Z6254,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨(R u127 Z3254 127),(R (R Z7404 u88 88) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4742 u38 38) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1468,Z5497,Z1468,Z1468⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6558 u116 116),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3465,(R Z7649 u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3704,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u15 Z759 15),(R Z4933 u20 20),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1920 u102 102),(R (R Z5814 u38 38) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2987 u26 26),(R Z6975 u104 104),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3982 u20 20),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u86 Z1057 86),Z5090,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u44 Z2248 44),(R Z6159 u116 116),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3140 63),(R Z7217 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4438,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1364,(R Z5267 u20 20),Z1364,Z1364⟩,⟨(R u113 Z2525 113),Z6292,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3271 63),(R (R Z7505 u88 88) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z608,(R Z4780 u20 20),Z608,Z608⟩,⟨Z1553,(R (R Z5622 u38 38) u102 102),Z1553,Z1553⟩,⟨Z2750,Z6596,Z2750,Z2750⟩,⟨Z3525,(R (R Z7714 u94 94) u104 104),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3761,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u79 Z791 79),(R (R Z4982 u38 38) u102 102),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2029,Z5863,Z2029,Z2029⟩,⟨(R u106 (R u90 Z3007 90) 106),(R (R Z7088 u88 88) u104 104),(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩⟩,⟨⟨(R u86 Z285 86),Z4063,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1142,(R (R Z5139 u38 38) u102 102),Z1142,Z1142⟩,⟨Z2342,(R Z6195 u82 82),Z2342,Z2342⟩,⟨Z3195,(R (R Z7250 u82 82) u104 104),Z3195,Z3195⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R (R Z4520 u38 38) u102 102),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1401,(R Z5307 u20 20),Z1401,Z1401⟩,⟨(R u49 Z2542 49),(R Z6388 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3318,(R Z7525 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z648 79),Z4837,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1653 u88 88) u94 94),(R (R Z5676 u38 38) u102 102),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u63 Z2814 63),(R Z6663 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3575,Z7768,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z152,Z3813,Z152,Z152⟩,⟨Z917,Z5011,Z917,Z917⟩,⟨(R u106 Z2110 106),(R Z6020 u116 116),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3056 127),Z7135,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4114,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1205 u20 20) u22 22),Z5183,(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2384,(R Z6226 u82 82),Z2384,Z2384⟩,⟨(R Z3227 u94 94),(R (R Z7291 u82 82) u116 116),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u106 (R u90 Z504 90) 106),Z4646,(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨(R u90 Z1433 90),Z5456,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u49 Z2596 49),Z6460,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3395,(R (R Z7565 u88 88) u116 116),Z3395,Z3395⟩⟩,⟨⟨Z694,(R (R Z4872 u38 38) u102 102),Z694,Z694⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5724 u38 38) u102 102),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2862,(R (R Z6750 u82 82) u88 88),Z2862,Z2862⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3684,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z746 79),Z4917,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R Z5802 u38 38) u102 102),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R u49 Z2921 49),(R Z6894 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z188,Z3874,Z188,Z188⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),Z5056,(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R (R u106 Z2184 106) u108 108),Z6112,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R Z3119 u116 116),(R Z7200 u82 82),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4238 u20 20),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),(R Z5247 u20 20),(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨(R Z2503 u108 108),(R Z6266 u104 104),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3258 127),Z7424,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u44 Z569 44),Z4749,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1490,Z5506,Z1490,Z1490⟩,⟨(R u49 Z2706 49),Z6566,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3491,(R Z7667 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3727,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u15 Z763 15),Z4953,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1978,Z5825,Z1978,Z1978⟩,⟨(R (R Z2991 u26 26) u42 42),Z6999,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4014 u38 38) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1075,Z5098,Z1075,Z1075⟩,⟨(R u44 (R (R Z2263 u36 36) u42 42) 44),(R Z6170 u82 82),(R u44 (R (R Z2263 u36 36) u42 42) 44),(R u44 (R (R Z2263 u36 36) u42 42) 44)⟩,⟨(R u127 Z3154 127),(R Z7228 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4466,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1371,(R (R (R Z5281 u20 20) u38 38) u102 102),Z1371,Z1371⟩,⟨(R u113 Z2530 113),(R Z6350 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3291 127),(R Z7511 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z615 u108 108),Z4800,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5648,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2774 u38 38),Z6608,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3545,(R (R Z7730 u94 94) u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3765,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z810,Z4990,Z810,Z810⟩,⟨Z2050,Z5869,Z2050,Z2050⟩,⟨(R u106 (R u90 Z3011 90) 106),(R Z7100 u104 104),(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩⟩,⟨⟨Z300,Z4077,Z300,Z300⟩,⟨Z1168,Z5146,Z1168,Z1168⟩,⟨Z2347,(R Z6204 u82 82),Z2347,Z2347⟩,⟨Z3199,(R Z7255 u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u90 Z488 90),Z4544,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z5311 u20 20),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u49 Z2546 49),(R Z6400 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3324,(R (R Z7532 u88 88) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z659 79),Z4845,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1657 u88 88),Z5686,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u127 Z2834 127),(R Z6692 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3582,(R Z7852 u116 116),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3829,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z941 u20 20),(R (R Z5025 u38 38) u102 102),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u106 Z2116 106),(R Z6034 u82 82),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3063 127),(R Z7154 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4146,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1259 u26 26),Z5191,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u106 Z2393 106),(R Z6231 u82 82),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3235 63),(R Z7310 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4706,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1437,Z5463,Z1437,Z1437⟩,⟨(R u113 Z2632 113),(R Z6494 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3417,(R Z7594 u116 116),Z3417,Z3417⟩⟩,⟨⟨Z708,Z4879,Z708,Z708⟩,⟨(R u106 (R u100 Z1753 100) 106),Z5739,(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨Z2872,(R Z6796 u88 88),Z2872,Z2872⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z720 u94 94),Z4893,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1789 u36 36),Z5748,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2883,Z6814,Z2883,Z2883⟩⟩,⟨⟨Z175,Z3843,Z175,Z175⟩,⟨Z952,Z5032,Z952,Z952⟩,⟨(R u106 Z2167 106),Z6062,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3075,(R (R Z7174 u82 82) u88 88),Z3075,Z3075⟩⟩,⟨⟨Z357,Z4170,Z357,Z357⟩,⟨(R u90 Z1267 90),(R Z5216 u20 20),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6240 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3247 63),Z7333,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4730,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1447,(R (R Z5478 u38 38) u102 102),Z1447,Z1447⟩,⟨(R Z2645 u116 116),Z6540,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3437,(R (R Z7636 u94 94) u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3691,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u79 Z751 79),(R Z4924 u20 20),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1894 u38 38),(R (R Z5807 u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2947 113),(R (R Z6914 u82 82) u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3882,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1023,(R (R (R Z5064 u20 20) u38 38) u102 102),Z1023,Z1023⟩,⟨Z2189,Z6130,Z2189,Z2189⟩,⟨Z3124,(R (R Z7206 u82 82) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4334 u38 38) u102 102),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1343,(R Z5257 u20 20),Z1343,Z1343⟩,⟨(R u49 Z2511 49),Z6280,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3264,(R (R Z7490 u88 88) u94 94),Z3264,Z3264⟩⟩,⟨⟨Z586,Z4764,Z586,Z586⟩,⟨(R Z1497 u94 94),Z5596,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2731 113),Z6579,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3500,(R Z7685 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3738,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u15 Z768 15),Z4960,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2016,Z5833,Z2016,Z2016⟩,⟨(R u90 Z2998 90),(R (R Z7050 u82 82) u116 116),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R Z268 u22 22),Z4040,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R Z5118 u38 38) u102 102),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2318,(R (R Z6180 u82 82) u88 88),Z2318,Z2318⟩,⟨(R u127 Z3166 127),(R Z7236 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z455,Z4498,Z455,Z455⟩,⟨Z1388,(R Z5289 u20 20),Z1388,Z1388⟩,⟨(R u113 Z2535 113),(R Z6363 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3296 127),(R (R Z7518 u88 88) u94 94),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4809,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1606,Z5655,Z1606,Z1606⟩,⟨(R u86 Z2783 86),(R Z6638 u104 104),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3555,(R Z7750 u104 104),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3794,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5001,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2083,Z5982,Z2083,Z2083⟩,⟨(R u63 Z3031 63),(R (R Z7121 u94 94) u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4086 u38 38) u102 102),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1181,(R (R Z5162 u38 38) u102 102),Z1181,Z1181⟩,⟨Z2364,(R Z6212 u82 82),Z2364,Z2364⟩,⟨Z3208,(R (R Z7274 u82 82) u104 104),Z3208,Z3208⟩⟩,⟨⟨Z496,(R (R Z4602 u38 38) u102 102),Z496,Z496⟩,⟨Z1425,Z5440,Z1425,Z1425⟩,⟨(R u49 Z2551 49),Z6436,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3357,(R (R (R Z7549 u88 88) u104 104) u116 116),Z3357,Z3357⟩⟩,⟨⟨Z683,Z4854,Z683,Z683⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5707,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z2847 127),(R Z6720 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3647,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z730 15),Z4901,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u100 Z1799 100),Z5752,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R Z6832 u94 94) u104 104),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z179,Z3849,Z179,Z179⟩,⟨Z964,Z5047,Z964,Z964⟩,⟨(R u106 Z2171 106),Z6079,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3086,(R (R Z7185 u82 82) u116 116),Z3086,Z3086⟩⟩,⟨⟨Z372,(R Z4194 u20 20),Z372,Z372⟩,⟨Z1280,(R Z5221 u20 20),Z1280,Z1280⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6248,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3251 127),Z7361,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4738,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1456,Z5487,Z1456,Z1456⟩,⟨(R Z2669 u20 20),Z6554,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3460,(R Z7645 u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3699,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z755 79),(R Z4929 u20 20),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1913,(R (R Z5811 u38 38) u102 102),Z1913,Z1913⟩,⟨Z2961,(R Z6949 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z225 65),Z3974,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u86 Z1051 86),(R Z5070 u20 20),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2238 u108 108),(R Z6144 u104 104),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3128 63),(R (R (R Z7212 u82 82) u88 88) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4360,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1356,(R Z5264 u20 20),Z1356,Z1356⟩,⟨(R u49 Z2517 49),Z6286,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3268 63),(R Z7499 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z602,(R Z4773 u20 20),Z602,Z602⟩,⟨Z1510,Z5607,Z1510,Z1510⟩,⟨(R u113 Z2739 113),(R Z6591 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3521,(R Z7696 u94 94),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3758,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u79 Z788 79),Z4965,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2025 u104 104),Z5859,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u90 Z3004 90),(R Z7083 u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4050,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1132,Z5134,Z1132,Z1132⟩,⟨Z2330,(R Z6188 u82 82),Z2330,Z2330⟩,⟨Z3185,(R (R Z7246 u82 82) u94 94),Z3185,Z3185⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4517 u38 38) u102 102),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1393,(R Z5302 u20 20),Z1393,Z1393⟩,⟨(R u113 Z2539 113),(R (R Z6375 u88 88) u104 104),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3300 127),(R Z7522 u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4834,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1629,Z5662,Z1629,Z1629⟩,⟨(R u86 Z2797 86),(R Z6652 u104 104),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3561,(R Z7763 u116 116),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z139,Z3800,Z139,Z139⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z5008,(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R Z2105 u42 42),Z6015,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3049 127),(R Z7126 u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4100,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1202,Z5170,Z1202,Z1202⟩,⟨Z2378,(R (R Z6222 u82 82) u116 116),Z2378,Z2378⟩,⟨Z3224,(R (R Z7280 u82 82) u116 116),Z3224,Z3224⟩⟩,⟨⟨(R u106 Z500 106),Z4630,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1430,Z5451,Z1430,Z1430⟩,⟨(R (R Z2593 u82 82) u116 116),Z6454,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3378,(R Z7562 u88 88),Z3378,Z3378⟩⟩,⟨⟨Z691,(R (R Z4868 u38 38) u102 102),Z691,Z691⟩,⟨Z1712,(R (R Z5721 u38 38) u102 102),Z1712,Z1712⟩,⟨Z2855,Z6740,Z2855,Z2855⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3665,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z743 79),Z4910,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1848 100),(R (R Z5793 u38 38) u102 102),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2912,(R Z6881 u116 116),Z2912,Z2912⟩⟩,⟨⟨(R u100 Z185 100),Z3866,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z969,Z5052,Z969,Z969⟩,⟨(R u106 Z2181 106),(R Z6104 u82 82),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3093,(R Z7192 u82 82),Z3093,Z3093⟩⟩,⟨⟨Z378,(R (R (R Z4218 u20 20) u38 38) u102 102),Z378,Z378⟩,⟨(R u90 Z1324 90),(R Z5243 u20 20),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2478,Z6256,Z2478,Z2478⟩,⟨(R u127 Z3255 127),(R Z7412 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z562,Z4745,Z562,Z562⟩,⟨Z1469,Z5503,Z1469,Z1469⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6559 u116 116),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3467,Z7650,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3706,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u15 Z760 15),(R Z4934 u20 20),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1922 u102 102),(R (R Z5815 u38 38) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2988 u26 26) u42 42),Z6978,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z233 65),Z3992,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u86 Z1058 86),Z5091,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u44 Z2249 44),(R Z6160 u116 116),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3151 127),(R (R Z7220 u82 82) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4454,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1366,(R (R (R Z5277 u20 20) u38 38) u102 102),Z1366,Z1366⟩,⟨(R u113 Z2526 113),Z6310,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3272 63),(R Z7506 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z612,(R Z4781 u20 20),Z612,Z612⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5623 u38 38) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2753,Z6599,Z2753,Z2753⟩,⟨Z3536,(R (R (R Z7715 u94 94) u104 104) u116 116),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3762,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u79 Z792 79),Z4987,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2038,Z5864,Z2038,Z2038⟩,⟨(R u106 Z3008 106),(R Z7091 u88 88),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u86 Z287 86),Z4064,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1153,Z5140,Z1153,Z1153⟩,⟨Z2343,(R Z6196 u82 82),Z2343,Z2343⟩,⟨Z3196,(R Z7251 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4538,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1404,(R Z5308 u20 20),Z1404,Z1404⟩,⟨(R u49 Z2543 49),(R (R Z6390 u88 88) u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3319,(R (R Z7528 u88 88) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z656 79),Z4838,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1654 u88 88) u94 94),(R (R Z5677 u38 38) u102 102),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u63 Z2815 63),(R Z6664 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3577,Z7796,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3817,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z934,(R (R Z5021 u38 38) u102 102),Z934,Z934⟩,⟨(R u106 Z2112 106),Z6023,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3057 127),Z7143,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4118,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1208 u20 20) u22 22),Z5185,(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,⟨(R u106 Z2386 106),(R Z6227 u82 82),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R Z3228 u94 94),(R Z7292 u82 82),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u106 (R u90 Z505 90) 106),Z4678,(R u106 (R u90 Z505 90) 106),(R u106 (R u90 Z505 90) 106)⟩,⟨(R u90 Z1434 90),Z5458,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u49 Z2597 49),(R Z6482 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3397,(R Z7566 u88 88),Z3397,Z3397⟩⟩,⟨⟨Z695,(R (R Z4873 u38 38) u102 102),Z695,Z695⟩,⟨(R (R Z1736 u36 36) u42 42),Z5726,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2869,(R Z6752 u82 82),Z2869,Z2869⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3686,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z747 79),Z4918,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R (R Z5803 u38 38) u102 102),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116)⟩,⟨(R u49 Z2932 49),(R (R Z6903 u82 82) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z194,Z3875,Z194,Z194⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R Z5058 u20 20),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z6114 u88 88),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R Z3120 u108 108),(R (R Z7202 u82 82) u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4242 u20 20),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R (R (R Z5249 u20 20) u38 38) u102 102),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R Z2504 u104 104),(R Z6268 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3259 127),(R (R Z7437 u94 94) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u44 Z578 44),Z4756,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1491,Z5507,Z1491,Z1491⟩,⟨(R u49 Z2707 49),Z6567,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3493,(R Z7669 u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3729,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u15 Z764 15),Z4954,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2001,Z5826,Z2001,Z2001⟩,⟨Z2992,(R Z7018 u104 104),Z2992,Z2992⟩⟩,⟨⟨Z244,Z4018,Z244,Z244⟩,⟨(R u86 Z1112 86),Z5099,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u44 (R (R Z2264 u36 36) u42 42) 44),(R Z6172 u82 82),(R u44 (R (R Z2264 u36 36) u42 42) 44),(R u44 (R (R Z2264 u36 36) u42 42) 44)⟩,⟨(R u127 Z3162 127),(R Z7230 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4470,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1375,(R (R (R Z5282 u20 20) u38 38) u102 102),Z1375,Z1375⟩,⟨(R u113 Z2531 113),(R Z6354 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3292 127),(R (R Z7512 u88 88) u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z616 u108 108),Z4801,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5650,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6616,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3546,(R (R Z7731 u94 94) u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3767,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4991,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z2051 u36 36) u38 38),Z5870,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z3018,Z7108,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z302 15),Z4078,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1176 u88 88),(R (R Z5157 u38 38) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2348,(R (R Z6206 u82 82) u104 104),Z2348,Z2348⟩,⟨Z3200,(R Z7256 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u106 Z489 106),Z4546,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u90 Z1421 90),(R Z5312 u20 20),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u49 Z2547 49),Z6410,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3325,(R Z7537 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z660 79),Z4848,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5694,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2837 127),Z6700,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3585⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3830,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z948,(R (R Z5026 u38 38) u102 102),Z948,Z948⟩,⟨(R u106 Z2119 106),(R Z6036 u82 82),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3068,(R (R Z7155 u104 104) u116 116),Z3068,Z3068⟩⟩,⟨⟨Z349,(R (R Z4153 u38 38) u102 102),Z349,Z349⟩,⟨(R Z1260 u26 26),Z5192,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2398 u102 102),(R Z6232 u82 82),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3237 63),(R (R Z7313 u88 88) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4710,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1438,(R (R Z5473 u38 38) u102 102),Z1438,Z1438⟩,⟨(R u113 Z2633 113),(R Z6496 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3418,(R Z7612 u104 104),Z3418,Z3418⟩⟩,⟨⟨Z712,Z4880,Z712,Z712⟩,⟨Z1765,Z5740,Z1765,Z1765⟩,⟨Z2875,(R (R Z6799 u88 88) u104 104),Z2875,Z2875⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3642,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z721 u94 94),Z4898,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u100 Z1796 100),Z5749,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2884,Z6816,Z2884,Z2884⟩⟩,⟨⟨(R u100 Z176 100),Z3845,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z960,Z5034,Z960,Z960⟩,⟨(R u106 Z2168 106),Z6064,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u44 Z3079 44),(R Z7176 u82 82),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z365,Z4174,Z365,Z365⟩,⟨(R u90 Z1268 90),(R Z5218 u20 20),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6242,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3248 127),(R Z7355 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4733,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1452,(R (R Z5479 u38 38) u102 102),Z1452,Z1452⟩,⟨Z2652,(R Z6542 u104 104),Z2652,Z2652⟩,⟨Z3452,(R (R Z7640 u94 94) u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3694,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u79 Z752 79),(R Z4925 u20 20),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1896 u38 38),(R (R Z5808 u38 38) u102 102),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2953 113),(R Z6915 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3884,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1044 u22 22),(R Z5067 u20 20),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u44 Z2191 44),Z6132,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3125 63),(R (R Z7207 u82 82) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z406,(R (R Z4336 u38 38) u102 102),Z406,Z406⟩,⟨Z1349,(R (R (R Z5259 u20 20) u38 38) u102 102),Z1349,Z1349⟩,⟨(R u49 Z2514 49),(R Z6282 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3265 63),(R Z7491 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z593,Z4765,Z593,Z593⟩,⟨Z1499,(R (R Z5599 u38 38) u102 102),Z1499,Z1499⟩,⟨(R u113 Z2732 113),Z6580,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3501,(R (R Z7690 u94 94) u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3739,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u79 Z785 79),Z4962,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2019,Z5853,Z2019,Z2019⟩,⟨(R u106 (R u90 Z3001 90) 106),Z7058,(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4042,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),Z5124,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94)⟩,⟨Z2319,(R Z6182 u82 82),Z2319,Z2319⟩,⟨Z3177,(R Z7237 u82 82),Z3177,Z3177⟩⟩,⟨⟨Z459,Z4502,Z459,Z459⟩,⟨Z1389,(R Z5299 u20 20),Z1389,Z1389⟩,⟨(R u113 Z2536 113),(R Z6368 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3297 127),(R (R (R Z7519 u88 88) u94 94) u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4811,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1617,Z5659,Z1617,Z1617⟩,⟨(R u86 Z2788 86),(R Z6640 u104 104),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3557,(R (R Z7751 u104 104) u116 116),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3795,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5003 u38 38) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2095,Z5983,Z2095,Z2095⟩,⟨(R u63 Z3036 63),(R Z7122 u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4087 u38 38) u102 102),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1190,(R (R Z5163 u38 38) u102 102),Z1190,Z1190⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6218 u82 82),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3211,(R (R (R Z7275 u82 82) u104 104) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u90 Z497 90),(R (R Z4606 u38 38) u102 102),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1427,Z5443,Z1427,Z1427⟩,⟨(R u113 Z2572 113),(R Z6440 u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3373,(R (R Z7550 u88 88) u104 104),Z3373,Z3373⟩⟩,⟨⟨Z688,Z4855,Z688,Z688⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5717 u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2849 127),Z6727,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3649,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z732 15),(R Z4904 u20 20),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1800 100),(R (R Z5790 u38 38) u102 102),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6837 u94 94),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u100 Z180 100),Z3854,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z965,Z5049,Z965,Z965⟩,⟨(R u106 Z2172 106),Z6080,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u44 Z3087 44),(R Z7186 u82 82),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z374,(R Z4210 u20 20),Z374,Z374⟩,⟨Z1287,(R Z5235 u20 20),Z1287,Z1287⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6250 u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3252 127),(R (R Z7400 u88 88) u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4739,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1464,Z5495,Z1464,Z1464⟩,⟨(R (R Z2670 u20 20) u36 36),Z6556,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3462,Z7646,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3701,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z757 79),(R Z4931 u20 20),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1918 u102 102),(R (R Z5812 u38 38) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2965,(R Z6955 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z226 65),Z3976,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u86 Z1052 86),(R Z5071 u20 20),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2240 u108 108),Z6148,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3136 63),(R (R Z7213 u82 82) u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4362,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1362,(R Z5265 u20 20),Z1362,Z1362⟩,⟨(R u49 Z2518 49),Z6288,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3269 63),(R (R Z7501 u88 88) u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z603,(R (R (R Z4775 u20 20) u38 38) u102 102),Z603,Z603⟩,⟨Z1516,(R (R Z5619 u38 38) u102 102),Z1516,Z1516⟩,⟨(R u113 Z2743 113),(R Z6592 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3522,(R (R Z7698 u94 94) u104 104),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z88,Z3759,Z88,Z88⟩,⟨(R u79 Z789 79),Z4979,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z2027 u104 104),Z5860,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u106 Z3005 106),(R (R Z7084 u88 88) u94 94),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4054 u20 20),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1136,Z5135,Z1136,Z1136⟩,⟨Z2338,(R (R Z6190 u82 82) u94 94),Z2338,Z2338⟩,⟨Z3189,(R (R Z7247 u82 82) u94 94),Z3189,Z3189⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4518 u38 38) u102 102),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1394,(R Z5303 u20 20),Z1394,Z1394⟩,⟨(R u113 Z2540 113),(R Z6378 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3316,(R Z7523 u88 88),Z3316,Z3316⟩⟩,⟨⟨(R u79 Z646 79),Z4835,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1630,(R (R Z5672 u38 38) u102 102),Z1630,Z1630⟩,⟨(R Z2800 u102 102),Z6659,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3572,(R Z7766 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z141,Z3810,Z141,Z141⟩,⟨(R (R Z887 u20 20) u22 22),Z5009,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R Z2107 u42 42),Z6016,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3050 127),(R Z7130 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4106,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1203 u20 20) u22 22),Z5178,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u106 Z2380 106),(R (R Z6223 u82 82) u116 116),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R Z3225 u94 94),(R (R Z7287 u82 82) u116 116),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u106 (R u90 Z501 90) 106),Z4634,(R u106 (R u90 Z501 90) 106),(R u106 (R u90 Z501 90) 106)⟩,⟨(R u90 Z1431 90),Z5453,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2594,Z6455,Z2594,Z2594⟩,⟨Z3380,(R Z7563 u88 88),Z3380,Z3380⟩⟩,⟨⟨Z692,(R (R Z4870 u38 38) u102 102),Z692,Z692⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z5722 u38 38) u102 102),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨Z2859,Z6744,Z2859,Z2859⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3670,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z744 79),(R (R Z4912 u38 38) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R (R Z5794 u38 38) u102 102),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116)⟩,⟨(R u49 Z2914 49),Z6883,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u100 Z186 100),Z3868,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1004,Z5053,Z1004,Z1004⟩,⟨(R u106 Z2182 106),Z6106,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3110,(R (R Z7195 u82 82) u104 104),Z3110,Z3110⟩⟩,⟨⟨Z380,(R (R (R Z4219 u20 20) u38 38) u102 102),Z380,Z380⟩,⟨(R u90 Z1330 90),(R Z5244 u20 20),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R (R Z2501 u104 104) u108 108),Z6260,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3256 127),Z7413,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z565,Z4747,Z565,Z565⟩,⟨Z1470,Z5504,Z1470,Z1470⟩,⟨Z2700,(R Z6560 u116 116),Z2700,Z2700⟩,⟨Z3488,Z7651,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3725,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u15 Z761 15),(R Z4935 u20 20),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1923,(R (R Z5816 u38 38) u102 102),Z1923,Z1923⟩,⟨(R (R Z2989 u26 26) u42 42),(R (R Z6985 u94 94) u104 104),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z237 65),Z4006,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1063,(R (R Z5093 u38 38) u102 102),Z1063,Z1063⟩,⟨(R u44 Z2252 44),Z6164,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3152 127),(R (R Z7224 u82 82) u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4458,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1369,(R (R (R Z5279 u20 20) u38 38) u102 102),Z1369,Z1369⟩,⟨(R u113 Z2527 113),Z6316,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3273 63),(R (R Z7509 u88 88) u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4782 u20 20),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5624 u38 38) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2755,Z6600,Z2755,Z2755⟩,⟨Z3539,(R (R Z7716 u94 94) u104 104),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3763,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u79 Z793 79),Z4988,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2039,Z5865,Z2039,Z2039⟩,⟨(R u90 Z3009 90),(R (R Z7092 u88 88) u116 116),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u86 Z290 86),Z4070,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1154,Z5144,Z1154,Z1154⟩,⟨Z2344,(R Z6200 u82 82),Z2344,Z2344⟩,⟨Z3197,(R Z7253 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z4540,(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1413,(R Z5309 u20 20),Z1413,Z1413⟩,⟨(R u49 Z2544 49),(R Z6398 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3320,(R Z7529 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4840 u38 38) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1655 u94 94),(R (R Z5678 u38 38) u102 102),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u63 Z2824 63),Z6670,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3578,(R (R Z7831 u104 104) u116 116),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3823,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z935,(R (R Z5023 u38 38) u102 102),Z935,Z935⟩,⟨(R u106 Z2113 106),Z6027,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3061 127),(R Z7145 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4138,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1235,Z5187,Z1235,Z1235⟩,⟨(R u106 Z2387 106),(R Z6228 u82 82),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R Z3229 u94 94),(R Z7308 u88 88),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z512,Z4686,Z512,Z512⟩,⟨(R u90 Z1435 90),Z5460,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u49 Z2598 49),(R Z6483 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3399,Z7568,Z3399,Z3399⟩⟩,⟨⟨Z702,(R (R Z4874 u38 38) u102 102),Z702,Z702⟩,⟨(R (R Z1737 u38 38) u42 42),Z5728,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2870,(R Z6794 u88 88),Z2870,Z2870⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3688,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z748 79),Z4919,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R (R Z5804 u38 38) u102 102),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116)⟩,⟨(R u113 Z2940 113),(R Z6905 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3879,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1020 u82 82) u116 116),(R Z5060 u20 20),(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z6116 u88 88),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R Z7203 u82 82) u88 88),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4246 u20 20),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),(R Z5254 u20 20),(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨(R (R Z2505 u104 104) u108 108),Z6270,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3260 127),(R Z7446 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u44 Z580 44),Z4757,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R Z1494 u94 94),Z5587,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2718 49),Z6568,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3495,(R (R Z7670 u104 104) u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3732,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u15 Z765 15),Z4955,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2002,Z5827,Z2002,Z2002⟩,⟨(R u106 Z2994 106),(R (R Z7039 u82 82) u88 88),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z247,Z4034,Z247,Z247⟩,⟨(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),Z5100,(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94)⟩,⟨(R u44 (R (R Z2268 u36 36) u42 42) 44),(R Z6174 u82 82),(R u44 (R (R Z2268 u36 36) u42 42) 44),(R u44 (R (R Z2268 u36 36) u42 42) 44)⟩,⟨(R u127 Z3163 127),(R (R Z7231 u82 82) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4478 u38 38) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1376,(R (R (R Z5283 u20 20) u38 38) u102 102),Z1376,Z1376⟩,⟨(R u113 Z2532 113),(R (R Z6358 u88 88) u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3293 127),(R (R Z7513 u88 88) u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z617 u108 108),Z4802,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5651,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6620 u116 116),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3547,(R Z7741 u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3769,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4993 u38 38) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5891,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u63 Z3019 63),(R Z7118 u94 94),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z305 15),Z4079,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1177 u88 88),(R (R Z5159 u38 38) u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2351,(R (R Z6208 u82 82) u104 104),Z2351,Z2351⟩,⟨Z3201,(R (R Z7265 u82 82) u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u90 Z491 90),Z4550,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1422 90),Z5431,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u49 Z2548 49),Z6412,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3351,(R (R Z7539 u88 88) u104 104),Z3351,Z3351⟩⟩,⟨⟨Z671,(R (R Z4850 u38 38) u102 102),Z671,Z671⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5699,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2840 127),(R Z6704 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3589⟩⟩,⟨⟨⟨Z172,Z3831,Z172,Z172⟩,⟨Z949,(R (R Z5027 u38 38) u102 102),Z949,Z949⟩,⟨Z2122,Z6038,Z2122,Z2122⟩,⟨Z3071,(R Z7156 u104 104),Z3071,Z3071⟩⟩,⟨⟨Z353,(R (R Z4154 u38 38) u102 102),Z353,Z353⟩,⟨(R u90 Z1262 90),(R Z5209 u20 20),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2401,Z6234,Z2401,Z2401⟩,⟨(R u63 Z3239 63),(R Z7318 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z529 15),Z4714,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1439,(R (R Z5475 u38 38) u102 102),Z1439,Z1439⟩,⟨(R u113 Z2634 113),(R Z6500 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3420,(R Z7630 u116 116),Z3420,Z3420⟩⟩,⟨⟨Z715,Z4890,Z715,Z715⟩,⟨Z1782,Z5741,Z1782,Z1782⟩,⟨Z2878,(R Z6802 u88 88),Z2878,Z2878⟩,Z3635⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29880 ok29880)
